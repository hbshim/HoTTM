;;; hottm-pg-discovery.el --- Live Rocq completion for Proof General  -*- lexical-binding: t; -*-

;; Copyright (C) 2026 Hyungbo Shim
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Loaded by hottm-pg.el.  Each explicit interaction owns a fresh inventory.
;; The minibuffer and completion at point share filtering, type batches and
;; optional previews.  Choosing a name inserts its spelling literally.

;;; Code:

(require 'cl-lib)
(require 'subr-x)

(defvar proof-script-buffer)
(defvar proof-shell-buffer)
(defvar proof-action-list)
(defvar proof-second-action-list)
(defvar proof-shell-error-regexp)
(defvar coq-error-regexp)
(defvar coq-commands-db)
(defvar coq-tactics-db)
(defvar coq-solve-tactics-db)
(defvar coq-tacticals-db)
(defvar hottm-pg--eldoc-generation)
(defvar hottm-pg--reading)
(defvar hottm-pg--documentation-file)
(defvar marginalia-annotators)
(declare-function proof-queue-or-locked-end "proof-script" ())
(declare-function hottm-pg--session "hottm-pg" ())
(declare-function hottm-pg--query "hottm-pg" (session command &optional optional))
(defvar hottm-pg--observer-failure)
(declare-function hottm-pg--project-root "hottm-pg" (file))
(declare-function hottm-pg--read-registry "hottm-pg" (file visit))
(declare-function hottm-pg--id-char-p "hottm-pg" (ch &optional initial))
(declare-function hottm-pg--name-p "hottm-pg" (name &optional single))
(declare-function hottm-pg--page "hottm-pg" (session name))
(declare-function vertico--candidate "ext:vertico" (&optional hl))

(defcustom hottm-pg-command-entries nil
  "Additional or preferred vernacular completions.
Each entry is (LABEL :insert TEXT :annotation DESCRIPTION).  Both
properties are optional.  A matching LABEL overrides a discovered
command.  For example, (\"Prod Inductive\" :insert \"Prod Inductive \"
:annotation \"Structure with generated predicates\")."
  :type '(repeat (cons string (plist :options ((:insert string) (:annotation string)))))
  :group 'hottm-pg)

(cl-defstruct (hottm-pg--item (:constructor hottm-pg--item (kind &optional signature full insert)))
  kind signature full insert)

(defvar proof-shell-annotated-prompt-regexp)
(defvar proof-shell-busy)
(defvar proof-marker)
(defvar-local hottm-pg--direct-input nil)

(defun hottm-pg--observe-input (&rest _)
  "Notice shell RET, which bypasses PG's queue and insert hook.
PG itself sets `proof-marker' at point immediately before sending."
  (when (and (eq (current-buffer) (bound-and-true-p proof-shell-buffer))
             (derived-mode-p 'coq-shell-mode)
             (bound-and-true-p proof-marker) (marker-position proof-marker)
             (or (not (= proof-marker (point))) (stringp hottm-pg--reading)))
    (let ((input (buffer-substring-no-properties
                  (process-mark (get-buffer-process (current-buffer))) (point))))
      (if (= proof-marker (point))
          ;; A queued command may arrive while a synchronous query waits.
          (unless (or (equal input hottm-pg--reading)
                      (equal input (subst-char-in-string ?\n ?\s hottm-pg--reading)))
            (cl-incf hottm-pg--eldoc-generation))
        (cl-incf hottm-pg--eldoc-generation)
        ;; After arbitrary multiline input there is no PG action to await.
        ;; A single Import is safe once its own prompt has arrived.
        (setq hottm-pg--direct-input
              (if (and (not hottm-pg--direct-input) (not proof-shell-busy)
                       (string-match-p "\\`[ \t]*Import[ \t]+[[:alnum:]_'. \t]+\\.[ \t]*\\'" input)
                       (not (string-match-p "\\.[ \t]+[^ \t]" input)))
                  (point-marker) 'unknown))))))

(defun hottm-pg--state ()
  "Identify the current script, process, accepted extent and command generation."
  (unless (and (derived-mode-p 'coq-mode) (eq (current-buffer) (bound-and-true-p proof-script-buffer)))
    (user-error "Process a command in this Rocq script first"))
  (when (or (bound-and-true-p proof-action-list) (bound-and-true-p proof-second-action-list))
    (user-error "Proof General has queued commands"))
  (let ((session (hottm-pg--session)))
    (with-current-buffer proof-shell-buffer
      (when hottm-pg--observer-failure
        (user-error "Discovery disabled for this Rocq session. Restart to retry"))
      (let ((end (process-mark (nth 1 session))))
        (unless (= end (point-max)) (user-error "Unsent input in the Rocq shell"))
        (when hottm-pg--direct-input
          (unless (and (markerp hottm-pg--direct-input)
                       (save-excursion
                         (goto-char end)
                         (skip-chars-backward " \t\n\r")
                         (let ((last (point)))
                           (and (re-search-backward proof-shell-annotated-prompt-regexp
                                                    hottm-pg--direct-input t)
                                (>= (match-end 0) last)))))
            (user-error "Wait for the shell import or resume processing through Proof General"))
          (setq hottm-pg--direct-input nil)))
      (cons hottm-pg--eldoc-generation (cdr session)))))

(defun hottm-pg--inventory-query (session command)
  ;; A symbol called Error and the option "Coqtop Exit On Error:" both
  ;; match PG's unanchored error regexp. Keep genuine error headers active.
  (let* ((coq-error-regexp "^\\(?:Toplevel input,\\|Anomaly:\\|Syntax error:\\|User [Ee]rror:\\)")
         (proof-shell-error-regexp coq-error-regexp))
    (hottm-pg--query session command t)))

(defun hottm-pg--native-query (session op &rest args)
  "Request one framed reply from the optional editor plugin through PG."
  (let* ((token (md5 (format "%S/%s" (current-time) (emacs-pid))))
         (cmd (pcase op ("names" "HoTTMInventory") ("types" "HoTTMTypes") ("verify" "HoTTMVerify")))
         (reply (hottm-pg--query
                 session (concat cmd " " (mapconcat
                                         (lambda (arg) (concat "\"" (string-replace "\"" "\"\"" arg) "\""))
                                         (cons token args) " "))))
         (case-fold-search nil))
    (unless (string-match
             (concat "\\`[ \t\n]*HMI " token " " op " \\([0-9]+\\) \\([a-f0-9]\\{32\\}\\)\n") reply)
      (user-error "Stale or invalid Rocq completion header"))
    (let* ((count (string-to-number (match-string 1 reply))) (digest (match-string 2 reply))
           (pos (match-end 0)) (trailer (concat "\nEND " token)))
      (unless (and (string-suffix-p trailer reply) (<= pos (- (length reply) (length trailer))))
        (user-error "Truncated Rocq completion reply"))
      (let* ((raw (base64-decode-string (substring reply pos (- (length trailer)))))
             (rows (split-string (decode-coding-string raw 'utf-8-unix) "\n" t)))
        (unless (and (equal (md5 raw nil nil 'binary) digest) (= count (length rows)))
          (user-error "Incomplete Rocq completion reply"))
        (mapcar (lambda (line) (split-string line "\t" nil)) rows)))))

(defun hottm-pg--native-names (session table)
  (dolist (row (hottm-pg--native-query session "names"))
    (pcase-let ((`(,name ,full ,kind) row))
      (when (or (/= (length row) 3) (gethash name table))
        (user-error "Malformed or ambiguous Rocq inventory entry %s" name))
      (puthash name (hottm-pg--item kind nil (unless (string-empty-p full) full)) table))))

(defun hottm-pg--search-names (session table &optional owner)
  "Read stock Search results, resolving collisions with the local context."
  (let ((text (or (hottm-pg--inventory-query session (if owner (concat "Search _ inside " owner) "Search _")) ""))
        (pos 0) conflicts)
    ;; Printing options can hide all signatures or wrap them on indented lines.
    (while (string-match "^\\([^[:space:]:]+\\)\\(?::\\(.*\\(?:\n[ \t]+.*\\)*\\)\\)?$" text pos)
      (setq pos (match-end 0))
      (let ((name (match-string 1 text)) (type (match-string 2 text)))
        (when (hottm-pg--name-p name)
          (if (gethash name table)
              (cl-pushnew name conflicts :test #'equal)
            (puthash name (hottm-pg--item "name" type) table)))))
    ;; Search may print an imported object and a local as the same word.
    ;; Use Locate only for those collisions. Avoid attributing either type
    ;; to the other, even when both have exactly the same type.
    (dolist (name conflicts)
      (let ((reply (or (hottm-pg--query session (concat "Locate " name) t) "")) (start 0))
        (puthash name (hottm-pg--item "variable") table)
        (while (string-match "^\\(Constant\\|Inductive\\|Constructor\\) \\([^[:space:]]+\\)" reply start)
          (setq start (match-end 0))
          (let ((full (match-string 2 reply)))
            (when (string-search "." full)
              (puthash full (hottm-pg--item (downcase (match-string 1 reply)) nil full) table))))))))

(defun hottm-pg--grammar-argument (arg)
  "Translate a grammar nonterminal into a short invocation hint."
  (pcase arg
    ((or "ident" "q_ident" "identref" "preident" "hyp" "name" "ident_decl") "id")
    ((or "constr" "lconstr" "uconstr" "constr_with_bindings_arg" "open_constr") "term")
    ((or "reference" "q_reference" "smart_global" "global" "qualid") "name")
    ("q_hintdb" "database")
    ("q_intropattern" "pattern")
    ((or "SELF" "NEXT" "ltac_expr" "ltac2_expr" "generic_tactic") "tactic")
    ((or "induction_clause_list" "q_induction_clause") "term")
    ((or "q_rewriting" "oriented_rewriter") "equality")
    ((or "binder" "binders") "binders")
    ((or "dirpath" "filtered_import") "module")
    ((or "natural" "integer" "int") "n")
    ("gallina" "declaration")
    ("hit_input" "signature")
    ((or "q_intropatterns" "ne_intropatterns") "patterns")
    ((or "q_clause" "clause") "clause")
    ((or "string" "ne_string") "string")
    ((or "q_bindings" "bindings") "bindings")
    ("tacdef_body" "name args := tactic")
    ("tac2def_syn" "syntax := expression")))

(defun hottm-pg--invocation (parts)
  "Translate the leading arguments of a printed grammar rule."
  (let (args)
    (while (and parts (< (length args) 6))
      (let ((part (pop parts)))
        (cond
         ((string-match "\\`OPT +\\[ +\\(?:IDENT +\\)?\"\\([[:alpha:]]+\\)\"" part)
          (let ((literal (match-string 1 part)) group)
            (while (and parts (not (string-search "]" part)))
              (setq part (pop parts))
              (push (string-trim-right part " *\\].*") group))
            (push (concat "[" (string-join
                                (delq nil (list literal (hottm-pg--invocation (nreverse group)))) " ")
                          "]") args)))
         ((string-match "\\`\\(?:IDENT +\\)?\"\\([[:alpha:]]+\\)\"\\'" part)
          (push (match-string 1 part) args))
         ((string-match "\\`\\(?:\\(OPT\\|LIST[01]\\) +\\)?\\(?:\\[ +\\)?\\([[:alnum:]_]+\\)" part)
          (let* ((mult (match-string 1 part))
                 (arg (hottm-pg--grammar-argument (match-string 2 part))))
            (when arg
              (push (pcase mult ("OPT" (concat "[" arg "]"))
                           ((or "LIST0" "LIST1") (concat arg "…")) (_ arg)) args)))))))
    (when args (string-join (nreverse args) " "))))

(defun hottm-pg--grammar-rule (rule)
  "Return the literal head and abbreviated argument pattern of RULE."
  (let ((parts (split-string rule ";[ \t\n]*" t "[ \t\n]+")) words)
    (while (equal (car parts) "ghost") (pop parts))
    (while (and parts
                (string-match "\\`\\(?:IDENT[ \t\n]+\\)?\"\\([[:alpha:]_][[:alnum:]_']*!?\\)\"\\'" (car parts)))
      (push (match-string 1 (pop parts)) words))
    (when words
      (let ((name (string-join (nreverse words) " ")))
        (when (equal (car parts) "\"?\"") (pop parts) (setq name (concat name "?")))
        (cons name (hottm-pg--invocation parts))))))

(defun hottm-pg--grammar (text table kind &optional prefix)
  "Collect literal productions of TEXT, ignoring nested alternatives."
  (let ((case-fold-search nil))
    (dolist (rule (split-string (replace-regexp-in-string "\n    +\\([^ |\n]\\)" " \\1" text) "\n" t))
      (when (string-match "^  [|[] +\\(.+?\\)\\(?: \\] \\]\\| \\]\\)?$" rule)
        (when-let* ((entry (hottm-pg--grammar-rule (match-string 1 rule))))
          (let* ((name (concat prefix (car entry)))
                 (hint (cdr entry))
                 (old (gethash name table)))
            ;; Keep the first grammar alternative at a given precedence.
            (unless (and old (equal kind (hottm-pg--item-kind old)))
              (puthash name (hottm-pg--item kind hint) table))))))))

(defun hottm-pg--tactics (session grammar table)
  (let ((ltac2 (string-search "\"Ltac2\";" grammar)))
    (dolist (line (split-string (or (hottm-pg--query session "Print Ltac Signatures" t) "") "\n" t))
      (when (string-match "\\`\\([^ \t]+\\)\\(?: +\\(.*\\)\\)?\\'" line)
        (let ((name (match-string 1 line)) (args (match-string 2 line)))
          (when (hottm-pg--name-p name)
            (puthash name (hottm-pg--item "Ltac" args) table)))))
    (when ltac2
      (let ((signatures (or (hottm-pg--query session "Print Ltac2 Signatures" t) "")))
        (dolist (line (split-string (replace-regexp-in-string "\n[ \t]+" " " signatures) "\n" t))
          (when (string-match "\\`\\([^ \t]+\\) +: +\\(.+\\)\\'" line)
            (let ((name (match-string 1 line)) (type (match-string 2 line)))
              (when (hottm-pg--name-p name)
                (puthash name (hottm-pg--item
                               (if (string-match-p "\\(?:\\`\\|-> \\)unit\\'" type) "Ltac2" "function")
                               type nil (and (equal type "unit -> unit") (concat name " ()")))
                         table)))))))
    ;; Prefer a notation's spelling and argument pattern to its implementation.
    (hottm-pg--grammar (or (hottm-pg--query session "Print Grammar tactic" t) "") table "tactic")
    (when ltac2
      (hottm-pg--grammar (or (hottm-pg--query session "Print Grammar ltac2" t) "") table "notation")
      ;; Identifier aliases such as Ltac2's refine have no production or
      ;; signature of their own. Require a matching live primitive as well
      ;; as a PG entry, and distinguish these suggestions from live syntax.
      (dolist (entry (append coq-tactics-db coq-solve-tactics-db coq-tacticals-db))
        (let ((name (car entry)))
          (when (and (stringp name) (not (gethash name table))
                     (or (gethash (concat "Control." name) table)
                         (gethash (concat "Std." name) table)))
            (puthash name (hottm-pg--item "PG hint") table)))))))

(defun hottm-pg--commands (session grammar table)
  (hottm-pg--grammar grammar table "command")
  (let ((tokens (hottm-pg--query session
                 "Print Grammar thm_token assumption_token assumptions_token def_token finite_token inductive_token" t)))
    (if tokens (hottm-pg--grammar tokens table "declaration")
      (dolist (entry coq-commands-db)
        (when (and (stringp (car entry)) (not (gethash (car entry) table)))
          (puthash (car entry) (hottm-pg--item "PG template") table)))))
  (hottm-pg--grammar (or (hottm-pg--query session "Print Grammar printable" t) "") table "query" "Print ")
  (dolist (head '("Print HoTTM Names" "HoTTMInventory" "HoTTMTypes" "HoTTMVerify"))
    (remhash head table))
  ;; Locality attributes, export tokens and plugin-specific nonterminals
  ;; do not appear as literal prefixes in the top-level grammar.
  (dolist (pair '(("Local" . "Definition") ("Local" . "Notation")
                  ("Local" . "Lemma") ("Local" . "Instance") ("Local" . "Open Scope")
                  ("Global" . "Instance") ("Global" . "Notation")
                  ("Require" . "Import") ("Require" . "Export")
                  ("Univalence" . "Definition")))
    (when (and (gethash (cdr pair) table)
               (or (member (car pair) '("Local" "Global")) (gethash (car pair) table)))
      (puthash (concat (car pair) " " (cdr pair)) (hottm-pg--item "command") table)))
  (when (string-match-p "\"Prod\";[ \t\n]+prod_inductive" grammar)
    (remhash "Prod" table)
    (if (string-match-p "HoTTM\\.Foundation\\.BasicTypes" (or (hottm-pg--query session "Print Libraries" t) ""))
        (progn
          (dolist (name '("Class" "Record" "Variant" "Prod Inductive" "Higher Inductive"))
            (remhash name table))
          (puthash "Structure" (hottm-pg--item "structure" "name := field : A; next : B field") table)
          (puthash "Inductive" (hottm-pg--item "constructors" "name : Type := | constructor : name") table)
          (puthash "CoInductive" (hottm-pg--item "constructors" "ordinary coinductive family") table)
          (puthash "Inductive?" (hottm-pg--item "preview" "higher constructors and computation laws") table))
      (puthash "Prod Inductive" (hottm-pg--item "structure" "name := field : A; next : B field") table)))
  (when (string-match-p "\"Print\";[ \t\n]+structure reference" grammar)
    (puthash "Print Structure" (hottm-pg--item "query" "record or constructor") table)
    (puthash "Print Prod Constructors" (hottm-pg--item "query" "constructor fields") table))
  (let ((options (or (hottm-pg--inventory-query session "Print Options") "")) (pos 0))
    (while (string-match "^  \\([^:\n]+\\): \\(on\\|off\\)$" options pos)
      (setq pos (match-end 0))
      (let ((name (match-string 1 options)) (value (match-string 2 options)))
        (dolist (verb '("Set " "Unset "))
          (puthash (concat verb name) (hottm-pg--item "option" (concat "currently " value)) table))))))

(cl-defstruct (hottm-pg--view (:constructor hottm-pg--view))
  source state choices descriptions native start end tick)

(defun hottm-pg--discover (category &optional view)
  "Read one fresh index for CATEGORY.  Only VIEW retains it during a read."
  (let* ((state (hottm-pg--state))
         (session (hottm-pg--session))
         (index (make-hash-table :test #'equal))
         (grammar (hottm-pg--query session "Print Grammar vernac")))
    (pcase category
      ('hottm-pg-name
       (if (string-search "\"HoTTMInventory\"" grammar)
           (progn
             (when view (setf (hottm-pg--view-native view) t))
             (hottm-pg--native-names session index))
         (hottm-pg--search-names session index))
       (when (zerop (hash-table-count index))
         (user-error "Rocq returned no names in this environment")))
      ('hottm-pg-tactic (hottm-pg--tactics session grammar index))
      ('hottm-pg-command (hottm-pg--commands session grammar index)))
    (unless (equal state (hottm-pg--state)) (user-error "Rocq changed during discovery"))
    index))

;;;; Completion and presentation

(defface hottm-pg-kind '((t :inherit font-lock-keyword-face :weight normal))
  "Declaration kind or tactic language." :group 'hottm-pg)
(defface hottm-pg-signature '((t :inherit font-lock-type-face))
  "Mathematical type or syntax hint." :group 'hottm-pg)
(defface hottm-pg-origin '((t :inherit completions-annotations))
  "Module qualifier." :group 'hottm-pg)

(defvar hottm-pg--choices nil "Candidate table during a Rocq minibuffer read.")
(defvar hottm-pg--descriptions nil)
(defvar hottm-pg--preview nil)
(defvar hottm-pg--source nil)

(defun hottm-pg--descriptions (file)
  "Read the first prose reference for each documented object in FILE."
  (let ((docs (make-hash-table :test #'equal)))
    (when (and file (file-readable-p file))
      (with-temp-buffer
        (hottm-pg--read-registry
         file (lambda (entry _beg _end)
                (when-let* ((prose (cl-find-if #'stringp (cddr entry))))
                  (puthash (car entry) prose docs))))))
    docs))

(defun hottm-pg--abbreviate (str width &optional owner)
  "Fit STR in WIDTH columns, eliding repeated OWNER qualifiers if needed."
  (let ((case-fold-search nil)
        (s (string-trim (replace-regexp-in-string "[ \t\n\r]+" " " (or str "")))))
    ;; Elide a whole telescope before cutting into the result. Commas
    ;; inside dependent binder types do not end the telescope.
    (when (and (> (string-width s) width) (string-match "\\`\\(∏\\|∀\\|forall\\) " s))
      (let ((quantifier (match-string 1 s)) (depth 0) (pos (match-end 0)))
        (while (and (< pos (length s)) (not (and (zerop depth) (= (aref s pos) ?,))))
          (pcase (aref s pos)
            ((or ?\( ?\{ ?\[) (cl-incf depth))
            ((or ?\) ?\} ?\]) (cl-decf depth)))
          (cl-incf pos))
        (when (< pos (length s))
          (setq s (concat quantifier " …" (substring s pos))))))
    ;; For an annotated projection, its owner is already visible at left.
    ;; Shorten sibling fields only at identifier boundaries.
    (when (and owner (> (string-width s) width))
      (setq s (replace-regexp-in-string
               (concat "\\(?:\\`\\|[^[:alnum:]_'.]\\)\\(" (regexp-quote owner) "\\.\\)")
               "" s t t 1)))
    (cond
     ((<= (string-width s) width) s)
     ;; Keep the last complete result instead of half of an argument.
     ((and (string-match ".* \\(→\\|->\\) " s)
           (<= (+ 2 (string-width (substring s (match-beginning 1)))) width))
      (concat "… " (substring s (match-beginning 1))))
     ((< width 22) (truncate-string-to-width s width nil nil "…"))
     (t
      (let* ((tail (/ width 2))
             (left (truncate-string-to-width s (- width tail 3)))
             (right (truncate-string-to-width s (string-width s) (- (string-width s) tail))))
        (concat (replace-regexp-in-string " [^ ]*\\'" "" left) " … "
                (replace-regexp-in-string "\\`[^ ]* " "" right)))))))

(defun hottm-pg--annotation (name &optional view)
  "Format NAME using the active snapshot, with an optional focused VIEW."
  (when-let* ((item (and hottm-pg--choices (gethash name hottm-pg--choices))))
    (let* ((full (hottm-pg--item-full item))
           (kind (hottm-pg--item-kind item))
           (doc (and full hottm-pg--descriptions (gethash full hottm-pg--descriptions)))
           (signature (hottm-pg--item-signature item))
           (owner (and (equal kind "field") (string-match "\\([^.]+\\)\\.[^.]+\\'" name)
                       (match-string 1 name)))
           (width (window-body-width (or (active-minibuffer-window) (selected-window))))
           (start (max (+ 2 (string-width name)) (min 37 (/ width 3))))
           (space (- width start 3))
           (body (pcase view
                   ('origin (when (and full (not (equal full name)))
                              (string-remove-suffix (concat "." name) full)))
                   ('signature signature)
                   (_ (or doc signature))))
           (show-kind (or (eq view 'origin) (not body) (string-empty-p body)
                          (and (not view) (not doc) (> space 47)
                               (not (member kind '("name" "command" "notation" "tactic"))))))
           (badge (if (and show-kind (<= (+ 2 (string-width kind)) space))
                      (concat (propertize kind 'face 'hottm-pg-kind) "  ") ""))
           (room (- space (string-width badge))))
      (when (> space 4)
        (concat (make-string (- start (string-width name)) ?\s)
                badge
                (when (and body (> room 3))
                  (propertize (hottm-pg--abbreviate body room (when (eq body signature) owner))
                              'face (cond ((eq view 'origin) 'hottm-pg-origin)
                                          ((and (not view) doc) 'default)
                                          (t 'hottm-pg-signature)))))))))

(defun hottm-pg-annotate-signature (candidate)
  "Show the type or invocation of CANDIDATE."
  (hottm-pg--annotation candidate 'signature))

(defun hottm-pg-annotate-origin (candidate)
  "Show the declaration kind and provenance of CANDIDATE."
  (hottm-pg--annotation candidate 'origin))

(with-eval-after-load 'marginalia
  (dolist (category '(hottm-pg-name hottm-pg-tactic hottm-pg-command))
    (unless (assq category marginalia-annotators)
      (push (list category 'builtin #'hottm-pg-annotate-signature
                  #'hottm-pg-annotate-origin 'none)
            marginalia-annotators))))

;;;; Shared name completion

(defvar hottm-pg--name-view nil "Live snapshot during a name minibuffer read.")
(defvar completion-in-region--data)
(declare-function hottm-pg--name-bounds "hottm-pg" (&optional partial))
(declare-function hottm-pg--code-p "hottm-pg" (pos))
(declare-function hottm-pg--term-bounds "hottm-pg" (begin &optional partial-end))
(declare-function hottm-pg--single-term-p "hottm-pg" (text))
(declare-function hottm-pg--expanded "hottm-pg" (about))
(declare-function hottm-pg--leaf "hottm-pg" (name))
(declare-function hottm-pg--inheritance-context "hottm-pg" ())
(declare-function hottm-pg--inherited-fields "hottm-pg" (session owner))
(declare-function hottm-pg--remaining-fields "hottm-pg" (fields text))
(declare-function hottm-pg--eldoc-text "hottm-pg" (beg end))

(defun hottm-pg--same-field-p (view &optional completed)
  "Check only the buffer and editable field of VIEW.
An active frontend can edit its filter.  Some frontends also call
`test-completion' with COMPLETED after replacing the field themselves."
  (let ((start (hottm-pg--view-start view)) (end (hottm-pg--view-end view)))
    (and (eq (current-buffer) (hottm-pg--view-source view))
         (<= (max (point-min) (proof-queue-or-locked-end)) start end (point-max))
         (or (= (hottm-pg--view-tick view) (buffer-chars-modified-tick))
             (and completion-in-region-mode
                  (equal end (cadr completion-in-region--data))
                  (= start (car completion-in-region--data)))
             (and completed (equal completed (buffer-substring-no-properties start end)))))))

(defun hottm-pg--current (view &optional check-source)
  "Check the PG snapshot for discovery, annotations or a preview.
With CHECK-SOURCE also check that the completion field is still current."
  (unless (buffer-live-p (hottm-pg--view-source view)) (user-error "Rocq script closed"))
  (with-current-buffer (hottm-pg--view-source view)
    (unless (and (equal (hottm-pg--view-state view) (hottm-pg--state))
                 (<= (proof-queue-or-locked-end) (hottm-pg--view-start view) (hottm-pg--view-end view))
                 (or (not check-source) (hottm-pg--same-field-p view)))
      (user-error "Source or Rocq state changed, reopen completion"))))

(defun hottm-pg--inherited-choices (bounds)
  "Complete the source field of the current entry, keeping its left side."
  (when-let* ((context (hottm-pg--inheritance-context)))
    (pcase-let ((`(,owner ,beg ,end) context))
      (when (<= beg (car bounds) (cdr bounds) end)
        (let* ((before (hottm-pg--eldoc-text beg (car bounds)))
               (after (hottm-pg--eldoc-text (cdr bounds) end))
               (others (append (butlast (split-string before ";" nil))
                               (cdr (split-string after ";" nil))))
               (items (string-join (remove "" (mapcar #'string-trim others)) "; "))
               (fields (hottm-pg--inherited-fields (hottm-pg--session) owner))
               (table (make-hash-table :test #'equal)))
          (unless (string-empty-p items)
            (setq fields (hottm-pg--remaining-fields fields items)))
          (dolist (field fields)
            (puthash field (hottm-pg--item "field" (concat "from " owner)) table))
          table)))))

(defun hottm-pg--open-names (bounds &optional expanded)
  "Open one interaction over BOUNDS.  EXPANDED requests full names."
  (let* ((start (car bounds)) (end (cdr bounds))
         (pos (point)) (tick (buffer-chars-modified-tick))
         (prefix (buffer-substring-no-properties start (point)))
         (view (hottm-pg--view :source (current-buffer) :state (hottm-pg--state)
                               :start start :end (copy-marker end t) :tick tick))
         (inherited (and (not expanded) (hottm-pg--inherited-choices bounds)))
         (choices (or inherited (hottm-pg--choices (hottm-pg--discover 'hottm-pg-name view)
                                                   'hottm-pg-name prefix expanded))))
    ;; After Import, stock Search displays short names even inside a module.
    ;; Ask just that module when a user explicitly types its qualification.
    (when (and (not inherited) (not (hottm-pg--view-native view))
               (string-match "\\`\\(.+\\)\\.[^.]*\\'" prefix))
      (let ((owner (match-string 1 prefix)))
        (when (hottm-pg--name-p owner)
          (let ((fields (make-hash-table :test #'equal)))
            (hottm-pg--search-names (hottm-pg--session) fields owner)
            (maphash (lambda (word item)
                       (let ((name (if (string-prefix-p (concat owner ".") word) word
                                     (concat owner "." word))))
                         (unless (gethash name choices) (puthash name item choices))))
                     fields)))))
    (when (and (string-suffix-p "." prefix) (not (try-completion prefix choices)))
      (user-error "Point follows a sentence terminator"))
    (setf (hottm-pg--view-choices view) choices
          (hottm-pg--view-descriptions view)
          (when-let* (buffer-file-name (root (hottm-pg--project-root buffer-file-name)))
            (hottm-pg--descriptions (expand-file-name hottm-pg--documentation-file root))))
    (hottm-pg--current view)
    ;; A synchronous discovery query can run timers, even inside the field.
    (unless (and (eq (current-buffer) (hottm-pg--view-source view))
                 (= pos (point)) (= tick (buffer-chars-modified-tick)))
      (user-error "Completion target changed during discovery"))
    view))

(defun hottm-pg--key (name item)
  (or (hottm-pg--item-full item) (concat "~" name)))

(defun hottm-pg--affix (view names)
  "Query missing native types in one batch for the visible NAMES."
  (let* ((hottm-pg--choices (hottm-pg--view-choices view))
         (hottm-pg--descriptions (hottm-pg--view-descriptions view))
         ;; Some clients request every row in the environment.  Keep those
         ;; lists cheap until filtering has reduced the number of matches.
         (pairs (when (and (hottm-pg--view-native view) (not (length> names (frame-height))))
                  (cl-loop for name in names for item = (gethash name hottm-pg--choices)
                           when (and item (not (hottm-pg--item-signature item)))
                           collect (cons (hottm-pg--key name item) item)))))
    (hottm-pg--current view)
    (when pairs
      (with-current-buffer (hottm-pg--view-source view)
        (let ((rows (hottm-pg--native-query (hottm-pg--session) "types" (mapconcat #'car pairs " "))))
          (hottm-pg--current view)
          (unless (and (equal (mapcar #'car pairs) (mapcar #'car rows))
                       (cl-every (lambda (r) (= (length r) 2)) rows))
            (user-error "Wrong Rocq type batch"))
          (cl-mapc (lambda (pair row) (setf (hottm-pg--item-signature (cdr pair)) (cadr row)))
                   pairs rows))))
    (mapcar (lambda (name) (list name "" (or (hottm-pg--annotation name) ""))) names)))

(defun hottm-pg--name-table (view &optional in-region)
  (lambda (input pred action)
    ;; A detached CAPF must not replace a field changed since discovery.
    (when (and in-region (eq action 'lambda) (not (hottm-pg--same-field-p view input)))
      (user-error "Completion target changed, reopen completion"))
    (if (eq action 'metadata)
        (list 'metadata '(category . hottm-pg-name)
              (cons 'affixation-function (lambda (names) (hottm-pg--affix view names)))
              (cons 'annotation-function
                    (lambda (name) (caddar (hottm-pg--affix view (list name))))))
      (complete-with-action action (hottm-pg--view-choices view) input pred))))

(defun hottm-pg--stock-spelling (session name item before after)
  "Verify NAME in a plain Rocq session, including same-type notation.
About identifies the declaration. Compare the enclosing expressions
syntactically and check that the notation uses the insertion site.
Capture a proof local before entering any source-level binders."
  (let* ((about (hottm-pg--query session (concat "About " name)))
         (expansion (hottm-pg--expanded about))
         (local (or (equal (car expansion) "Variable")
                    (string-match-p "of the goal context" about)))
         (full (if local name (cdr expansion)))
         (key (hottm-pg--item-full item))
         (ref (concat "rocqRef" (md5 (format "%S" (current-time))))))
    (unless (and (hottm-pg--name-p full) (or (not key) (equal full key))
                 (or local (not (equal (hottm-pg--item-kind item) "variable"))))
      (user-error "Cannot identify %s in this Rocq session" name))
    ;; Stock Corelib has no reference comparison command. Use its built-in
    ;; quotation inside a read-only Check. No tactic is sent to the proof.
    (cl-loop for word in (delete-dups (list name full))
             for query = (format
                          (concat "Check (ltac:(let %1$s := constr:(@%2$s) in %3$s"
                                  "let a%1$s := open_constr:((%4$s%5$s%6$s)) in "
                                  "let e%1$s := open_constr:((%4$s%7$s%6$s)) in "
                                  "let h%1$s := open_constr:((%4$s_%6$s)) in "
                                  "constr_eq a%1$s e%1$s; "
                                  "tryif constr_eq e%1$s h%1$s then fail 0 else "
                                  "lazymatch e%1$s with context [%1$s] => exact Type end))")
                          ref full (if local (concat "is_var " ref "; ") "")
                          before word after (if local ref full))
             when (hottm-pg--query session query t) return word)))

(defun hottm-pg--verified (view name)
  "Resolve NAME in context for an optional declaration preview."
  (hottm-pg--current view t)
  (with-current-buffer (hottm-pg--view-source view)
    (let* ((item (gethash name (hottm-pg--view-choices view)))
           (start (hottm-pg--view-start view)) (end (marker-position (hottm-pg--view-end view)))
           (context (hottm-pg--term-bounds (proof-queue-or-locked-end) end))
           (session (hottm-pg--session)) (tick (buffer-chars-modified-tick)))
      (unless (and item (hottm-pg--name-p name) context (<= (car context) start end (cdr context)))
        (user-error "Select a name in the first unprocessed term"))
      (let ((before (buffer-substring-no-properties (car context) start))
            (after (buffer-substring-no-properties end (cdr context))))
        (unless (hottm-pg--single-term-p (concat before name after))
          (user-error "Cannot safely check this Gallina context"))
        (let ((result
               (if (not (hottm-pg--view-native view))
                   (hottm-pg--stock-spelling session name item before after)
                 (let ((key (hottm-pg--key name item)))
                   (cl-loop for word in (delete-dups (delq nil (list name (hottm-pg--item-full item))))
                            for rows = (hottm-pg--native-query session "verify" key word before after)
                            for row = (car rows)
                            when (and (= 1 (length rows)) (= 4 (length row))
                                      (equal (car row) key) (equal (cadr row) word)
                                      (not (string-empty-p (nth 2 row))) (not (string-empty-p (nth 3 row)))
                                      (or (not (hottm-pg--item-signature item))
                                          (equal (hottm-pg--item-signature item) (nth 2 row))))
                            return word)))))
          (hottm-pg--current view t)
          (unless (and result (= tick (buffer-chars-modified-tick)))
            (user-error "Cannot verify %s in the current expression" name))
          result)))))

(defun hottm-pg--name-page (view name)
  (let* ((word (hottm-pg--verified view name))
         (page (with-current-buffer (hottm-pg--view-source view)
                 (hottm-pg--page (hottm-pg--session) word))))
    (hottm-pg--current view t)
    page))

(defun hottm-pg--popup-doc (view name)
  "Return a verified preview for Corfu without opening a Help window."
  (when-let* ((page (ignore-errors (hottm-pg--name-page view name))))
    (with-current-buffer (get-buffer-create " *Rocq completion*")
      (let ((inhibit-read-only t))
        (erase-buffer) (insert page) (goto-char (point-min)) (special-mode))
      (current-buffer))))

(defun hottm-pg--before-field-edit (beg end)
  "Dismiss cached candidates before an unrelated edit shifts the field."
  (pcase-let ((`(,start ,stop . ,_) completion-in-region--data))
    (cond
     ((not (and (markerp stop) (eq (marker-buffer stop) (current-buffer))))
      (remove-hook 'before-change-functions #'hottm-pg--before-field-edit t))
     ((or (waiting-for-user-input-p) hottm-pg--reading
          (not (<= (proof-queue-or-locked-end) start beg end stop)))
      (completion-in-region-mode -1)))))

(defun hottm-pg--watch-field ()
  "Guard only an active Rocq completion, including frontends caching the list."
  (if (and completion-in-region-mode (plist-get completion-extra-properties :hottm-pg-view))
      (add-hook 'before-change-functions #'hottm-pg--before-field-edit nil t)
    (remove-hook 'before-change-functions #'hottm-pg--before-field-edit t)))

;;;###autoload
(defun hottm-pg-completion-at-point ()
  "Offer names from the current Proof General session on explicit completion.
Idle probes do no discovery.  While a frontend is active its predicate
can ask for the field bounds again on every command."
  (when (and (derived-mode-p 'coq-mode) (not buffer-read-only)
             (eq (current-buffer) (bound-and-true-p proof-script-buffer))
             (not (or (bound-and-true-p proof-shell-busy) (bound-and-true-p proof-action-list)
                      (bound-and-true-p proof-second-action-list))))
    (let ((active (and completion-in-region-mode (nth 4 completion-in-region--data))))
      (cond
       ((plist-get active :hottm-pg-view)
        (let ((view (plist-get active :hottm-pg-view)))
          (when (and (eq (current-buffer) (hottm-pg--view-source view))
                     (<= (proof-queue-or-locked-end)
                         (hottm-pg--view-start view) (point) (hottm-pg--view-end view))
                     (equal (hottm-pg--view-state view) (ignore-errors (hottm-pg--state))))
            (append (seq-take completion-in-region--data 3) active))))
       ((memq this-command '(completion-at-point complete-symbol completion-help-at-point))
        (when-let* (((hottm-pg--code-p (point)))
                    (bounds (or (hottm-pg--name-bounds t)
                                (and (not (eq (char-before) ?.)) (cons (point) (point)))))
                    ((>= (car bounds) (proof-queue-or-locked-end))))
          (let ((view (hottm-pg--open-names bounds)))
            (add-hook 'completion-in-region-mode-hook #'hottm-pg--watch-field nil t)
            ;; Use the same moving end for the frontend and the target guard.
            (list (car bounds) (hottm-pg--view-end view) (hottm-pg--name-table view t)
                  :hottm-pg-view view :exclusive 'no
                  :company-doc-buffer (lambda (name) (hottm-pg--popup-doc view name))))))))))

(defun hottm-pg--preview-name ()
  "Inspect the current minibuffer candidate without exiting completion."
  (interactive)
  (let ((name (if (and (bound-and-true-p vertico--input) (fboundp 'vertico--candidate))
                  (vertico--candidate)
                (minibuffer-contents-no-properties))))
    (unless (and (gethash name hottm-pg--choices) (hottm-pg--name-p name))
      (user-error "Select a Rocq declaration first"))
    (when-let* ((page (condition-case err (hottm-pg--name-page hottm-pg--name-view name)
                        (error (message "Preview unavailable: %s" (error-message-string err)) nil))))
      (unless (buffer-live-p hottm-pg--preview)
        (setq hottm-pg--preview (generate-new-buffer "*Rocq Preview*")))
      (with-current-buffer hottm-pg--preview
        (let ((inhibit-read-only t))
          (erase-buffer) (insert page) (goto-char (point-min)) (special-mode)))
      (display-buffer hottm-pg--preview
                      '((display-buffer-reuse-window display-buffer-pop-up-window)
                        (inhibit-same-window . t))))))

(defun hottm-pg--prefix (index category)
  "Find a partial word or the longest command prefix at point."
  (let ((end (point)) (limit (max (line-beginning-position) (proof-queue-or-locked-end))))
    (save-excursion
      (while (and (> (point) limit)
                  (or (hottm-pg--id-char-p (char-before))
                      (and (eq (char-before) ?.)
                           (> (point) (1+ limit)) (hottm-pg--id-char-p (char-before (1- (point)))))))
        (backward-char))
      (let ((start (point)))
        (when (memq category '(hottm-pg-command hottm-pg-tactic))
          (while (and (> (point) limit) (memq (char-before) '(?\s ?\t)))
            (skip-chars-backward " \t" limit)
            (let ((space (point)))
              (skip-chars-backward "[:alpha:]_" limit)
              (if (= space (point)) (goto-char limit)
                (when (try-completion (buffer-substring-no-properties (point) end) index)
                  (setq start (point)))))))
        (buffer-substring-no-properties start end)))))

(defun hottm-pg--choices (index category prefix expanded)
  "Choose spellings from the current index, applying private overrides last."
  (pcase category
    ('hottm-pg-command
     (let ((choices (copy-hash-table index)))
       (dolist (entry hottm-pg-command-entries)
         (puthash (car entry) (hottm-pg--item "command" (plist-get (cdr entry) :annotation)
                                             nil (plist-get (cdr entry) :insert)) choices))
       choices))
    ('hottm-pg-tactic
     (if expanded index
       (let ((choices (copy-hash-table index)))
         (maphash (lambda (name item)
                    (when (or (equal (hottm-pg--item-kind item) "function")
                              (and (string-match "\\`\\(.+\\)0\\'" name)
                                   (gethash (match-string 1 name) index)))
                      (remhash name choices))) index)
         choices)))
    (_
     (if (or expanded (string-search "." prefix))
         (let ((choices (make-hash-table :test #'equal))
               (suffix (concat "\\." (regexp-quote prefix))) conflicts)
           (maphash
            (lambda (name item)
              (let* ((full (hottm-pg--item-full item))
                     (word (cond
                            ((and full expanded) full)
                            ((or (not full) (string-prefix-p prefix name)) name)
                            ((string-prefix-p prefix full) full)
                            ((string-match suffix full) (substring full (1+ (match-beginning 0))))
                            (t name)))
                     (other (gethash word choices)))
                ;; Disambiguate module suffixes without trusting hash order.
                ;; Keep the ordinary shortest spelling if it already exists.
                (cond
                 ((or (member word conflicts)
                      (and (gethash word index) (not (eq item (gethash word index)))))
                  (puthash full item choices))
                 ((or (not other) (eq other item)) (puthash word item choices))
                 (t
                  (push word conflicts)
                  (remhash word choices)
                  (puthash (hottm-pg--item-full other) other choices)
                  (puthash full item choices)))))
            index)
           choices)
       index))))

(defun hottm-pg--read (category prompt prefix)
  (let* ((hottm-pg--source (current-buffer))
         (hottm-pg--preview nil)
         (table (if hottm-pg--name-view (hottm-pg--name-table hottm-pg--name-view)
                  (lambda (input pred action)
                    (if (eq action 'metadata)
                        (list 'metadata (cons 'category category)
                              (cons 'annotation-function #'hottm-pg--annotation))
                      (complete-with-action action hottm-pg--choices input pred))))))
    (unwind-protect
        (save-window-excursion
          (minibuffer-with-setup-hook
              (lambda ()
                (when (and (eq category 'hottm-pg-name) (not (key-binding (kbd "C-c ?"))))
                  (let ((map (make-sparse-keymap)))
                    (define-key map (kbd "C-c ?") #'hottm-pg--preview-name)
                    (use-local-map (make-composed-keymap map (current-local-map))))))
            (completing-read prompt table nil t prefix)))
      (when (buffer-live-p hottm-pg--preview) (kill-buffer hottm-pg--preview)))))

(defun hottm-pg--insert (category prompt expanded)
  (let* ((source (current-buffer))
         (state (hottm-pg--state))
         (end (point)) (tick (buffer-chars-modified-tick)))
    (when (< end (proof-queue-or-locked-end))
      (user-error "Place point in the unprocessed script"))
    (let* ((bounds (and (eq category 'hottm-pg-name)
                        (or (hottm-pg--name-bounds t) (cons end end))))
           (hottm-pg--name-view (when bounds (hottm-pg--open-names bounds expanded)))
           (hottm-pg--choices (if bounds (hottm-pg--view-choices hottm-pg--name-view)
                                (hottm-pg--choices (hottm-pg--discover category) category "" expanded)))
           (prefix (if bounds (buffer-substring-no-properties (car bounds) end)
                     (hottm-pg--prefix hottm-pg--choices category)))
           (hottm-pg--descriptions (and bounds (hottm-pg--view-descriptions hottm-pg--name-view)))
           (name (hottm-pg--read category prompt prefix))
           (item (gethash name hottm-pg--choices))
           (start (- end (length prefix))))
      (unless item (user-error "No Rocq candidate selected"))
      (unless (and (eq source (current-buffer)) (= end (point))
                   (= tick (buffer-chars-modified-tick)) (>= start (proof-queue-or-locked-end))
                   (or bounds (equal state (hottm-pg--state))))
        (user-error "Insertion target changed, choose again"))
      (let ((text (if bounds (substring-no-properties name)
                    (or (hottm-pg--item-insert item) name))))
        (atomic-change-group
          (delete-region start (if bounds (cdr bounds) end))
          (insert (if (and (string-suffix-p " " text) (memq (char-after) '(?\s ?\t)))
                      (string-trim-right text) text)))))))

;;;###autoload
(defun hottm-pg-insert-name (&optional qualified)
  "Insert the selected Rocq name literally, without checking the expression.
With prefix QUALIFIED, offer full paths when the prover supplies them."
  (interactive "*P")
  (hottm-pg--insert 'hottm-pg-name "Rocq name: " qualified))

;;;###autoload
(defun hottm-pg-insert-tactic (&optional all)
  "Insert a tactic or notation.  With prefix ALL, include Ltac2 helpers."
  (interactive "*P")
  (hottm-pg--insert 'hottm-pg-tactic "Rocq tactic: " all))

;;;###autoload
(defun hottm-pg-insert-command ()
  "Insert vernacular syntax or a preferred `hottm-pg-command-entries' spelling."
  (interactive "*")
  (hottm-pg--insert 'hottm-pg-command "Rocq command: " nil))

(provide 'hottm-pg-discovery)
;;; hottm-pg-discovery.el ends here
