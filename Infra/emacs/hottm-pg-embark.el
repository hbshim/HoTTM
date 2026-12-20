;;; hottm-pg-embark.el --- Rocq targets for Embark -*- lexical-binding: t; -*-

;; Copyright (C) 2026 Hyungbo Shim
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Loaded only with Embark.  Finding targets is local, including in an
;; inactive script.  Only the selected action may talk to Proof General.

;;; Code:

(require 'embark)
(require 'hottm-pg-discovery)
(defvar hottm-pg-region-map)
(defvar proof-omit-proofs-option)
(declare-function coq-find-real-start "coq-indent" ())
(declare-function coq-script-parse-cmdend-forward "coq-indent" (&optional limit))
(declare-function coq-goal-command-str-p "coq-syntax" (str))
(declare-function coq-save-command-p "coq-syntax" (span str))
(declare-function proof-unprocessed-begin "proof-script" ())
(declare-function proof-assert-until-point "proof-script" (&optional displayflags))
(declare-function proof-retract-until-point "proof-script" (&optional undo-action displayflags))
(declare-function hottm-pg--location "hottm-pg" (session about name parent))
(declare-function hottm-pg--source-hit "hottm-pg" (loc))
(declare-function hottm-pg--loc-file "hottm-pg" (loc))
(declare-function hottm-pg--expanded "hottm-pg" (reply))
(declare-function hottm-pg--visit-source "hottm-pg" (loc))
(declare-function hottm-pg--leaf "hottm-pg" (name))
(declare-function hottm-pg--code-p "hottm-pg" (pos))
(declare-function hottm-pg--term-bounds "hottm-pg" (begin &optional partial-end))
(declare-function hottm-pg--single-term-p "hottm-pg" (text))
(declare-function hottm-pg--name-bounds "hottm-pg" (&optional partial))
(declare-function hottm-pg--name-p "hottm-pg" (name &optional single))
(declare-function hottm-pg--session "hottm-pg" ())
(declare-function hottm-pg--query "hottm-pg" (session command &optional optional))
(declare-function hottm-pg-describe "hottm-pg" (name))
(declare-function hottm-pg-edit-documentation "hottm-pg" (&optional name))

;; Match a candidate header, then insist that PG sees a command start.
;; Restrict proof blocks to named, non-mutual declarations.  In particular,
;; an unfinished proof never consumes a following declaration.
(defconst hottm-pg--heading
  (rx symbol-start (* (seq (or "Local" "Global" "Polymorphic" "Monomorphic" "Univalence")
                           (+ space)))
      (group (or "Definition" "Example" "Theorem" "Lemma" "Fact" "Remark" "Corollary"
                 "Proposition" "Fixpoint" "CoFixpoint" "Inductive" "CoInductive"
                 "Record" "Structure" "Class" "Prod Inductive" "Higher Inductive"))
      (+ space)))

(defun hottm-pg--find-heading (&optional backward)
  "Find the next named command in the selected direction, moving to its start."
  (let ((case-fold-search nil) result)
    (while (and (not result)
                (if backward (re-search-backward hottm-pg--heading nil t)
                  (re-search-forward hottm-pg--heading nil t)))
      ;; Backward search may find just "Inductive" in "Prod Inductive".
      ;; Re-read from PG's command start and require the same name position.
      (let ((pos (match-end 0)))
        (save-excursion
          (goto-char (match-beginning 0))
          (when-let* (((hottm-pg--code-p (point)))
                      (beg (coq-find-real-start))
                      ((progn (goto-char beg) (looking-at hottm-pg--heading)))
                      ((= pos (match-end 0)))
                      (kind (match-string-no-properties 1))
                      (bounds (progn (goto-char pos) (hottm-pg--name-bounds)))
                      ((= pos (car bounds)))
                      (name (buffer-substring-no-properties pos (cdr bounds)))
                      ((hottm-pg--name-p name t)))
            (setq result (list beg kind name pos))))))
    (when result (goto-char (car result)))
    result))

(defun hottm-pg--declaration ()
  "Return the enclosing header, extent and last complete PG command."
  (save-excursion
    (let ((pos (point)) (case-fold-search nil))
      (end-of-line)
      (let ((heading (hottm-pg--find-heading t)))
        (while (and heading (> (car heading) pos)) (setq heading (hottm-pg--find-heading t)))
        (when heading
          (pcase-let* ((`(,beg ,kind ,name ,name-pos) heading)
                       (last nil) (end nil) (closed nil))
            (cl-labels
                ((sentence (from)
                   ;; A missing dot must not cause PG to consume a later
                   ;; declaration. Skip the current header's own modifiers.
                   (when (eq (coq-script-parse-cmdend-forward) 'cmd)
                     (let ((limit (point)))
                       (save-excursion
                         (goto-char from)
                         (while (and (not end) (re-search-forward hottm-pg--heading limit t))
                           (when (hottm-pg--code-p (match-beginning 0))
                             (setq end (match-beginning 0)))))
                       (unless end (setq last limit))))))
              (when (sentence name-pos)
                ;; PG's assignment test for Lemma also handles let binders
                ;; and matches. Apply it to the other theorem synonyms too.
                (if (and (member kind '("Lemma" "Theorem" "Proposition" "Fact" "Remark"
                                        "Corollary" "Example" "Definition"))
                         (coq-goal-command-str-p
                          (concat "Lemma " (buffer-substring-no-properties name-pos last))))
                    (while (not end)
                      (forward-comment (point-max))
                      (let ((start (point)))
                        (cond
                         ((or (looking-at hottm-pg--heading)
                              (looking-at "\\_<\\(?:Section\\|End\\|Module\\|Goal\\)\\_>"))
                          (setq end last))
                         ((not (sentence start)) (unless end (setq end (point-max))))
                         (t
                          (let ((cmd (buffer-substring-no-properties start last)))
                            (when (coq-save-command-p nil cmd)
                              (setq end last closed (not (string-match-p "\\`Abort\\_>" cmd)))))))))
                  (setq end last closed t))))
            (unless end (setq end (point-max)))
            (when (<= beg pos end)
              (list beg end last (and closed name) name-pos))))))))

(defun hottm-pg-embark-targets ()
  "Offer a selection, a qualified identifier, enclosing terms and a declaration."
  (when (derived-mode-p 'coq-mode)
    (save-excursion
      (save-match-data
        (let ((pos (point)) targets)
          (cl-labels ((add (type start end &optional declaration)
                        (when (and (< start end)
                                   (not (cl-find-if (lambda (it)
                                                      (and (eq type (car it))
                                                           (equal (cddr it) (cons start end))))
                                                    targets)))
                          (let ((text (buffer-substring-no-properties start end)))
                            (put-text-property 0 1 'hottm-pg-origin
                                               (list (current-buffer) (buffer-chars-modified-tick)
                                                     start end declaration) text)
                            (push (cons type (cons text (cons start end))) targets)))))
            (when (use-region-p)
              (let* ((a (region-beginning)) (b (region-end)) (text (buffer-substring-no-properties a b)))
                (when (and (hottm-pg--code-p a) (hottm-pg--single-term-p text))
                  (add (if (hottm-pg--name-p text) 'rocq-identifier 'rocq-expression) a b))
                (when (cdr hottm-pg-region-map) (add 'rocq-region a b))))
            (when (hottm-pg--code-p pos)
              (when-let* ((id (hottm-pg--name-bounds))) (add 'rocq-identifier (car id) (cdr id)))
              (let ((opens (reverse (nth 9 (syntax-ppss)))))
                (when (and (eq (char-after) ?\() (not (looking-at "[(][*]"))) (push pos opens))
                (dolist (start opens)
                  (when-let* (((eq (char-after start) ?\())
                              (end (ignore-errors (scan-sexps start 1))))
                    (add 'rocq-expression start end))))
              (when-let* ((bounds (hottm-pg--term-bounds (save-excursion (coq-find-real-start))))
                          ((<= (car bounds) pos (cdr bounds)))
                          (text (buffer-substring-no-properties (car bounds) (cdr bounds)))
                          ((not (hottm-pg--name-p text))) ((hottm-pg--single-term-p text)))
                (add 'rocq-expression (car bounds) (cdr bounds)))
              (when-let* ((decl (hottm-pg--declaration)))
                (add (if (nth 3 decl) 'rocq-declaration 'rocq-open-declaration)
                     (car decl) (cadr decl) decl)))
            (nreverse targets)))))))

(defun hottm-pg--target (text)
  "Validate a captured target before acting on the original script."
  (pcase-let ((`(,source ,tick ,start ,end ,decl) (get-text-property 0 'hottm-pg-origin text)))
    (unless (and (eq (current-buffer) source) (= tick (buffer-chars-modified-tick))
                 (<= (point-min) start end (point-max))
                 (equal text (buffer-substring-no-properties start end)))
      (user-error "Rocq target has changed"))
    decl))

(defun hottm-pg--inspect (verb text)
  (let* ((decl (hottm-pg--target text)) (state (hottm-pg--state))
         (name (if decl (nth 3 decl) (substring-no-properties text))))
    (when (and decl (or (not name) (> (cadr decl) (proof-unprocessed-begin))))
      (user-error "Process the complete declaration first"))
    (when decl
      (let* ((session (hottm-pg--session))
             (about (hottm-pg--query session (concat "About " name)))
             (loc (hottm-pg--location session about name nil)))
        (unless (and loc buffer-file-name (file-equal-p buffer-file-name (hottm-pg--loc-file loc))
                     (equal (car (hottm-pg--source-hit loc)) (nth 4 decl)))
          (user-error "The active binding cannot be traced to this declaration"))
        (setq name (cdr (hottm-pg--expanded about)))))
    (unless (and name (hottm-pg--single-term-p name)
                 (or (not (member verb '("Print" "About"))) (hottm-pg--name-p name)))
      (user-error "Select one Gallina term"))
    (let* ((term (if (member verb '("Print" "About")) name (concat "(" name ")")))
           (reply (hottm-pg--query (hottm-pg--session) (concat verb " " term))))
      (hottm-pg--target text)
      (unless (equal state (hottm-pg--state)) (user-error "Rocq changed during inspection"))
      ;; Keep PG's response, goals and window layout. Long answers are
      ;; available in full without forcing an extra window onto the script.
      (with-current-buffer (get-buffer-create "*Rocq Inspection*")
        (let ((inhibit-read-only t))
          (erase-buffer) (insert reply) (goto-char (point-min)) (special-mode)))
      (message "%s" reply))))

(defun hottm-pg-print (text) "Print the declaration." (hottm-pg--inspect "Print" text))
(defun hottm-pg-about (text) "Show declaration details." (hottm-pg--inspect "About" text))
(defun hottm-pg-check (text) "Check the Gallina type." (hottm-pg--inspect "Check" text))
(defun hottm-pg-search (text) "Search by term." (hottm-pg--inspect "Search" text))
(defun hottm-pg-compute (text) "Compute the Gallina term." (hottm-pg--inspect "Compute" text))
(defun hottm-pg-cbv (text) "Evaluate by call by value." (hottm-pg--inspect "Eval cbv in" text))

(defun hottm-pg-source (name)
  "Visit the verified declaring source."
  (hottm-pg--target name)
  (hottm-pg--state)
  (let* ((session (hottm-pg--session))
         (about (hottm-pg--query session (concat "About " (substring-no-properties name))))
         (parent (when (string-match " is a \\(?:primitive \\)?projection of \\([^ \t\r\n]+\\)" about)
                   (match-string 1 about)))
         (loc (hottm-pg--location session about (hottm-pg--leaf name) parent)))
    (unless loc (user-error "No verified source for %s" name))
    (hottm-pg--visit-source loc)))

(defun hottm-pg-help (name)
  "Describe the selected Rocq name."
  (hottm-pg--target name)
  (hottm-pg--state)
  (hottm-pg-describe (substring-no-properties name)))

(defun hottm-pg-document (name)
  "Edit documentation, leaving the documentation prompt to the user."
  (hottm-pg--target name)
  (hottm-pg--state)
  (hottm-pg-edit-documentation (substring-no-properties name)))

(defun hottm-pg-process-declaration (text)
  "Process through the last complete sentence without retracting."
  (let ((end (nth 2 (hottm-pg--target text))) (proof-omit-proofs-option nil))
    (hottm-pg--state)
    (unless (and end (> end (proof-unprocessed-begin)))
      (user-error "No further complete command in this declaration"))
    (save-excursion (goto-char end) (proof-assert-until-point))))

(defun hottm-pg-retract-declaration (text)
  "Retract through the declaration header using Proof General."
  (let ((beg (car (hottm-pg--target text))))
    (hottm-pg--state)
    (unless (< beg (proof-unprocessed-begin)) (user-error "Declaration is unprocessed"))
    (save-excursion (goto-char beg) (proof-retract-until-point))))

(defun hottm-pg-next-declaration (text)
  "Move to the next named declaration without processing it."
  (goto-char (or (save-excursion
                   (goto-char (cadr (hottm-pg--target text)))
                   (car (hottm-pg--find-heading)))
                 (user-error "No following declaration"))))

(defvar-keymap hottm-pg-expression-map
  "RET" #'hottm-pg-check "c" #'hottm-pg-check "s" #'hottm-pg-search
  "C" #'hottm-pg-compute "e" #'hottm-pg-cbv)
(defvar-keymap hottm-pg-identifier-map
  :parent hottm-pg-expression-map
  "p" #'hottm-pg-print "a" #'hottm-pg-about "h" #'hottm-pg-help
  "g" #'hottm-pg-source "d" #'hottm-pg-document)
(defvar-keymap hottm-pg-open-declaration-map
  "p" #'hottm-pg-process-declaration "r" #'hottm-pg-retract-declaration
  "n" #'hottm-pg-next-declaration)
(defvar-keymap hottm-pg-declaration-map
  :parent hottm-pg-open-declaration-map
  "a" #'hottm-pg-about "c" #'hottm-pg-check "C" #'hottm-pg-compute)
(defvar-keymap hottm-pg-region-map
  :doc "Optional actions that require a live Rocq selection.")

(add-hook 'embark-target-finders #'hottm-pg-embark-targets -20)
(dolist (entry '((rocq-identifier . hottm-pg-identifier-map)
                 (rocq-expression . hottm-pg-expression-map)
                 (rocq-declaration . hottm-pg-declaration-map)
                 (rocq-open-declaration . hottm-pg-open-declaration-map)
                 (rocq-region . hottm-pg-region-map)))
  (setf (alist-get (car entry) embark-keymap-alist) (cdr entry)))

(provide 'hottm-pg-embark)
;;; hottm-pg-embark.el ends here
