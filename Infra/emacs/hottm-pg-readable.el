;;; hottm-pg-readable.el --- On-demand proof comments  -*- lexical-binding: t; -*-

;; Copyright (C) 2026 Hyungbo Shim
;; SPDX-License-Identifier: GPL-3.0-or-later

;;; Commentary:
;; Read a snapshot of the unprocessed script.  All parsing takes place in a
;; scratch buffer, with character positions corresponding to the source.
;; There is no prover query, reference cache, file access or editing hook.

;;; Code:

(require 'hottm-pg)

(declare-function proof-queue-or-locked-end "proof-script" ())

(defconst hottm-pg-readable--title "(* Readable proof (universe annotations omitted)")
(defconst hottm-pg-readable--stamp "hottm-pg:")

(defun hottm-pg-readable--mask ()
  "Mask strings and nested comments, preserving character positions.
Return outer comment ranges.  Match the lexical rules in the reference
reader (tools/mathematical-reference/selected.py, function markers).
An unfinished suffix cannot supply a closing period."
  (let (comments)
    (while (re-search-forward (rx (or "(*" "*)" "\"")) nil t)
      (let* ((beg (match-beginning 0))
             (quoted (eq (char-after beg) ?\"))
             (in-string quoted)
             (depth (if quoted 0 1)))
        (when (eq (char-after beg) ?*)
          (user-error "Check the unmatched comment delimiter"))
        (while (or in-string (> depth 0))
          (cond
           ((not (re-search-forward (rx (or "(*" "*)" "\"")) nil t))
            (goto-char (point-max)) (setq depth 0 in-string nil))
           ((eq (char-before) ?\") (setq in-string (not in-string)))
           (in-string nil)
           ((eq (char-before) ?*) (cl-incf depth))
           (t (cl-decf depth))))
        (let ((end (point)))
          (unless quoted (push (cons beg end) comments))
          (delete-region beg end)
          ;; A string is a term, not whitespace.
          (insert-char (if quoted ?? ?\s) (- end beg)))))
    (nreverse comments)))

(defconst hottm-pg-readable--header
  (rx (* (seq (or "Local" "Global" "Polymorphic" "Monomorphic" "Univalence")
              (+ (any " \t\r\n"))))
      (or "Definition" "Let" "Theorem" "Lemma" "Fact" "Remark" "Corollary"
          "Proposition" "Example")
      (+ (any " \t\r\n")) (group (+ (or word ?_ ?')))))

(defconst hottm-pg-readable--boundary
  (regexp-opt '("Definition" "Let" "Theorem" "Lemma" "Fact" "Remark" "Corollary"
                "Proposition" "Example" "Fixpoint" "CoFixpoint" "Inductive"
                "CoInductive" "Record" "Structure" "Class" "Instance" "Goal"
                "Obligation" "Section" "Module" "End" "Axiom" "Parameter"
                "Check" "Require" "Notation" "Proof" "Qed" "Defined" "Save"
                "Print" "About" "From" "Import" "Export" "Arguments" "Variable"
                "Admitted" "Abort") 'symbols))

(defun hottm-pg-readable--sentence ()
  "Skip one command, preserving dotted names, projections and double dots."
  (unless (catch 'end
            (while (re-search-forward "\\.+" nil t)
              (when (and (memq (- (point) (match-beginning 0)) '(1 3))
                         (or (eobp) (memq (char-after) '(?\s ?\t ?\n ?\r ?}))))
                (throw 'end t))))
    (user-error "Finish the declaration or proof with a period first"))
  (point))

(defun hottm-pg-readable--check (begin end)
  "Reject a missing period or nested declaration between BEGIN and END."
  (save-excursion
    (goto-char begin)
    (when (looking-at (rx (or "exact" "apply" "refine") (* (any " \t\r\n")) "."))
      (user-error "Finish the proof step first"))
    (when (re-search-forward hottm-pg-readable--boundary end t)
      (user-error "Ambiguous command near %s, check periods and proof boundaries"
                  (match-string 0)))))

(defun hottm-pg-readable--balanced (begin end)
  "Check delimiter kinds as well as nesting depth between BEGIN and END."
  (save-excursion
    (goto-char begin)
    (let (stack)
      (while (re-search-forward (rx (any "()[]{}")) end t)
        (let ((ch (char-before)))
          (if (eq (char-syntax ch) ?\()
              (push (matching-paren ch) stack)
            (unless (eq (pop stack) ch)
              (user-error "Correct mismatched delimiters first")))))
      (when stack (user-error "Finish the bracketed expression first")))))

(defun hottm-pg-readable--direct-p (name-end end)
  "Recognize an outer assignment between NAME-END and END.
Skip grouped binders, named arguments and attributes.  An ungrouped
let in the signature could introduce its own assignment."
  (save-excursion
    (goto-char name-end)
    (let (direct signature)
      (while (and (not direct)
                  (re-search-forward (rx (or (any "([{") ":=" ":" (seq symbol-start "let" symbol-end)))
                                     end t))
        (pcase (match-string 0)
          (":" (skip-chars-forward " \t\r\n")
               (when (>= (point) (1- end)) (user-error "Finish the type first"))
               (setq signature t))
          (":=" (skip-chars-forward " \t\r\n")
                (when (>= (point) (1- end)) (user-error "Finish the defining term first"))
                (setq direct t))
          ("let" (user-error "Parenthesize the let in the signature first"))
          (_ (goto-char (scan-sexps (match-beginning 0) 1)))))
      (unless (or direct signature) (user-error "Finish the statement or defining term first"))
      direct)))

(defun hottm-pg-readable--proof (end)
  "Find a complete script after header END, with or without Proof."
  (goto-char end)
  (skip-chars-forward " \t\r\n")
  (let ((start (point)) opener body close)
    (while (not close)
      (let* ((at (point))
             (finish (hottm-pg-readable--sentence)))
        (goto-char at)
        (cond
         ((and (looking-at (rx (or "Qed" "Defined") (* (any " \t\n\r")) "."))
               (= finish (match-end 0)))
          (unless body (user-error "Finish the proof before its closing command"))
          (setq close at))
         ((and (= at start) (looking-at (rx "Proof" (* (any " \t\n\r"))
                                            (or "." (seq "using" symbol-end)
                                                (seq "with" symbol-end)))))
          (setq opener finish)
          (hottm-pg-readable--check (+ at 5) finish))
         ;; The reviewed universe command is a whole proof step.  Keep
         ;; rejecting "Proof" inside any other sentence as ambiguous.
         ((and body
               (looking-at (rx "Specialize" (+ space) "Proof" (+ space)
                               "Universes" (+ space) (+ digit) (* space) "."))
               (= finish (match-end 0))))
         (t (hottm-pg-readable--check at finish)
            (setq body t)))
        (goto-char finish)
        (unless close (skip-chars-forward " }\t\r\n"))))
    (list start (point) opener close)))

(defun hottm-pg-readable--bounds (pos)
  "Find the declaration at POS and the complete range to reproduce."
  (goto-char (point-min))
  (let ((previous (point)) heading)
    (while (progn (skip-chars-forward " \t\r\n")
                  (and (not (eobp)) (<= (point) pos)))
      (let ((start (point)))
        (while (looking-at "#\\[")
          (goto-char (scan-sexps (1+ (point)) 1))
          (skip-chars-forward " \t\r\n"))
        (when (and (looking-at hottm-pg-readable--header)
                   (hottm-pg--name-p (match-string 1) t))
          (setq heading (list previous start (match-end 1))))
        (goto-char start)
        (setq previous (hottm-pg-readable--sentence))))
    (unless heading (user-error "Move to a named definition or theorem"))
    (pcase-let ((`(,before ,start ,name-end) heading))
      (goto-char name-end)
      (let ((end (hottm-pg-readable--sentence)))
        (hottm-pg-readable--check name-end end)
        (hottm-pg-readable--balanced start end)
        (let ((range (if (hottm-pg-readable--direct-p name-end end)
                         (list start end nil nil)
                       (hottm-pg-readable--proof end))))
          (unless (<= start pos (cadr range))
            (user-error "Move inside the declaration or its complete proof"))
          (hottm-pg-readable--balanced end (cadr range))
          (list before start end range))))))

(defun hottm-pg-readable--copy (source begin end)
  "Copy SOURCE from BEGIN to END, omitting only identifier instances in code."
  (goto-char begin)
  (let ((from begin) parts)
    (while (search-forward "@{" end t)
      (let ((at (- (point) 2)))
        (unless (hottm-pg--id-char-p (char-before at))
          (user-error "Ambiguous @{ syntax, use an explicit named instance"))
        ;; A single linear scan, even for a vector with 100,000 positions.
        (skip-chars-forward "[:alnum:]_' \t\r\n;.|,+<=" end)
        (unless (and (< (point) end) (eq (char-after) ?}))
          (user-error "Unsupported or incomplete universe instance"))
        (forward-char)
        (push (substring source (1- from) (1- at)) parts)
        (when (hottm-pg--id-char-p (char-after)) (push " " parts))
        (setq from (point))))
    (push (substring source (1- from) (1- end)) parts)
    (apply #'concat (nreverse parts))))

(defun hottm-pg-readable--indent (source pos)
  "Return the indentation of the line containing POS in SOURCE."
  (goto-char pos)
  (let ((start (1- (line-beginning-position))))
    (string-match "[ \t]*" source start)
    (match-string 0 source)))

(defun hottm-pg-readable--indent-lines (text base prefix)
  "Replace BASE indentation by PREFIX outside string literals in TEXT."
  (let ((start 0) (pos 0) quoted parts)
    (while (string-match "[\"\n]" text pos)
      (setq pos (match-end 0))
      (cond
       ((eq (aref text (1- pos)) ?\") (setq quoted (not quoted)))
       ((not quoted)
        (push (substring text start pos) parts)
        (push prefix parts)
        (let ((end (+ pos (length base))))
          (setq start (if (and (<= end (length text)) (equal base (substring text pos end)))
                          end pos))))))
    (push (substring text start) parts)
    (apply #'concat (nreverse parts))))

(defun hottm-pg-readable--one-line (tactics)
  "Break a long exact application after its head in TACTICS."
  (if (and (> (length tactics) 75)
           (string-match (rx string-start "exact (" (? "@") (+ (or word (any "_'.")))
                             (group (+ blank)) (or word ?@)) tactics))
      (replace-match "\n    " t t tactics 1)
    tactics))

(defun hottm-pg-readable--render (source range indent)
  "Format the complete RANGE in SOURCE, indenting the copy by INDENT."
  (pcase-let* ((`(,beg ,end ,opener ,close) range)
               (prefix (concat indent "   "))
               (base (hottm-pg-readable--indent source beg))
               (one-line (and opener (not (string-match-p
                                           "\n" (substring source (1- beg) (1- end))))))
               (copy (lambda (a b) (hottm-pg-readable--copy source a b)))
               (text (if one-line
                         (concat (funcall copy beg opener) "\n  "
                                 (hottm-pg-readable--one-line
                                  (string-trim (funcall copy opener close))) "\n"
                                 (funcall copy close end))
                       (funcall copy beg end)))
               (body (concat hottm-pg-readable--title "\n" prefix
                             (hottm-pg-readable--indent-lines text (if one-line "" base) prefix)
                             "\n" indent)))
    (concat body hottm-pg-readable--stamp
            (substring (secure-hash 'sha256 body) 0 16) " *)")))

(defun hottm-pg-readable--owned-p (comment)
  "Recognize a previously generated COMMENT and protect manual changes."
  (when (or (string-match-p (rx string-start "(* Readable proof") comment)
            (string-search hottm-pg-readable--stamp comment))
    (unless (and (string-match (concat hottm-pg-readable--stamp
                                       "\\([0-9a-f]\\{16\\}\\) \\*)\\'") comment)
                 (equal (match-string 1 comment)
                        (substring (secure-hash 'sha256
                                                (substring comment 0 (match-beginning 0)))
                                   0 16)))
      (user-error "Readable comment was edited, move it away or remove it before refreshing"))
    t))

(defun hottm-pg-readable--plan (source pos)
  "Plan an edit and its protected interval for SOURCE at POS."
  (let ((syntax (syntax-table)))
    ;; Accept indentation and trailing whitespace, but do not jump from a
    ;; commented-out proof or a blank line to a different declaration.
    (save-excursion
      (goto-char pos)
      (when (save-excursion (skip-chars-backward " \t") (bolp))
        (skip-chars-forward " \t"))
      (when (eobp) (skip-chars-backward " \t\r\n"))
      (setq pos (point)))
    (with-temp-buffer
      (set-syntax-table (copy-syntax-table))
      (modify-syntax-entry ?' "w")
      (modify-syntax-entry ?_ "w")
      (modify-syntax-entry ?\\ ".")
      (insert source)
      (goto-char (point-min))
      (let* ((case-fold-search nil)
             (comments (hottm-pg-readable--mask)))
        (pcase-dolist (`(,a . ,b) comments)
          (when (and (<= a pos) (< pos b)
                     (hottm-pg-readable--owned-p (substring source (1- a) (1- b))))
            (goto-char b)
            (skip-chars-forward " \t\r\n")
            (setq pos (point))))
        (pcase-let* ((`(,before ,decl ,header ,range) (hottm-pg-readable--bounds pos))
                     (direct (= decl (car range)))
                     (anchor (car range))
                     (old nil))
          ;; Keep the leading documentation directly next to a term definition.
          ;; For a script, keep comments between its header and Proof in place.
          (pcase-dolist (`(,a . ,b) comments)
            (when (and (>= a before) (<= b (cadr range)))
              (when (and direct (<= b decl)
                         ;; Leave a trailing note on the preceding command.
                         (or (= before (point-min))
                             (eq (aref source (1+ a)) ?*)
                             (string-search "\n" (substring source (1- before) (1- a)))))
                (setq anchor (min anchor a)))
              (when (hottm-pg-readable--owned-p (substring source (1- a) (1- b)))
                (when (or old (> b (car range)) (and (not direct) (< a header)))
                  (user-error "Check misplaced or duplicate readable comments first"))
                (setq old (cons a b)))))
          (let* ((at (or (car old) anchor))
                 (indent (hottm-pg-readable--indent source at))
                 (inline (not (= (+ (line-beginning-position) (length indent)) at)))
                 (text (hottm-pg-readable--render source range indent)))
            ;; Rocq honors quotes inside comments.  PG may see a delimiter
            ;; inside a quoted string.  Require both to see ONE comment.
            (erase-buffer)
            (set-syntax-table syntax)
            (insert text)
            (goto-char (point-min))
            (unless (and (forward-comment 1) (eobp))
              (user-error "Quoted delimiters make this comment unsafe for Proof General"))
            (list at (or (cdr old) at)
                  (if old text
                    (concat (when inline (concat "\n" indent)) text "\n" indent))
                  (min decl at) (cadr range))))))))

(defun hottm-pg-readable--writable (beg end)
  "Refuse edits to a processed, queued or read-only declaration from BEG to END."
  (when (or (bound-and-true-p proof-shell-busy)
            (bound-and-true-p proof-cancel-preparation))
    (user-error "Wait for Proof General to finish processing"))
  (when (< beg (proof-queue-or-locked-end))
    (user-error "Retract before this declaration yourself or use an unprocessed copy"))
  (when buffer-read-only (user-error "Use a writable Rocq buffer"))
  (while (< beg end)
    (when (get-char-property beg 'read-only)
      (user-error "Use a writable copy of this declaration"))
    (setq beg (next-single-char-property-change beg 'read-only nil end))))

;;;###autoload
(defun hottm-pg-insert-readable-proof ()
  "Insert or refresh an ordinary comment above the proof at point.
Omit universe annotations in the copy only.  The original proof remains
authoritative.  This command neither runs Rocq nor saves the buffer."
  (interactive)
  (unless (derived-mode-p 'coq-mode) (user-error "Visit a Rocq script first"))
  (when (or (buffer-narrowed-p) (buffer-base-buffer))
    (user-error "Use the widened, original Rocq buffer"))
  (save-match-data
    (let* ((tick (buffer-chars-modified-tick))
           (source (buffer-substring-no-properties (point-min) (point-max)))
           (plan (condition-case nil (hottm-pg-readable--plan source (point))
                   (scan-error (user-error "Check the declaration's delimiters first")))))
      (pcase-let ((`(,at ,end ,text ,beg ,last) plan))
        (hottm-pg-readable--writable beg last)
        (unless (= tick (buffer-chars-modified-tick))
          (user-error "Source changed, repeat the command"))
        (if (equal text (buffer-substring-no-properties at end))
            (message "Readable proof is current")
          (let ((here (= (point) at)))
            (atomic-change-group
              (save-excursion
                (goto-char at)
                (delete-region at end)
                (insert text)))
            (when here (goto-char (+ at (length text))))))))))

(provide 'hottm-pg-readable)
;;; hottm-pg-readable.el ends here
