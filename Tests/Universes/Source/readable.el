;;; readable.el --- Check the reviewed reading copies in batch  -*- lexical-binding: t; -*-

(require 'ert)
(require 'hottm-pg-readable)

(defconst hottm-source--file
  (expand-file-name "../../../Mathematics/Arithmetic/FormalDifferences.v"
                    (file-name-directory load-file-name)))

(defun hottm-source--refresh (name)
  (goto-char (point-min))
  (let ((case-fold-search nil)
        (header (concat "^Definition " (regexp-quote name) "@{")))
    (unless (re-search-forward header nil t) (error "Missing %s" name))
    (when (save-excursion (re-search-forward header nil t))
      (error "Ambiguous %s" name)))
  (hottm-pg-insert-readable-proof))

(ert-deftest hottm-source-checked-in-copies ()
  ;; No visiting buffer, save, Rocq process or editor hooks on the source.
  (with-temp-buffer
    (coq-mode)
    (insert-file-contents hottm-source--file)
    (dolist (name '("integer_ring" "abs_mul"))
      (ert-info ((concat "Refresh the reading copy of " name))
        (let ((tick (buffer-chars-modified-tick)))
          (hottm-source--refresh name)
          (should (= tick (buffer-chars-modified-tick))))))))

(ert-deftest hottm-source-refresh-and-protection ()
  (with-temp-buffer
    (coq-mode)
    (let ((note "(** @math [1] Keep @f@{x}. *)\n")
          (start "Definition trial@{i} : A.\n")
          (proof (concat "Proof. (* Keep (* nested *) @g@{i}. *)\n"
                         "  exact (@f@{i} x).\n  Specialize Proof Universes 4.\nDefined.\n")))
      (insert note start proof)
      (hottm-source--refresh "trial")
      (should (string-prefix-p (concat note start) (buffer-string)))
      (should (string-suffix-p proof (buffer-string)))
      (should (string-search "exact (@f x)." (buffer-string)))
      (should (string-search "(* Keep (* nested *) @g@{i}. *)" (buffer-string)))
      (goto-char (point-max))
      (search-backward "exact (@f@{i} x)")
      (replace-match "exact (@f@{i} y)" t t)
      (let ((stale (buffer-string)))
        (hottm-source--refresh "trial")
        (should-not (equal stale (buffer-string))))
      (should (string-search "exact (@f y)." (buffer-string)))
      (let ((tick (buffer-chars-modified-tick)))
        (hottm-source--refresh "trial")
        (should (= tick (buffer-chars-modified-tick))))
      (goto-char (point-min))
      (search-forward "exact (@f y)")
      (replace-match "my explanation" t t)
      (let ((edited (buffer-string)))
        (should-error (hottm-source--refresh "trial") :type 'user-error)
        (should (equal edited (buffer-string)))))))

(ert-deftest hottm-source-ambiguous-command ()
  (dolist (step '("Specialize Proof Universes missing."
                  "Specialize Proof Universes 4 Proof."
                  "exact x Specialize Proof Universes 4."))
    (with-temp-buffer
      (coq-mode)
      (insert "Definition trial@{i} : A.\nProof. exact x. " step " Defined.")
      (let ((original (buffer-string)))
        (should-error (hottm-source--refresh "trial") :type 'user-error)
        (should (equal original (buffer-string)))))))

;;; readable.el ends here
