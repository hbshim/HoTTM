;;; measure-transfer.el --- Paired PG transfer measurements -*- lexical-binding: t; -*-

;; Run only in a disposable source copy, in a fresh batch Emacs with the
;; corresponding checkout's Infra/emacs on load-path. Use the same script
;; for the historical and native installations.
(require 'hottm-pg)
(require 'json)
(defvar proof-query-file-save-when-activating-scripting)

(defun hottm-measure-transfer ()
  "Time the first import and successive accepted commands on one PG process."
  (unless (and noninteractive (getenv "HOTTM_PG_TEST_ROOT")
               (not (proof-shell-live-buffer)))
    (error "Use a fresh batch Emacs and a private HOTTM_PG_TEST_ROOT"))
  (let* ((root (file-name-as-directory (getenv "HOTTM_PG_TEST_ROOT")))
         (dir (make-temp-file (expand-file-name "PgTransfer" root) t))
         (file (expand-file-name "Probe.v" dir))
         (groups
          '((import . "From HoTTM.Infra Require Import TrocqHITTranslation.")
            (statement . "Definition move (A B : Type) (r : Param44.Rel A B)
  (h : ∏ (x y : A), x = y → x = y) : ∏ (x y : B), x = y → x = y.
Proof.")
            (transfer . "  trocq_relation r in h as k.")
            (finish . "  exact k.
Defined.")
            (graph . "Higher Inductive Interval := | west : Interval | east : Interval;
  seam : west = east.")
            (check . "Check Interval_rect_beta_seam.")))
         (proof-query-file-save-when-activating-scripting nil)
         (times nil)
         prover)
    (unwind-protect
        (progn
          (with-temp-file file
            (dolist (group groups) (insert (cdr group) "\n")))
          (find-file file)
          (unless (file-equal-p root hottm-pg--guarded-root)
            (error "Wrong project selected"))
          (goto-char (point-min))
          (dolist (group groups)
            (search-forward (cdr group))
            (let ((boundary (point)) (start (current-time)))
              (proof-assert-until-point)
              (proof-shell-wait)
              (push (cons (car group) (float-time (time-since start))) times)
              (unless (equal boundary (proof-unprocessed-begin))
                (error "Unaccepted %s: %s" (car group) proof-shell-last-output))
              (let ((live (get-buffer-process proof-shell-buffer)))
                (unless (and (process-live-p live) (or (null prover) (eq prover live)))
                  (error "Expected one live PG process"))
                (setq prover live))))
          (princ (concat (json-encode (nreverse times)) "\n")))
      (when (proof-shell-live-buffer) (proof-shell-exit t))
      (when-let* ((buffer (find-buffer-visiting file))) (kill-buffer buffer))
      (delete-directory dir t))))

(provide 'measure-transfer)
;;; measure-transfer.el ends here
