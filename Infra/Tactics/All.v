(** The cumulative environment of elementary HoTTM tactics. Quiver elimination enters the foundation with the free equality groupoid. *)
From Ltac2 Require Export Ltac2.
From HoTTM.Infra.Tactics Require Export
  refl lhs rhs inverse construct pathelim sig_eq_elim contradiction ua
  cancel_concat simplify_concat eq_elim rewrite.
