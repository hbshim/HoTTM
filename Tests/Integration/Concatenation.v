From HoTTM.Foundation Require Import Equality.

Section Eliminators.
  Context {A : Type} (x y : A) (p : x = y).
  Context (P : ∏ z, x = z → Type) (b : P x (refl x)).
  Example based_term : P y p := eq_dom_rect x P b y p.
  Example based_tactic : P y p.
  Proof. elim p using eq_dom_rect. exact b. Defined.
  Context (Q : ∏ z, z = y → Type) (c : Q y (refl y)).
  Example ending_term : Q x p := eq_cod_based_rect y Q c x p.
  Example ending_tactic : Q x p.
  Proof. elim p using eq_cod_based_rect. exact c. Defined.
End Eliminators.

Definition ap_concat_level@{u |} := @ap_concat@{u}.
Example ap_concat_points {A B : Type} (f : A → B) (x : A) :
  ap_concat f (refl x) (refl x) = refl (refl (f x)) := refl _.

Section Boundaries.
  Context {A : Type} {a b c d e f : A}.
  Context (p : a=b) (q : b=c) (r u : c=d) (s : d=e) (t : e=f).

  Local Notation lhs := (((p · q) · ((r · s) · t))%_eq).
  Local Notation rhs := ((p · (q · (u · (s · t))))%_eq).
  Example cancel_both (h : r = u) : lhs = rhs.
  Proof. cancel_concat?. cancel_concat. exact h. Defined.
  Example cancel_hyp (h : lhs = rhs) : r = u.
  Proof. cancel_concat? in h. cancel_concat in h. exact h. Defined.
  Example hyp_position (h : lhs = rhs) (later : A) : r = u.
  Proof.
    let names () := List.map (fun (name, _, _) => name) (Control.hyps ()) in
    let original := names () in
    cancel_concat in h; Control.assert_true (List.equal Ident.equal original (names ())).
    exact h.
  Defined.
  Example dependent_hyp (h : lhs = rhs) (P : lhs = rhs → Type) (k : P h) : P h.
  Proof. Fail cancel_concat in h. exact k. Defined.
  Example complete : lhs = (p · (q · (r · (s · t))))%_eq.
  Proof. cancel_concat. change (refl f = refl f). exact (refl _). Defined.
  Example complete_hyp (h : lhs = lhs) : refl f = refl f.
  Proof. cancel_concat in h. exact h. Defined.
  Example compatible_factor (k : r = u) :
    ((p · q) · r)%_eq = (id _ p · (q · u))%_eq.
  Proof. cancel_concat. exact k. Defined.
  Let prefix := (p · q)%_eq.
  Example abbreviated_prefix (k : r = u) : (prefix · r)%_eq = (p · (q · u))%_eq.
  Proof. cancel_concat. exact k. Defined.
  Example residual_order (k : (p · q · r)%_eq = (p · q · u)%_eq) :
    ((p · q) · r · s · t)%_eq = ((p · q) · u · s · t)%_eq.
  Proof. cancel_concat in k. cancel_concat. exact k. Defined.
  Example associated_residual (v : b=c) (w : d=e)
    (k : (q · r · s)%_eq = (v · u · w)%_eq) :
    (p · (q · (r · (s · t))))%_eq = (((p · v) · (u · w)) · t)%_eq.
  Proof. cancel_concat. exact k. Defined.
  Example singleton_right (w : b=b) (k : w = refl b) : (p · w)%_eq = p.
  Proof. cancel_concat. exact k. Defined.
  Example singleton_left (w : a=a) (k : refl a = w) : p = (w · p)%_eq.
  Proof. cancel_concat. exact k. Defined.
  Example empty_middle (w : b=b) (k : w = refl b) : (p · w · q)%_eq = (p · q)%_eq.
  Proof. cancel_concat. exact k. Defined.
  Example empty_middle_hyp (w : b=b) (k : (p · q)%_eq = (p · (w · q))%_eq) : refl b = w.
  Proof. cancel_concat in k. exact k. Defined.
  Example interior_only (v : a=b) (w : c=d)
    (k : (p · q · r)%_eq = (v · q · w)%_eq) : (p · q · r)%_eq = (v · q · w)%_eq.
  Proof. cancel_concat?. Fail cancel_concat. Fail cancel_concat in k. exact k. Defined.
  Example retains_inverse (k : (q⁻¹ · q)%_eq = refl c) :
    (r⁻¹ · (q⁻¹ · q))%_eq = (r⁻¹ · refl c)%_eq.
  Proof. cancel_concat. exact k. Defined.
End Boundaries.

Section Reduction.
  Context {A : Type} {a b c d : A} (p : a=b) (q : b=c) (r : b=d).
  Example left_inverse : (p⁻¹ · (p · r))%_eq = r.
  Proof. simplify_concat?. simplify_concat. refl. Defined.
  Example nested (w : a=c) :
    (p⁻¹ · (w · (w⁻¹ · (p · r))))%_eq = r.
  Proof. simplify_concat. exact (refl _). Defined.
  Example unit_and_inverse : (refl a · (p · (refl b · p⁻¹)))%_eq = refl a.
  Proof. simplify_concat. exact (refl _). Defined.
  Example compound_right : (p · (q · (p · q)⁻¹))%_eq = refl a.
  Proof. simplify_concat. exact (refl _). Defined.
  Example compound_left : ((p · q)⁻¹ · p · q)%_eq = refl c.
  Proof. simplify_concat. exact (refl _). Defined.
  Example under_inverse : (p⁻¹ · (p · r))⁻¹%_eq = r⁻¹%_eq.
  Proof. simplify_concat. exact (refl _). Defined.
  Let back := (p · q)⁻¹%_eq.
  Example abbreviated_inverse : (back · p · q)%_eq = refl c.
  Proof. simplify_concat. exact (refl _). Defined.
  Example convertible_unit : (id _ (refl a) · p)%_eq = p.
  Proof. simplify_concat. exact (refl _). Defined.
  Example simplifies_both : (refl a · p)%_eq = (p · refl b)%_eq.
  Proof. simplify_concat. exact (refl _). Defined.
  Example only_reassociate (w : c=d) : (p · (q · w))%_eq = (p · q · w)%_eq.
  Proof. simplify_concat. Fail simplify_concat. exact (refl _). Defined.
  Example identity_op (k : p = p) : p = p.
  Proof. simplify_concat?. Fail simplify_concat. Fail cancel_concat. exact k. Defined.
  Example preserves_boundary (v : b=c) (k : (p · q)%_eq = (p · v)%_eq) :
    (p · q)%_eq = (p · v)%_eq.
  Proof. Fail simplify_concat. exact k. Defined.
End Reduction.

Section Higher.
  Context {A : Type} {x y : A} (a b c d : x=y)
    (p : a=b) (q r : b=c) (s : c=d).
  Example higher_cancel (h : q=r) : (p · (q · s))%_eq = (p · r · s)%_eq.
  Proof. cancel_concat. exact h. Defined.
  Example higher_simplify : (p⁻¹ · (p · q))%_eq = q.
  Proof. simplify_concat. exact (refl _). Defined.
End Higher.

Definition cancel_one_level@{i |} {A : Type@{i}} {a b c d : A}
  (p : a=b) (q r : b=c) (s : c=d) (h : q=r) :
  (p · (q · s))%_eq = (p · r · s)%_eq.
Proof. cancel_concat. exact h. Defined.

Definition simplify_one_level@{i |} {A : Type@{i}} {a b c : A} (p : a=b) (q : b=c) :
  (p⁻¹ · (p · q))%_eq = q.
Proof. simplify_concat. exact (refl _). Defined.
