(** Correct one boundary at a time. The two comparisons below serve
    different purposes. A lower method is read through a fibre equivalence.
    The action of the extended section is compared along the inclusion.
    Retain both paths when descending into the next equality type. *)
From HoTTM.Mathematics.CellAttachment Require Export UniformAction Compare.
Local Notation S := Nat.succ.

Section Restriction.
  Context {X Y : Type} (J : X → Y) (B : Y → Type) (A : X → Type)
    (m : ∏ x, B (J x) ≃ A x) (b : ∏ x, B (J x)) (f : ∏ x, A x)
    (h : ∏ x, m x (b x) = f x).
  Definition read {x : X} {u : B (J x)} (p : f x = m x u) : b x = u :=
    equiv_injective (m x) (h x · p)%_eq.
  Definition restore {x : X} {u : B (J x)} (p : f x = m x u) :
    ap (m x) (read p) = (h x · p)%_eq :=
    Equiv.counit (equiv_ap_equiv (m x) (b x) u) (h x · p)%_eq.
  Definition descend {x y : X} {u : B (J x)} {v : B (J y)}
    (p : f x = m x u) (q : f y = m y v) (r : x = y) :
    change J B A m r u v
      (move (Sig.lift B (ap J r)) (read p) (read q) (sides J B b r)) =
    move (Sig.lift A r) p q (apd f r).
  Proof.
    revert v q. elim r using eq_dom_rect. intros v q.
    change (ap (m x) (move (@eq _) (read p) (read q) (refl (b x))) =
      move (@eq _) p q (refl (f x))).
    refine '(shift_both (m x) (read p) (read q) · _)%_eq.
    rewrite (restore p). rewrite (restore q). exact (slide (h x) p q).
  Defined.
End Restriction.

Definition corrected_action {Y : Type} {B : Y → Type} (g : ∏ y, B y)
  {x y : Y} {u : B x} {v : B y} (l : g x = u) (r : g y = v) (p : x = y) :
  Sig.lift B p u v := move (Sig.lift B p) l r (apd g p).

Section Alignment.
  Context {X Y : Type} (J : X → Y) (B : Y → Type) (b : ∏ x, B (J x))
    {x y : X} {u : B (J x)} {v : B (J y)} (l : b x = u) (r : b y = v).
  Local Notation U := (@ap X Y J x y).
  Definition next (p : x = y) : Sig.lift B (ap J p) u v :=
    move (Sig.lift B (ap J p)) l r (sides J B b p).
End Alignment.
Section Moving.
  Context {X Y : Type} (J : X → Y) (B : Y → Type) (b : ∏ x, B (J x))
    {x y : X} {u : B (J x)} {v : B (J y)} (l : b x = u) (r : b y = v).
  Local Notation U := (@ap X Y J x y).
  Definition close (a : J x = J y) : Sig.lift B a (b x) (b y) ≃ Sig.lift B a u v.
  Proof. destruct l using eq_dom_rect. destruct r using eq_dom_rect. exact (id_equiv _). Defined.
  Definition align (n : Nat) (w : rim n (x = y)) (a : goal n _ _ U w) :
    display (S n) _ _ J (x,(y,w)) B b a ≃ display n _ _ U w (over B u v) (next J B b l r) a.
  Proof. destruct l using eq_dom_rect. destruct r using eq_dom_rect. exact (id_equiv _). Defined.
End Moving.

Section Extension.
  Context {X Y : Type} (J : X → Y) (B : Y → Type) (g : ∏ y, B y)
    (b : ∏ x, B (J x)) (e : (λ x ↦ g (J x)) = b).
  Definition observe n (w : rim n X) (a : goal n X Y J w) :=
    transport (λ t ↦ display n X Y J w B t a) e (act n X Y J w B g a).
  Definition combine {x : X} {u : B (J x)} (l : b x = u) : g (J x) = u :=
    (happly e x · l)%_eq.
End Extension.
Section Action.
  Context {X Y : Type} (J : X → Y) (B : Y → Type) (g : ∏ y, B y)
    (b : ∏ x, B (J x)) (e : (λ x ↦ g (J x)) = b).
  Context {x y : X} {u : B (J x)} {v : B (J y)} (l : b x = u) (r : b y = v).
  Local Notation U := (@ap X Y J x y).
  Local Notation G := (corrected_action g (combine J B g b e l) (combine J B g b e r)).
  Definition link : (λ p : x = y ↦ G (U p)) = next J B b l r.
  Proof.
    destruct e using eq_dom_rect. destruct l using eq_dom_rect. destruct r using eq_dom_rect.
    exact (funext_equiv _ _ (λ p ↦ compare J g (refl (U p)) (refl _))).
  Defined.
  Definition final (a : J x = J y) :
    G a = close J B b l r a (observe J B g b e Nat.zero (x,y) a).
  Proof.
    destruct e using eq_dom_rect. destruct l using eq_dom_rect. destruct r using eq_dom_rect.
    exact (refl _).
  Defined.
End Action.

Definition advance {X Y : Type} (J : X → Y) (B : Y → Type) (g : ∏ y, B y)
  (b : ∏ x, B (J x)) (e : (λ x ↦ g (J x)) = b)
  {x y : X} {u : B (J x)} {v : B (J y)} (l : b x = u) (r : b y = v)
  (n : Nat) (w : rim n (x = y)) (a : goal n _ _ (@ap X Y J x y) w) :
  observe (@ap X Y J x y) (over B u v)
    (corrected_action g (combine J B g b e l) (combine J B g b e r))
    (next J B b l r) (link J B g b e l r) n w a =
  align J B b l r n w a (observe J B g b e (S n) (x,(y,w)) a).
Proof.
  destruct e using eq_dom_rect. destruct l using eq_dom_rect. destruct r using eq_dom_rect.
  exact (refl _).
Defined.

Definition carry_beta {X Y : Type} (e : X ≃ Y) {x : X} {y : Y}
  (h : y = e x) (v : Y) (p : x = Equiv.inverse e v) : y = v :=
  (h · ap e p · Equiv.counit e v)%_eq.

(** A constant target gives ordinary equalities at every height. *)
Section Constant.
  Context {X T : Type} (A : X → Type) (m : ∏ x, T ≃ A x).
  Definition constant_change {x y : X} (p : x = y) (u v : T) :
    (u = v) ≃ Sig.lift A p (m x u) (m y v).
  Proof. elim p. intro t. exact (equiv_ap_equiv (m t) u v). Defined.
  Context (g : X → T) (f : ∏ x, A x) (h : ∏ x, m x (g x) = f x).
  Definition constant_read {x : X} {u : T} (p : f x = m x u) : g x = u :=
    equiv_injective (m x) (h x · p)%_eq.
  Definition constant_restore {x : X} {u : T} (p : f x = m x u) :
    ap (m x) (constant_read p) = (h x · p)%_eq :=
    Equiv.counit (equiv_ap_equiv (m x) (g x) u) (h x · p)%_eq.
  Definition constant_descend {x y : X} {u v : T}
    (l : f x = m x u) (r : f y = m y v) (p : x = y) :
    constant_change p u v
      (move (@eq T) (constant_read l) (constant_read r) (ap g p)) =
    move (Sig.lift A p) l r (apd f p).
  Proof.
    revert r. elim p using eq_dom_rect. intro r.
    change (ap (m x) (move (@eq _) (constant_read l) (constant_read r) (refl (g x))) =
      move (@eq _) l r (refl (f x))).
    refine '(shift_both (m x) (constant_read l) (constant_read r) · _)%_eq.
    rewrite (constant_restore l). rewrite (constant_restore r). exact (slide (h x) l r).
  Defined.
End Constant.
