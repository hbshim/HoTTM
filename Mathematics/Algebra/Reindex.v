(** * Operations and order pulled back along an equivalence *)
From HoTTM.Mathematics Require Export Algebra.OrderedRings UnivalentFamilies.
Module Reindex.
Section AlongEquivalence.
  Context {A : Type} (s : is_set A) (R : CommutativeRing) (e : A ≃ CommutativeRing.carrier R).
  Local Notation back := (Equiv.inverse e).
  Local Notation plus := (CommutativeRing.add R).
  Local Notation times := (CommutativeRing.mul R).
  Local Notation opp := (CommutativeRing.neg R).
  Definition zero := back (CommutativeRing.zero R).
  Definition one := back (CommutativeRing.one R).
  Definition add (x y : A) := back (plus (e x) (e y)).
  Definition neg (x : A) := back (opp (e x)).
  Definition mul (x y : A) := back (times (e x) (e y)).
  Definition preserves_zero : e zero = CommutativeRing.zero R := Equiv.counit e _.
  Definition preserves_one : e one = CommutativeRing.one R := Equiv.counit e _.
  Definition preserves_add (x y : A) : e (add x y) = plus (e x) (e y) := Equiv.counit e _.
  Definition preserves_neg (x : A) : e (neg x) = opp (e x) := Equiv.counit e _.
  Definition preserves_mul (x y : A) : e (mul x y) = times (e x) (e y) := Equiv.counit e _.
  Definition ring : CommutativeRing.
  Proof.
    refine 'CommutativeRing.literal {| carrier := A; carrier_set := s;
      zero := zero; one := one; add := add; neg := neg; mul := mul;
      add_comm := _; add_assoc := _; add_zero := _; add_neg := _;
      mul_comm := _; mul_assoc := _; mul_one := _; distrib := _ |}.
    - intros x y. exact (ap back (CommutativeRing.add_comm R _ _)).
    - intros x y z. apply (ap back).
      exact (ap (λ u ↦ plus u (e z)) (preserves_add x y) · CommutativeRing.add_assoc R _ _ _
        · ap (plus (e x)) (preserves_add y z)⁻¹%_eq)%_eq.
    - intro x. exact (ap back (ap (plus (e x)) preserves_zero · CommutativeRing.add_zero R _)%_eq
        · (Equiv.unit e x)⁻¹)%_eq.
    - intro x. exact (ap back (ap (plus (e x)) (preserves_neg x) · CommutativeRing.add_neg R _)%_eq).
    - intros x y. exact (ap back (CommutativeRing.mul_comm R _ _)).
    - intros x y z. apply (ap back).
      exact (ap (λ u ↦ times u (e z)) (preserves_mul x y) · CommutativeRing.mul_assoc R _ _ _
        · ap (times (e x)) (preserves_mul y z)⁻¹%_eq)%_eq.
    - intro x. exact (ap back (ap (times (e x)) preserves_one · CommutativeRing.mul_one R _)%_eq
        · (Equiv.unit e x)⁻¹)%_eq.
    - intros x y z. apply (ap back).
      exact (ap (times (e x)) (preserves_add y z) · CommutativeRing.distrib R _ _ _ ·
        ap (λ u ↦ plus u (times (e x) (e z))) (preserves_mul x y)⁻¹%_eq ·
        ap (plus (e (mul x y))) (preserves_mul x z)⁻¹%_eq)%_eq.
  Defined.
  Definition hom : RingHom ring R := @RingHom.literal ring R {| map := λ x ↦ e x;
    preserves_zero := preserves_zero; preserves_one := preserves_one;
    preserves_add := preserves_add; preserves_neg := preserves_neg; preserves_mul := preserves_mul |}.
  Definition lift {B : CommutativeRing} (f : RingHom B R) (g : B → A)
    (p : ∏ x, e (g x) = f x) : RingHom B ring.
  Proof.
    refine '(@RingHom.literal B ring {| map := g; preserves_zero := _; preserves_one := _;
      preserves_add := _; preserves_neg := _; preserves_mul := _ |}).
    - exact (Equiv.unit e _ · ap back (p _ · RingHom.preserves_zero f)%_eq)%_eq.
    - exact (Equiv.unit e _ · ap back (p _ · RingHom.preserves_one f)%_eq)%_eq.
    - intros x y. exact (Equiv.unit e _ · ap back (p _ · RingHom.preserves_add f x y ·
        ap (λ z ↦ plus z (f y)) (p x)⁻¹%_eq · ap (plus (e (g x))) (p y)⁻¹%_eq)%_eq)%_eq.
    - intro x. exact (Equiv.unit e _ · ap back (p _ · RingHom.preserves_neg f x ·
        ap opp (p x)⁻¹%_eq)%_eq)%_eq.
    - intros x y. exact (Equiv.unit e _ · ap back (p _ · RingHom.preserves_mul f x y ·
        ap (λ z ↦ times z (f y)) (p x)⁻¹%_eq · ap (times (e (g x))) (p y)⁻¹%_eq)%_eq)%_eq.
  Defined.
  Definition field (F : FieldStructure R) : FieldStructure ring.
  Proof.
    refine '(@FieldStructure.literal ring {| nontrivial := _; invert_nonzero := _ |}).
    - intro p. exact (FieldStructure.nontrivial F (preserves_one⁻¹ · ap (λ x ↦ e x) p · preserves_zero)%_eq).
    - intros x h. destruct (FieldStructure.invert_nonzero F (e x)
        (λ p ↦ h (Equiv.unit e x · ap back p)%_eq)) as [y q].
      exists (back y). exact (ap back (q · ap (times (e x)) (Equiv.counit e y)⁻¹%_eq)%_eq).
  Defined.
  Context (P : PositiveCone R).
  Local Notation pos := (PositiveCone.positive P).
  Definition cone : PositiveCone ring.
  Proof.
    refine '(@PositiveCone.literal ring {| positive := λ x ↦ pos (e x);
      excludes_zero := _; contains_one := _; sum := _; product := _ |}).
    - intro h. exact (PositiveCone.excludes_zero P (transport (λ t ↦ HProp.carrier (pos t)) preserves_zero h)).
    - exact (transport (λ t ↦ HProp.carrier (pos t)) preserves_one⁻¹%_eq (PositiveCone.contains_one P)).
    - intros x y u v. exact (transport (λ t ↦ HProp.carrier (pos t)) (preserves_add x y)⁻¹%_eq
        (PositiveCone.sum P _ _ u v)).
    - intros x y u v. exact (transport (λ t ↦ HProp.carrier (pos t)) (preserves_mul x y)⁻¹%_eq
        (PositiveCone.product P _ _ u v)).
  Defined.
  Definition linear (T : LinearOrderStructure P) : LinearOrderStructure cone.
  Proof.
    refine 'LinearOrderStructure.literal {| tight := _; split_sum := _ |}.
    - intros x u v. refine '(Equiv.unit e x · ap back (LinearOrderStructure.tight T (e x) u _))%_eq.
      intro h. exact (v (transport (λ t ↦ HProp.carrier (pos t)) (preserves_neg x)⁻¹%_eq h)).
    - intros x y h. exact (LinearOrderStructure.split_sum T _ _
        (transport (λ t ↦ HProp.carrier (pos t)) (preserves_add x y) h)).
  Defined.
  Definition strict (x y : A) : Order.lt cone x y = Order.lt P (e x) (e y) :=
    ap pos (preserves_add (neg x) y · ap (λ t ↦ plus t (e y)) (preserves_neg x))%_eq.
End AlongEquivalence.
End Reindex.

(** Transport computations are propositional. No compatibility of
    chosen approximations or locators is implied by carrier equality. *)
Module OperationTransport.
  Definition binary {A B : Type} (e : A ≃ B) (f : B → B → B) :
    transport (λ X : Type ↦ X → X → X) (ua e)
      (λ x y ↦ Equiv.inverse e (f (e x) (e y))) = f.
  Proof.
    assert (h : ∏ (Y : Type) (p : A = Y) (g : Y → Y → Y),
      transport (λ X : Type ↦ X → X → X) p
        (λ x y ↦ Equiv.inverse (idtoequiv p) (g (idtoequiv p x) (idtoequiv p y))) = g).
    { intros Y p. elim p using eq_dom_rect. intro g. exact (refl _). }
    exact (ap (λ d : A ≃ B ↦ transport (λ X : Type ↦ X → X → X) (ua e)
      (λ x y ↦ Equiv.inverse d (f (d x) (d y)))) (ua_counit e)⁻¹%_eq · h B (ua e) f)%_eq.
  Defined.
  Definition unary {A B : Type} (e : A ≃ B) (f : B → B) :
    transport (λ X : Type ↦ X → X) (ua e) (λ x ↦ Equiv.inverse e (f (e x))) = f.
  Proof.
    assert (h : ∏ (Y : Type) (p : A = Y) (g : Y → Y),
      transport (λ X : Type ↦ X → X) p
        (λ x ↦ Equiv.inverse (idtoequiv p) (g (idtoequiv p x))) = g).
    { intros Y p. elim p using eq_dom_rect. intro g. exact (refl _). }
    exact (ap (λ d : A ≃ B ↦ transport (λ X : Type ↦ X → X) (ua e)
      (λ x ↦ Equiv.inverse d (f (d x)))) (ua_counit e)⁻¹%_eq · h B (ua e) f)%_eq.
  Defined.
  Definition relation {A B T : Type} (e : A ≃ B) (f : B → B → T) :
    transport (λ X : Type ↦ X → X → T) (ua e) (λ x y ↦ f (e x) (e y)) = f.
  Proof.
    assert (h : ∏ (Y : Type) (p : A = Y) (g : Y → Y → T),
      transport (λ X : Type ↦ X → X → T) p (λ x y ↦ g (idtoequiv p x) (idtoequiv p y)) = g).
    { intros Y p. elim p using eq_dom_rect. intro g. exact (refl _). }
    exact (ap (λ d : A ≃ B ↦ transport (λ X : Type ↦ X → X → T) (ua e)
      (λ x y ↦ f (d x) (d y))) (ua_counit e)⁻¹%_eq · h B (ua e) f)%_eq.
  Defined.
End OperationTransport.
