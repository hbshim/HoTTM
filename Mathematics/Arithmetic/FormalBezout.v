From HoTTM.Mathematics Require Export Arithmetic.FormalDivision.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.
Local Open Scope formal_difference_scope.

Module IntegerIdentities.
Import NaturalIdentities.
Ltac2 integer_sum_view t :=
  lazy_match! t with | integer_add ?a ?b => Some (a,b) | _ => None end.
Ltac2 integer_product_view t :=
  lazy_match! t with | integer_mul ?a ?b => Some (a,b) | _ => None end.
Ltac2 Notation "ring_identity" :=
  cbn [CommutativeRing.add CommutativeRing.mul CommutativeRing.one CommutativeRing.zero integer_ring]; cbv beta;
  (* Retry other occurrences when the first candidate has incompatible
     operation instances. Each rewrite elaborates its law at the matched operands. *)
  repeat (multi_match! goal with
    | [ |- context [(?a ⊕ ?b) ⊗ ?c] ] => rewrite (integer_distrib_right $a $b $c)
    | [ |- context [?a ⊗ (?b ⊕ ?c)] ] => rewrite (integer_distrib $a $b $c)
    | [ |- context [(?a ⊗ ?b) ⊗ ?c] ] => rewrite (integer_mul_assoc $a $b $c)
    | [ |- context [(?a ⊕ ?b) ⊕ ?c] ] => rewrite (integer_add_assoc $a $b $c)
    | [ |- context [?a ⊗ (of_nat 0)] ] => rewrite (integer_mul_zero $a)
    | [ |- context [of_nat 0 ⊗ ?a] ] => rewrite (zero_mul $a)
    | [ |- context [?a ⊗ (of_nat 1)] ] => rewrite (integer_mul_one $a)
    | [ |- context [of_nat 1 ⊗ ?a] ] => rewrite (one_mul $a)
    | [ |- context [?a ⊕ (of_nat 0)] ] => rewrite (integer_add_zero $a)
    | [ |- context [of_nat 0 ⊕ ?a] ] => rewrite (zero_add $a)
    end; cbv beta);
  lazy_match! Control.goal () with
  | @eq _ ?x ?y =>
    let monomial := align_terms constr:(integer_mul) integer_product_view
      constr:(integer_mul_comm) constr:(integer_mul_swap) identical in
    let path := align_terms constr:(integer_add) integer_sum_view constr:(integer_add_comm)
      constr:(integer_add_swap) monomial x y in exact $path
  end.
End IntegerIdentities.
Import IntegerIdentities.

Local Notation "a ∣ b" := (divides integer_ring a b) (at level 70) : formal_difference_scope.

Definition divides_sum (g x y : Integer) (h : g ∣ x) (k : g ∣ y) : g ∣ (x ⊕ y).
Proof.
  exists (h.1 ⊕ k.1). exact (ap (λ z ↦ z ⊕ y) h.2 ·
    ap (integer_add (g ⊗ h.1)) k.2 · (integer_distrib g h.1 k.1)⁻¹)%_eq.
Defined.
Definition divides_multiple (g x t : Integer) (h : g ∣ x) : g ∣ (x ⊗ t).
Proof. exists (h.1 ⊗ t). exact (ap (λ z ↦ z ⊗ t) h.2 · integer_mul_assoc g h.1 t)%_eq. Defined.

Local Opaque integer_add integer_mul integer_neg of_nat absolute.

Local Definition bezout_step (a b q r : Integer) (p : a=b ⊗ q ⊕ r)
  (d : BezoutGCD integer_ring b r) : BezoutGCD integer_ring a b.
Proof.
  pose (g := BezoutGCD.gcd d).
  pose (s := BezoutGCD.left_coefficient d).
  pose (t := BezoutGCD.right_coefficient d).
  pose (h := BezoutGCD.divides_left d). pose (k := BezoutGCD.divides_right d).
  refine '(@BezoutGCD.literal _ _ _
    {| gcd := g;
       divides_left := _;
       divides_right := h;
       left_coefficient := t;
       right_coefficient := (s ⊕ integer_neg (q ⊗ t));
       identity := _ |}).
  - exact (transport (divides integer_ring g) p⁻¹%_eq (divides_sum g _ r (divides_multiple g b q h) k)).
  - refine '(BezoutGCD.identity d · _)%_eq.
    change (b ⊗ s ⊕ r ⊗ t = a ⊗ t ⊕ b ⊗ (s ⊕ integer_neg (q ⊗ t))).
    rewrite p. rewrite (integer_distrib b s (integer_neg (q ⊗ t))). rewrite (mul_neg b (q ⊗ t)).
    lhs ((b ⊗ s ⊕ r ⊗ t) ⊕ (b ⊗ (q ⊗ t) ⊕ integer_neg (b ⊗ (q ⊗ t)))).
    + rewrite (integer_add_neg (b ⊗ (q ⊗ t))). exact (integer_add_zero _)⁻¹%_eq.
    + ring_identity.
Defined.

Definition integer_bezout (a b : Integer) : BezoutGCD integer_ring a b.
Proof.
  refine '(nat_strong_induction (λ n ↦ ∏ x y, absolute y=n → BezoutGCD integer_ring x y)
    _ (absolute b) a b (refl _)).
  intros [|n] smaller x y measure.
  - rewrite (abs_zero y measure). refine '(@BezoutGCD.literal _ _ _
    {| gcd := x;
       divides_left := (divides_refl _ x);
       divides_right := _;
       left_coefficient := (of_nat 1);
       right_coefficient := (of_nat 0);
       identity := _ |}).
    + exists (of_nat 0). exact (integer_mul_zero x)⁻¹%_eq.
    + change (x = x ⊗ of_nat 1 ⊕ of_nat 0 ⊗ (of_nat 0)). ring_identity.
  - assert (nz : (y=of_nat 0) → Zero).
    { intro p. exact (succ_ne_zero (measure⁻¹ · ap absolute p · abs_nat 0)%_eq). }
    elim (integer_division x y nz) using Sig.Sig_rect. intros q [r [p bound]].
    exact (bezout_step x y q (of_nat r) p
      (smaller r (transport (nat_lt r) measure bound) y (of_nat r) (abs_nat r))).
Defined.

Definition gcd_greatest (a b : Integer) (d : BezoutGCD integer_ring a b) (c : Integer)
  (h : c ∣ a) (k : c ∣ b) : c ∣ BezoutGCD.gcd d :=
  transport (divides integer_ring c) (BezoutGCD.identity d)⁻¹%_eq
    (divides_sum c _ _ (divides_multiple c a _ h) (divides_multiple c b _ k)).

(** Euclid's lemma. An irreducible p has gcd with a either a unit or an
    associate of p. In the unit case multiply the Bézout identity by b. *)

Definition euclid_lemma (p : Integer) (irr : irreducible integer_ring p) (a b : Integer)
  (hab : p ∣ (a ⊗ b)) : Sum (p ∣ a) (p ∣ b).
Proof.
  pose (d := integer_bezout p a). pose (g := BezoutGCD.gcd d).
  pose (hp := BezoutGCD.divides_left d). pose (ha := BezoutGCD.divides_right d).
  pose (s := BezoutGCD.left_coefficient d). pose (t := BezoutGCD.right_coefficient d).
  elim (irr.2.2 g hp.1 hp.2) using Sum.Sum_rect.
  - intro u. apply Sum.inr.
    assert (gb : p ∣ (g ⊗ b)).
    { assert (e : g ⊗ b = p ⊗ (s ⊗ b) ⊕ (a ⊗ b) ⊗ t).
      { refine '(ap (λ z ↦ z ⊗ b) (BezoutGCD.identity d) · _)%_eq.
        change ((p ⊗ s ⊕ a ⊗ t) ⊗ b = p ⊗ (s ⊗ b) ⊕ (a ⊗ b) ⊗ t). ring_identity. }
      exact (transport (divides integer_ring p) e⁻¹%_eq
        (divides_sum p _ _ (s ⊗ b,refl _) (divides_multiple p _ t hab))). }
    assert (e : (g ⊗ b) ⊗ u.1 = b).
    { lhs ((g ⊗ u.1) ⊗ b). ring_identity. exact (ap (λ z ↦ z ⊗ b) u.2⁻¹%_eq · one_mul b)%_eq. }
    exact (transport (divides integer_ring p) e (divides_multiple p _ u.1 gb)).
  - intro u. apply Sum.inl. apply (divides_trans integer_ring p g a).
    + exists u.1. change (g=p ⊗ u.1).
      lhs (g ⊗ (of_nat 1)). exact (integer_mul_one g)⁻¹%_eq.
      exact (ap (integer_mul g) u.2 · (integer_mul_assoc g hp.1 u.1)⁻¹ · ap (λ z ↦ z ⊗ u.1) hp.2⁻¹%_eq)%_eq.
    + exact ha.
Defined.

Definition prime_of_irreducible (p : Integer) (h : irreducible integer_ring p) : prime integer_ring p :=
  (h.1,(h.2.1,euclid_lemma p h)).

Definition irreducible_of_prime (p : Integer) (h : prime integer_ring p) : irreducible integer_ring p.
Proof.
  refine '(@Sig.pair _ _ h.1 (@Sig.pair _ _ h.2.1 _)). intros a b eqn.
  assert (cofactor : ∏ x y, p=x ⊗ y → p ∣ x → Divisibility.unit integer_ring y).
  { intros x y e [k path]. exists k. apply (integer_cancel p h.1).
    change (p ⊗ of_nat 1 = p ⊗ (y ⊗ k)). rewrite (integer_mul_one p).
    refine '(e · ap (λ t ↦ t ⊗ y) path · _)%_eq. ring_identity. }
  elim (h.2.2 a b (CommutativeRing.one integer_ring,(eqn⁻¹ · (integer_mul_one p)⁻¹)%_eq))
    using Sum.Sum_rect.
  - intro v. exact (Sum.inr (cofactor a b eqn v)).
  - intro v. exact (Sum.inl (cofactor b a (eqn · integer_mul_comm a b)%_eq v)).
Defined.

Definition prime_iff_irreducible (p : Integer) : prime integer_ring p ↔ irreducible integer_ring p :=
  (irreducible_of_prime p,prime_of_irreducible p).
