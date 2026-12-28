(** * Rearranging sums of signed monomials

    Move minus signs to the outside of each product. Use the same
    associative and commutative rearrangement as for natural numbers.
    This operation preserves multiplicities. Cancellation is separate. *)
From HoTTM.Mathematics.Algebra Require Export OrderedRings.
Module RingIdentities.
Section Laws.
  Context (R : CommutativeRing).
  Local Notation add := (CommutativeRing.add R).
  Local Notation mul := (CommutativeRing.mul R).
  Local Notation neg := (CommutativeRing.neg R).
  Local Notation zero := (CommutativeRing.zero R).
  Definition swap (x y z : R) : mul x (mul y z) = mul y (mul x z) :=
    ((CommutativeRing.mul_assoc R _ _ _)⁻¹ · ap (λ t ↦ mul t z)
      (CommutativeRing.mul_comm R x y) · CommutativeRing.mul_assoc R _ _ _)%_eq.
  Definition add_swap (x y z : R) : add x (add y z) = add y (add x z) :=
    ((CommutativeRing.add_assoc R _ _ _)⁻¹ · ap (λ t ↦ add t z)
      (CommutativeRing.add_comm R x y) · CommutativeRing.add_assoc R _ _ _)%_eq.
  Definition distrib_right (x y z : R) : mul (add x y) z = add (mul x z) (mul y z) :=
    Ring.distrib_right (underlying_ring R) x y z.
  Definition neg_zero : neg zero = zero :=
    ((left_zero R _)⁻¹ · CommutativeRing.add_neg R _)%_eq.
  Definition neg_neg (x : R) : neg (neg x) = x :=
    group_cancel_left (additive_group R) (neg x) _ _
      (CommutativeRing.add_neg R _ · (Group.inverse_left (additive_group R) x)⁻¹)%_eq.
  Definition neg_add (x y : R) : neg (add x y) = add (neg x) (neg y).
  Proof.
    apply (group_cancel_left (additive_group R) (add x y)).
    refine '(CommutativeRing.add_neg R _ · _)%_eq. inverse.
    exact (CommutativeRing.add_assoc R _ _ _ · ap (add x) (add_swap y _ _) ·
      (CommutativeRing.add_assoc R _ _ _)⁻¹ ·
      ap (λ t ↦ add t (add y (neg y))) (CommutativeRing.add_neg R x) ·
      left_zero R _ · CommutativeRing.add_neg R y)%_eq.
  Defined.
  Definition mul_neg (x y : R) : mul x (neg y) = neg (mul x y).
  Proof.
    apply (group_cancel_left (additive_group R) (mul x y)).
    exact ((CommutativeRing.distrib R x y (neg y))⁻¹ ·
      ap (mul x) (CommutativeRing.add_neg R y) · times_zero R x ·
      (CommutativeRing.add_neg R _)⁻¹)%_eq.
  Defined.
  Definition neg_mul (x y : R) : mul (neg x) y = neg (mul x y) :=
    (CommutativeRing.mul_comm R _ _ · mul_neg y x · ap neg (CommutativeRing.mul_comm R y x))%_eq.
  Definition zero_mul (x : R) : mul zero x = zero :=
    (CommutativeRing.mul_comm R _ _ · times_zero R x)%_eq.
End Laws.
Import NaturalIdentities.
Ltac2 sums t := lazy_match! t with | CommutativeRing.add _ ?a ?b => Some (a,b) | _ => None end.
Ltac2 products t := lazy_match! t with | CommutativeRing.mul _ ?a ?b => Some (a,b) | _ => None end.
Ltac2 signed_term r x y :=
  let product := align_terms constr:(CommutativeRing.mul $r) products
    constr:(CommutativeRing.mul_comm $r) constr:(swap $r) identical in
  lazy_match! x with
  | CommutativeRing.neg _ ?a =>
    lazy_match! y with
    | CommutativeRing.neg _ ?b => let p := product a b in constr:(ap (CommutativeRing.neg $r) $p)
    | _ => Control.zero (Tactic_failure None)
    end
  | _ => product x y
  end.
Ltac2 Notation "ring_identity" r(constr) :=
  repeat (lazy_match! goal with
    | [ |- context [CommutativeRing.mul _ (CommutativeRing.add _ ?x ?y) ?z] ] => rewrite (distrib_right $r $x $y $z)
    | [ |- context [CommutativeRing.mul _ ?x (CommutativeRing.add _ ?y ?z)] ] => rewrite (CommutativeRing.distrib $r $x $y $z)
    | [ |- context [CommutativeRing.neg _ (CommutativeRing.add _ ?x ?y)] ] => rewrite (neg_add $r $x $y)
    | [ |- context [CommutativeRing.mul _ (CommutativeRing.neg _ ?x) ?y] ] => rewrite (neg_mul $r $x $y)
    | [ |- context [CommutativeRing.mul _ ?x (CommutativeRing.neg _ ?y)] ] => rewrite (mul_neg $r $x $y)
    | [ |- context [CommutativeRing.neg _ (CommutativeRing.neg _ ?x)] ] => rewrite (neg_neg $r $x)
    | [ |- context [CommutativeRing.mul _ (CommutativeRing.mul _ ?x ?y) ?z] ] => rewrite (CommutativeRing.mul_assoc $r $x $y $z)
    | [ |- context [CommutativeRing.add _ (CommutativeRing.add _ ?x ?y) ?z] ] => rewrite (CommutativeRing.add_assoc $r $x $y $z)
    | [ |- context [CommutativeRing.mul _ ?x (CommutativeRing.one _)] ] => rewrite (CommutativeRing.mul_one $r $x)
    | [ |- context [CommutativeRing.mul _ (CommutativeRing.one _) ?x] ] => rewrite (left_one $r $x)
    | [ |- context [CommutativeRing.mul _ ?x (CommutativeRing.zero _)] ] => rewrite (times_zero $r $x)
    | [ |- context [CommutativeRing.mul _ (CommutativeRing.zero _) ?x] ] => rewrite (zero_mul $r $x)
    | [ |- context [CommutativeRing.neg _ (CommutativeRing.zero _)] ] => rewrite (neg_zero $r)
    | [ |- context [CommutativeRing.add _ ?x (CommutativeRing.zero _)] ] => rewrite (CommutativeRing.add_zero $r $x)
    | [ |- context [CommutativeRing.add _ (CommutativeRing.zero _) ?x] ] => rewrite (left_zero $r $x)
    end; cbv beta);
  lazy_match! Control.goal () with
  | @eq _ ?x ?y =>
    let p := align_terms constr:(CommutativeRing.add $r) sums
      constr:(CommutativeRing.add_comm $r) constr:(add_swap $r) (signed_term r) x y in
    exact $p
  end.
End RingIdentities.
