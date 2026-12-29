(** * Fractions with positive denominator

    The raw operations return explicit integers. Only equality of values
    identifies different representatives. *)
From HoTTM.Mathematics.Arithmetic Require Export OrderedIntegers.
From HoTTM.Mathematics.Arithmetic Require Import NaturalArithmetic.
Local Open Scope integer_scope.

Module SignedLaws.
  Definition comm (x y : ℤ) : x * y = y * x := CommutativeRing.mul_comm SignedRing.ring x y.
  Definition assoc (x y z : ℤ) : x * y * z = x * (y * z) := CommutativeRing.mul_assoc SignedRing.ring x y z.
  Definition swap (x y z : ℤ) : x * (y * z) = y * (x * z) :=
    ((assoc x y z)⁻¹ · ap (λ t ↦ t * z) (comm x y) · assoc y x z)%_eq.
  Definition one (x : ℤ) : x * 1 = x := CommutativeRing.mul_one SignedRing.ring x.
  Definition left_one (x : ℤ) : 1 * x = x := (comm _ _ · one x)%_eq.
  Definition add_comm (x y : ℤ) : x + y = y + x := CommutativeRing.add_comm SignedRing.ring x y.
  Definition add_assoc (x y z : ℤ) : x + y + z = x + (y + z) := CommutativeRing.add_assoc SignedRing.ring x y z.
  Definition add_swap (x y z : ℤ) : x + (y + z) = y + (x + z) :=
    ((add_assoc x y z)⁻¹ · ap (λ t ↦ t + z) (add_comm x y) · add_assoc y x z)%_eq.
  Definition distrib (x y z : ℤ) : x * (y + z) = x * y + x * z := CommutativeRing.distrib SignedRing.ring x y z.
  Definition distrib_right (x y z : ℤ) : (x + y) * z = x * z + y * z :=
    Ring.distrib_right (underlying_ring SignedRing.ring) x y z.
  Definition neg_mul (x y : ℤ) : (-x) * y = -(x * y).
  Proof.
    apply (group_cancel_left (additive_group SignedRing.ring) (x * y)).
    exact ((distrib_right x (-x) y)⁻¹ · ap (λ t ↦ t * y) (Integer.sub_self x) ·
      (Integer.sub_self (x * y))⁻¹)%_eq.
  Defined.
  Definition neg_neg (x : ℤ) : -(-x) = x.
  Proof. destruct x as [|[n|n]]. all: exact (refl _). Defined.

  Import NaturalIdentities.
  Ltac2 sums t := lazy_match! t with | Integer.add ?a ?b => Some (a,b) | _ => None end.
  Ltac2 products t := lazy_match! t with | Integer.mul ?a ?b => Some (a,b) | _ => None end.
  Ltac2 Notation "signed_identity" :=
    repeat (lazy_match! goal with
      | [ |- context [(?x + ?y) * ?z] ] => rewrite (distrib_right $x $y $z)
      | [ |- context [?x * (?y + ?z)] ] => rewrite (distrib $x $y $z)
      | [ |- context [(?x * ?y) * ?z] ] => rewrite (assoc $x $y $z)
      | [ |- context [(?x + ?y) + ?z] ] => rewrite (add_assoc $x $y $z)
      | [ |- context [?x * 1] ] => rewrite (one $x)
      | [ |- context [1 * ?x] ] => rewrite (left_one $x)
      | [ |- context [?x * 0] ] => rewrite (Integer.mul_zero $x)
      | [ |- context [0 * ?x] ] => rewrite (comm 0 $x)
      | [ |- context [?x + 0] ] => rewrite (Integer.add_zero $x)
      | [ |- context [0 + ?x] ] => rewrite (add_comm 0 $x)
      end; cbv beta);
    lazy_match! Control.goal () with
    | @eq _ ?x ?y =>
      let monomial := align_terms constr:(Integer.mul) products constr:(comm) constr:(swap) identical in
      let p := align_terms constr:(Integer.add) sums constr:(add_comm) constr:(add_swap) monomial x y in
      exact $p
    end.
End SignedLaws.

(** @math [5.2.10] Integer numerator, positive denominator. *)
Prod Inductive Fraction :=
  numerator : ℤ;
  denominator : ℤ;
  positive : IntegerOrder.positive denominator.

Module Fractions.
  Import SignedLaws.
  Local Notation n := Fraction.numerator.
  Local Notation d := Fraction.denominator.
  Local Opaque Integer.add Integer.mul Integer.neg.
  Definition integral (z : ℤ) := Fraction.literal {| numerator := z; denominator := 1; positive := One.pt |}.
  Definition add (a b : Fraction) := Fraction.literal {|
    numerator := n a * d b + n b * d a; denominator := d a * d b;
    positive := IntegerOrder.product _ _ (Fraction.positive a) (Fraction.positive b) |}.
  Definition mul (a b : Fraction) := Fraction.literal {|
    numerator := n a * n b; denominator := d a * d b;
    positive := IntegerOrder.product _ _ (Fraction.positive a) (Fraction.positive b) |}.
  Definition neg (a : Fraction) := Fraction.literal {|
    numerator := -n a; denominator := d a; positive := Fraction.positive a |}.
  (** @math [5.2.20] Cross multiplication forgets the presentation. *)
  Definition same (a b : Fraction) := n a * d b = n b * d a.
  Definition same_prop (a b : Fraction) : HProp :=
    HProp.literal {| carrier := same a b; witness := Comparison.carrier_set _ _ |}.
  Definition trans (a b c : Fraction) (p : same a b) (q : same b c) : same a c.
  Proof.
    apply (IntegralDomainStructure.cancel SignedRing.domain (d b) (λ e ↦ disprove (IntegerOrder.nonzero _ (Fraction.positive b) e))).
    change (d b * (n a * d c) = d b * (n c * d a)).
    lhs ((n a * d b) * d c). signed_identity.
    unfold same in p, q. rewrite p. lhs ((n b * d c) * d a). signed_identity.
    rewrite q. signed_identity.
  Defined.
  Definition laws : EquivalenceRelation.relation_pred same :=
    ((λ _ ↦ refl _), ((λ _ _ p ↦ p⁻¹%_eq),trans)).
  Definition add_commutes (a b : Fraction) : same (add a b) (add b a).
  Proof. unfold same. cbn [add Fraction.numerator Fraction.denominator]. signed_identity. Defined.
  Definition mul_commutes (a b : Fraction) : same (mul a b) (mul b a).
  Proof. unfold same. cbn [mul Fraction.numerator Fraction.denominator]. signed_identity. Defined.
  Definition add_respects (a b : Fraction) (p : same a b) (c : Fraction) : same (add a c) (add b c).
  Proof.
    unfold same in p |- *. cbn [add Fraction.numerator Fraction.denominator].
    lhs ((n a * d b) * (d c * d c) + n c * d a * d b * d c). signed_identity.
    rewrite p. signed_identity.
  Defined.
  Definition mul_respects (a b : Fraction) (p : same a b) (c : Fraction) : same (mul a c) (mul b c).
  Proof.
    unfold same in p |- *. cbn [mul Fraction.numerator Fraction.denominator].
    lhs ((n a * d b) * (n c * d c)). signed_identity. rewrite p. signed_identity.
  Defined.
  Definition neg_respects (a b : Fraction) (p : same a b) : same (neg a) (neg b) :=
    (neg_mul _ _ · ap Integer.neg p · (neg_mul _ _)⁻¹)%_eq.
End Fractions.
