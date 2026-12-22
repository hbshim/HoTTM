(* Two views of the existing integer ring. Keep the arithmetic interfaces
   unchanged, including Group's two-sided identity and inverse laws. *)
From HoTTM Require Import Foundation FundamentalTheoremOfArithmetic FermatLittleTheorem.

Prod Inductive CommutativeMonoid := {
  carrier :> Type;
  carrier_set : is_set carrier;
  identity : carrier;
  multiply : carrier → carrier → carrier;
  associative : ∏ x y z, multiply (multiply x y) z = multiply x (multiply y z);
  identity_right : ∏ x, multiply x identity = x;
  commutative : ∏ x y, multiply x y = multiply y x
}.

Prod Inductive Ring := {
  additive {| carrier; carrier_set; zero ::= identity; add ::= multiply; neg ::= inverse;
              add_assoc ::= associative; zero_add ::= identity_left; add_zero ::= identity_right;
              neg_add ::= inverse_left; add_neg ::= inverse_right |} :> Group;
  multiplicative {| carrier; carrier_set; one ::= identity; mul ::= multiply;
                    mul_assoc ::= associative; mul_one ::= identity_right;
                    mul_comm ::= commutative |} :> CommutativeMonoid;
  add_comm : ∏ x y, add x y = add y x;
  distrib : ∏ x y z, mul x (add y z) = add (mul x y) (mul x z)
}.

Definition from_ring (R : CommutativeRing) : Ring := Ring.literal {|
  carrier := CommutativeRing.carrier R;
  carrier_set := CommutativeRing.carrier_set R;
  zero := CommutativeRing.zero R;
  add := CommutativeRing.add R;
  neg := CommutativeRing.neg R;
  add_assoc := CommutativeRing.add_assoc R;
  zero_add := λ x ↦ (CommutativeRing.add_comm R (CommutativeRing.zero R) x ·
                       CommutativeRing.add_zero R x)%_eq;
  add_zero := CommutativeRing.add_zero R;
  neg_add := λ x ↦ (CommutativeRing.add_comm R (CommutativeRing.neg R x) x ·
                      CommutativeRing.add_neg R x)%_eq;
  add_neg := CommutativeRing.add_neg R;
  one := CommutativeRing.one R;
  mul := CommutativeRing.mul R;
  mul_assoc := CommutativeRing.mul_assoc R;
  mul_one := CommutativeRing.mul_one R;
  mul_comm := CommutativeRing.mul_comm R;
  add_comm := CommutativeRing.add_comm R;
  distrib := CommutativeRing.distrib R
|}.

Example common_carrier (R : Ring) :
  Group.carrier R = CommutativeMonoid.carrier R := refl _.
Example common_witness (R : Ring) :
  Group.carrier_set R = CommutativeMonoid.carrier_set R := refl _.
Example additive_law (R : Ring) : Group.associative R = Ring.add_assoc R := refl _.
Example multiplicative_law (R : Ring) :
  CommutativeMonoid.associative R = Ring.mul_assoc R := refl _.

(* Stop conversion at the original integer operations and proofs. The
   computation under test is projection from the two reconstructed parents. *)
Local Opaque integer_add integer_mul integer_add_assoc integer_mul_assoc integer_distrib integer_set.
Definition integers := from_ring integer_ring.
Example integer_carrier : Group.carrier integers = Integer := refl _.
Example monoid_carrier : CommutativeMonoid.carrier integers = Integer := refl _.
Example group_witness : Group.carrier_set integers = integer_set := refl _.
Example integer_witness : CommutativeMonoid.carrier_set integers = integer_set := refl _.
Example addition : Group.multiply integers = integer_add := refl _.
Example multiplication : CommutativeMonoid.multiply integers = integer_mul := refl _.
Example addition_assoc : Group.associative integers = integer_add_assoc := refl _.
Example multiplication_assoc :
  CommutativeMonoid.associative integers = integer_mul_assoc := refl _.
Example distribute (x y z : Integer) :
  integer_mul x (integer_add y z) = integer_add (integer_mul x y) (integer_mul x z) :=
  Ring.distrib integers x y z.
Example integer_law : Ring.distrib integers = integer_distrib := refl _.

Print Structure Ring.
Print Assumptions from_ring.
Print Assumptions integers.
