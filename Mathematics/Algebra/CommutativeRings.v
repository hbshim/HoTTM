From HoTTM Require Export Foundation.

Prod Inductive CommutativeRing :=
  carrier :> Type;
  carrier_set : is_set carrier;
  zero : carrier;
  one : carrier;
  add : carrier → carrier → carrier;
  neg : carrier → carrier;
  mul : carrier → carrier → carrier;
  add_comm : ∏ x y, add x y = add y x;
  add_assoc : ∏ x y z, add (add x y) z = add x (add y z);
  add_zero : ∏ x, add x zero = x;
  add_neg : ∏ x, add x (neg x) = zero;
  mul_comm : ∏ x y, mul x y = mul y x;
  mul_assoc : ∏ x y z, mul (mul x y) z = mul x (mul y z);
  mul_one : ∏ x, mul x one = x;
  distrib : ∏ x y z, mul x (add y z) = add (mul x y) (mul x z).

(** @math [3.2.20] Preserve the two operations and their units. *)
Prod Inductive RingHom (R S : CommutativeRing) :=
  map :> R → S; preserves_zero : map (CommutativeRing.zero R)=CommutativeRing.zero S;
  preserves_one : map (CommutativeRing.one R)=CommutativeRing.one S;
  preserves_add : ∏ x y, map (CommutativeRing.add R x y)=CommutativeRing.add S (map x) (map y);
  preserves_neg : ∏ x, map (CommutativeRing.neg R x)=CommutativeRing.neg S (map x);
  preserves_mul : ∏ x y, map (CommutativeRing.mul R x y)=CommutativeRing.mul S (map x) (map y).

Definition ring_power (R : CommutativeRing) (x : R) : ℕ → R :=
  Nat.Nat_rect (λ _ ↦ CommutativeRing.carrier R) (CommutativeRing.one R) (λ _ y ↦ CommutativeRing.mul R x y).
Definition hom_ring_power {R S} (f : RingHom R S) (x : R) (n : ℕ) :
  f (ring_power R x n)=ring_power S (f x) n.
Proof. elim n using Nat.Nat_rect. exact (RingHom.preserves_one f).
  intros k ih. exact (RingHom.preserves_mul f x _ · ap (CommutativeRing.mul S (f x)) ih)%_eq. Defined.
