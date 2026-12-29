From HoTTM.Mathematics Require Export Algebra.Divisibility Algebra.Groups.

(** An inverse is part of the unit witness. Its uniqueness makes that witness type a proposition. *)
Declare Scope fermat_ring_scope.
Delimit Scope fermat_ring_scope with fermat_ring.
Section RingLaws.
  Context (R : CommutativeRing).
  Local Notation "1" := (CommutativeRing.one R) : fermat_ring_scope.
  Local Notation "0" := (CommutativeRing.zero R) : fermat_ring_scope.
  Local Open Scope fermat_ring_scope.
  Local Infix "⊞" := (CommutativeRing.add R) (at level 50, left associativity) : fermat_ring_scope.
  Local Infix "⊠" := (CommutativeRing.mul R) (at level 40, left associativity) : fermat_ring_scope.
  Definition left_one (x : R) : 1 ⊠ x=x := (CommutativeRing.mul_comm R _ _ · CommutativeRing.mul_one R x)%_eq.
  Definition left_zero (x : R) : 0 ⊞ x=x := (CommutativeRing.add_comm R _ _ · CommutativeRing.add_zero R x)%_eq.
  Definition additive_group : Group :=
    Group.literal
      {| carrier := R;
         carrier_set := (CommutativeRing.carrier_set R);
         identity := 0;
         multiply := (CommutativeRing.add R);
         inverse := (CommutativeRing.neg R);
         associative := (CommutativeRing.add_assoc R);
         identity_left := left_zero;
         identity_right := (CommutativeRing.add_zero R);
         inverse_left := (λ x ↦ (CommutativeRing.add_comm R _ _ · CommutativeRing.add_neg R x)%_eq);
         inverse_right := (CommutativeRing.add_neg R) |}.
  Definition times_zero (x : R) : x ⊠ 0=0.
  Proof. apply (group_cancel_left additive_group (x ⊠ 0)).
    exact ((CommutativeRing.distrib R x 0 0)⁻¹ · ap (CommutativeRing.mul R x) (left_zero 0) ·
           (CommutativeRing.add_zero R _)⁻¹)%_eq.
  Defined.
  Definition ring_interchange (a b c d : R) : (a ⊠ b) ⊠ (c ⊠ d)=(a ⊠ c) ⊠ (b ⊠ d).
  Proof.
    pose (assoc := CommutativeRing.mul_assoc R). pose (mul := CommutativeRing.mul R).
    exact (assoc a b _ · ap (mul a) ((assoc b c d)⁻¹ · ap (λ t ↦ t ⊠ d) (CommutativeRing.mul_comm R b c) · assoc c b d)%_eq · (assoc a c _)⁻¹)%_eq.
  Defined.
  Definition inverse_unique (a b c : R) (p : 1=a ⊠ b) (q : 1=a ⊠ c) : b=c :=
    ((CommutativeRing.mul_one R b)⁻¹ · ap (CommutativeRing.mul R b) q ·
     (CommutativeRing.mul_assoc R b a c)⁻¹ ·
     ap (λ t ↦ t ⊠ c) (CommutativeRing.mul_comm R b a · p⁻¹)%_eq · left_one c)%_eq.
  Definition unit_is_prop (x : R) : is_prop (Divisibility.unit R x) :=
    λ u v ↦ @subtype_eq _ (λ k ↦ 1=x ⊠ k) (λ k ↦ CommutativeRing.carrier_set R _ _) u v
      (inverse_unique x _ _ u.2 v.2).
  Definition ring_unit_product {x y : R} (u : Divisibility.unit R x) (v : Divisibility.unit R y) : Divisibility.unit R (x ⊠ y) :=
    (u.1 ⊠ v.1,((CommutativeRing.mul_one R 1)⁻¹ ·
      ap (λ t ↦ t ⊠ 1) u.2 · ap (CommutativeRing.mul R (x ⊠ u.1)) v.2 · ring_interchange x u.1 y v.1)%_eq).
  Definition Units := ∑ x : R, Divisibility.unit R x.
  Definition unit_value (u : Units) : R := u.1.
  (** @math [3.2.30] Invertible elements under multiplication. *)
  Definition units_group : Group.
  Proof.
    refine '(Group.literal
      {| carrier := Units;
         carrier_set := (subtype_is_set (CommutativeRing.carrier_set R) (λ x ↦ HProp.literal {| carrier := _; witness := unit_is_prop x |}));
         identity := (1,one_unit R);
         multiply := (λ u v ↦ (u.1 ⊠ v.1,ring_unit_product u.2 v.2));
         inverse := (λ u ↦ (u.2.1,(u.1,(u.2.2 · CommutativeRing.mul_comm R _ _)%_eq)));
         associative := _;
         identity_left := _;
         identity_right := _;
         inverse_left := _;
         inverse_right := _ |}).
    - intros u v w. apply (subtype_eq unit_is_prop). apply (CommutativeRing.mul_assoc R).
    - intro u. apply (subtype_eq unit_is_prop). apply left_one.
    - intro u. apply (subtype_eq unit_is_prop). apply (CommutativeRing.mul_one R).
    - intro u. apply (subtype_eq unit_is_prop). exact (CommutativeRing.mul_comm R _ _ · u.2.2⁻¹)%_eq.
    - intro u. apply (subtype_eq unit_is_prop). exact u.2.2⁻¹%_eq.
  Defined.
  Definition unit_value_product (u v : Units) : unit_value (Group.multiply units_group u v)=u.1 ⊠ v.1 := refl _.
  Definition unit_value_power (u : Units) (n : ℕ) : unit_value (group_power units_group u n)=ring_power R u.1 n.
  Proof. elim n using Nat.Nat_rect. exact (refl _).
    intros k ih. exact (ap (CommutativeRing.mul R u.1) ih).
  Defined.
End RingLaws.

(** @math [3.2.40] Nontrivial, with an inverse for each nonzero element. *)
Prod Inductive FieldStructure (R : CommutativeRing) :=
  nontrivial : unequal (CommutativeRing.one R) (CommutativeRing.zero R);
  invert_nonzero : ∏ x : R, unequal x (CommutativeRing.zero R) → Divisibility.unit R x.
