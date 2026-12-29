From HoTTM.Mathematics Require Export Algebra.Fields Algebra.FiniteGroups.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.

Section FiniteUnits.
  Context (R : CommutativeRing).
  Local Notation "1" := (CommutativeRing.one R) : fermat_ring_scope.
  Local Infix "⊠" := (CommutativeRing.mul R) (at level 40, left associativity) : fermat_ring_scope.
  Local Open Scope fermat_ring_scope.
  Definition decide_unit (f : is_finite (CommutativeRing.carrier R)) (a : R) : decidable (Divisibility.unit R a) :=
    PropTrunc_rec (HProp.witness (decidability_prop HProp.literal {| carrier := _; witness := unit_is_prop R a |}))
      (λ w ↦ search_enumeration w (λ b ↦ 1=a ⊠ b) (λ b ↦ finite_decides_equality f _ _)) f.
  Definition finite_units (f : is_finite (CommutativeRing.carrier R)) : group_is_finite (units_group R) :=
    finite_subset f (λ x ↦ HProp.literal {| carrier := _; witness := unit_is_prop R x |}) (decide_unit f).
  Definition unit_power_cardinal (f : is_finite (CommutativeRing.carrier R)) (a : R) (u : Divisibility.unit R a) :
    ring_power R a (cardinal (finite_units f))=1 :=
    ((unit_value_power R (a,u) _)⁻¹ · ap (unit_value R) (finite_group_power (units_group R) (a,u) (finite_units f)))%_eq.
End FiniteUnits.

Section FiniteFields.
  Context {R : CommutativeRing} (K : FieldStructure R).
  Definition unit_nonzero (x : R) (u : Divisibility.unit R x) : unequal x (CommutativeRing.zero R) :=
    λ p ↦ FieldStructure.nontrivial K (u.2 · ap (λ t ↦ CommutativeRing.mul R t u.1) p ·
              CommutativeRing.mul_comm R _ _ · times_zero R _)%_eq.
  Definition field_units_nonzero : Units R ≃ punctured (CommutativeRing.zero R).
  Proof.
    refine '(@equivalence_from_inverses (Units R) (punctured (CommutativeRing.zero R))
      (λ u ↦ (u.1,unit_nonzero u.1 u.2)) (λ v ↦ (v.1,FieldStructure.invert_nonzero K v.1 v.2)) _ _).
    - intro u. apply (subtype_eq (unit_is_prop R)). exact (refl _).
    - intro v. apply (subtype_eq (λ x ↦ HProp.witness (negation_prop (x=CommutativeRing.zero R)))). exact (refl _).
  Defined.
  Context (f : is_finite (CommutativeRing.carrier R)).
  Definition field_cardinal_units : cardinal f=Nat.succ (cardinal (finite_units R f)).
  Proof.
    pose (c := finite_under_equiv field_units_nonzero (finite_units R f)).
    exact (cardinal_punctured f _ c · ap Nat.succ (cardinal_eq_of_equiv c _ (equiv_inverse field_units_nonzero)))%_eq.
  Defined.
  (** @math [3.2.50] In a field of $q$ elements, $x^q=x$. *)
  Theorem finite_field_power (x : R) : ring_power R x (cardinal f)=x.
  Proof.
    refine '(map_small_eq (ring_power R x) field_cardinal_units · _)%_eq.
    elim (finite_decides_equality f x (CommutativeRing.zero R)) using Sum.Sum_rect.
    - intro p. exact (ap (λ t ↦ CommutativeRing.mul R t _) p · CommutativeRing.mul_comm R _ _ ·
        times_zero R _ · p⁻¹)%_eq.
    - intro h. exact (ap (CommutativeRing.mul R x) (unit_power_cardinal R f x (FieldStructure.invert_nonzero K x h)) ·
        CommutativeRing.mul_one R x)%_eq.
  Defined.
End FiniteFields.
