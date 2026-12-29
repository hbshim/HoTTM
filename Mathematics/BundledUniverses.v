(** Predicative bundles for small propositions and sets. Both coercion
    routes from a proposition to its underlying type preserve the carrier. *)
From HoTTM.Mathematics Require Export TruncatedTypes.
From HoTTM.Mathematics Require Import Subsets.

Prod Inductive HSet :=
  carrier :> Type;
  witness : is_set carrier.

Definition set_of_prop (P : HProp) : HSet :=
  HSet.literal {| carrier := P; witness := prop_is_set (HProp.witness P) |}.
Definition set_of_prop_carrier (P : HProp) :
  HSet.carrier (set_of_prop P) = HProp.carrier P := refl _.

Local Notation prop_level := (trunc_index_S minus_two).
Local Notation set_level := (trunc_index_S prop_level).

Definition set_witness_unique (A : Type) : is_prop (is_set A) :=
  prop_valued_pi_is_prop (λ x ↦ prop_valued_pi_is_prop (λ y ↦
    HProp.witness (propositionality_prop (x = y)))).

Definition propositions_equiv : HProp ≃ TruncatedType prop_level.
Proof.
  equiv_from_qinv.
  refine 'QuasiInvertibleMap.literal {|
    map := λ P : HProp ↦ @TruncatedType.literal prop_level
      {| carrier := P; witness := equality_is_contractible_of_prop (HProp.witness P) |};
    inverse := λ T : TruncatedType prop_level ↦ HProp.literal
      {| carrier := TruncatedType.carrier T; witness := prop_of_eq_contr (TruncatedType.witness T) |};
    unit := _; counit := _ |}.
  - intros [A h].
    exact (ap (λ t ↦ HProp.literal {| carrier := A; witness := t |})
      (HProp.witness (propositionality_prop A) _ _)).
  - intros [A h].
    exact (ap (λ t ↦ @TruncatedType.literal prop_level {| carrier := A; witness := t |})
      (truncated_witness_unique prop_level A _ _)).
Defined.

Definition sets_equiv : HSet ≃ TruncatedType set_level.
Proof.
  equiv_from_qinv.
  refine 'QuasiInvertibleMap.literal {|
    map := λ S : HSet ↦ @TruncatedType.literal set_level
      {| carrier := S; witness := λ x y ↦ equality_is_contractible_of_prop (HSet.witness S x y) |};
    inverse := λ T : TruncatedType set_level ↦ HSet.literal
      {| carrier := TruncatedType.carrier T; witness := λ x y ↦ prop_of_eq_contr (TruncatedType.witness T x y) |};
    unit := _; counit := _ |}.
  - intros [A h].
    exact (ap (λ t ↦ HSet.literal {| carrier := A; witness := t |}) (set_witness_unique A _ _)).
  - intros [A h].
    exact (ap (λ t ↦ @TruncatedType.literal set_level {| carrier := A; witness := t |})
      (truncated_witness_unique set_level A _ _)).
Defined.

Definition hprop_is_set : is_set HProp := subset_classifier_set.
Definition hset_is_groupoid (S T : HSet) : is_set (S = T) :=
  let e := truncated_equiv (trunc_index_S set_level) (equiv_inverse sets_equiv)
    (universe_truncated_types set_level) in
  λ p q ↦ prop_of_eq_contr (e S T p q).
