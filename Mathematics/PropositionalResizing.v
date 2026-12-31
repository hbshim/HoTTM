(** * Propositional resizing from excluded middle

    The classifier has two values in the least universe. A supplied
    decision computes. The classical specialization invokes [Logic.lem].
    Import this file explicitly to use the classical equivalences. *)
From HoTTM Require Export Foundation.

(** Repack the two fields so that projecting a lifted variable computes.
    The following path compares this map with cumulative inclusion. *)
Definition lift_prop@{i j | i <= j} (P : Prop@{i}) : Prop@{j} :=
  {| HProp.carrier := HProp.carrier P; HProp.witness := HProp.witness P |}.

Definition lift_prop_inclusion@{i j h | i <= j, j < h} (P : Prop@{i}) :
  @eq@{h} Prop@{j} (lift_prop@{i j} P) P.
Proof. destruct P. exact (refl@{h} _). Defined.

Definition decode_prop (b : Two@{0}) : Prop@{0}.
Proof.
  destruct b.
  - exact empty_prop@{0}.
  - exact unit_prop@{0}.
Defined.

Definition decision_value@{u |} {P : Prop@{u}}
  (d : Sum@{u} P (P → Zero@{0})) : Two@{0}.
Proof.
  destruct d.
  - exact Two.one@{0}.
  - exact Two.zero@{0}.
Defined.

Definition decision_iff@{u |} (P : Prop@{u}) (d : Sum@{u} P (P → Zero@{0})) :
  (P ↔ HProp.carrier@{0} (decode_prop (decision_value (P := P) d)) : Type@{u}).
Proof.
  destruct d as [p | n].
  - exact (λ _ ↦ One.pt@{0}, λ _ ↦ p).
  - exact (n, Zero_rect@{0 u} (λ _ ↦ HProp.carrier P)).
Defined.

Definition truth_value@{u h | u < h} (P : Prop@{u}) : Two@{0} :=
  decision_value (P := P) (lem@{u u u 0 h u h h} P).

Definition small_prop@{u h | u < h} (P : Prop@{u}) : Prop@{0} :=
  decode_prop (truth_value@{u h} P).

Definition small_prop_iff@{u h | u < h} (P : Prop@{u}) :
  (P ↔ HProp.carrier@{0} (small_prop@{u h} P) : Type@{u}) :=
  decision_iff P (lem@{u u u 0 h u h h} P).

Definition small_prop_equiv@{u h | u < h} (P : Prop@{u}) :
  Equiv@{u 0 u} (HProp.carrier P) (HProp.carrier@{0} (small_prop@{u h} P)).
Proof.
  apply quasi_invertible_map_to_equiv@{u 0 u}.
  pose (d := small_prop_iff@{u h} P).
  exact QuasiInvertibleMap.literal@{u 0}
    {| map := d.1; inverse := d.2;
       unit := λ x ↦ HProp.witness P x _;
       counit := λ y ↦ HProp.witness (small_prop@{u h} P) _ y |}.
Defined.

Definition resize_prop@{j i h | j < h} (P : Prop@{j}) : Prop@{i} :=
  lift_prop@{0 i} (small_prop@{j h} P).

Definition resize_unit@{i j h | i <= j, j < h} (P : Prop@{i}) :
  @eq@{h} Prop@{i} P (resize_prop@{j i h} (lift_prop@{i j} P)).
Proof.
  apply (hprop_ext@{h i} _ _).
  pose (d := small_prop_iff@{j h} (lift_prop@{i j} P)).
  exact (d.1,d.2).
Defined.

Definition resize_counit@{i j h | i <= j, j < h} (P : Prop@{j}) :
  @eq@{h} Prop@{j} (lift_prop@{i j} (resize_prop@{j i h} P)) P.
Proof.
  apply (hprop_ext@{h j} _ _).
  pose (d := small_prop_iff@{j h} P).
  exact (d.2,d.1).
Defined.

Definition propositional_resizing@{i j h | i <= j, j < h} :
  Equiv@{h h h} Prop@{i} Prop@{j} :=
  quasi_invertible_map_to_equiv@{h h h}
    QuasiInvertibleMap.literal@{h h}
      {| map := lift_prop@{i j}; inverse := resize_prop@{j i h};
         unit := resize_unit@{i j h}; counit := resize_counit@{i j h} |}.

Definition truth_counit@{u h | u < h} (b : Two@{0}) :
  @eq@{0} Two@{0} (truth_value@{u h} (lift_prop@{0 u} (decode_prop b))) b.
Proof.
  unfold truth_value.
  destruct b.
  - destruct (lem@{u u u 0 h u h h} (lift_prop@{0 u} (decode_prop Two.zero@{0}))) as [p | n].
    + destruct p.
    + exact (refl@{0} _).
  - destruct (lem@{u u u 0 h u h h} (lift_prop@{0 u} (decode_prop Two.one@{0}))) as [p | n].
    + exact (refl@{0} _).
    + destruct (n One.pt@{0}).
Defined.

Definition prop_equiv_two@{u h | u < h} : Equiv@{h 0 h} Prop@{u} Two@{0} :=
  quasi_invertible_map_to_equiv@{h 0 h}
    QuasiInvertibleMap.literal@{h 0}
      {| map := truth_value@{u h};
         inverse := λ b ↦ lift_prop@{0 u} (decode_prop b);
         unit := λ P ↦ (resize_counit@{0 u h} P)⁻¹%_eq;
         counit := truth_counit@{u h} |}.

(** Keep both directions pointwise, including on a variable predicate. *)
Definition predicate_classifier@{a u h k | a <= h, u < h, h < k}
  (A : Type@{a}) : Equiv@{h a h} (A → Prop@{u}) (A → Two@{0}).
Proof.
  pose (e := prop_equiv_two@{u h}).
  apply quasi_invertible_map_to_equiv@{h a h}.
  refine 'QuasiInvertibleMap.literal@{h a}
    {| map := λ P x ↦ e (P x);
       inverse := λ b x ↦ Equiv.inverse@{h 0 h} e (b x);
       unit := _; counit := _ |}.
  - intro P. exact (funext_equiv@{a h h k} _ _ (λ x ↦ Equiv.unit e (P x))).
  - intro b. exact (funext_equiv@{a 0 h k} _ _ (λ x ↦ Equiv.counit e (b x))).
Defined.

Definition prop_eq_two@{u h k | u < h, h < k} :
  @eq@{k} Type@{h} Prop@{u} Two@{0} :=
  ua@{h 0 k} prop_equiv_two@{u h}.
