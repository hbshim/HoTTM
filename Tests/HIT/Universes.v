From HoTTM.Foundation Require Import BasicHigherInductiveTypes.
From HoTTM.Foundation Require TypeSequence.

(* Closed universe declarations reject any additional inferred constraints. *)
Definition free_equality_groupoid_levels@{o a h | o <= h, a <= h} := @FreeEqualityGroupoid@{o a h}.
Definition short_carrier_levels@{o a h | o <= h, a <= h} := @FrEqGrpd@{o a h}.
Fail Definition free_large_arrows@{h a | h < a} := @FreeEqualityGroupoid@{h a h}.
Fail Definition short_large_arrows@{h a | h < a} := @FrEqGrpd@{h a h}.
Definition realization_mor_levels@{v e h | v <= h, e <= h} := @FreeEqualityGroupoid.mor@{v e h}.
Definition realization_compt_levels@{v e h m k | v <= h, e <= h, h <= k, m <= k} := @FreeEqualityGroupoid_compt1@{v e h m k}.
Definition flat_pair_levels@{u h | u <= h}
  {A B : Type@{u}} (R : A → B → Type@{u}) : Type@{h} := RelatedPair R.
Definition flat_witness_levels@{o a h | o <= h, a <= h}
  (A : Type@{o}) (R : EndoRelation@{o a} A) : Type@{h} := EndoRelatedPair@{h h} R.
Definition fixed_witness_levels@{u h |}
  (A : Type@{u}) (R : EndoRelation@{u h} A) (x y : A) :
  EndoRelatedPair.pred R x y → R x y := λ w ↦ w.
Definition heterogeneous_pair_levels@{a b w h | a <= h, b <= h, w <= h}
  (A : Type@{a}) (B : Type@{b}) (R : A → B → Type@{w}) : Type@{h} :=
  RelatedPair R.
Definition quiver_rec_above@{o a h m | o <= h, a <= h, h < m} := @FreeEqualityGroupoid_rec@{o a h m m}.
Definition quiver_rec_below@{o a h m | o <= h, a <= h, m < h} := @FreeEqualityGroupoid_comp1@{o a h m h}.
Definition relation_rec_above@{h o a m | o <= h, a <= h, h < m} := @FreeEqualityGroupoidRel_rec@{h o a m m}.
Definition relation_rec_below@{h o a m | o <= h, a <= h, m < h} := @FreeEqualityGroupoidRel_comp1@{h o a m h}.

(* The diagram, indices and colimit share u. The motive may live independently. *)
Definition seq_incl_levels@{u |} := @TypeSequence.incl@{u u u}.
Definition seq_cocone_levels@{u |} := @TypeSequence.cocone@{u u u}.
Definition seq_rect_levels@{u m k | u <= k, m <= k} := @TypeSequence.rect@{u u u m k u}.
Definition seq_rec_above@{u m | u < m} := @TypeSequence.rec_beta_cocone@{u m m}.
Definition seq_rec_below@{u m | m < u} := @TypeSequence.rec_beta_cocone@{u m u}.
Definition seq_cocone_beta_levels@{u m k | u <= k, m <= k} := @TypeSequence.rect_beta_cocone@{u u u m k u}.

Section SequentialLevels.
  Universes s h.
  Constraint s < h.
  Context (X : Nat@{s} → Type@{s}) (step : ∏ n, X n → X (Nat.succ n)).

  Definition seq_contraction_above (a : ∏ n, X n)
    (null : ∏ n x, step n x = a (Nat.succ n)) :
    PointwiseEquality.is_contractible@{h} (TypeSequence.colimit@{h h h} X step) :=
    @TypeSequence.contract_null_sequence@{h h h} X step a null.

  Definition seq_small_fiber_stage (P : TypeSequence.colimit@{h h h} X step → Type@{s})
    (n : Nat@{s}) : Type@{s} := @TypeSequence.total_stage@{s s h s s} X step P n.
End SequentialLevels.

Definition interval_levels@{h m k | h <= k, m <= k} := @Interval_rect@{h m k}.
Definition circle_levels@{h m k | h <= k, m <= k} := @Circle_rec_beta_loop@{h m k}.
Definition suspension_levels@{h a m k | a <= h, h <= k, m <= k} := @Suspension_rect@{h a m k}.
Definition relation_realization_levels@{h v e m k | v <= h, e <= h, h <= k, m <= k} := @FreeEqualityGroupoidRel_compt1@{h v e m k}.
Definition coeq_levels@{h a b m k | a <= h, b <= h, h <= k, m <= k} := @Coequalizer.rec@{h a b m k}.
Definition pushout_levels@{h a b c m k | a <= h, b <= h, c <= h, h <= k, m <= k} := @Pushout.rec_beta_cocone@{h a b c m k}.

Definition eliminate_up@{h m | h < m} := @Interval_rect@{h m m}.
Definition eliminate_down@{h m | m < h} := @Interval_rect@{h m h}.
Definition eliminate_set := @Interval_rec@{Set Set Set}.
Definition quiver_large_arrows@{v e m | v < e, e < m} := @FreeEqualityGroupoidRel_rect@{e v e m m}.
Definition quiver_large_objects@{v e m | e < v, m < v} := @FreeEqualityGroupoidRel_rect@{v v e m v}.
Fail Definition no_arrow_resizing@{h e | h < e} := @FreeEqualityGroupoidRel@{h h e}.

(* The carrier keeps even unused parameters. Only stored fields impose
   size bounds. A type parameter used as data requires its successor. *)
Higher Inductive Phantom (Unused : Type) :=
  ph : Phantom Unused;
  ph_loop : ph = ph :> Phantom Unused.
Definition phantom_large@{h a | h < a} := @Phantom@{h a}.

Module ExplicitSort.
  Monomorphic Universe ext.
  Higher Inductive Typed :=
    tag : Type@{ext} → Typed;
    self : forall T : Type@{ext}, tag T = tag T :> Typed.
  Fail Definition no_type_resizing := Typed@{ext}.
End ExplicitSort.
