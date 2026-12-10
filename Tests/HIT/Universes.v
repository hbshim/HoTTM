From HoTTM.HIT Require Import Higher.
From HoTTM.HITTests Require Import Examples.
From HoTTM.Foundation Require Sequential.

(* Closed universe declarations reject any additional inferred constraints. *)
Definition free_eq_grpd_levels@{o a h | o <= h, a <= h} := @FreeEqGrpd@{o a h}.
Fail Definition free_large_arrows@{h a | h < a} := @FreeEqGrpd@{h a h}.
Definition realization_mor_levels@{v e h | v <= h, e <= h} := @FreeEqGrpd.mor@{v e h}.
Definition realization_compt_levels@{v e h m k | v <= h, e <= h, h <= k, m <= k} := @FreeEqGrpd_compt1@{v e h m k}.
Definition flat_witness_levels@{o a h | o <= h, a <= h} := @rel@{o a h}.
Definition graph_rec_above@{o a h m | o <= h, a <= h, h < m} := @FreeEqGrpd_rec@{o a h m m}.
Definition graph_rec_below@{o a h m | o <= h, a <= h, m < h} := @FreeEqGrpd_comp1@{o a h m h}.
Definition relation_rec_above@{h o a m | o <= h, a <= h, h < m} := @FreeEqGrpdRel_rec@{h o a m m}.
Definition relation_rec_below@{h o a m | o <= h, a <= h, m < h} := @FreeEqGrpdRel_comp1@{h o a m h}.

(* The diagram, indices and colimit share u. The motive may live independently. *)
Definition seq_incl_levels@{u |} := @Sequential.incl@{u}.
Definition seq_eq_cocone_levels@{u |} := @Sequential.eq_cocone@{u}.
Definition seq_rect_levels@{u m k | u <= k, m <= k} := @Sequential.rect@{u m k}.
Definition seq_rec_above@{u m | u < m} := @Sequential.rec_beta_eq_cocone@{u m m}.
Definition seq_rec_below@{u m | m < u} := @Sequential.rec_beta_eq_cocone@{u m u}.
Definition seq_eq_cocone_beta_levels@{u m k | u <= k, m <= k} := @Sequential.rect_beta_eq_cocone@{u m k}.

Section SequentialLevels.
  Universes s h.
  Constraint s < h.
  Context (X : Nat@{s} → Type@{s}) (step : ∏ n, X n → X (Nat.succ n)).

  Definition seq_contraction_above (a : ∏ n, X n)
    (null : ∏ n x, step n x = a (Nat.succ n)) :
    Homotopy.contr_pred@{h} (Sequential.colimit@{h} X step) :=
    @Sequential.contract_null_sequence@{h} X step a null.

  Definition seq_small_fiber_stage (P : Sequential.colimit@{h} X step → Type@{s})
    (n : Nat@{s}) : Type@{s} := @Sequential.total_stage@{s h s s} X step P n.
End SequentialLevels.

Definition interval_levels@{h m k | h <= k, m <= k} := @Interval_rect@{h m k}.
Definition circle_levels@{h m k | h <= k, m <= k} := @Circle_rec_beta_loop@{h m k}.
Definition suspension_levels@{h a m k | a <= h, h <= k, m <= k} := @Suspension_rect@{h a m k}.
Definition relation_realization_levels@{h v e m k | v <= h, e <= h, h <= k, m <= k} := @FreeEqGrpdRel_compt1@{h v e m k}.
Definition coeq_levels@{h a b m k | a <= h, b <= h, h <= k, m <= k} := @Coequalizer_rec@{h a b m k}.
Definition pushout_levels@{h a b c m k | a <= h, b <= h, c <= h, h <= k, m <= k} := @Pushout_rec_beta_pushout_eq_cocone@{h a b c m k}.

Definition eliminate_up@{h m | h < m} := @Interval_rect@{h m m}.
Definition eliminate_down@{h m | m < h} := @Interval_rect@{h m h}.
Definition eliminate_set := @Interval_rec@{Set Set Set}.
Definition graph_large_arrows@{v e m | v < e, e < m} := @FreeEqGrpdRel_rect@{e v e m m}.
Definition graph_large_objects@{v e m | e < v, m < v} := @FreeEqGrpdRel_rect@{v v e m v}.
Fail Definition no_arrow_resizing@{h e | h < e} := @FreeEqGrpdRel@{h h e}.

(* The carrier keeps even unused parameters. Only stored fields impose
   size bounds. A type parameter used as data requires its successor. *)
Higher Inductive Phantom (Unused : Type) := {
  { ph : Phantom Unused };
  ph_loop : ph = ph :> Phantom Unused;
}.
Definition phantom_large@{h a | h < a} := @Phantom@{h a}.

Module ExplicitSort.
  Monomorphic Universe ext.
  Higher Inductive Typed := {
    { tag : Type@{ext} → Typed };
    self : forall T : Type@{ext}, tag T = tag T :> Typed;
  }.
  Fail Definition no_type_resizing := Typed@{ext}.
End ExplicitSort.
