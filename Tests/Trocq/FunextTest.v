From Trocq Require Import Trocq.
Require Import HoTTM.Foundation.Equivalence HoTTM.Infra.Trocq.Bridge.

Fail Trocq Register Funext equiv_to_param happly_funext.
Fail Trocq Register Funext funext happly_funext.
Fail Trocq Register Funext Equivalence.path_from_homotopy.

Section StrongArrow.
  Context (A A' B B' : Type).
  Context (RA : Param02a.Rel A A') (RB : Param2b0.Rel B B').
  Context (Observe Observe' : Type → Type).
  Context (consume : ∏ (X X' : Type), Param2b0.Rel X X' → Observe' X' → Observe X).

  Definition observe_relation (X X' : Type) (R : Param2b0.Rel X X') :
    Param01.Rel (Observe X) (Observe' X') := mkParam01 (consume X X' R).

  Trocq Use RA RB observe_relation.

  Definition strong_arrow_transfer (target : Observe' (A' → B')) : Observe (A → B).
  Proof.
    ltac1:(trocq to (Observe' (A' -> B'))).
    exact target.
  Defined.
End StrongArrow.

Print Assumptions strong_arrow_transfer.

Section IndependentInstances.
  Universe low high.
  Constraint low < high.

  Context (Small Small' : Type@{low}).
  Context (Large Large' : Type@{high}).
  Context (small_domain : Param02a.Rel@{low} Small Small')
          (small_codomain : Param2b0.Rel@{low} Small Small').
  Context (large_domain : Param02a.Rel@{high} Large Large')
          (large_codomain : Param2b0.Rel@{high} Large Large').

  Context (observe_small observe_small' : Type@{low} → Type)
          (observe_large observe_large' : Type@{high} → Type).
  Context (consume_small : ∏ (X X' : Type@{low}),
    Param2b0.Rel@{low} X X' → observe_small' X' → observe_small X).
  Context (consume_large : ∏ (X X' : Type@{high}),
    Param2b0.Rel@{high} X X' → observe_large' X' → observe_large X).

  Definition strong_arrow_at_two_levels
    (small : observe_small' (Small' → Small'))
    (large : observe_large' (Large' → Large')) :
    observe_small (Small → Small) × observe_large (Large → Large) :=
    (strong_arrow_transfer Small Small' Small Small' small_domain small_codomain
      observe_small observe_small' consume_small small,
     strong_arrow_transfer Large Large' Large Large' large_domain large_codomain
      observe_large observe_large' consume_large large).
End IndependentInstances.

Print Assumptions strong_arrow_at_two_levels.
