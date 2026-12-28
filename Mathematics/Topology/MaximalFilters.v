(** * Ultrafilter extension *)
From HoTTM.Mathematics.Topology Require Export Filters.
Local Open Scope subset_scope.

(** The union of a chain of proper refinements is again proper.
    Including F makes this also work for the empty chain. *)
Section Extension.
  Context {X : Type} (F : Filter X).
  Definition refinement := ∑ G, finer F G.
  Definition refines (p q : refinement) := finer p.1 q.1.
  Context (C : Subset refinement)
    (chain : ∏ p q, C p → C q → refines p q + refines q p).

  Local Definition union_member (U : Subset X) :=
    merely (belongs F U + (∑ p : refinement, C p × belongs p.1 U)).
  Local Definition small_member (U : Subset X) := decided_truth (union_member U) (lem _).
  Local Definition union_spec (U : Subset X) : small_member U ↔ union_member U :=
    decided_truth_spec _ _.

  Local Definition union_pair (U V : Subset X) : small_member U → small_member V → small_member (U ∩ V).
  Proof.
    intros u v. apply ((union_spec _).2).
    refine '(PropTrunc_rec prop_trunc_is_prop _ ((union_spec _).1 u)). intros [a|[p [c a]]].
    - refine '(PropTrunc_rec prop_trunc_is_prop _ ((union_spec _).1 v)). intros [b|[q [d b]]].
      + exact (ptr (Sum.inl (Filter.inter F a b))).
      + apply ptr. apply Sum.inr. exact (@Sig.pair _ _ q (d,Filter.inter q.1 (q.2 _ a) b)).
    - refine '(PropTrunc_rec prop_trunc_is_prop _ ((union_spec _).1 v)). intros [b|[q [d b]]].
      + apply ptr. apply Sum.inr. exact (@Sig.pair _ _ p (c,Filter.inter p.1 a (p.2 _ b))).
      + apply ptr. apply Sum.inr. elim (chain p q c d) using Sum.Sum_rect.
        * intro s. exact (@Sig.pair _ _ q (d,Filter.inter q.1 (s _ a) b)).
        * intro s. exact (@Sig.pair _ _ p (c,Filter.inter p.1 a (s _ b))).
  Defined.

  Local Definition union_filter : Filter X.
  Proof.
    refine 'Filter.literal {| member := small_member;
        whole := (union_spec _).2 (ptr (Sum.inl (Filter.whole F))); upward := _;
        inter := union_pair; proper := _ |}.
      - intros U V s u. apply ((union_spec _).2).
        refine '(PropTrunc_rec prop_trunc_is_prop _ ((union_spec _).1 u)). intros [a|[p [c a]]].
        + exact (ptr (Sum.inl (Filter.upward F s a))).
        + apply ptr. apply Sum.inr. exact (@Sig.pair _ _ p (c,Filter.upward p.1 s a)).
      - intros U u. refine '(PropTrunc_rec prop_trunc_is_prop _ ((union_spec _).1 u)).
        intros [a|[p [c a]]]. exact (Filter.proper F a). exact (Filter.proper p.1 a).
  Defined.

  Definition chain_bound : exists_merely (λ t ↦ ∏ p, C p → refines p t).
  Proof.
    apply ptr. refine '(@Sig.pair _ _ (union_filter,_) _).
    - intros U a. exact ((union_spec U).2 (ptr (Sum.inl a))).
    - intros p c U a. apply ((union_spec U).2). apply ptr. apply Sum.inr. exact (@Sig.pair _ _ p (c,a)).
  Defined.
End Extension.

(** Maximal refinements and ultrafilter extensions are interchangeable.
    The chain bound alone does not construct a maximal element. *)
Definition ultrafilter_extension {X} (F : Filter X)
  (m : exists_merely (λ p ↦ ∏ q, refines F p q → refines F q p)) :
  exists_merely (λ G ↦ finer F G × ultrafilter G).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ m). intros [[G s] h].
  apply ptr. refine '(@Sig.pair _ _ G _). refine '(s,_). apply (maximal_ultra G).
  intros H t. exact (h (H,λ U u ↦ t U (s U u)) t).
Defined.
