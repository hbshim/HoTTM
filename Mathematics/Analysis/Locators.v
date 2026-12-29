(** * Optional locators for rounded cuts

    Mathematical specification after Auke B. Booij, “Extensional constructive
    real analysis via locators”, Math. Structures Comput. Sci. 31 (2021),
    64–88, §§3.1 and 3.6, https://arxiv.org/abs/1805.06781v5,
    DOI 10.1017/S0960129520000171. Independent HoTTM proofs.

    In the overlap the two answers are both valid. The choice is data on
    an existing real and plays no part in equality of the underlying cuts. *)
From HoTTM.Mathematics.Analysis Require Export Dedekind.
Import RationalScale.
Local Open Scope enclosure_scope.
Local Opaque RationalScale.line.

(** @math [6.3.10] For $p<q$, choose $p<x$ or $x<q$. Both can hold. *)
Definition Locator (x : Dedekind.Real.Real) :=
  ∏ q r : Q, q < r → Sum (Dedekind.lt (Dedekind.rational q) x)
                          (Dedekind.lt x (Dedekind.rational r)).

Module Locators.
  Import Dedekind.
  Definition from_lower (x : Real) (q : Q) (h : Real.lower x q) :
    Dedekind.lt (rational q) x.
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (Real.round x q h)). intros [r [p k]].
    exact (ptr (@Sig.pair _ (λ t ↦ upper (rational q) t × Real.lower x t) r
      (upper_intro (L := Real.lower (rational q)) p (reflexive q),k))).
  Defined.
  Definition to_lower (x : Real) (q : Q) (h : Dedekind.lt (rational q) x) : Real.lower x q.
  Proof.
    refine '(PropTrunc_rec (HProp.witness (Real.lower x q)) _ h). intros [s [a b]].
    refine '(PropTrunc_rec (HProp.witness (Real.lower x q)) _ a). intros [r [p k]].
    exact (Real.down x q s (mixed k p) b).
  Defined.
  Definition from_upper (x : Real) (r : Q) (h : upper x r) : Dedekind.lt x (rational r).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (upper_rounded x r h)). intros [s [p k]].
    exact (ptr (@Sig.pair _ (λ t ↦ upper x t × Real.lower (rational r) t) s (k,p))).
  Defined.
  Definition to_upper (x : Real) (r : Q) (h : Dedekind.lt x (rational r)) : upper x r.
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [q [a b]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ a). intros [s [p k]].
    exact (upper_intro (L := Real.lower x) (trans p b) k).
  Defined.
  Definition rational_locator (a : Q) : Locator (rational a).
  Proof.
    intros q r h. destruct (decide_lt q a) as [p|p].
    - exact (Sum.inl (from_lower (rational a) q p)).
    - exact (Sum.inr (from_upper (rational a) r (upper_intro (L := Real.lower (rational a)) h p))).
  Defined.
  (** @math [6.3.30] Excluded middle chooses branches for an arbitrary cut. *)
  Definition classical (x : Real) : Locator x.
  Proof.
    intros q r h. destruct (lem (Dedekind.lt (rational q) x)) as [p|p].
    - exact (Sum.inl p).
    - exact (Sum.inr (from_upper x r (upper_intro (L := Real.lower x) h
        (λ a ↦ p (from_lower x q a))))).
  Defined.
  Definition answer {A B : Type} : Sum A B → ℕ :=
    Sum.Sum_rect _ _ (λ _ ↦ ℕ) (λ _ ↦ 0%nat) (λ _ ↦ 1%nat).
End Locators.
