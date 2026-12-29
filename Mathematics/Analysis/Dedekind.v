(** * Rounded, located cuts of the rationals

    The upper side consists of the rationals strictly above an excluded
    rational. This enforces openness on the right and leaves no decision
    procedure for membership in an arbitrary cut. *)
From HoTTM.Mathematics Require Export Analysis.Precision.
From HoTTM.Mathematics Require Import SetsAndEmbeddings.
Local Open Scope rational_scope.
Local Open Scope subset_scope.
Local Opaque RationalScale.line.

Module Dedekind.
  Import RationalScale.
  Local Open Scope enclosure_scope.
  Monomorphic Definition upper_side (L : Subset Q) (q : Q) : HProp :=
    exists_merely (λ r ↦ (r < q) × (L r → Zero)).
  Monomorphic Definition inhabited (L : Subset Q) := exists_merely (λ x ↦ L x).
  Monomorphic Definition bounded (L : Subset Q) := exists_merely (λ x ↦ L x → Zero).
  Monomorphic Definition downward (L : Subset Q) :=
    forall_hprop (λ x ↦ forall_hprop (λ y ↦ forall_hprop (λ _ : x < y ↦
      forall_hprop (λ _ : L y ↦ L x)))).
  Monomorphic Definition rounded (L : Subset Q) :=
    forall_hprop (λ x ↦ forall_hprop (λ _ : L x ↦ exists_merely (λ y ↦ (x < y) × L y))).
  Monomorphic Definition located (L : Subset Q) :=
    forall_hprop (λ x ↦ forall_hprop (λ y ↦ forall_hprop (λ _ : x < y ↦
      merely (Sum (L x) (upper_side L y))))).

  (** @math [6.1.10] A rounded, inhabited, bounded lower set with locatedness. *)
  Prod Inductive Real :=
    lower : Subset Q;
    has_lower : inhabited lower;
    has_bound : bounded lower;
    down : downward lower;
    round : rounded lower;
    locate : located lower.

  Definition upper (x : Real) := upper_side (Real.lower x).
  Definition le (x y : Real) := Real.lower x ⊆ Real.lower y.
  Definition lt (x y : Real) := exists_merely (λ q ↦ upper x q × Real.lower y q).
  (** @math [6.1.20] The lower set determines the real. *)
  Definition ext (x y : Real) (p : le x y) (q : le y x) : x = y.
  Proof.
    destruct x as [L a b c d e], y as [M f g h i j].
    assert (s : L = M). { exact (subset_ext L M p q). } clear p q.
    revert f g h i j. elim s using eq_dom_rect. intros f g h i j.
    destruct (HProp.witness (inhabited L) a f).
    destruct (HProp.witness (bounded L) b g).
    destruct (HProp.witness (downward L) c h).
    destruct (HProp.witness (rounded L) d i).
    destruct (HProp.witness (located L) e j). exact (refl _).
  Defined.
  Definition carrier_set : is_set Real :=
    set_of_reflexive_prop_relation (λ x y : Real ↦ le x y × le y x)
      (λ x ↦ (subset_refl _,subset_refl _))
      (λ x y ↦ HProp.witness (and (le x y) (le y x)))
      (λ x y p ↦ ext x y p.1 p.2).

  Definition upper_intro {L : Subset Q} {q r : Q} (p : r < q) (h : L r → Zero) :
    upper_side L q := ptr (@Sig.pair _ (λ s ↦ (s < q) × (L s → Zero)) r (p,h)).
  Definition upper_inhabited (x : Real) : inhabited (upper x).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (Real.has_bound x)). intros [r h].
    exact (ptr (@Sig.pair _ (λ t ↦ HProp.carrier (upper x t)) (above r)
      (upper_intro (lt_above r) h))).
  Defined.
  Definition upper_rounded (x : Real) (q : Q) (p : upper x q) :
    exists_merely (λ r ↦ (r < q) × upper x r).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ p). intros [s [h k]].
    exact (ptr (@Sig.pair _ (λ r ↦ (r < q) × upper x r) (midpoint s q)
      (midpoint_right s q h,upper_intro (midpoint_left s q h) k))).
  Defined.
  Definition separated (x : Real) (p q : Q) (a : Real.lower x p) (b : upper x q) : p < q.
  Proof.
    refine '(PropTrunc_rec (HProp.witness (p < q)) _ b). intros [r [s t]].
    exact (mixed (λ h ↦ t (Real.down x r p h a)) s).
  Defined.
  Definition rational (a : Q) : Real.
  Proof.
    refine 'Real.literal {| lower := λ q ↦ q < a; has_lower := _;
      has_bound := _; down := _; round := _; locate := _ |}.
    - exact (ptr (@Sig.pair _ (λ q ↦ HProp.carrier (q < a)) (below a) (below_lt a))).
    - exact (ptr (@Sig.pair _ (λ q ↦ (q < a) → Zero) a (reflexive a))).
    - intros x y p q. exact (trans p q).
    - intros x p. exact (ptr (@Sig.pair _ (λ y ↦ (x < y) × (y < a)) (midpoint x a)
        (midpoint_left x a p,midpoint_right x a p))).
    - intros x y h. apply ptr. destruct (decide_lt x a) as [p|q].
      + exact (Sum.inl p).
      + apply Sum.inr. exact (upper_intro (L := λ z ↦ z < a) h q).
  Defined.
  Definition rational_order (a b : Q) : le (rational a) (rational b) ↔ (a ≤ b).
  Proof.
    refine '(_, _).
    - intros h e. exact (reflexive b (h b e)).
    - intros h q e. exact (mixed_right e h).
  Defined.
  Definition rational_injective (a b : Q) (p : rational a = rational b) : a = b.
  Proof.
    apply antisym.
    - apply (rational_order a b).1. rewrite p. exact (subset_refl _).
    - apply (rational_order b a).1. rewrite p. exact (subset_refl _).
  Defined.

  Section Suprema.
    Context {I : Type} (x : I → Real).
    Definition union := indexed_union (λ i ↦ Real.lower (x i)).
    Definition upper_bound (b : Real) := ∏ i, le (x i) b.
    (** @math [6.1.40] Union of lower sets for an inhabited bounded family, given locatedness of the union. *)
    Definition supremum (nonempty : PropTrunc I) (b : Real) (bound : upper_bound b)
      (loc : located union) : Real.
    Proof.
      refine 'Real.literal {| lower := union; has_lower := _; has_bound := _;
        down := _; round := _; locate := loc |}.
      - refine '(PropTrunc_rec prop_trunc_is_prop _ nonempty). intro i.
        refine '(PropTrunc_rec prop_trunc_is_prop _ (Real.has_lower (x i))). intros [q h].
        exact (ptr (@Sig.pair _ (λ r ↦ HProp.carrier (union r)) q
          (union_intro (λ j ↦ Real.lower (x j)) i q h))).
      - refine '(PropTrunc_rec prop_trunc_is_prop _ (Real.has_bound b)). intros [q h].
        exact (ptr (@Sig.pair _ (λ r ↦ union r → Zero) q
          (λ w ↦ h (union_least (λ j ↦ Real.lower (x j)) (Real.lower b) bound q w)))).
      - intros p q e w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [i h].
        exact (union_intro (λ j ↦ Real.lower (x j)) i p (Real.down (x i) p q e h)).
      - intros p w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [i h].
        refine '(PropTrunc_rec prop_trunc_is_prop _ (Real.round (x i) p h)). intros [q [e v]].
        exact (ptr (@Sig.pair _ (λ r ↦ (p < r) × union r) q
          (e,union_intro (λ j ↦ Real.lower (x j)) i q v))).
    Defined.
    Definition least (nonempty : PropTrunc I) (b : Real) (bound : upper_bound b)
      (loc : located union) :
      let s := supremum nonempty b bound loc in
      upper_bound s × (∏ z, upper_bound z → le s z) :=
      (union_intro (λ i ↦ Real.lower (x i)),
       λ z ↦ union_least (λ i ↦ Real.lower (x i)) (Real.lower z)).
    (** @math [6.1.50] Excluded middle supplies locatedness for a cut. *)
    Definition classical_location : located union.
    Proof.
      intros p q h. apply ptr. destruct (lem (union p)) as [a|a].
      - exact (Sum.inl a).
      - exact (Sum.inr (upper_intro (L := union) h a)).
    Defined.
  End Suprema.
End Dedekind.
