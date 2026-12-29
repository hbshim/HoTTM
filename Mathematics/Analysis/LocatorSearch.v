(** * Finding rational brackets with a locator

    Start at a supplied lower bound. Test successive gaps of one quarter
    of the tolerance. The first right answer and the preceding left answer
    give a bracket. An upper bound proves termination, without any choice
    of a sequence of witnesses. *)
From HoTTM.Mathematics Require Export Analysis.RealComparison Arithmetic.Archimedean.

Module LocatorSearch.
  Module Mesh.
    Import Precision RationalInterval Rational.
    Local Open Scope rational_scope.
    Local Opaque Rational.add Rational.neg Rational.mul.
    Definition halve (e : Precision) : Precision := (half e.1,half_positive _ e.2).
    Definition quarter (e : Precision) := halve (halve e).
    Definition bound (x : ℚ) (e : Precision) :
      x + (quarter e).1 + (quarter e).1 < x + e.1.
    Proof.
      pose (d := (halve e).1).
      assert (p : d < e.1).
      { exact (transport (λ t ↦ HProp.carrier (d < t)) (twice e.1)
          (extend d d (halve e).2)). }
      exact (transport (λ t ↦ HProp.carrier (t < x + e.1))
        (add_assoc x (half d) (half d) · ap (add x) (twice d))⁻¹%_eq (translate x p)).
    Defined.
  End Mesh.
  Import RationalScale RealComparison.
  Local Open Scope enclosure_scope.
  Definition grid (a : Q) (e : E) := iterate_from (λ t ↦ shift t e) a.
  Definition quarter : E → E := Mesh.quarter.
  Definition bound (x : Q) (e : E) :
    shift (shift x (quarter e)) (quarter e) < shift x e := Mesh.bound x e.
  Definition beyond (a b : Q) (e : E) : exists_merely (λ n ↦ b < grid a e n) :=
    Archimedean.beyond a b e.1 e.2.
  Local Opaque RationalScale.line.

  (** Test which constructor was supplied, without deciding either
      mathematical proposition in the overlap. *)
  Section Search.
    Context (x : Dedekind.Real.Real) (loc : Locator x) (a : Q) (e : E).
    Local Notation L := (Dedekind.Real.lower x).
    Local Notation U := (Dedekind.upper x).
    Definition point := grid a (quarter e).
    Definition step (n : ℕ) : point n < point (Nat.succ n) := advance _ _.
    Definition query (n : ℕ) := loc _ _ (step n).
    Definition success (n : ℕ) : HProp :=
      HProp.literal {| carrier := Locators.answer (query n) = 1%nat; witness := nat_is_set _ _ |}.
    Definition test (n : ℕ) : decidable (success n) := nat_eq_dec _ _.
    Definition right (n : ℕ) (h : success n) : U (point (Nat.succ n)).
    Proof.
      change (Locators.answer (query n) = 1%nat) in h. destruct (query n) as [p|p].
      - exact (disprove (succ_ne_zero h⁻¹%_eq)).
      - exact (Locators.to_upper _ _ p).
    Defined.
    Definition left (n : ℕ) (h : success n → Zero) : L (point n).
    Proof.
      change (Locators.answer (query n) = 1%nat → Zero) in h. destruct (query n) as [p|p].
      - exact (Locators.to_lower _ _ p).
      - exact (disprove (h (refl _))).
    Defined.
    Definition terminates : exists_merely (λ n ↦ success n).
    Proof.
      refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.Real.has_bound x)). intros [b h].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (beyond a b (quarter e))). intros [n p].
      apply ptr. exists n. destruct (test n) as [t|t].
      - exact t.
      - exact (disprove (h (Dedekind.Real.down x _ _ p (left n t)))).
    Defined.
    Definition refine_with (h : L a) (w : exists_merely (λ n ↦ success n)) : Interval L U e.
    Proof.
      pose (chosen := least_index success test w). destruct chosen as [[|n] [p s]].
      - refine '(@Interval.literal L U e {| lower := a; upper := point 1%nat;
          left := h; right := right 0%nat p; thin := _ |}).
        exact (trans (step 1%nat) (bound a e)).
      - refine '(@Interval.literal L U e {| lower := point n; upper := point (Nat.succ (Nat.succ n));
          left := left n (s n (0%nat,ap Nat.succ (add_zero n))); right := right _ p;
          thin := bound (point n) e |}).
    Defined.
    Definition refine_from (h : L a) := refine_with h terminates.
    (** A known successful test avoids evaluating the existence proof
        of an upper bound, for example after transport of a cut. *)
    Definition refine_before (h : L a) (n : ℕ) (p : success n) :=
      refine_with h (ptr (@Sig.pair _ (λ i ↦ HProp.carrier (success i)) n p)).
  End Search.
  (** @math [6.3.20] From a lower witness, search for the first successful grid point at each precision. The family exists merely. *)
  Definition brackets (x : Dedekind.Real.Real) (loc : Locator x) :
    PropTrunc (supplies x).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.Real.has_lower x)). intros [a p].
    exact (ptr (λ e ↦ refine_from x loc a e p)).
  Defined.
  Definition classical_brackets (x : Dedekind.Real.Real) := brackets x (Locators.classical x).
  Definition to_cauchy (x : Dedekind.Real.Real) := inverse x (classical_brackets x).
  (** @math [6.3.40] The two real lines are equivalent, with no additional countable choice axiom. *)
  Definition comparison := equivalence classical_brackets.
  (** @math [6.3.50] Univalence turns this equivalence into equality. *)
  Definition real_lines_equal := carrier_eq classical_brackets.
  Definition transported_lower := lower_transport classical_brackets.
End LocatorSearch.
