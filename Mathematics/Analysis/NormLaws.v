(** * From a sum of squares to its nonnegative square root *)
From HoTTM.Mathematics Require Export Analysis.SquareRoot Algebra.Polarization.
Import CutAddition RealRoot.
Local Opaque RationalScale.line RealRing.mul CutAddition.add CutAddition.neg.
Local Notation D := Dedekind.Real.Real.
Local Notation R := RealRing.ring.
Local Notation P := RealOrder.cone.
Local Notation T := RealOrder.linear.
Local Notation M := RealRing.mul.
Local Notation nn := PositiveProduct.nonnegative.
Local Notation le := Dedekind.le.
Module NormLaws.
  Definition nonneg {x : D} (p : Squares.nonnegative P x) : nn x :=
    transport (λ t ↦ HProp.carrier (nn t)) (involution x) (Differences.nonpositive (neg x) p).
  Definition square_nonnegative (x : D) : nn (M x x) := nonneg (x := M x x) (Squares.square P T x).
  Definition transitive {x y z : D} (s : le x y) (t : le y z) : le x z := λ q h ↦ t q (s q h).
  Definition plus_right (x y : D) (p : nn y) : le x (add x y).
  Proof.
    refine '(transport (λ t ↦ HProp.carrier (le t (add x y))) (add_zero x) _).
    exact (@Differences.add_le x zero x y (subset_refl _) p).
  Defined.
  Definition monotone {x y : D} (p : le x y) : le (sqrt x) (sqrt y).
  Proof.
    intros q w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [k|[a [[h u] v]]].
    - exact (ptr (Sum.inl k)).
    - exact (RealRoot.intro y h u (p _ v)).
  Defined.
  Definition component (x y : D) (h : le (M x x) y) : le x (sqrt y).
  Proof.
    destruct (lem (PositiveProduct.positive x)) as [p|p].
    - exact (transport (λ t ↦ HProp.carrier (le t (sqrt y)))
        (of_square x (PositiveProduct.weak x p)) (monotone h)).
    - intros q w. apply (nonnegative y). change (HProp.carrier (RationalScale.lt q Ground.zero)).
      destruct (RationalScale.decide_lt q Ground.zero) as [t|t]. exact t.
      exact (disprove (p (lower_le x t w))).
  Defined.
  Definition expansion (a b : D) :
    M (add a b) (add a b) = add (add (M a a) (M b b)) (add (M a b) (M a b)) :=
    (RealRing.right_add (add a b) a b ·
      ap (λ z ↦ add z (M (add a b) b)) (RealRing.left_add a a b) ·
      ap (add (add (M a a) (M b a))) (RealRing.left_add b a b) ·
      ap (λ z ↦ add (add (M a a) (M b a)) z) (add_comm (M a b) (M b b)) ·
      Differences.interchange _ _ _ _ ·
      ap (λ z ↦ add (add (M a a) (M b b)) (add z (M a b))) (RealRing.comm b a))%_eq.
  Definition triangle (x y d : D) (p : nn x) (q : nn y) (w : le d (sqrt (M x y))) :
    le (sqrt (add (add x y) (add d d))) (add (sqrt x) (sqrt y)).
  Proof.
    pose (s := transport (λ t ↦ HProp.carrier (le d t)) (multiplicative x y p q) w).
    pose (a := sqrt x). pose (b := sqrt y).
    refine '(transport (λ t ↦ HProp.carrier (le (sqrt (add (add x y) (add d d))) t))
      (of_square _ (Differences.nonnegative_sum (nonnegative x) (nonnegative y))) (monotone _)).
    refine '(transport (λ t ↦ HProp.carrier (le (add (add x y) (add d d)) t))
      (expansion a b · ap (λ t ↦ add (add t (M b b)) (add (M a b) (M a b))) (square x p) ·
       ap (λ t ↦ add (add x t) (add (M a b) (M a b))) (square y q))⁻¹%_eq _).
    exact (@Differences.add_le (add x y) _ (add x y) _ (subset_refl _) (Differences.add_le s s)).
  Qed.
  Definition definite (x : D) (p : nn x) (e : sqrt x = zero) : x = zero :=
    ((square x p)⁻¹ · ap (λ t ↦ M t t) e · times_zero R zero)%_eq.
End NormLaws.
