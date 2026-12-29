(** Reuse the extended algorithm and its choice of gcd up to a unit. *)
From HoTTM.Mathematics.Arithmetic Require Export IntegerComparison.
From HoTTM.Mathematics.Arithmetic Require Import FormalBezout.
Import Comparison SignedRing.
Local Open Scope integer_scope.
Local Open Scope formal_difference_scope.

Module SignedBezout.
  (** Map a divisibility witness over both related endpoints. Trocq's
      dependent sum map normalizes the cofactor itself, without transporting
      the pair along a path of integers. *)
  Local Definition backward c u (p : graph c u) a v (q : graph a v) :
    divides integer_ring u v → divides ring c a :=
    sig_map _ _ reverse (λ t ↦ v = u ⊗ t) (λ x ↦ a = c * x)
      (λ t x r ↦ Param10_paths _ _ reverse v a q (u ⊗ t) (c * x)
        (mul_graph c u p x t r)).

  Local Definition common (g : Integer) (a : ℤ) :=
    backward (normalize g) g (value_normalize g) a (value a) (refl _).

  (** Keep the gcd and coefficient projections transparent. Lifting the
      identity between related endpoints avoids the costly final conversion
      after rewriting both coefficients inside the old arithmetic. *)
  Local Definition pullback (a b : ℤ) (d : BezoutGCD integer_ring (value a) (value b)) :
    BezoutGCD ring a b.
  Proof.
    pose (g := BezoutGCD.gcd d).
    pose (s := BezoutGCD.left_coefficient d). pose (t := BezoutGCD.right_coefficient d).
    refine '(@BezoutGCD.literal ring a b
      {| gcd := normalize g;
         divides_left := _;
         divides_right := _;
         left_coefficient := normalize s;
         right_coefficient := normalize t;
         identity := _ |}).
    - exact (common g a (BezoutGCD.divides_left d)).
    - exact (common g b (BezoutGCD.divides_right d)).
    - refine '(comap (Param01_paths _ _ graph _ _ _ _ _ _) (BezoutGCD.identity d)).
      + exact (value_normalize g).
      + change (graph (a * normalize s + b * normalize t) (value a ⊗ s ⊕ value b ⊗ t)).
        refine '(add_graph _ _ _ _ _ _).
        * refine '(mul_graph _ _ (refl _) _ _ _). exact (value_normalize s).
        * refine '(mul_graph _ _ (refl _) _ _ _). exact (value_normalize t).
  Defined.

  (** @math [4.1.40] A gcd with coefficients $u,v$ for $ua+vb$. *)
  Definition bezout (a b : ℤ) : BezoutGCD ring a b :=
    pullback a b (integer_bezout (value a) (value b)).

  (** At literal images the forward cofactor has a two-step proof.
      Use [backward] again on the result of the old greatestness theorem. *)
  Local Definition forward (c a : ℤ) (h : divides ring c a) :
    divides integer_ring (value c) (value a) :=
    (value h.1, (ap value h.2 · value_mul c h.1)%_eq).

  Theorem greatest (a b c : ℤ) (h : divides ring c a) (k : divides ring c b) :
    divides ring c (BezoutGCD.gcd (bezout a b)).
  Proof.
    pose (d := integer_bezout (value a) (value b)).
    refine '(backward c (value c) (refl _) (normalize (BezoutGCD.gcd d)) (BezoutGCD.gcd d) _
      (gcd_greatest (value a) (value b) d (value c) (forward c a h) (forward c b k))).
    exact (value_normalize _).
  Defined.
End SignedBezout.
