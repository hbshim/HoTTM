(** * Extending the positive product by additivity *)
From HoTTM.Mathematics.Analysis Require Export CutDifferences.
Import RationalScale CutAddition.
Local Opaque RationalScale.line.
Local Open Scope enclosure_scope.
Local Open Scope ground_scope.
Local Notation D := Dedekind.Real.Real.
Local Notation L := Dedekind.Real.lower.
Local Notation O := Ground.zero.
Local Notation nn := PositiveProduct.nonnegative.
Local Notation pos := PositiveProduct.positive.

Module RealRing.
  Import Differences.
  Local Notation m := PositiveProduct.mul.
  Local Opaque add neg zero one PositiveProduct.mul.
  Definition row (u : D) := extension (m u).
  Definition row_law (u : D) (h : nn u) : on_cone (m u) :=
    λ x y ↦ PositiveProduct.distrib u x y h.
  Definition row_add (u : D) (h : nn u) : additive (row u) := extend_add _ (row_law u h).
  Definition row_on (u x : D) (p : nn u) (q : nn x) : row u x = m u x :=
    extend_nonnegative _ (row_law u p) x q.
  Definition column (y u : D) := row u y.
  Definition column_law (y : D) : on_cone (column y).
  Proof.
    intros u v p q. pose (t := nonnegative_sum p q).
    refine '(agree (row (add u v)) (λ x ↦ add (row u x) (row v x)) (row_add _ t) _ _ y).
    - intros a b. rewrite (row_add u p a b). rewrite (row_add v q a b). exact (interchange _ _ _ _).
    - intros x r. rewrite (row_on _ _ t r). rewrite (row_on _ _ p r). rewrite (row_on _ _ q r).
      rewrite (PositiveProduct.comm (add u v) x). rewrite (PositiveProduct.comm u x).
      rewrite (PositiveProduct.comm v x). exact (PositiveProduct.distrib x u v r p q).
  Qed.
  Definition mul (x y : D) := extension (column y) x.
  Definition right_add (x : D) : additive (mul x) :=
    difference_additive (row (split x).1) (row (split x).2.1)
      (row_add _ (split x).2.2.1.1) (row_add _ (split x).2.2.1.2).
  Definition left_add (y : D) : additive (λ x ↦ mul x y) := extend_add _ (column_law y).
  Definition mul_nn (x y : D) (s : nn x) (t : nn y) : mul x y = m x y :=
    (extend_nonnegative _ (column_law y) x s · row_on x y s t)%_eq.
  Local Opaque mul.
  Definition comm (x y : D) : mul x y = mul y x.
  Proof.
    refine '(agree _ _ (left_add y) (right_add y) _ x). intros a p.
    refine '(agree _ _ (right_add a) (left_add a) _ y). intros b q.
    exact (mul_nn a b p q · PositiveProduct.comm a b · (mul_nn b a q p)⁻¹)%_eq.
  Qed.
  Definition mul_one (x : D) : mul x one = x.
  Proof.
    refine '(agree _ (λ y ↦ y) (left_add one) (λ y z ↦ refl _) _ x). intros a h.
    exact (mul_nn a one h nonnegative_one · PositiveProduct.mul_one a h)%_eq.
  Qed.
  Definition compose (f g : D → D) (p : additive f) (q : additive g) :
    additive (λ x ↦ f (g x)) := λ x y ↦ (ap f (q x y) · p _ _)%_eq.
  Definition assoc (x y z : D) : mul (mul x y) z = mul x (mul y z).
  Proof.
    refine '(agree _ _ (compose _ _ (left_add z) (left_add y)) (left_add (mul y z)) _ x).
    intros a p.
    refine '(agree _ _ (compose _ _ (left_add z) (right_add a))
      (compose _ _ (right_add a) (left_add z)) _ y). intros b q.
    refine '(agree _ _ (right_add (mul a b)) (compose _ _ (right_add a) (right_add b)) _ z).
    intros c r. rewrite (mul_nn a b p q). rewrite (mul_nn b c q r).
    rewrite (mul_nn _ _ (PositiveProduct.nonneg a b) r).
    rewrite (mul_nn _ _ p (PositiveProduct.nonneg b c)). exact (PositiveProduct.assoc a b c).
  Qed.
  Monomorphic Definition ring : CommutativeRing := CommutativeRing.literal {|
    carrier := D; carrier_set := Dedekind.carrier_set; zero := zero; one := one;
    add := add; neg := neg; mul := mul; add_comm := add_comm; add_assoc := add_assoc;
    add_zero := add_zero; add_neg := add_neg; mul_comm := comm; mul_assoc := assoc;
    mul_one := mul_one; distrib := right_add |}.
End RealRing.
