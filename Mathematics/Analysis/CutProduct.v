(** * Multiplication of nonnegative cuts *)
From HoTTM.Mathematics.Analysis Require Export CutAddition.
Import RationalScale CutAddition.
Local Opaque RationalScale.line.
Local Open Scope enclosure_scope.
Local Open Scope ground_scope.
Local Notation R := RationalScale.ring.
Local Notation D := Dedekind.Real.Real.
Local Notation L := Dedekind.Real.lower.
Local Notation U := Dedekind.upper.
Local Notation O := Ground.zero.
Local Notation I := Ground.one.
Local Notation down := Dedekind.Real.down.
Local Notation round := Dedekind.Real.round.
Local Notation incl := Dedekind.rational.

Module GroundProduct.
  Definition positive_one : O < I := (Order.lt_zero cone _).2 (PositiveCone.contains_one cone).
  Definition comm (a b : Q) := CommutativeRing.mul_comm R a b.
  Definition assoc (a b c : Q) := CommutativeRing.mul_assoc R a b c.
  Definition positive {a b : Q} (u : O < a) (v : O < b) : O < a * b :=
    (Order.lt_zero cone _).2 (PositiveCone.product cone _ _ ((Order.lt_zero cone _).1 u)
      ((Order.lt_zero cone _).1 v)).
  Definition plus {a b : Q} (u : O < a) (v : O < b) : O < a + b :=
    (Order.lt_zero cone _).2 (PositiveCone.sum cone _ _ ((Order.lt_zero cone _).1 u)
      ((Order.lt_zero cone _).1 v)).
  Definition mul {x a b : Q} (p : O < x) (h : a < b) : x * a < x * b :=
    Order.multiply cone x a b ((Order.lt_zero cone _).1 p) h.
  Definition right {x a b : Q} (p : O < x) (h : a < b) : a * x < b * x.
  Proof. rewrite (comm a x). rewrite (comm b x). exact (mul p h). Defined.
  Definition mul_le {x a b : Q} (p : O < x) (h : a ≤ b) : x * a ≤ x * b.
  Proof.
    destruct (decide_lt a b) as [t|t]. exact (Ground.weak (mul p t)).
    rewrite (antisym h t). exact (reflexive _).
  Defined.
  Definition right_le {x a b : Q} (p : O < x) (h : a ≤ b) : a * x ≤ b * x.
  Proof. rewrite (comm a x). rewrite (comm b x). exact (mul_le p h). Defined.
  Definition nonzero {x : Q} (p : O < x) (e : x = O) : Zero :=
    reflexive O (transport (λ z ↦ HProp.carrier (O < z)) e p).
  Definition unit {a : Q} (p : O < a) := FieldStructure.invert_nonzero field a (nonzero p).
  Definition divide (x : Q) {a : Q} (p : O < a) := (unit p).1 * x.
  Definition cancel (x : Q) {a : Q} (p : O < a) : a * divide x p = x :=
    ((assoc _ _ _)⁻¹ · ap (λ t ↦ t * x) (unit p).2⁻¹%_eq · left_one R x)%_eq.
  Definition reflect {x a b : Q} (p : O < x) (h : x * a < x * b) : a < b.
  Proof. destruct (decide_lt a b) as [s|s]. exact s. exact (disprove (mul_le p s h)). Defined.
  Definition quotient_positive {x a : Q} (p : O < a) (h : O < x) : O < divide x p.
  Proof.
    apply (reflect p). rewrite (cancel x p). change (HProp.carrier (a * CommutativeRing.zero R < x)).
    rewrite (times_zero R a). exact h.
  Defined.
End GroundProduct.

Module PositiveProduct.
  Definition nonnegative (x : D) := Dedekind.le zero x.
  Definition positive (x : D) := L x O.
  Definition weak (x : D) (h : positive x) : nonnegative x := λ p k ↦ down x p O k h.
  Definition cases (x : D) (h : nonnegative x) : Sum (positive x) (x = zero).
  Proof.
    destruct (lem (L x O)) as [p|p]. exact (Sum.inl p).
    apply Sum.inr. apply Dedekind.ext. 2: exact h.
    intros a s. destruct (decide_lt a O) as [t|t]. exact t.
    exact (disprove (p (lower_le x t s))).
  Defined.
  Definition above (x : D) {a : Q} (h : positive x) (p : L x a) :
    exists_merely (λ b ↦ (a ≤ b) × (O < b) × L x b).
  Proof.
    destruct (decide_lt O a) as [u|u].
    - apply ptr. exists a. exact ((reflexive _,u),p).
    - refine '(PropTrunc_rec prop_trunc_is_prop _ (round x _ h)). intros [b [t v]].
      apply ptr. exists b. exact ((Ground.weak (mixed u t),t),v).
  Defined.
  Definition ceiling (x : D) : exists_merely (λ a ↦ (O < a) × U x a).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.upper_inhabited x)). intros [a h].
    destruct (decide_lt O a) as [p|p].
    - apply ptr. exists a. exact (p,h).
    - apply ptr. exists I. exact (GroundProduct.positive_one,
        upper_up x (mixed p GroundProduct.positive_one) h).
  Defined.
  Definition witness (x y : D) (q : Q) :=
    ∑ a, ∑ b, (O < a) × L x a × (O < b) × L y b × (q ≤ a * b).
  Definition product (x y : D) : Subset Q := λ q ↦ merely (Sum (q < O) (witness x y q)).
  Definition include (x y : D) {a b q : Q} (u : O < a) (p : L x a) (v : O < b) (r : L y b)
    (h : q ≤ a * b) : product x y q.
  Proof. apply ptr. apply Sum.inr. exists a. exists b. exact ((((u,p),v),r),h). Defined.
  Definition mul (x y : D) : D.
  Proof.
    refine '(cut (product x y) _ _ _ _).
    - apply ptr. exists (below O). exact (ptr (Sum.inl (below_lt O))).
    - refine '(PropTrunc_rec prop_trunc_is_prop _ (ceiling x)). intros [s [i f]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (ceiling y)). intros [t [j g]].
      apply ptr. exists (s * t). intro w. refine '(PropTrunc_rec (HProp.witness empty_prop) _ w).
      intros [k|[a [b [[[[u p] v] r] h]]]].
      + exact (Ground.weak (GroundProduct.positive i j) k).
      + exact (h (trans (GroundProduct.right v (Dedekind.separated x a s p f))
          (GroundProduct.mul i (Dedekind.separated y b t r g)))).
    - intros q s z w. refine '(PropTrunc_rec prop_trunc_is_prop _ w).
      intros [k|[a [b [[[[u p] v] r] h]]]].
      + exact (ptr (Sum.inl (trans z k))).
      + exact (include x y u p v r (Ground.weak (mixed_right z h))).
    - intros q w. refine '(PropTrunc_rec prop_trunc_is_prop _ w).
      intros [k|[a [b [[[[u p] v] r] h]]]].
      + apply ptr. exists (midpoint q O). exact (midpoint_left q O k,ptr (Sum.inl (midpoint_right q O k))).
      + refine '(PropTrunc_rec prop_trunc_is_prop _ (round x a p)). intros [c [i f]].
        apply ptr. exists (c * b). exact (mixed h (GroundProduct.right v i),
          include x y (trans u i) f v r (reflexive _)).
  Defined.
  Definition nonneg (x y : D) : nonnegative (mul x y) := λ q h ↦ ptr (Sum.inl h).
  Definition strictly (x y : D) (s : positive x) (t : positive y) : positive (mul x y).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (round x _ s)). intros [a [u p]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ (round y _ t)). intros [b [v r]].
    exact (include x y u p v r (Ground.weak (GroundProduct.positive u v))).
  Defined.
  Definition comm (x y : D) : mul x y = mul y x.
  Proof.
    assert (s : ∏ x y, Dedekind.le (mul x y) (mul y x)).
    { intros f g q w. refine '(PropTrunc_rec prop_trunc_is_prop _ w).
      intros [k|[a [b [[[[u p] v] r] h]]]].
      - exact (ptr (Sum.inl k)).
      - refine '(include g f v r u p _). rewrite (GroundProduct.comm b a). exact h. }
    exact (Dedekind.ext _ _ (s x y) (s y x)).
  Defined.
  Definition mul_zero (x : D) : mul x zero = zero.
  Proof.
    apply Dedekind.ext. 2: exact (nonneg _ _).
    intros q w. refine '(PropTrunc_rec (HProp.witness (q < O)) _ w).
    intros [k|[a [b [[[[u p] v] r] h]]]]. exact k. exact (disprove (Ground.weak v r)).
  Defined.
  Definition zero_mul (x : D) : mul zero x = zero := (comm _ _ · mul_zero x)%_eq.
  Definition extract (x y : D) (s : positive x) (t : positive y) {q : Q} (w : L (mul x y) q) :
    PropTrunc (witness x y q).
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [k|h]. 2: exact (ptr h).
    refine '(PropTrunc_rec prop_trunc_is_prop _ (round x _ s)). intros [a [u p]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ (round y _ t)). intros [b [v r]].
    apply ptr. exists a. exists b. exact ((((u,p),v),r),Ground.weak (trans k (GroundProduct.positive u v))).
  Defined.
  Definition mul_one (x : D) (s : nonnegative x) : mul x one = x.
  Proof.
    destruct (cases x s) as [t|t]. 2: { rewrite t. exact (zero_mul _). }
    apply Dedekind.ext.
    - intros q w. refine '(PropTrunc_rec (HProp.witness (L x q)) _ w).
      intros [k|[a [b [[[[u p] v] r] h]]]]. exact (s q k).
      refine '(down x q a _ p). exact (transport (λ z ↦ HProp.carrier (q < z))
        (CommutativeRing.mul_one R a) (mixed h (GroundProduct.mul u r))).
    - intros q w. refine '(PropTrunc_rec prop_trunc_is_prop _ (above x t w)). intros [a [[h u] p]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (round x a p)). intros [b [v r]].
      pose (k := trans u v).
      refine '(include x one k r (GroundProduct.quotient_positive k u) _ _).
      + change (HProp.carrier (GroundProduct.divide a k < I)). apply (GroundProduct.reflect k).
        rewrite (GroundProduct.cancel a k). exact (transport (λ z ↦ HProp.carrier (a < z))
          (CommutativeRing.mul_one R b)⁻¹%_eq v).
      + rewrite (GroundProduct.cancel a k). exact h.
  Defined.
  Definition assoc_le (x y z : D) : Dedekind.le (mul (mul x y) z) (mul x (mul y z)).
  Proof.
    intros q w. refine '(PropTrunc_rec prop_trunc_is_prop _ w).
    intros [k|[s [c [[[[i f] j] g] h]]]]. exact (ptr (Sum.inl k)).
    refine '(PropTrunc_rec prop_trunc_is_prop _ f).
    intros [k|[a [b [[[[u p] v] r] m]]]]. exact (disprove (Ground.weak i k)).
    refine '(include x (mul y z) u p (GroundProduct.positive v j) (include y z v r j g (reflexive _)) _).
    rewrite <- (GroundProduct.assoc a b c). exact (Ground.chain h (GroundProduct.right_le j m)).
  Defined.
  Definition assoc (x y z : D) : mul (mul x y) z = mul x (mul y z).
  Proof.
    apply Dedekind.ext. exact (assoc_le x y z).
    rewrite (comm x (mul y z)). rewrite (comm y z). rewrite (comm (mul x y) z).
    rewrite (comm x y). exact (assoc_le z y x).
  Defined.

  Definition expand (x y z : D) (t : positive y) (v : positive z) :
    Dedekind.le (mul x (add y z)) (add (mul x y) (mul x z)).
  Proof.
    intros q initial. refine '(PropTrunc_rec prop_trunc_is_prop _ initial).
    intros [k|[a [s [[[[i p] j] f] h]]]].
    - pose (r := midpoint q O).
      pose (u := midpoint_left q O k). pose (m := midpoint_right q O k).
      assert (d : -r + q < O).
      { apply Ground.subtract. rewrite (Ground.add_zero r). exact u. }
      refine '(intro_sum (mul x y) (mul x z) (nonneg x y r m) (nonneg x z _ d) _).
      rewrite (Ground.undo r q). exact (reflexive _).
    - refine '(PropTrunc_rec prop_trunc_is_prop _ f). intros [b [c [[l r] g]]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (above y t l)). intros [d [[e u] m]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (above z v r)). intros [k [[n o] w]].
      refine '(intro_sum (mul x y) (mul x z) (include x y i p u m (reflexive _))
        (include x z i p o w (reflexive _)) _).
      rewrite <- (CommutativeRing.distrib R a d k).
      exact (Ground.chain h (GroundProduct.mul_le i (Ground.chain g (Ground.sum_le e n)))).
  Defined.
  Definition combine (x y z : D) (s : positive x) (t : positive y) (v : positive z) :
    Dedekind.le (add (mul x y) (mul x z)) (mul x (add y z)).
  Proof.
    intros q initial. refine '(PropTrunc_rec prop_trunc_is_prop _ initial). intros [i [j [[f g] h]]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ (extract x y s t f)).
    intros [a [b [[[[u p] k] r] m]]].
    refine '(PropTrunc_rec prop_trunc_is_prop _ (extract x z s v g)).
    intros [c [d [[[[l w] n] o] e]]].
    assert (common : ∑ t, (O < t) × L x t × (a ≤ t) × (c ≤ t)).
    { destruct (decide_lt a c) as [z'|z'].
      - exists c. exact (((l,w),Ground.weak z'),reflexive _).
      - exists a. exact (((u,p),reflexive _),z'). }
    destruct common as [a' [[[u' p'] s'] t']].
    refine '(include x (add y z) u' p' (GroundProduct.plus k n)
      (intro_sum y z r o (reflexive _)) _).
    rewrite (CommutativeRing.distrib R a' b d).
    exact (Ground.chain h (Ground.sum_le (Ground.chain m (GroundProduct.right_le k s'))
      (Ground.chain e (GroundProduct.right_le n t')))).
  Defined.
  Definition distrib (x y z : D) (s : nonnegative x) (t : nonnegative y) (v : nonnegative z) :
    mul x (add y z) = add (mul x y) (mul x z).
  Proof.
    destruct (cases x s) as [p|p].
    2: { rewrite p. rewrite (zero_mul _). rewrite (zero_mul _). rewrite (zero_mul _).
         exact (add_zero _)⁻¹%_eq. }
    destruct (cases y t) as [r|r].
    2: { rewrite r. rewrite (mul_zero x). rewrite (zero_add z). exact (zero_add _)⁻¹%_eq. }
    destruct (cases z v) as [u|u].
    2: { rewrite u. rewrite (mul_zero x). rewrite (add_zero y). exact (add_zero _)⁻¹%_eq. }
    exact (Dedekind.ext _ _ (expand x y z r u) (combine x y z p r u)).
  Defined.
End PositiveProduct.
