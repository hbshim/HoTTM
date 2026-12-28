(** * Extending the positive product by additivity *)
From HoTTM.Mathematics.Analysis Require Export CutProduct.
Import RationalScale CutAddition.
Local Opaque RationalScale.line.
Local Open Scope enclosure_scope.
Local Open Scope ground_scope.
Local Notation D := Dedekind.Real.Real.
Local Notation L := Dedekind.Real.lower.
Local Notation O := Ground.zero.
Local Notation nn := PositiveProduct.nonnegative.
Local Notation pos := PositiveProduct.positive.

Module Differences.
  Definition nonnegative_zero : nn zero := subset_refl _.
  Definition nonnegative_one : nn one := PositiveProduct.weak one GroundProduct.positive_one.
  Definition add_le {x y z w : D} (s : Dedekind.le x z) (t : Dedekind.le y w) :
    Dedekind.le (add x y) (add z w).
  Proof.
    intros p h. refine '(PropTrunc_rec prop_trunc_is_prop _ h). intros [a [b [[u v] k]]].
    exact (intro_sum z w (s _ u) (t _ v) k).
  Qed.
  Definition nonnegative_sum {x y : D} (s : nn x) (t : nn y) : nn (add x y) :=
    transport (λ z ↦ HProp.carrier (Dedekind.le z (add x y))) (add_zero zero) (@add_le zero zero x y s t).
  Definition nonpositive (x : D) (s : pos x → Zero) : nn (neg x).
  Proof.
    intros p h. refine '(Dedekind.upper_intro (L := L x) (r := O) _ s).
    exact (transport (λ z ↦ HProp.carrier (z < -p)) (RingIdentities.neg_zero ring) (Ground.opposite h)).
  Qed.
  Definition signs (x : D) : Sum (nn x) (nn (neg x)).
  Proof.
    destruct (lem (pos x)) as [p|p].
    - exact (Sum.inl (PositiveProduct.weak x p)).
    - exact (Sum.inr (nonpositive x p)).
  Qed.
  Definition cancel (a x y : D) (e : add x a = add y a) : x = y :=
    group_cancel_left group a x y (add_comm a x · e · add_comm y a)%_eq.
  Definition swap (a b c : D) : add a (add b c) = add b (add a c) :=
    ((add_assoc a b c)⁻¹ · ap (λ t ↦ add t c) (add_comm a b) · add_assoc b a c)%_eq.
  Definition interchange (a b c d : D) :
    add (add a b) (add c d) = add (add a c) (add b d) :=
    (add_assoc _ _ _ · ap (add a) (swap _ _ _) · (add_assoc _ _ _)⁻¹)%_eq.
  Definition sub (x y : D) := add x (neg y).
  Definition undo (x y : D) : add (sub x y) y = x :=
    (add_assoc _ _ _ · ap (add x) (Group.inverse_left group y) · add_zero x)%_eq.
  Definition sub_zero (x : D) : sub x zero = x := (ap (add x) negate_zero · add_zero x)%_eq.
  Definition sub_sum (a b c d : D) :
    sub (add a c) (add b d) = add (sub a b) (sub c d).
  Proof.
    apply (cancel (add b d)).
    exact (undo _ _ · (ap (λ t ↦ add t (add (sub c d) d)) (undo a b) ·
      ap (add a) (undo c d))⁻¹ · (interchange (sub a b) (sub c d) b d)⁻¹)%_eq.
  Qed.
  Definition balance (a b c d : D) : (sub a b = sub c d) ↔ (add a d = add c b).
  Proof.
    assert (t : ∏ x y z, add (sub x y) (add y z) = add x z).
    { intros x y z. exact ((add_assoc _ _ _)⁻¹ · ap (λ u ↦ add u z) (undo x y))%_eq. }
    pose (q := (ap (add (sub c d)) (add_comm b d) · t c d b)%_eq).
    refine '(_, _).
    - intro h. exact ((t a b d)⁻¹ · ap (λ x ↦ add x (add b d)) h · q)%_eq.
    - intro h. exact (cancel (add b d) _ _ (t a b d · h · q⁻¹)%_eq).
  Qed.
  Definition split (x : D) : ∑ a, ∑ b, nn a × nn b × (x = sub a b).
  Proof.
    destruct (signs x) as [p|p].
    - exists x. exists zero. exact ((p,nonnegative_zero),(sub_zero x)⁻¹%_eq).
    - exists zero. exists (neg x).
      exact ((nonnegative_zero,p),(zero_add _ · involution x)⁻¹%_eq).
  Qed.
  Local Opaque add neg zero one.
  Definition extension (f : D → D) (x : D) := sub (f (split x).1) (f (split x).2.1).
  Definition additive (f : D → D) := ∏ x y, f (add x y) = add (f x) (f y).
  Definition on_cone (f : D → D) := ∏ x y, nn x → nn y → f (add x y) = add (f x) (f y).
  Definition extend_sub (f : D → D) (h : on_cone f) (x a b : D)
    (s : nn a) (t : nn b) (e : x = sub a b) : extension f x = sub (f a) (f b).
  Proof.
    unfold extension. destruct (split x) as [c [d [[u v] k]]]. apply (balance _ _ _ _).2.
    exact ((h c b u t)⁻¹ · ap f ((balance c d a b).1 (k⁻¹ · e)%_eq) · h a d s v)%_eq.
  Qed.
  Definition extend_add (f : D → D) (h : on_cone f) : additive (extension f).
  Proof.
    intros x y. pose (p := split x). pose (q := split y).
    pose (u := p.2.2.1.1). pose (v := p.2.2.1.2). pose (s := q.2.2.1.1). pose (t := q.2.2.1.2).
    refine '(extend_sub f h (add x y) _ _ (nonnegative_sum u s) (nonnegative_sum v t) _ · _)%_eq.
    - exact (ap (λ z ↦ add z y) p.2.2.2 · ap (add _) q.2.2.2 · (sub_sum _ _ _ _)⁻¹)%_eq.
    - rewrite (h _ _ u s). rewrite (h _ _ v t). exact (sub_sum _ _ _ _).
  Qed.
  Definition extend_nonnegative (f : D → D) (h : on_cone f) (x : D) (s : nn x) : extension f x = f x.
  Proof.
    assert (k : f zero = zero).
    { apply (cancel (f zero)).
      exact ((h zero zero nonnegative_zero nonnegative_zero)⁻¹ ·
        ap f (add_zero zero) · (zero_add _)⁻¹)%_eq. }
    exact (extend_sub f h x x zero s nonnegative_zero (sub_zero x)⁻¹%_eq ·
      ap (sub (f x)) k · sub_zero _)%_eq.
  Qed.
  Definition preserve_sub (f : D → D) (h : additive f) (a b : D) :
    f (sub a b) = sub (f a) (f b) :=
    cancel (f b) _ _ ((h _ _)⁻¹ · ap f (undo a b) · (undo _ _)⁻¹)%_eq.
  Definition agree (f g : D → D) (u : additive f) (v : additive g)
    (s : ∏ x, nn x → f x = g x) (x : D) : f x = g x.
  Proof.
    pose (a := (split x).1). pose (b := (split x).2.1).
    pose (e := (split x).2.2.2).
    exact (ap f e · preserve_sub f u a b ·
      ap (λ t ↦ sub t (f b)) (s a (split x).2.2.1.1) ·
      ap (sub (g a)) (s b (split x).2.2.1.2) · (preserve_sub g v a b)⁻¹ · (ap g e)⁻¹)%_eq.
  Qed.
  Definition difference_additive (f g : D → D) (u : additive f) (v : additive g) :
    additive (λ x ↦ sub (f x) (g x)).
  Proof. intros x y. rewrite (u x y). rewrite (v x y). exact (sub_sum _ _ _ _). Defined.
End Differences.
