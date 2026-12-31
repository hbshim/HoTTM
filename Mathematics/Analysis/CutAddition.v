(** * Arithmetic of rounded lower cuts

    Sums use rational lower bounds, and negation exchanges the two open
    sides. The cut constructor uses excluded middle for locatedness. *)
From HoTTM.Mathematics Require Export Analysis.LocatorSearch Algebra.RingIdentities.
Import RationalScale.
Local Opaque RationalScale.line.
Local Open Scope enclosure_scope.
Declare Scope ground_scope.
Delimit Scope ground_scope with ground.
Infix "+" := (CommutativeRing.add RationalScale.ring) : ground_scope.
Infix "*" := (CommutativeRing.mul RationalScale.ring) : ground_scope.
Notation "- x" := (CommutativeRing.neg RationalScale.ring x) : ground_scope.
Local Open Scope ground_scope.
Module Ground.
  Local Notation R := RationalScale.ring.
  Definition zero := CommutativeRing.zero R.
  Definition one := CommutativeRing.one R.
  Definition weak {a b : Q} (h : a < b) : a ≤ b := Order.weak cone h.
  Definition chain {a b c : Q} (p : a ≤ b) (q : b ≤ c) : a ≤ c := Order.le_trans cone linear p q.
  Definition plus (x : Q) {a b : Q} (h : a < b) : x + a < x + b := Order.translate cone x a b h.
  Definition swap (a b : Q) := CommutativeRing.add_comm R a b.
  Definition assoc (a b c : Q) := CommutativeRing.add_assoc R a b c.
  Definition cancel (a : Q) := CommutativeRing.add_neg R a.
  Definition undo (a b : Q) : a + (-a + b) = b := @Order.cancel R a b.
  Definition add_zero (x : Q) : x + zero = x := CommutativeRing.add_zero R _.
  Definition zero_add (x : Q) : zero + x = x := left_zero R _.
  Definition double (a : Q) : -(-a) = a := RingIdentities.neg_neg R a.
  Definition right (x : Q) {a b : Q} (h : a < b) : a + x < b + x.
  Proof. rewrite (swap a x). rewrite (swap b x). exact (plus x h). Defined.
  Definition sums {a b c d : Q} (h : a < b) (k : c < d) : a + c < b + d :=
    trans (right c h) (plus b k).
  Definition plus_le (x : Q) {a b : Q} (h : a ≤ b) : x + a ≤ x + b :=
    λ p ↦ h (transport (λ t ↦ HProp.carrier (b < t)) (@Order.cancel_opp R x a)
      (transport (λ t ↦ HProp.carrier (t < -x + (x + a))) (@Order.cancel_opp R x b)
        (plus (-x) p))).
  Definition right_le (x : Q) {a b : Q} (h : a ≤ b) : a + x ≤ b + x.
  Proof. rewrite (swap a x). rewrite (swap b x). exact (plus_le x h). Defined.
  Definition sum_le {a b c d : Q} (h : a ≤ b) (k : c ≤ d) : a + c ≤ b + d :=
    chain (right_le c h) (plus_le b k).
  Definition subtract {a b c : Q} (h : a < b + c) : -b + a < c :=
    transport (λ t ↦ HProp.carrier (-b + a < t)) (@Order.cancel_opp R b c) (plus (-b) h).
  Definition opposite {a b : Q} (h : a < b) : -b < -a.
  Proof.
    pose (t := plus (-b) (right (-a) h)).
    exact (transport (λ u ↦ HProp.carrier (-b < u)) (@Order.cancel_opp R b (-a))
      (transport (λ u ↦ HProp.carrier (u < -b + (b + -a)))
        (ap (CommutativeRing.add R (-b)) (cancel a) · add_zero _)%_eq t)).
  Defined.
End Ground.

Module CutAddition.
  Local Notation R := RationalScale.ring.
  Local Notation D := Dedekind.Real.Real.
  Local Notation L := Dedekind.Real.lower.
  Local Notation U := Dedekind.upper.
  Local Notation O := Ground.zero.
  Local Notation down := Dedekind.Real.down.
  Local Notation round := Dedekind.Real.round.
  Local Notation incl := Dedekind.rational.
  Definition cut (F : Subset Q) (a : Dedekind.inhabited F) (b : Dedekind.bounded F)
    (d : Dedekind.downward F) (r : Dedekind.rounded F) : D.
  Proof.
    refine 'Dedekind.Real.literal {| lower := F; has_lower := a; has_bound := b;
      down := d; round := r; locate := _ |}.
    intros p q h. apply ptr. destruct (lem (F p)) as [s|s].
    - exact (Sum.inl s).
    - exact (Sum.inr (Dedekind.upper_intro (L := F) h s)).
  Defined.
  Definition lower_le (x : D) {p q : Q} (h : p ≤ q) (k : L x q) : L x p.
  Proof.
    refine '(PropTrunc_rec (HProp.witness (L x p)) _ (round x q k)). intros [r [u v]].
    exact (down x p r (mixed h u) v).
  Defined.
  Definition sum (x y : D) (q : Q) :=
    exists_merely (λ a ↦ ∑ b, L x a × L y b × (q ≤ a + b)).
  Definition intro_sum (x y : D) {a b q : Q} (p : L x a) (r : L y b) (s : q ≤ a + b) :
    sum x y q.
  Proof. apply ptr. exists a. exists b. exact ((p,r),s). Defined.
  Definition zero := incl O.
  Definition one := incl Ground.one.
  Definition add (x y : D) : D.
  Proof.
    refine '(cut (sum x y) _ _ _ _).
    - refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.Real.has_lower x)). intros [a p].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.Real.has_lower y)). intros [b r].
      apply ptr. exists (a + b). exact (intro_sum x y p r (reflexive _)).
    - refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.upper_inhabited x)). intros [a p].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.upper_inhabited y)). intros [b r].
      apply ptr. exists (a + b). intro w. refine '(PropTrunc_rec (HProp.witness empty_prop) _ w).
      intros [c [d [[u v] s]]]. exact (s (Ground.sums
        (Dedekind.separated x c a u p) (Dedekind.separated y d b v r))).
    - intros p q h w. refine '(PropTrunc_rec prop_trunc_is_prop _ w).
      intros [a [b [[u v] s]]]. exact (intro_sum x y u v (Ground.weak (mixed_right h s))).
    - intros p w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [a [b [[u v] s]]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (round x a u)). intros [c [h k]].
      apply ptr. exists (c + b). exact (mixed s (Ground.right b h),intro_sum x y k v (reflexive _)).
  Defined.
  Definition add_comm (x y : D) : add x y = add y x.
  Proof.
    assert (t : ∏ a b, Dedekind.le (add a b) (add b a)).
    { intros a b p w. refine '(PropTrunc_rec prop_trunc_is_prop _ w).
      intros [s [r [[u v] h]]]. apply (intro_sum b a v u). rewrite (Ground.swap r s). exact h. }
    exact (Dedekind.ext _ _ (t x y) (t y x)).
  Defined.
  Definition add_assoc (x y z : D) : add (add x y) z = add x (add y z).
  Proof.
    apply Dedekind.ext.
    - intros p w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [s [c [[t u] h]]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ t). intros [a [b [[v k] m]]].
      apply (intro_sum x (add y z) v (intro_sum y z k u (reflexive _))).
      rewrite <- (Ground.assoc a b c). exact (Ground.chain h (Ground.right_le c m)).
    - intros p w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [a [s [[u t] h]]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ t). intros [b [c [[v k] m]]].
      apply (intro_sum (add x y) z (intro_sum x y u v (reflexive _)) k).
      rewrite (Ground.assoc a b c). exact (Ground.chain h (Ground.plus_le a m)).
  Defined.
  Definition add_zero (x : D) : add x zero = x.
  Proof.
    apply Dedekind.ext.
    - intros p w. refine '(PropTrunc_rec (HProp.witness (L x p)) _ w). intros [a [b [[u v] h]]].
      refine '(down x p a _ u). exact (transport (λ t ↦ HProp.carrier (p < t)) (Ground.add_zero a)
        (mixed h (Ground.plus a v))).
    - intros p h. refine '(PropTrunc_rec prop_trunc_is_prop _ (round x p h)). intros [a [s u]].
      apply (intro_sum x zero u (b := -a + p)).
      + change (HProp.carrier (-a + p < O)). apply Ground.subtract. rewrite (Ground.add_zero a). exact s.
      + rewrite (Ground.undo a p). exact (reflexive _).
  Defined.
  Definition zero_add (x : D) : add zero x = x := (add_comm _ _ · add_zero _)%_eq.
  Definition upper_up (x : D) {p q : Q} (h : p < q) (k : U x p) : U x q.
  Proof.
    refine '(PropTrunc_rec prop_trunc_is_prop _ k). intros [a [s t]].
    exact (Dedekind.upper_intro (L := L x) (trans s h) t).
  Defined.
  Definition neg (x : D) : D.
  Proof.
    refine '(cut (λ p ↦ U x (-p)) _ _ _ _).
    - refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.upper_inhabited x)). intros [p h].
      apply ptr. exists (-p). rewrite (Ground.double p). exact h.
    - refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.Real.has_lower x)). intros [p h].
      apply ptr. exists (-p). rewrite (Ground.double p).
      intro k. exact (reflexive p (Dedekind.separated x p p h k)).
    - intros p q h k. exact (upper_up x (Ground.opposite h) k).
    - intros p h. refine '(PropTrunc_rec prop_trunc_is_prop _ (Dedekind.upper_rounded x _ h)).
      intros [q [s k]]. apply ptr. exists (-q). refine '(_, _).
      + exact (transport (λ t ↦ HProp.carrier (t < -q)) (Ground.double p) (Ground.opposite s)).
      + rewrite (Ground.double q). exact k.
  Defined.
  (** Choose one universe instance of the bracket construction for
      this fixed real line. The inverse law remains transparent. *)
  Local Monomorphic Definition brackets := LocatorSearch.classical_brackets.

  Definition add_neg (x : D) : add x (neg x) = zero.
  Proof.
    apply Dedekind.ext.
    - intros q w. refine '(PropTrunc_rec (HProp.witness (q < O)) _ w). intros [a [b [[u v] h]]].
      exact (mixed h (transport (λ z ↦ HProp.carrier (a + b < z))
        (Ground.swap (-b) b · Ground.cancel b)%_eq (Ground.right b (Dedekind.separated x a (-b) u v)))).
    - intros q h. change (HProp.carrier (q < O)) in h.
      refine '(PropTrunc_rec prop_trunc_is_prop _ (brackets x)). intro f.
      pose (t := f (between q O h)).
      pose (a := RealComparison.Interval.lower t). pose (b := RealComparison.Interval.upper t).
      refine '(intro_sum x (neg x) (a := a) (b := -b) (RealComparison.Interval.left t) _ _).
      + change (HProp.carrier (U x (-(-b)))). rewrite (Ground.double b). exact (RealComparison.Interval.right t).
      + pose (s := RealComparison.Interval.thin t).
        assert (k : b < a + -q).
        { exact (transport (λ z ↦ HProp.carrier (b < z))
            (gap_shift q O h a · ap (CommutativeRing.add R a) (Ground.add_zero (-q)))%_eq s). }
        assert (v : b + q < a).
        { exact (transport (λ z ↦ HProp.carrier (b + q < z))
            (Ground.assoc a (-q) q · ap (CommutativeRing.add R a)
              (Ground.swap (-q) q · Ground.cancel q)%_eq · Ground.add_zero a)%_eq (Ground.right q k)). }
        apply Ground.weak. exact (transport (λ z ↦ HProp.carrier (z < a + -b))
          (ap (λ z ↦ z + -b) (Ground.swap b q) · Ground.assoc q b (-b) ·
           ap (CommutativeRing.add R q) (Ground.cancel b) · Ground.add_zero q)%_eq (Ground.right (-b) v)).
  Defined.
  Definition group : Group := Group.literal {| carrier := D; carrier_set := Dedekind.carrier_set;
    identity := zero; multiply := add; inverse := neg; associative := add_assoc;
    identity_left := zero_add; identity_right := add_zero;
    inverse_left := λ x ↦ (add_comm _ _ · add_neg x)%_eq; inverse_right := add_neg |}.
  Definition negate_zero : neg zero = zero := ((zero_add _)⁻¹ · add_neg zero)%_eq.
  Definition involution (x : D) : neg (neg x) = x :=
    group_cancel_left group (neg x) _ _ (add_neg (neg x) · (Group.inverse_left group x)⁻¹)%_eq.
  Definition rational_add (a b : Q) : incl (a + b) = add (incl a) (incl b).
  Proof.
    apply Dedekind.ext.
    - intros p h. change (HProp.carrier (p < a + b)) in h.
      pose (s := Ground.subtract h).
      pose (d := midpoint (-a + p) b).
      refine '(intro_sum (incl a) (incl b) (a := -d + p) (b := d) _ (midpoint_right _ _ s) _).
      + change (HProp.carrier (-d + p < a)). apply Ground.subtract. rewrite (Ground.swap d a).
        exact (transport (λ z ↦ HProp.carrier (z < a + d)) (Ground.undo a p)
          (Ground.plus a (midpoint_left _ _ s))).
      + rewrite (Ground.swap _ d). rewrite (Ground.undo d p). exact (reflexive _).
    - intros p w. refine '(PropTrunc_rec (HProp.witness (p < a + b)) _ w). intros [c [d [[u v] h]]].
      exact (mixed h (Ground.sums u v)).
  Defined.
  Definition rational_neg (x : Q) : incl (-x) = neg (incl x).
  Proof.
    apply (group_cancel_left group (incl x)).
    exact ((rational_add x (-x))⁻¹ · ap incl (Ground.cancel x) · (add_neg (incl x))⁻¹)%_eq.
  Defined.
End CutAddition.
