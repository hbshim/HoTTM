From HoTTM.Mathematics Require Export Algebra.Factorization Arithmetic.FormalBezout Arithmetic.Primes.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.
Local Open Scope formal_difference_scope.

Import IntegerIdentities.

Local Notation "a ∣ b" := (divides integer_ring a b) (at level 70) : formal_difference_scope.

Local Opaque integer_add integer_mul integer_neg of_nat absolute.

(** Existence. Search the finite square of possible proper factors. If it
    is empty, multiplicativity of absolute value rules out every splitting
    into two nonunits, including splittings involving negative integers. *)

Definition unit_product (a b : Integer) (h : Divisibility.unit integer_ring a) (k : Divisibility.unit integer_ring b) :
  Divisibility.unit integer_ring (a ⊗ b).
Proof.
  exists (h.1 ⊗ k.1). change (of_nat 1 = (a ⊗ b) ⊗ (h.1 ⊗ k.1)).
  lhs ((a ⊗ h.1) ⊗ (b ⊗ k.1)).
  - exact ((integer_mul_one (of_nat 1))⁻¹ · ap (λ z ↦ z ⊗ (of_nat 1)) h.2 · ap (integer_mul (a ⊗ h.1)) k.2)%_eq.
  - ring_identity.
Defined.

Definition factorization_unit (x : Integer) (u : Divisibility.unit integer_ring x) : Factorization integer_ring x :=
  @Factorization.literal integer_ring x
    {| coefficient := x;
       invertible := u;
       factors := empty;
       irreducibles := One.pt;
       evaluates := (integer_mul_one x)⁻¹%_eq |}.

Definition factorization_single (p : Integer) (h : irreducible integer_ring p) : Factorization integer_ring p :=
  @Factorization.literal integer_ring p
    {| coefficient := (of_nat 1);
       invertible := (one_unit _);
       factors := (cons p empty);
       irreducibles := (h,One.pt);
       evaluates := (one_mul _ · integer_mul_one p)⁻¹%_eq |}.

Definition factorization_product (x y : Integer)
  (f : Factorization integer_ring x) (g : Factorization integer_ring y) : Factorization integer_ring (x ⊗ y).
Proof.
  pose (u := Factorization.coefficient f). pose (v := Factorization.coefficient g).
  pose (xs := Factorization.factors f). pose (ys := Factorization.factors g).
  refine '(@Factorization.literal integer_ring (x ⊗ y)
    {| coefficient := (u ⊗ v);
       invertible := (unit_product u v (Factorization.invertible f) (Factorization.invertible g));
       factors := (append_factors xs ys);
       irreducibles := (all_append _ xs ys (Factorization.irreducibles f) (Factorization.irreducibles g));
       evaluates := _ |}).
  refine '(ap (λ z ↦ z ⊗ y) (Factorization.evaluates f) ·
    ap (integer_mul (u ⊗ Algebra.Factorization.product integer_ring xs)) (Factorization.evaluates g) · _)%_eq.
  change ((u ⊗ Algebra.Factorization.product integer_ring xs) ⊗ (v ⊗ Algebra.Factorization.product integer_ring ys) =
    (u ⊗ v) ⊗ Algebra.Factorization.product integer_ring (append_factors xs ys)).
  rewrite (product_append integer_ring xs ys). ring_identity.
Defined.

Local Definition proper_splitting (n : N) := below (λ a ↦ below (λ b ↦ n=a*b) n) n.
Local Definition decide_splitting (n : N) : Sum (proper_splitting n) (proper_splitting n → Zero) :=
  bounded_search _ (λ a ↦ bounded_search _ (λ b ↦ nat_eq_dec n (a*b)) n) n.

Local Definition proper_factor_bound : ∏ a b : N,
  ((a*b=0) → Zero) → ((b=1) → Zero) → nat_lt a (a*b).
Proof.
  intros [|a] [|[|b]] nz nu.
  - exact (initial_to _ (nz (refl _))).
  - exact (initial_to _ (nz (refl _))).
  - exact (initial_to _ (nz (refl _))).
  - exact (initial_to _ (nz (mul_zero (Nat.succ a)))).
  - exact (initial_to _ (nu (refl _))).
  - exists (b+a*(Nat.succ b)). exact ((add_succ (Nat.succ a) (b+a*(Nat.succ b)))⁻¹ · (mul_succ (Nat.succ a) (Nat.succ b))⁻¹)%_eq.
Defined.

Local Definition irreducible_without_splitting (n : N) (nz : (n=0) → Zero)
  (nu : (n=1) → Zero) (none : proper_splitting n → Zero) : irreducible integer_ring (of_nat n).
Proof.
  pose (unit_at_one := unit_of_abs_one).
  apply Sig.pair.
  - intro h. exact (nz (of_nat_injective n 0 h)).
  - apply Sig.pair.
    + intro h. exact (nu ((abs_nat n)⁻¹ · integer_unit_abs _ h)%_eq).
    + intros a b e. elim (nat_eq_dec (absolute a) 1) using Sum.Sum_rect.
      * intro p. exact (Sum.inl (unit_at_one a p)).
      * intro ha. elim (nat_eq_dec (absolute b) 1) using Sum.Sum_rect.
        -- intro p. exact (Sum.inr (unit_at_one b p)).
        -- intro hb. pose (p := ((abs_nat n)⁻¹ · ap absolute e · abs_mul a b)%_eq).
           pose (q := (p · mul_comm (absolute a) (absolute b))%_eq).
           apply (initial_to _). apply none. exists (absolute a). apply Sig.pair.
           ++ exact (transport (nat_lt (absolute a)) p⁻¹%_eq
                (proper_factor_bound _ _ (λ z ↦ nz (p · z)%_eq) hb)).
           ++ exists (absolute b). apply Sig.pair.
              ** exact (transport (nat_lt (absolute b)) q⁻¹%_eq
                   (proper_factor_bound _ _ (λ z ↦ nz (q · z)%_eq) ha)).
              ** exact p.
Defined.

Definition factorize_natural : ∏ n : N, ((n=0) → Zero) → Factorization integer_ring (of_nat n).
Proof.
  refine '(nat_strong_induction (λ n ↦ ((n=0) → Zero) → Factorization integer_ring (of_nat n)) _).
  intros n smaller nz.
  elim (nat_eq_dec n 1) using Sum.Sum_rect.
  - intro p. exact (transport (λ k ↦ Factorization integer_ring (of_nat k)) p⁻¹%_eq
      (factorization_unit (of_nat 1) (one_unit _))).
  - intro nu. elim (decide_splitting n) using Sum.Sum_rect.
    + intros [a [ha [b [hb p]]]].
      assert (za : (a=0) → Zero).
      { intro e. exact (nz (p · ap (λ k ↦ k*b) e)%_eq). }
      assert (zb : (b=0) → Zero).
      { intro e. exact (nz (p · ap (nat_mul a) e · mul_zero a)%_eq). }
      exact (transport (Factorization integer_ring) (ap of_nat p · of_nat_mul a b)⁻¹%_eq
        (factorization_product _ _ (smaller a ha za) (smaller b hb zb))).
    + intro h. exact (factorization_single _ (irreducible_without_splitting n nz nu h)).
Defined.

Local Definition negate_factorization (x : Integer) (f : Factorization integer_ring x) :
  Factorization integer_ring (integer_neg x).
Proof.
  pose (u := Factorization.coefficient f). pose (h := Factorization.invertible f).
  refine '(@Factorization.literal integer_ring (integer_neg x)
    {| coefficient := (integer_neg u);
       invertible := _;
       factors := (Factorization.factors f);
       irreducibles := (Factorization.irreducibles f);
       evaluates := (ap integer_neg (Factorization.evaluates f) · (neg_mul _ _)⁻¹)%_eq |}).
  exists (integer_neg h.1). change (of_nat 1=integer_neg u ⊗ integer_neg h.1).
  rewrite (neg_mul u (integer_neg h.1)). rewrite (mul_neg u h.1). rewrite (neg_neg (u ⊗ h.1)).
  exact h.2.
Defined.

(** @math [4.2.10] Factor a nonzero integer into a unit and irreducibles. *)
Definition integer_factorization : ∏ z : Integer, ((z=of_nat 0) → Zero) → Factorization integer_ring z.
Proof.
  pose (factor := factorize_natural).
  refine '(integer_sign_cases (λ z ↦ ((z=of_nat 0) → Zero) → Factorization integer_ring z) _ _).
  - intros n nz. exact (factor n (λ p ↦ nz (ap of_nat p))).
  - intros n nz.
    assert (neg_zero : integer_neg (of_nat 0)=of_nat 0).
    { exact ((zero_add _)⁻¹ · integer_add_neg (of_nat 0))%_eq. }
    pose (h := factor n (λ p ↦ nz (ap (λ k ↦ integer_neg (of_nat k)) p · neg_zero)%_eq)).
    exact (negate_factorization (of_nat n) h).
Defined.

(** Uniqueness. Given an occurrence of p on the left, find an associate
    on the right, move its unit into the coefficient, and cancel p. *)

Local Definition find_associate (p : Integer) (hp : irreducible integer_ring p) :
  ∏ ys, all_factors (irreducible integer_ring) ys → p ∣ Algebra.Factorization.product integer_ring ys →
    ∑ q zs, Removal q ys zs × associated integer_ring q p.
Proof.
  refine '(Factors_rect Integer (λ ys ↦ all_factors (irreducible integer_ring) ys →
    p ∣ Algebra.Factorization.product integer_ring ys → ∑ q zs, Removal q ys zs × associated integer_ring q p) _ _).
  - intros _ h. exact (initial_to _ (hp.2.1 h)).
  - intros y ys ih hs h. elim (euclid_lemma p hp y (Algebra.Factorization.product integer_ring ys) h) using Sum.Sum_rect.
    + intros [k eqn]. elim (hs.1.2.2 p k eqn) using Sum.Sum_rect.
      * intro u. exact (initial_to _ (hp.2.1 u)).
      * intro u. exists y. exists ys. apply Sig.pair. exact (remove_head ys).
        exists k. exact (u,(eqn · integer_mul_comm p k)%_eq).
    + intro k. elim (ih hs.2 k) using Sig.Sig_rect. intros q [zs [d hq]].
      exists q. exists (cons y zs). exact (remove_later y d,hq).
Defined.

Local Definition match_products : ∏ xs ys, all_factors (irreducible integer_ring) xs →
  all_factors (irreducible integer_ring) ys → ∏ u v, Divisibility.unit integer_ring u → Divisibility.unit integer_ring v →
  u ⊗ Algebra.Factorization.product integer_ring xs = v ⊗ Algebra.Factorization.product integer_ring ys → Matching (associated integer_ring) xs ys.
Proof.
  refine '(Factors_rect Integer (λ xs ↦ ∏ ys, all_factors (irreducible integer_ring) xs →
    all_factors (irreducible integer_ring) ys → ∏ u v, Divisibility.unit integer_ring u → Divisibility.unit integer_ring v →
    u ⊗ Algebra.Factorization.product integer_ring xs = v ⊗ Algebra.Factorization.product integer_ring ys → Matching (associated integer_ring) xs ys) _ _).
  - intros [|q qs] _ hs u v hu hv e.
    + exact match_empty.
    + assert (d : q ∣ u).
      { exists (v ⊗ Algebra.Factorization.product integer_ring qs).
        refine '((integer_mul_one u)⁻¹ · e · _)%_eq.
        change (v ⊗ (q ⊗ Algebra.Factorization.product integer_ring qs) = q ⊗ (v ⊗ Algebra.Factorization.product integer_ring qs)).
        exact (integer_mul_swap _ _ _). }
      exact (initial_to _ (hs.1.2.1 (divides_trans integer_ring q u (of_nat 1) d hu))).
  - intros p xs ih ys hs ht u v hu hv e.
    assert (d : p ∣ (v ⊗ Algebra.Factorization.product integer_ring ys)).
    { exists (u ⊗ Algebra.Factorization.product integer_ring xs). refine '(e⁻¹ · _)%_eq.
      change (u ⊗ (p ⊗ Algebra.Factorization.product integer_ring xs) = p ⊗ (u ⊗ Algebra.Factorization.product integer_ring xs)).
      exact (integer_mul_swap _ _ _). }
    elim (euclid_lemma p hs.1 v (Algebra.Factorization.product integer_ring ys) d) using Sum.Sum_rect.
    + intro k. exact (initial_to _ (hs.1.2.1 (divides_trans integer_ring p v (of_nat 1) k hv))).
    + intro k. elim (find_associate p hs.1 ys ht k) using Sig.Sig_rect.
      intros q [zs [rem assoc]].
      refine '(match_cons (associate_symmetric integer_ring q p assoc) rem
        (ih zs hs.2 (all_remove _ rem ht) u (v ⊗ assoc.1) hu (unit_product _ _ hv assoc.2.1) _)).
      apply (integer_cancel p hs.1.1).
      refine '(integer_mul_swap p u _ · e · ap (integer_mul v) (removal_product integer_ring rem) ·
        ap (λ z ↦ v ⊗ (z ⊗ Algebra.Factorization.product integer_ring zs)) assoc.2.2 · _)%_eq.
      change (v ⊗ ((assoc.1 ⊗ p) ⊗ Algebra.Factorization.product integer_ring zs) =
        p ⊗ ((v ⊗ assoc.1) ⊗ Algebra.Factorization.product integer_ring zs)). ring_identity.
Defined.

Definition integer_factorization_unique (x : Integer) (f g : Factorization integer_ring x) :
  Matching (associated integer_ring) (Factorization.factors f) (Factorization.factors g) :=
  match_products _ _ (Factorization.irreducibles f) (Factorization.irreducibles g)
    _ _ (Factorization.invertible f) (Factorization.invertible g)
    ((Factorization.evaluates f)⁻¹ · Factorization.evaluates g)%_eq.

(** @math [4.2.20] Match the factor indices, allowing associates. *)
Theorem integer_factorization_permutation (z : Integer) (f g : Factorization integer_ring z) :
  (factor_count (Factorization.factors f) = factor_count (Factorization.factors g)) ×
  IndexMatching (associated integer_ring) (Factorization.factors f) (Factorization.factors g).
Proof. pose (m := integer_factorization_unique z f g). exact (matching_count m,matching_bijection m). Defined.

Definition abs_product (xs : Factors Integer) :
  absolute (Algebra.Factorization.product integer_ring xs) = natural_product (map_factors absolute xs).
Proof. elim xs using (Factors_rect Integer). exact (abs_nat 1).
  intros a ts ih. exact (abs_mul a (Algebra.Factorization.product integer_ring ts) · ap (nat_mul (absolute a)) ih)%_eq.
  Specialize Proof Universes 2000000.
Defined.
Definition of_nat_product (xs : Factors N) :
  of_nat (natural_product xs) = Algebra.Factorization.product integer_ring (map_factors of_nat xs).
Proof. elim xs using (Factors_rect N). exact (refl _).
  intros a ts ih. exact (of_nat_mul a (natural_product ts) · ap (integer_mul (of_nat a)) ih)%_eq. Defined.

Definition NumericalFactorization (n : N) :=
  ∑ xs : Factors N, all_factors natural_prime xs × (n=natural_product xs).

(** @math [4.2.30] Pass to positive factors by absolute value. *)
Definition normalize_factorization (n : N) (f : Factorization integer_ring (of_nat n)) : NumericalFactorization n.
Proof.
  pose (xs := Factorization.factors f). pose (u := Factorization.coefficient f).
  exists (map_factors absolute xs). apply Sig.pair.
  - exact (all_map absolute _ _ abs_irreducible_prime xs (Factorization.irreducibles f)).
  - exact ((abs_nat n)⁻¹ · ap absolute (Factorization.evaluates f) · abs_mul u (Algebra.Factorization.product integer_ring xs) ·
      ap (λ t ↦ t * absolute (Algebra.Factorization.product integer_ring xs)) (integer_unit_abs u (Factorization.invertible f)) ·
      add_zero _ · abs_product xs)%_eq.
  Specialize Proof Universes 2000000.
Defined.
Definition embed_factorization (n : N) (f : NumericalFactorization n) : Factorization integer_ring (of_nat n) :=
  @Factorization.literal integer_ring (of_nat n)
    {| coefficient := (of_nat 1);
       invertible := (one_unit _);
       factors := (map_factors of_nat f.1);
       irreducibles := (all_map of_nat _ _ natural_prime_irreducible f.1 f.2.1);
       evaluates := (ap of_nat f.2.2 · of_nat_product f.1 · (one_mul _)⁻¹)%_eq |}.

Local Definition abs_of_nat_list (xs : Factors N) : map_factors absolute (map_factors of_nat xs) = xs.
Proof.
  elim xs using (Factors_rect N). exact (refl _).
  intros a ts ih. exact (ap (λ z ↦ cons z (map_factors absolute (map_factors of_nat ts))) (abs_nat a) ·
    ap (cons a) ih)%_eq.
Defined.

Definition NumericalUniqueness (n : N) := ∏ f g : NumericalFactorization n,
  PropTrunc ((factor_count f.1 = factor_count g.1) × IndexMatching (@eq N) f.1 g.1).
