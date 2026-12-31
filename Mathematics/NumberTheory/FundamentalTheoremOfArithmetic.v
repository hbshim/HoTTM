From HoTTM.Mathematics Require Export Arithmetic.IntegerFactorization.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.
Local Open Scope formal_difference_scope.

Local Opaque integer_add integer_mul integer_neg of_nat absolute.

Theorem integers_are_a_unique_factorization_domain : UniqueFactorizationDomainStructure integer_ring.
Proof.
  exact (@UniqueFactorizationDomainStructure.literal integer_ring
    {| domain := integer_domain;
       existence := (λ x nz ↦ ptr (integer_factorization x nz));
       uniqueness := (λ x _ f g ↦ ptr (integer_factorization_unique x f g)) |}).
Defined.

(** The numerical theorem. Normalize each algebraic factor by taking its
    absolute value. Associated factors then become equal, and the unit
    contributes one. Conversely a numerical factorization embeds with
    coefficient one, so algebraic uniqueness compares any two of them. *)

Definition numerical_factorization_from_ufd (U : UniqueFactorizationDomainStructure integer_ring) (n : N)
  (gt : nat_lt 1 n) : PropTrunc (NumericalFactorization n) × NumericalUniqueness n.
Proof.
  pose (nz := λ p ↦ greater_one_nonzero gt (of_nat_injective n 0 p)).
  apply Sig.pair.
  - exact (PropTrunc_rec prop_trunc_is_prop (λ f ↦ ptr (normalize_factorization n f))
      (UniqueFactorizationDomainStructure.existence U (of_nat n) nz)).
  (* The two numerical factorizations can carry prime evidence at
     different levels. Instantiate the embedding once for each. *)
  - intros f g. refine '(PropTrunc_rec prop_trunc_is_prop _
      (UniqueFactorizationDomainStructure.uniqueness U (of_nat n) nz (embed_factorization n f) (embed_factorization n g))).
    intro m. pose (s := map_matching absolute absolute abs_associated m).
    pose (t := transport (λ xs ↦ Matching (@eq N) xs (map_factors absolute (map_factors of_nat g.1)))
      (IntegerFactorization.abs_of_nat_list f.1) s).
    pose (v := transport (Matching (@eq N) f.1) (IntegerFactorization.abs_of_nat_list g.1) t).
    exact (ptr (matching_count v,matching_bijection v)).
Defined.

(** @math [4.2.40] For $n>1$, mere existence of a prime factorization and uniqueness up to permutation. *)
Theorem fundamental_theorem_of_arithmetic (n : N) (gt : nat_lt 1 n) :
  PropTrunc (NumericalFactorization n) × NumericalUniqueness n.
Proof. exact (numerical_factorization_from_ufd integers_are_a_unique_factorization_domain n gt).
  Specialize Proof Universes 2000000.
Defined.

Theorem positive_integer_factorization (z : Integer) (gt : integer_lt (of_nat 1) z) :
  (z = of_nat (absolute z)) ×
  (PropTrunc (NumericalFactorization (absolute z)) × NumericalUniqueness (absolute z)).
Proof.
  pose (e := (gt.2 · (of_nat_add 1 (Nat.succ gt.1))⁻¹)%_eq).
  pose (p := (ap absolute e · abs_nat (Nat.succ (Nat.succ gt.1)))%_eq).
  apply Sig.pair.
  - exact (e · ap of_nat p⁻¹%_eq)%_eq.
  - apply fundamental_theorem_of_arithmetic.
    exact (transport (nat_lt 1) p⁻¹%_eq (gt.1,refl _)).
Defined.
