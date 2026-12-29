# Prime factors and finite fields

Two theorems about integers use very different arguments. For unique factorization, follow divisibility and units. For Fermat's theorem, pass to a finite field. Both developments take formal differences as the integer model. Translating a signed value into that model is a separate step.

## Moving from a theorem to its ingredients

| Former import | What the client needs | Module under `HoTTM.Mathematics` |
| --- | --- | --- |
| `FundamentalTheoremOfArithmetic` | Laws of addition, multiplication and comparison | `Arithmetic.NaturalArithmetic` |
| Same | Differences, division and Bézout | `Arithmetic.FormalDifferences`, `Arithmetic.FormalDivision`, `Arithmetic.FormalBezout` |
| Same | Associates, matching of factors, UFD | `Algebra.Divisibility`, `Algebra.Factorization`, `Arithmetic.IntegerFactorization` |
| Same | Numerical conclusions | `NumberTheory.FundamentalTheoremOfArithmetic` |
| `FermatLittleTheorem` | Decisions, finite enumeration and words | `Decisions`, `FiniteTypes`, `BinaryWords` |
| Same | Groups and element orders | `Algebra.Groups`, `Algebra.FiniteGroups` |
| Same | Fields and counting units | `Algebra.Fields`, `Algebra.FiniteFields` |
| Same | Residues and prime moduli | `Arithmetic.Residues`, `Arithmetic.PrimeResidues` |
| Same | Euler, Fermat and congruence examples | `NumberTheory.FermatLittleTheorem` |

For individual moves consult the [declaration migration table](https://github.com/hbshim/HoTTM/blob/main/docs/declaration-renames.tsv). Prefer the smallest import containing the result. The two final modules make useful downstream tests.

## What does uniqueness assert?

```rocq
From HoTTM.Mathematics.NumberTheory Require Import FundamentalTheoremOfArithmetic.
About integers_are_a_unique_factorization_domain.
About numerical_factorization_from_ufd.
About fundamental_theorem_of_arithmetic.
Example factors (n : ℕ) (gt : nat_lt 1 n) :
  PropTrunc (NumericalFactorization n) × NumericalUniqueness n :=
  fundamental_theorem_of_arithmetic n gt.
```

The domain proof handles factors up to associates. Passing to absolute values removes the sign of each factor. Given two numerical factorizations, embed them in the integers, use uniqueness there, and apply absolute value to the matching. Transport along `IntegerFactorization.abs_of_nat_list` recovers the two original lists. Counting and matching their positions retains multiplicities even when a prime occurs more than once.

The first projection of `factors n gt` is truncated. It suffices for proving a proposition by assuming a factorization temporarily. It does not select a list that a program can sort or print. The second projection compares supplied factorizations. The strict hypothesis $1<n$ excludes zero and the unit.

## Why two versions of Fermat?

```rocq
From HoTTM.Mathematics.NumberTheory Require Import FermatLittleTheorem.
About euler_theorem.
About totient_prime.
About fermat_little_nondivisible.
Example all_residues (p : ℕ) (pr : natural_prime p) (a : Integer) :
  modular_congruence p (ring_power integer_ring a p) a :=
  fermat_little_theorem p pr a.
About square_and_cube_mod_seven.
```

Euler's theorem starts with coprimality. The residue class is then a unit, and raising a unit to the cardinality of the unit group yields one. For a prime $p$ the unit group has $p-1$ elements. Thus $a^{p-1}\equiv1\bmod p$ requires the nondivisibility premise of `fermat_little_nondivisible`. At the zero class this conclusion would be false.

The statement $a^p\equiv a\bmod p$ includes zero. The proof in `fermat_little_theorem` uses the finite-field power law, transports along preservation of powers under reduction, and applies the forward direction of `residue_effective` to recover a congruence of integers. No cancellation by $a$ is needed. When a later proof demands divisibility rather than a congruence, inspect `euler_divisibility` and its modulus hypothesis before choosing the statement.

[Signed and formal integers](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Integers.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
