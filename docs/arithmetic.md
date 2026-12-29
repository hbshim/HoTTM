# Signed integers and polynomials in one variable

[Number systems and their universal properties](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md)

The experimental arithmetic modules compute with signed integers and canonical coefficient lists. Start with the polynomial import for calculations in $\mathbb Z[X]$. The following blocks compile in order as one Rocq client.

```rocq
From HoTTM.Mathematics.Arithmetic Require Import Polynomials.
Local Open Scope polynomial_scope.

Definition f : ℤ[X] := (X + 2) * (X - 3).
Example expansion : f = ⟦-6; -1; 1⟧ := refl _.
Example linear_term : coeff f 1 = (-1)%Z := refl _.
Example at_four : eval f 4 = 6%Z := refl _.
```

Read the coefficients from the constant term up. The expansion is $-6-X+X^2$. The coefficient at every index above two is zero. Evaluation uses Horner's rule, so the last line computes $-6 + 4(-1 + 4)$.

## Choosing an import

For the whole interface use `From HoTTM.Mathematics Require Import Arithmetic.` For one part, use the indicated module after `From HoTTM.Mathematics.Arithmetic Require Import`.

| Module | What it supplies | Direct dependencies |
| --- | --- | --- |
| [Integers](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Integers.v) | Signed ℤ, magnitude, arithmetic and literals | Foundation |
| [Polynomials](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Polynomials.v) | ℤ[X], `X`, `coeff`, `eval`, induction and coefficient laws | Integers |
| [Division](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Division.v) | Executable `Division.divmod` | Integers |
| [IntegerComparison](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/IntegerComparison.v) | `Comparison.equivalence`, `SignedRing.ring` and `SignedRing.domain` | Integers and [formal differences](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v) |
| [EuclideanDomain](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/EuclideanDomain.v) | Correctness, `integer_euclidean_domain` and `FormalDivision.division` | Division and IntegerComparison |
| [Bezout](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/Bezout.v) | `SignedBezout.bezout` and `SignedBezout.greatest` | IntegerComparison |

The [combined import](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic.v) leaves the older names in `FormalDifferences`. Import that module explicitly for its short names. Its `Integer` is the set quotient of pairs of naturals. The signed type is `ℤ`, also written `Integer.Integer`. Use `Comparison.value` and `Comparison.normalize` to pass between them.

## Scopes and coefficients

`Local Open Scope polynomial_scope.` makes the outer arithmetic polynomial arithmetic. For a single expression use `%poly`. Use `%Z` for a signed subexpression and `%nat` for a natural one. The coercions are `Integer.of_nat` followed by `Polynomial.constant`. Exponents and indices take natural numbers even in polynomial scope.

```rocq
Definition mixed (n : ℕ) (z : ℤ) (p : ℤ[X]) : ℤ[X] :=
  p * (X + n) - z * X ^ n + n.
Example mixed_at_X : mixed 2 (-3) X = ⟦2; 2; 4⟧ := refl _.
Example padding (a b : ℤ) : ⟦a; b; 0; 0⟧ = ⟦a; b⟧ := refl _.
Example gap : 1 - X ^ 3 = ⟦1; 0; 0; -1⟧ := refl _.
Example group_sum (n : ℕ) (z : ℤ) :
  X + (n + z)%Z = X + (n + z)%poly :=
  ap (Polynomial.add X) (Polynomial.constant_add n z).
```

The two groupings in `group_sum` agree by preservation of addition. With variables, the two additions need not reduce to the same term. The analogous laws for constants cover negation, subtraction, multiplication and powers.

Each nonzero integer stores a sign and the predecessor of its magnitude. Zero has its own constructor. The [numeral bridge](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Infra/RocqNumberBridge.v) reads unsigned decimal and hexadecimal digits for either sign. For example, `(-0xF)%Z` displays as `(-15)%Z`, and `(-0)%Z` reduces to zero. Only constant polynomials print as numerals. The last stored coefficient of every other polynomial is nonzero. Zeros at lower indices keep their positions.

## Induction and equality

`Polynomial.cons a p` forms $a+Xp$. The induction rule `Polynomial.rect` needs a base case at zero and a step from $P(p)$ to $P(a+Xp)$. The presentation `Polynomial.cons 0 0` reduces to zero, so a fold satisfying its step equation on every presentation must have `step 0 base = base`. This is the hypothesis of `Polynomial.fold_cons`.

```rocq
Example zero_tail (p : ℤ[X]) : Polynomial.tail (Polynomial.cons 0 p) = p :=
  Polynomial.tail_cons 0 p.

Example cancel (p : ℤ[X]) : p - p = 0.
Proof.
  apply Polynomial.ext. intro n.
  rewrite (Polynomial.coeff_sub p p n), (Polynomial.coeff_zero n).
  exact (Integer.sub_self (coeff p n)).
Defined.
```

`Polynomial.ext` proves formal equality from equality of every coefficient. The converse is the first map of `Polynomial.eq_iff_coeff`. Multiplication uses $(a+Xp)q=aq+X(pq)$. The base and successor equations for its coefficients are `Polynomial.coeff_mul_zero` and `Polynomial.coeff_mul_succ`.

## Euclidean division

For division alone, start a fresh file with this import. Neither it nor the polynomial import loads formal differences.

```rocq
From HoTTM.Mathematics.Arithmetic Require Import Division.
Local Open Scope nat_scope.
Local Open Scope integer_scope.

Example negative_dividend :
  Division.divmod (-17) 5 (Division.signed_nonzero _) = (-4, 3%nat) := refl _.
Example negative_divisor :
  Division.divmod (-17) (-5) (Division.signed_nonzero _) = (4, 3%nat) := refl _.
```

For $b\ne0$, the result $(q,r)$ has type `ℤ × ℕ` and satisfies $a=bq+r$ with $r<|b|$. For a variable divisor, supply a proof of `b = 0 → Zero`. For a nonzero literal, `Division.signed_nonzero _` uses its sign constructor. The counter for a positive divisor $d+1$ keeps both $r$ and its complement $d-r$. On the negative dividend $-(n+1)$ it counts through $n$, negates the successor of the quotient and returns the complement. This also handles exact multiples.

```rocq
From HoTTM.Mathematics.Arithmetic Require Import EuclideanDomain Bezout.
Local Open Scope integer_scope.

Example certified (a b : ℤ) (h : b = 0 → Zero) :
  let w := Division.divmod a b h in
  (a = b * w.1 + w.2) × nat_lt w.2 (Integer.magnitude b) :=
  Euclidean.divmod_valid a b h.
```

`Euclidean.natural_agreement` compares the result on naturals with the earlier natural division. The Euclidean domain uses magnitude as its measure. Its division field embeds the natural remainder in ℤ and supplies the strict measure bound.

## Transferring arithmetic in both directions

For the [formal differences](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Arithmetic/FormalDifferences.v), `(a ⊕ b ⊗ c)%diff` uses `integer_add` and `integer_mul`. Open `formal_difference_scope` locally for a sequence of these calculations. Divisibility `∣` is local to the factorization proof. The finite group proofs use `⋆` locally in `fermat_group_scope`. The field calculations use `0`, `1`, `⊞` and `⊠` in `fermat_ring_scope`. The latter interpretations depend on the chosen group or ring and expire with their sections.

The equivalence sends a signed integer to a formal difference and normalizes a difference on the way back. The following division uses two unreduced differences, $9-26$ and $8-3$.

```rocq
Import FormalDifferences.
Local Open Scope nat_scope.
Local Open Scope integer_scope.

Definition five_nonzero (h : difference 8 3 = of_nat 0) : Zero :=
  @succ_ne_zero 4 (ap absolute h).
Definition answer := FormalDivision.division (difference 9 26) (difference 8 3) five_nonzero.
Example quotient_and_remainder :
  ((Comparison.normalize answer.1, answer.2.1) : ℤ × ℕ) = (-4, 3%nat) := refl _.

Definition d := SignedBezout.bezout (-7) 3.
Example bezout_identity : 1 = (-7) * (-1) + 3 * (-2) := BezoutGCD.identity d.
```

The gcd and its two coefficients retain the sign convention of `integer_bezout`. The record also contains divisibility witnesses. `SignedBezout.greatest` turns a pair of common-divisor witnesses into a witness that the same divisor divides the gcd.

| Result | Choice and reason |
| --- | --- |
| Ring laws and cancellation | Trocq transfers commutativity, associativity, distributivity and cancellation from formal differences. Each law shares the operation graphs. Cancellation transports the equality in the nonzero premise in the reverse direction. |
| Zero, inverse, unit and nontriviality | Direct computations and short compatibility paths suffice. They avoid extra registrations and keep the elementary arithmetic independent. |
| Magnitude of a product | Rewriting along the comparison paths checked faster than registering another graph for natural multiplication. |
| Division | The signed counter computes directly. In the other direction Trocq normalizes the inputs and transfers the nonzero premise. A dependent result map embeds the quotient, keeps the remainder and supplies the older equation and bound. |
| Bézout and greatestness | Trocq's maps for dependent pairs and equality normalize the cofactors and carry the identity back without costly rewriting inside the older arithmetic. The forward divisibility proof is a direct application of multiplication compatibility. |

The [combined client](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Tests/Integration/ArithmeticClient.v) checks the public names, local scopes and polynomial induction. The [transfer client](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Tests/Integration/ArithmeticTransfer.v) checks these projections on variable inputs, and the [division client](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Tests/Integration/SignedDivision.v) checks the domain and concrete witnesses. The [polynomial client](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Tests/Integration/IntegerPolynomials.v) exercises the coercions, printer and formal equality.

Inside `nix develop`, `make -j8 all integration` compiles the guide, the clients and the [generated examples](https://github.com/hbshim/HoTTM/blob/main/Tests/Integration/arithmetic-cases.py). The same command checks [print/read round trips and assumptions](https://github.com/hbshim/HoTTM/blob/main/Tests/Integration/check-arithmetic.py). Run `make -j8 check-kernel` for the recursive kernel check.
