# Computing with integers

There are two useful ways to answer a question about an integer. Case analysis on a sign and magnitude makes division executable. Representing the same integer as a formal difference lets one reuse results proved before the signed representation was introduced.

## Where to start an induction

On naturals, some recursive equations compute on the first input. To prove the corresponding rule on the second input, make the first input the induction variable. In the successor step, congruence of the successor function lifts the induction hypothesis.

```rocq
From HoTTM.Mathematics.Arithmetic Require Import NaturalArithmetic.
Local Open Scope nat_scope.
Example right_zero (n : ℕ) : n + 0 = n.
Proof.
  elim n.
  - exact (refl _).
  - intros k ih. exact (ap Nat.succ ih).
Defined.
Check add_succ.
Check add_comm.
Check add_assoc.
```

The reusable import is `NaturalArithmetic`. This is sufficient for arguments that regroup finite sums or shift an index in a sequence. Unique factorization would add an unnecessary dependency.

## Which quotient?

```rocq
From HoTTM.Mathematics.Arithmetic Require Import Division.
Import Division.
Local Open Scope integer_scope.
Example neg_pos : divmod (-17) 5 (signed_nonzero _) = (-4, 3%nat) := refl _.
Example neg_neg : divmod (-17) (-5) (signed_nonzero _) = (4, 3%nat) := refl _.
Example exact_neg : divmod (-15) 5 (signed_nonzero _) = (-3, 0%nat) := refl _.
Example verify : -17 = 5 * (-4) + 3 := refl _.
```

The remainder belongs to $\mathbb N$ and satisfies $0\le r<|b|$. Dividing $17$ by $5$ gives $(3,2)$. For $-17$ the provisional remainder $-2$ falls outside the interval. Add $5$ to it and subtract one from the quotient. When the original remainder vanishes, this correction would produce a remainder equal to the modulus, so the exact case is separate. Negating the divisor only changes the sign of the quotient. A variable divisor needs a proof that it differs from zero.

## Comparing presentations

```rocq
From HoTTM.Mathematics.Arithmetic Require Import EuclideanDomain.
Local Open Scope integer_scope.
Example certified (a b : ℤ) (h : b = 0%Z → Zero) :
  let w := Division.divmod a b h in
  (a = b * w.1 + w.2) × nat_lt w.2 (Integer.magnitude b) :=
  Euclidean.divmod_valid a b h.
```

Here `w.1` is signed and `w.2` is natural. In the equation the latter enters through the natural-to-integer coercion. In the bound it stays natural. The concrete calculation above is judgmental. This theorem certifies its two specifications for variable inputs.

For formal differences, a pair $(a,b)$ represents $a-b$. Equality compares $a+d$ with $c+b$ for a second pair $(c,d)$. Normalizing removes the common part and retains the sign. To transfer division one must transport the nonzero premise, the quotient, and the proof of the equation. The natural remainder can be retained. Work through the [Bézout and division client](https://github.com/hbshim/HoTTM/blob/main/docs/arithmetic.md#transferring-arithmetic-in-both-directions) to see why this is a dependent transfer.

For polynomials, start with the [coefficient and evaluation examples](https://github.com/hbshim/HoTTM/blob/main/docs/arithmetic.md). A degree issue has a simple cause. Appending a zero leading coefficient leaves the same polynomial. The fold law therefore has a compatibility premise. The guide checks the boundary case and an extensional proof of cancellation.

[Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md) · [From integers to rationals](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Rationals.md)
