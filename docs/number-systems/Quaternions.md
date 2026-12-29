# Why the order of quaternion products matters

Write a quaternion as $a+bj$ with complex coefficients on the left. The rule $jc=\bar c j$ says exactly where multiplication ceases to commute. Expanding a product and using $j^2=-1$ gives
$$
(a+bj)(c+dj)=(ac-b\bar d)+(ad+b\bar c)j.
$$
In particular $ij=k$, while $ji=\bar i j=-k$. These identities already hold over an arbitrary commutative base ring. The assertion that the two products *differ* needs more. For instance, the signs coincide in characteristic two.

## Which statements need order?

```rocq
From HoTTM.Mathematics.Algebra Require Import Quaternions.
Import Hamilton.
Section Products.
  Context (R : CommutativeRing).
  Example forward : mul R (i R) (j R) = k R := ij R.
  Example backward : mul R (j R) (i R) = neg R (k R) := ji R.
  Example reverse (x y : Quaternion.Quaternion R) :
    conjugate R (mul R x y) = mul R (conjugate R y) (conjugate R x) :=
    conjugate_mul R x y.
  Check norm_mul R.
  Context (P : PositiveCone R) (L : LinearOrderStructure P).
  Example different : mul R (i R) (j R) = mul R (j R) (i R) → Zero :=
    noncommutative R P.
End Products.
```

To follow the proof of `Hamilton.noncommutative`, suppose the two products were equal. Project onto the second complex coefficient and then its imaginary coordinate. This forces $1=-1$ in the ordered base. The comparison uses the order laws only after reducing the problem to a scalar statement.

## Two proofs of inversion

Conjugation sends $a+bj$ to $\bar a-bj$. Let $N(x)=N_{\mathbb C}(a)+N_{\mathbb C}(b)$ be the squared norm. Both $x\bar x$ and $\bar x x$ are the central scalar $N(x)$. In the product $xy\overline{xy}=xy\bar y\bar x$ the middle two factors collapse first. Only that scalar is moved past $x$ to prove multiplicativity.

```rocq
Section Division.
  Context (R : CommutativeRing) (P : PositiveCone R)
          (L : LinearOrderStructure P) (K : FieldStructure R).
  Context (x : Quaternion.Quaternion R) (h : unequal x (zero R)).
  Definition y := inverse R P L K x h.
  Example right_product : mul R x y = one R := inverse_right R P L K x h.
  Example left_product : mul R y x = one R := inverse_left R P L K x h.
End Division.
Print Assumptions Hamilton.inverse_left.
Print Assumptions Hamilton.noncommutative.
```

Definiteness makes $N(x)$ nonzero whenever $x$ is nonzero. Thus $y=\bar x N(x)^{-1}$ exists over the indicated field. The two products have separate proofs. The ordering of the factors matters even though the final answers coincide. The construction works with a supplied ordered field. It does not equip a particular real carrier with field operations.

[Complex arithmetic](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Complex.md) · [Hamilton declarations](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Modules/Quaternions.md) · [Specialization to cuts](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Field.md#instantiating-the-two-algebras) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
