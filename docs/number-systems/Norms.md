# From squared norms to the triangle inequality

A squared norm is especially convenient for multiplication. For addition, however, $|x+y|^2\le |x|^2+|y|^2$ would already fail at $x=y=1$. The missing term is twice the scalar part of $x\bar y$. The [coordinate identities](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Modules/Polarization.md) isolate that term before any square roots are taken.

## Two algebras, one estimate

Over the Dedekind field write $N(x)$ for the squared norm and $\|x\|=\sqrt{N(x)}$. For complex numbers use the real coordinate. For a quaternion $a+bj$, use the real coordinate of $a$. In both cases the scalar component of $w$ is bounded above by $\|w\|$, since its square is one of the nonnegative summands of $N(w)$.

Set $w=x\bar y$. Multiplicativity and invariance under conjugation give
$$
\operatorname{Re}(x\bar y)\le\|x\bar y\|=\|x\|\,\|y\|.
$$
Consequently
$$
N(x+y)=N(x)+N(y)+2\operatorname{Re}(x\bar y)
 \le (\|x\|+\|y\|)^2.
$$
The right side is the square of a nonnegative real. Monotonicity of the square root and the [root of a square](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Roots.md) give the desired inequality. This works for quaternions because $x\bar y$ retains its order. No commutativity of the quaternion factors is needed.

```rocq
From HoTTM.Mathematics.Analysis Require Import Norms.
Local Notation R := RealRing.ring.
Example plane (x y : Complex.Complex R) :
  Dedekind.le (ComplexNorm.norm (ComplexNumbers.add R x y))
    (CutAddition.add (ComplexNorm.norm x) (ComplexNorm.norm y)) :=
  ComplexNorm.triangle x y.
Example space (x y : Quaternion.Quaternion R) :
  Dedekind.le (QuaternionNorm.norm (Hamilton.add R x y))
    (CutAddition.add (QuaternionNorm.norm x) (QuaternionNorm.norm y)) :=
  QuaternionNorm.triangle x y.
About ComplexNorm.product.
About QuaternionNorm.product.
About QuaternionNorm.definite.
Print Assumptions QuaternionNorm.triangle.
```

The two results are inequalities between cuts, so `Dedekind.le` can be used directly. The [metric chapter](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/metrics.md) restricts the complex norm to scalars to obtain real distance. This reuses its triangle inequality and brings in both the complex algebra and classical real arithmetic. A generic ball argument can instead import just `HoTTM.Mathematics.Topology.Metrics`.

Use `About` to inspect these signatures while reading. Rechecking the inferred type of the product law with `Check` can take much longer.

[Complex plane](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Complex.md) · [Quaternions](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Quaternions.md) · [Reading order](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/README.md)
