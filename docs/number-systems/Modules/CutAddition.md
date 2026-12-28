# CutAddition

[Adding two cuts](../Addition.md) · [Subject index](../Index.md) · [Source](../../../Mathematics/Analysis/CutAddition.v)

```text
Require Import HoTTM.Mathematics.Analysis.CutAddition.
```

## Definitions and results

### Ground.zero

[Line 17](../../../Mathematics/Analysis/CutAddition.v#L17) · definition

```text
ring
```

### Ground.one

[Line 18](../../../Mathematics/Analysis/CutAddition.v#L18) · definition

```text
ring
```

### Ground.weak

[Line 19](../../../Mathematics/Analysis/CutAddition.v#L19) · definition

```text
∏ {a b : Q}, a < b → a ≤ b
```

### Ground.chain

[Line 20](../../../Mathematics/Analysis/CutAddition.v#L20) · definition

```text
∏ {a b c : Q}, a ≤ b → b ≤ c → a ≤ c
```

### Ground.plus

[Line 21](../../../Mathematics/Analysis/CutAddition.v#L21) · definition

```text
∏ (x : Q) {a b : Q}, a < b → x + a < x + b
```

### Ground.swap

[Line 22](../../../Mathematics/Analysis/CutAddition.v#L22) · definition

```text
∏ a b : Q, a + b = b + a
```

### Ground.assoc

[Line 23](../../../Mathematics/Analysis/CutAddition.v#L23) · definition

```text
∏ a b c : Q, a + b + c = a + (b + c)
```

### Ground.cancel

[Line 24](../../../Mathematics/Analysis/CutAddition.v#L24) · definition

```text
∏ a : Q, a + - a = CommutativeRing.zero ring
```

### Ground.undo

[Line 25](../../../Mathematics/Analysis/CutAddition.v#L25) · definition

```text
∏ a b : Q, a + (- a + b) = b
```

### Ground.add_zero

[Line 26](../../../Mathematics/Analysis/CutAddition.v#L26) · definition

```text
∏ x : Q, x + Ground.zero = x
```

### Ground.zero_add

[Line 27](../../../Mathematics/Analysis/CutAddition.v#L27) · definition

```text
∏ x : Q, Ground.zero + x = x
```

### Ground.double

[Line 28](../../../Mathematics/Analysis/CutAddition.v#L28) · definition

```text
∏ a : Q, - - a = a
```

### Ground.right

[Line 29](../../../Mathematics/Analysis/CutAddition.v#L29) · definition

```text
∏ (x : Q) {a b : Q}, a < b → a + x < b + x
```

### Ground.sums

[Line 31](../../../Mathematics/Analysis/CutAddition.v#L31) · definition

```text
∏ {a b c d : Q}, a < b → c < d → a + c < b + d
```

### Ground.plus_le

[Line 33](../../../Mathematics/Analysis/CutAddition.v#L33) · definition

```text
∏ (x : Q) {a b : Q}, a ≤ b → x + a ≤ x + b
```

### Ground.right_le

[Line 37](../../../Mathematics/Analysis/CutAddition.v#L37) · definition

```text
∏ (x : Q) {a b : Q}, a ≤ b → a + x ≤ b + x
```

### Ground.sum_le

[Line 39](../../../Mathematics/Analysis/CutAddition.v#L39) · definition

```text
∏ {a b c d : Q}, a ≤ b → c ≤ d → a + c ≤ b + d
```

### Ground.subtract

[Line 41](../../../Mathematics/Analysis/CutAddition.v#L41) · definition

```text
∏ {a b c : Q}, a < b + c → - b + a < c
```

### Ground.opposite

[Line 43](../../../Mathematics/Analysis/CutAddition.v#L43) · definition

```text
∏ {a b : Q}, a < b → - b < - a
```

### CutAddition.cut

[Line 61](../../../Mathematics/Analysis/CutAddition.v#L61) · definition

```text
∏ F : Subset Q,
Dedekind.inhabited F
→ Dedekind.bounded F
  → Dedekind.downward F → Dedekind.rounded F → Dedekind.Real.Real
```

### CutAddition.lower_le

[Line 70](../../../Mathematics/Analysis/CutAddition.v#L70) · definition

```text
∏ (x : Dedekind.Real.Real) {p q : Q},
p ≤ q → Dedekind.Real.lower x q → Dedekind.Real.lower x p
```

### CutAddition.sum

[Line 75](../../../Mathematics/Analysis/CutAddition.v#L75) · definition

```text
Dedekind.Real.Real → Dedekind.Real.Real → Q → HProp
```

### CutAddition.intro_sum

[Line 77](../../../Mathematics/Analysis/CutAddition.v#L77) · definition

```text
∏ (x y : Dedekind.Real.Real) {a b q : Q},
Dedekind.Real.lower x a
→ Dedekind.Real.lower y b → q ≤ a + b → CutAddition.sum x y q
```

### CutAddition.zero

[Line 80](../../../Mathematics/Analysis/CutAddition.v#L80) · definition

```text
Dedekind.Real.Real
```

### CutAddition.one

[Line 81](../../../Mathematics/Analysis/CutAddition.v#L81) · definition

```text
Dedekind.Real.Real
```

### CutAddition.add

[Line 82](../../../Mathematics/Analysis/CutAddition.v#L82) · definition

```text
Dedekind.Real.Real → Dedekind.Real.Real → Dedekind.Real.Real
```

### CutAddition.add_comm

[Line 99](../../../Mathematics/Analysis/CutAddition.v#L99) · definition

```text
∏ x y : Dedekind.Real.Real, CutAddition.add x y = CutAddition.add y x
```

### CutAddition.add_assoc

[Line 106](../../../Mathematics/Analysis/CutAddition.v#L106) · definition

```text
∏ x y z : Dedekind.Real.Real,
CutAddition.add (CutAddition.add x y) z = CutAddition.add x (CutAddition.add y z)
```

### CutAddition.add_zero

[Line 118](../../../Mathematics/Analysis/CutAddition.v#L118) · definition

```text
∏ x : Dedekind.Real.Real, CutAddition.add x CutAddition.zero = x
```

### CutAddition.zero_add

[Line 129](../../../Mathematics/Analysis/CutAddition.v#L129) · definition

```text
∏ x : Dedekind.Real.Real, CutAddition.add CutAddition.zero x = x
```

### CutAddition.upper_up

[Line 130](../../../Mathematics/Analysis/CutAddition.v#L130) · definition

```text
∏ (x : Dedekind.Real.Real) {p q : Q},
p < q → Dedekind.upper x p → Dedekind.upper x q
```

### CutAddition.neg

[Line 135](../../../Mathematics/Analysis/CutAddition.v#L135) · definition

```text
Dedekind.Real.Real → Dedekind.Real.Real
```

### CutAddition.add_neg

[Line 149](../../../Mathematics/Analysis/CutAddition.v#L149) · definition

```text
∏ x : Dedekind.Real.Real, CutAddition.add x (CutAddition.neg x) = CutAddition.zero
```

### CutAddition.group

[Line 173](../../../Mathematics/Analysis/CutAddition.v#L173) · definition

```text
Group
```

### CutAddition.negate_zero

[Line 177](../../../Mathematics/Analysis/CutAddition.v#L177) · definition

```text
CutAddition.neg CutAddition.zero = CutAddition.zero
```

### CutAddition.involution

[Line 178](../../../Mathematics/Analysis/CutAddition.v#L178) · definition

```text
∏ x : Dedekind.Real.Real, CutAddition.neg (CutAddition.neg x) = x
```

### CutAddition.rational_add

[Line 180](../../../Mathematics/Analysis/CutAddition.v#L180) · definition

```text
∏ a b : Q,
Dedekind.rational (a + b) =
CutAddition.add (Dedekind.rational a) (Dedekind.rational b)
```

### CutAddition.rational_neg

[Line 194](../../../Mathematics/Analysis/CutAddition.v#L194) · definition

```text
∏ x : Q, Dedekind.rational (- x) = CutAddition.neg (Dedekind.rational x)
```

## Notation in context

[Line 11](../../../Mathematics/Analysis/CutAddition.v#L11) · `Infix "+" := (CommutativeRing.add RationalScale.ring) : ground_scope.`

[Line 12](../../../Mathematics/Analysis/CutAddition.v#L12) · `Infix "*" := (CommutativeRing.mul RationalScale.ring) : ground_scope.`

[Line 13](../../../Mathematics/Analysis/CutAddition.v#L13) · `Notation "- x" := (CommutativeRing.neg RationalScale.ring x) : ground_scope.`

[Line 16](../../../Mathematics/Analysis/CutAddition.v#L16) · `Local Notation R := RationalScale.ring.`

[Line 53](../../../Mathematics/Analysis/CutAddition.v#L53) · `Local Notation R := RationalScale.ring.`

[Line 54](../../../Mathematics/Analysis/CutAddition.v#L54) · `Local Notation D := Dedekind.Real.Real.`

[Line 55](../../../Mathematics/Analysis/CutAddition.v#L55) · `Local Notation L := Dedekind.Real.lower.`

[Line 56](../../../Mathematics/Analysis/CutAddition.v#L56) · `Local Notation U := Dedekind.upper.`

[Line 57](../../../Mathematics/Analysis/CutAddition.v#L57) · `Local Notation O := Ground.zero.`

[Line 58](../../../Mathematics/Analysis/CutAddition.v#L58) · `Local Notation down := Dedekind.Real.down.`

[Line 59](../../../Mathematics/Analysis/CutAddition.v#L59) · `Local Notation round := Dedekind.Real.round.`

[Line 60](../../../Mathematics/Analysis/CutAddition.v#L60) · `Local Notation incl := Dedekind.rational.`
