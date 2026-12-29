# RealEmbedding

[Comparing names and cuts](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Comparison.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v)

```text
Require Import HoTTM.Mathematics.Analysis.RealEmbedding.
```

## Definitions and results

### RealEmbedding.positive_mul

[Line 19](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L19) · theorem

```text
∏ a b : Q, O < a → O < b → incl (a * b) = PositiveProduct.mul (incl a) (incl b)
```

### RealEmbedding.both

[Line 40](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L40) · definition

```text
∏ a b : Q, O < a → O < b → incl (a * b) = RealRing.mul (incl a) (incl b)
```

### RealEmbedding.flip

[Line 43](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L43) · theorem

```text
∏ a b : Q,
incl (- a * b) = RealRing.mul (incl (- a)) (incl b)
→ incl (a * b) = RealRing.mul (incl a) (incl b)
```

### RealEmbedding.extend

[Line 50](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L50) · theorem

```text
∏ b : Q,
(∏ a : Scale.ring line, O < a → incl (a * b) = RealRing.mul (incl a) (incl b))
→ ∏ a : Q, incl (a * b) = RealRing.mul (incl a) (incl b)
```

### RealEmbedding.rational_mul

[Line 60](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L60) · theorem

```text
∏ a b : Q, incl (a * b) = RealRing.mul (incl a) (incl b)
```

### RealEmbedding.embedding

[Line 65](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L65) · definition

```text
RingHom R RealRing.ring
```

## Notation in context

[Line 7](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L7) · `Local Notation R := RationalScale.ring.`

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L8) · `Local Notation D := Dedekind.Real.Real.`

[Line 9](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L9) · `Local Notation L := Dedekind.Real.lower.`

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L10) · `Local Notation U := Dedekind.upper.`

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L11) · `Local Notation O := Ground.zero.`

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L12) · `Local Notation I := Ground.one.`

[Line 13](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L13) · `Local Notation down := Dedekind.Real.down.`

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L14) · `Local Notation round := Dedekind.Real.round.`

[Line 15](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L15) · `Local Notation incl := Dedekind.rational.`

[Line 18](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/RealEmbedding.v#L18) · `Local Notation M := RealRing.mul.`
