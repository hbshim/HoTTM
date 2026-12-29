# Precision

[A real number from its lower rationals](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Cuts.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v)

```text
Require Import HoTTM.Mathematics.Analysis.Precision.
```

## Definitions and results

### Precision.Precision

[Line 11](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L11) · definition

```text
Type
```

### Precision.unit

[Line 12](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L12) · definition

```text
Precision.Precision
```

### Precision.between

[Line 14](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L14) · definition

```text
∏ x y : ℚ, (x < y)%Q → Precision.Precision
```

### Precision.smaller

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L16) · definition

```text
Precision.Precision → ℚ
```

### Precision.advance

[Line 17](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L17) · definition

```text
∏ (x : ℚ) (e : Precision.Precision), (x < x + e.1)%Q
```

### Precision.shift_weak

[Line 19](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L19) · definition

```text
∏ t x y : ℚ, (x ≤ y)%Q → (x + t ≤ y + t)%Q
```

### Precision.shift_reflect

[Line 26](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L26) · definition

```text
∏ t x y : ℚ, (x + t < y + t)%Q → (x < y)%Q
```

### RationalScale.line

[Line 67](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L67) · definition

```text
Scale
```

### RationalScale.ring

[Line 76](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L76) · definition

```text
CommutativeRing
```

### RationalScale.cone

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L77) · definition

```text
PositiveCone (Scale.ring RationalScale.line)
```

### RationalScale.linear

[Line 78](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L78) · definition

```text
LinearOrderStructure (Scale.cone RationalScale.line)
```

### RationalScale.field

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L79) · definition

```text
FieldStructure (Scale.ring RationalScale.line)
```

### RationalScale.Q

[Line 80](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L80) · definition

```text
Type
```

### RationalScale.E

[Line 81](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L81) · definition

```text
Type
```

### RationalScale.lt

[Line 82](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L82) · definition

```text
Scale.ring RationalScale.line → Scale.ring RationalScale.line → HProp
```

### RationalScale.le

[Line 83](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L83) · definition

```text
RationalScale.Q → RationalScale.Q → HProp
```

### RationalScale.shift

[Line 84](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L84) · definition

```text
Scale.ring RationalScale.line
→ Scale.precision RationalScale.line → Scale.ring RationalScale.line
```

### RationalScale.retreat

[Line 85](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L85) · definition

```text
Scale.ring RationalScale.line
→ Scale.precision RationalScale.line → Scale.ring RationalScale.line
```

### RationalScale.restore

[Line 86](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L86) · definition

```text
∏ (x : Scale.ring RationalScale.line) (e : Scale.precision RationalScale.line),
Scale.shift RationalScale.line (Scale.retreat RationalScale.line x e) e = x
```

### RationalScale.shift_lt

[Line 87](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L87) · definition

```text
∏ (e : Scale.precision RationalScale.line) (x y : Scale.ring RationalScale.line),
Order.lt (Scale.cone RationalScale.line) x y
→ Order.lt (Scale.cone RationalScale.line) (Scale.shift RationalScale.line x e)
    (Scale.shift RationalScale.line y e)
```

### RationalScale.gap_shift

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L88) · definition

```text
∏ (a b : Scale.ring RationalScale.line)
(p : Order.lt (Scale.cone RationalScale.line) a b)
(x : Scale.ring RationalScale.line),
Scale.shift RationalScale.line x (Scale.between RationalScale.line a b p) =
CommutativeRing.add (Scale.ring RationalScale.line) x (Order.difference b a)
```

### RationalScale.unit

[Line 89](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L89) · definition

```text
Scale.precision RationalScale.line
```

### RationalScale.between

[Line 90](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L90) · definition

```text
∏ x y : Scale.ring RationalScale.line,
Order.lt (Scale.cone RationalScale.line) x y → Scale.precision RationalScale.line
```

### RationalScale.close

[Line 91](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L91) · definition

```text
∏ (x y : Scale.ring RationalScale.line)
(p : Order.lt (Scale.cone RationalScale.line) x y),
Scale.shift RationalScale.line x (Scale.between RationalScale.line x y p) = y
```

### RationalScale.advance

[Line 92](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L92) · definition

```text
∏ (x : Scale.ring RationalScale.line) (e : Scale.precision RationalScale.line),
Order.lt (Scale.cone RationalScale.line) x (Scale.shift RationalScale.line x e)
```

### RationalScale.shift_reflect

[Line 93](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L93) · definition

```text
∏ (e : Scale.precision RationalScale.line) (x y : Scale.ring RationalScale.line),
Order.lt (Scale.cone RationalScale.line) (Scale.shift RationalScale.line x e)
  (Scale.shift RationalScale.line y e)
→ Order.lt (Scale.cone RationalScale.line) x y
```

### RationalScale.reflexive

[Line 94](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L94) · definition

```text
∏ x : Scale.ring RationalScale.line, Order.lt RationalScale.cone x x → 0
```

### RationalScale.trans

[Line 95](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L95) · definition

```text
∏ {x y z : RationalScale.ring},
Order.lt RationalScale.cone x y
→ Order.lt RationalScale.cone y z → Order.lt RationalScale.cone x z
```

### RationalScale.mixed

[Line 97](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L97) · definition

```text
∏ {x y z : RationalScale.ring},
Order.le RationalScale.cone x y
→ Order.lt RationalScale.cone y z → Order.lt RationalScale.cone x z
```

### RationalScale.mixed_right

[Line 99](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L99) · definition

```text
∏ {x y z : RationalScale.ring},
Order.lt RationalScale.cone x y
→ Order.le RationalScale.cone y z → Order.lt RationalScale.cone x z
```

### RationalScale.antisym

[Line 101](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L101) · definition

```text
∏ {x y : RationalScale.ring},
Order.le RationalScale.cone x y → Order.le RationalScale.cone y x → x = y
```

### RationalScale.intervals

[Line 106](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L106) · definition

```text
IntervalAlgorithms RationalScale.ring RationalScale.cone
```

### RationalScale.decide_lt

[Line 111](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L111) · definition

```text
∏ x y : RationalScale.ring,
Order.lt RationalScale.cone x y + (Order.lt RationalScale.cone x y → 0)
```

### RationalScale.below

[Line 112](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L112) · definition

```text
RationalScale.ring → RationalScale.ring
```

### RationalScale.above

[Line 113](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L113) · definition

```text
RationalScale.ring → RationalScale.ring
```

### RationalScale.below_lt

[Line 114](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L114) · definition

```text
∏ x : RationalScale.ring,
Order.lt RationalScale.cone (IntervalAlgorithms.below RationalScale.intervals x) x
```

### RationalScale.lt_above

[Line 115](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L115) · definition

```text
∏ x : RationalScale.ring,
Order.lt RationalScale.cone x (IntervalAlgorithms.above RationalScale.intervals x)
```

### RationalScale.midpoint

[Line 116](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L116) · definition

```text
RationalScale.ring → RationalScale.ring → RationalScale.ring
```

### RationalScale.midpoint_left

[Line 117](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L117) · definition

```text
∏ x y : RationalScale.ring,
Order.lt RationalScale.cone x y
→ Order.lt RationalScale.cone x
    (IntervalAlgorithms.midpoint RationalScale.intervals x y)
```

### RationalScale.midpoint_right

[Line 118](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L118) · definition

```text
∏ x y : RationalScale.ring,
Order.lt RationalScale.cone x y
→ Order.lt RationalScale.cone
    (IntervalAlgorithms.midpoint RationalScale.intervals x y) y
```

## Structures and generated fields

### Scale.Scale

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · inductive

```text
Type
```

### Scale.Build_Scale

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · constructor

```text
∏ (ring : CommutativeRing) (cone : PositiveCone ring),
LinearOrderStructure cone
→ FieldStructure ring
  → ∏ precision : Type,
    precision
    → ∏ shift retreat : ring → precision → ring,
      (∏ (x : ring) (e : precision), shift (retreat x e) e = x)
      → (∏ (e : precision) (x y : ring),
         Order.lt cone x y → Order.lt cone (shift x e) (shift y e))
        → ∏ between : ∏ x y : ring, Order.lt cone x y → precision,
          (∏ (a b : ring) (p : Order.lt cone a b) (x : ring),
           shift x (between a b p) =
           CommutativeRing.add ring x (Order.difference b a))
          → (∏ (x y : ring) (p : Order.lt cone x y), shift x (between x y p) = y)
            → (∏ (x : ring) (e : precision), Order.lt cone x (shift x e))
              → (∏ (e : precision) (x y : ring),
                 Order.lt cone (shift x e) (shift y e) → Order.lt cone x y)
                → Scale
```

### Scale.Scale_rect

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ P : Scale → Type,
(∏ (ring : CommutativeRing) (cone : PositiveCone ring)
 (linear : LinearOrderStructure cone) (field : FieldStructure ring)
 (precision : Type) (unit : precision) (shift retreat : ring → precision → ring)
 (restore : ∏ (x : ring) (e : precision), shift (retreat x e) e = x)
 (shift_lt : ∏ (e : precision) (x y : ring),
             Order.lt cone x y → Order.lt cone (shift x e) (shift y e))
 (between : ∏ x y : ring, Order.lt cone x y → precision)
 (gap_shift : ∏ (a b : ring) (p : Order.lt cone a b) (x : ring),
              shift x (between a b p) =
              CommutativeRing.add ring x (Order.difference b a))
 (close : ∏ (x y : ring) (p : Order.lt cone x y), shift x (between x y p) = y)
 (advance : ∏ (x : ring) (e : precision), Order.lt cone x (shift x e))
 (reflect : ∏ (e : precision) (x y : ring),
            Order.lt cone (shift x e) (shift y e) → Order.lt cone x y),
 P
   {|
     Scale.ring := ring;
     Scale.cone := cone;
     Scale.linear := linear;
     Scale.field := field;
     Scale.precision := precision;
     Scale.unit := unit;
     Scale.shift := shift;
     Scale.retreat := retreat;
     Scale.restore := restore;
     Scale.shift_lt := shift_lt;
     Scale.between := between;
     Scale.gap_shift := gap_shift;
     Scale.close := close;
     Scale.advance := advance;
     Scale.reflect := reflect
   |})
→ ∏ s : Scale, P s
```

### Scale.Scale_ind

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ P : Scale → Prop,
(∏ (ring : CommutativeRing) (cone : PositiveCone ring)
 (linear : LinearOrderStructure cone) (field : FieldStructure ring)
 (precision : Type) (unit : precision) (shift retreat : ring → precision → ring)
 (restore : ∏ (x : ring) (e : precision), shift (retreat x e) e = x)
 (shift_lt : ∏ (e : precision) (x y : ring),
             Order.lt cone x y → Order.lt cone (shift x e) (shift y e))
 (between : ∏ x y : ring, Order.lt cone x y → precision)
 (gap_shift : ∏ (a b : ring) (p : Order.lt cone a b) (x : ring),
              shift x (between a b p) =
              CommutativeRing.add ring x (Order.difference b a))
 (close : ∏ (x y : ring) (p : Order.lt cone x y), shift x (between x y p) = y)
 (advance : ∏ (x : ring) (e : precision), Order.lt cone x (shift x e))
 (reflect : ∏ (e : precision) (x y : ring),
            Order.lt cone (shift x e) (shift y e) → Order.lt cone x y),
 P
   {|
     Scale.ring := ring;
     Scale.cone := cone;
     Scale.linear := linear;
     Scale.field := field;
     Scale.precision := precision;
     Scale.unit := unit;
     Scale.shift := shift;
     Scale.retreat := retreat;
     Scale.restore := restore;
     Scale.shift_lt := shift_lt;
     Scale.between := between;
     Scale.gap_shift := gap_shift;
     Scale.close := close;
     Scale.advance := advance;
     Scale.reflect := reflect
   |})
→ ∏ s : Scale, P s
```

### Scale.Scale_rec

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ P : Scale → Set,
(∏ (ring : CommutativeRing) (cone : PositiveCone ring)
 (linear : LinearOrderStructure cone) (field : FieldStructure ring)
 (precision : Type) (unit : precision) (shift retreat : ring → precision → ring)
 (restore : ∏ (x : ring) (e : precision), shift (retreat x e) e = x)
 (shift_lt : ∏ (e : precision) (x y : ring),
             Order.lt cone x y → Order.lt cone (shift x e) (shift y e))
 (between : ∏ x y : ring, Order.lt cone x y → precision)
 (gap_shift : ∏ (a b : ring) (p : Order.lt cone a b) (x : ring),
              shift x (between a b p) =
              CommutativeRing.add ring x (Order.difference b a))
 (close : ∏ (x y : ring) (p : Order.lt cone x y), shift x (between x y p) = y)
 (advance : ∏ (x : ring) (e : precision), Order.lt cone x (shift x e))
 (reflect : ∏ (e : precision) (x y : ring),
            Order.lt cone (shift x e) (shift y e) → Order.lt cone x y),
 P
   {|
     Scale.ring := ring;
     Scale.cone := cone;
     Scale.linear := linear;
     Scale.field := field;
     Scale.precision := precision;
     Scale.unit := unit;
     Scale.shift := shift;
     Scale.retreat := retreat;
     Scale.restore := restore;
     Scale.shift_lt := shift_lt;
     Scale.between := between;
     Scale.gap_shift := gap_shift;
     Scale.close := close;
     Scale.advance := advance;
     Scale.reflect := reflect
   |})
→ ∏ s : Scale, P s
```

### Scale.Scale_sind

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ P : Scale → SProp,
(∏ (ring : CommutativeRing) (cone : PositiveCone ring)
 (linear : LinearOrderStructure cone) (field : FieldStructure ring)
 (precision : Type) (unit : precision) (shift retreat : ring → precision → ring)
 (restore : ∏ (x : ring) (e : precision), shift (retreat x e) e = x)
 (shift_lt : ∏ (e : precision) (x y : ring),
             Order.lt cone x y → Order.lt cone (shift x e) (shift y e))
 (between : ∏ x y : ring, Order.lt cone x y → precision)
 (gap_shift : ∏ (a b : ring) (p : Order.lt cone a b) (x : ring),
              shift x (between a b p) =
              CommutativeRing.add ring x (Order.difference b a))
 (close : ∏ (x y : ring) (p : Order.lt cone x y), shift x (between x y p) = y)
 (advance : ∏ (x : ring) (e : precision), Order.lt cone x (shift x e))
 (reflect : ∏ (e : precision) (x y : ring),
            Order.lt cone (shift x e) (shift y e) → Order.lt cone x y),
 P
   {|
     Scale.ring := ring;
     Scale.cone := cone;
     Scale.linear := linear;
     Scale.field := field;
     Scale.precision := precision;
     Scale.unit := unit;
     Scale.shift := shift;
     Scale.retreat := retreat;
     Scale.restore := restore;
     Scale.shift_lt := shift_lt;
     Scale.between := between;
     Scale.gap_shift := gap_shift;
     Scale.close := close;
     Scale.advance := advance;
     Scale.reflect := reflect
   |})
→ ∏ s : Scale, P s
```

### Scale.ring

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
Scale → CommutativeRing
```

### Scale.cone

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ s : Scale, PositiveCone (Scale.ring s)
```

### Scale.linear

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ s : Scale, LinearOrderStructure (Scale.cone s)
```

### Scale.field

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ s : Scale, FieldStructure (Scale.ring s)
```

### Scale.precision

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
Scale → Type
```

### Scale.unit

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ s : Scale, Scale.precision s
```

### Scale.shift

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ s : Scale, Scale.ring s → Scale.precision s → Scale.ring s
```

### Scale.retreat

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ s : Scale, Scale.ring s → Scale.precision s → Scale.ring s
```

### Scale.restore

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (s : Scale) (x : Scale.ring s) (e : Scale.precision s),
Scale.shift s (Scale.retreat s x e) e = x
```

### Scale.shift_lt

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (s : Scale) (e : Scale.precision s) (x y : Scale.ring s),
Order.lt (Scale.cone s) x y
→ Order.lt (Scale.cone s) (Scale.shift s x e) (Scale.shift s y e)
```

### Scale.between

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (s : Scale) (x y : Scale.ring s), Order.lt (Scale.cone s) x y → Scale.precision s
```

### Scale.gap_shift

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (s : Scale) (a b : Scale.ring s) (p : Order.lt (Scale.cone s) a b)
(x : Scale.ring s),
Scale.shift s x (Scale.between s a b p) =
CommutativeRing.add (Scale.ring s) x (Order.difference b a)
```

### Scale.close

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (s : Scale) (x y : Scale.ring s) (p : Order.lt (Scale.cone s) x y),
Scale.shift s x (Scale.between s x y p) = y
```

### Scale.advance

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (s : Scale) (x : Scale.ring s) (e : Scale.precision s),
Order.lt (Scale.cone s) x (Scale.shift s x e)
```

### Scale.reflect

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (s : Scale) (e : Scale.precision s) (x y : Scale.ring s),
Order.lt (Scale.cone s) (Scale.shift s x e) (Scale.shift s y e)
→ Order.lt (Scale.cone s) x y
```

### Scale.ring_pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
CommutativeRing → Type
```

### Scale.cone_pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ ring : CommutativeRing, PositiveCone ring → Type
```

### Scale.linear_pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (ring : CommutativeRing) (cone : PositiveCone ring),
LinearOrderStructure cone → Type
```

### Scale.field_pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ ring : CommutativeRing, FieldStructure ring → Type
```

### Scale.precision_pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
Type → Type
```

### Scale.unit_pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ precision : Type, precision → Type
```

### Scale.shift_pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (ring : CommutativeRing) (precision : Type), (ring → precision → ring) → Type
```

### Scale.retreat_pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (ring : CommutativeRing) (precision : Type), (ring → precision → ring) → Type
```

### Scale.restore_pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (ring : CommutativeRing) (precision : Type)
(shift retreat : ring → precision → ring),
(∏ (x : ring) (e : precision), shift (retreat x e) e = x) → Type
```

### Scale.shift_lt_pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (ring : CommutativeRing) (cone : PositiveCone ring) (precision : Type)
(shift : ring → precision → ring),
(∏ (e : precision) (x y : ring),
 Order.lt cone x y → Order.lt cone (shift x e) (shift y e))
→ Type
```

### Scale.between_pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (ring : CommutativeRing) (cone : PositiveCone ring) (precision : Type),
(∏ x y : ring, Order.lt cone x y → precision) → Type
```

### Scale.gap_shift_pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (ring : CommutativeRing) (cone : PositiveCone ring) (precision : Type)
(shift : ring → precision → ring)
(between : ∏ x y : ring, Order.lt cone x y → precision),
(∏ (a b : ring) (p : Order.lt cone a b) (x : ring),
 shift x (between a b p) = CommutativeRing.add ring x (Order.difference b a))
→ Type
```

### Scale.close_pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (ring : CommutativeRing) (cone : PositiveCone ring) (precision : Type)
(shift : ring → precision → ring)
(between : ∏ x y : ring, Order.lt cone x y → precision),
(∏ (x y : ring) (p : Order.lt cone x y), shift x (between x y p) = y) → Type
```

### Scale.advance_pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (ring : CommutativeRing) (cone : PositiveCone ring) (precision : Type)
(shift : ring → precision → ring),
(∏ (x : ring) (e : precision), Order.lt cone x (shift x e)) → Type
```

### Scale.pred

[Line 37](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L37) · definition

```text
∏ (ring : CommutativeRing) (cone : PositiveCone ring) (precision : Type)
(shift : ring → precision → ring),
(∏ (e : precision) (x y : ring),
 Order.lt cone (shift x e) (shift y e) → Order.lt cone x y)
→ Type
```

### IntervalAlgorithms.IntervalAlgorithms

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · inductive

```text
∏ R : CommutativeRing, PositiveCone R → Type
```

### IntervalAlgorithms.Build_IntervalAlgorithms

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · constructor

```text
∏ (R : CommutativeRing) (P : PositiveCone R),
(∏ x y : R, Order.lt P x y + (Order.lt P x y → 0))
→ ∏ below above : R → R,
  (∏ x : R, Order.lt P (below x) x)
  → (∏ x : R, Order.lt P x (above x))
    → ∏ midpoint : R → R → R,
      (∏ x y : R, Order.lt P x y → Order.lt P x (midpoint x y))
      → (∏ x y : R, Order.lt P x y → Order.lt P (midpoint x y) y)
        → IntervalAlgorithms R P
```

### IntervalAlgorithms.IntervalAlgorithms_rect

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R) (P0 : IntervalAlgorithms R P → Type),
(∏ (decide_lt : ∏ x y : R, Order.lt P x y + (Order.lt P x y → 0))
 (below above : R → R) (below_lt : ∏ x : R, Order.lt P (below x) x)
 (lt_above : ∏ x : R, Order.lt P x (above x)) (midpoint : R → R → R)
 (midpoint_left : ∏ x y : R, Order.lt P x y → Order.lt P x (midpoint x y))
 (midpoint_right : ∏ x y : R, Order.lt P x y → Order.lt P (midpoint x y) y),
 P0
   {|
     IntervalAlgorithms.decide_lt := decide_lt;
     IntervalAlgorithms.below := below;
     IntervalAlgorithms.above := above;
     IntervalAlgorithms.below_lt := below_lt;
     IntervalAlgorithms.lt_above := lt_above;
     IntervalAlgorithms.midpoint := midpoint;
     IntervalAlgorithms.midpoint_left := midpoint_left;
     IntervalAlgorithms.midpoint_right := midpoint_right
   |})
→ ∏ i : IntervalAlgorithms R P, P0 i
```

### IntervalAlgorithms.IntervalAlgorithms_ind

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R) (P0 : IntervalAlgorithms R P → Prop),
(∏ (decide_lt : ∏ x y : R, Order.lt P x y + (Order.lt P x y → 0))
 (below above : R → R) (below_lt : ∏ x : R, Order.lt P (below x) x)
 (lt_above : ∏ x : R, Order.lt P x (above x)) (midpoint : R → R → R)
 (midpoint_left : ∏ x y : R, Order.lt P x y → Order.lt P x (midpoint x y))
 (midpoint_right : ∏ x y : R, Order.lt P x y → Order.lt P (midpoint x y) y),
 P0
   {|
     IntervalAlgorithms.decide_lt := decide_lt;
     IntervalAlgorithms.below := below;
     IntervalAlgorithms.above := above;
     IntervalAlgorithms.below_lt := below_lt;
     IntervalAlgorithms.lt_above := lt_above;
     IntervalAlgorithms.midpoint := midpoint;
     IntervalAlgorithms.midpoint_left := midpoint_left;
     IntervalAlgorithms.midpoint_right := midpoint_right
   |})
→ ∏ i : IntervalAlgorithms R P, P0 i
```

### IntervalAlgorithms.IntervalAlgorithms_rec

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R) (P0 : IntervalAlgorithms R P → Set),
(∏ (decide_lt : ∏ x y : R, Order.lt P x y + (Order.lt P x y → 0))
 (below above : R → R) (below_lt : ∏ x : R, Order.lt P (below x) x)
 (lt_above : ∏ x : R, Order.lt P x (above x)) (midpoint : R → R → R)
 (midpoint_left : ∏ x y : R, Order.lt P x y → Order.lt P x (midpoint x y))
 (midpoint_right : ∏ x y : R, Order.lt P x y → Order.lt P (midpoint x y) y),
 P0
   {|
     IntervalAlgorithms.decide_lt := decide_lt;
     IntervalAlgorithms.below := below;
     IntervalAlgorithms.above := above;
     IntervalAlgorithms.below_lt := below_lt;
     IntervalAlgorithms.lt_above := lt_above;
     IntervalAlgorithms.midpoint := midpoint;
     IntervalAlgorithms.midpoint_left := midpoint_left;
     IntervalAlgorithms.midpoint_right := midpoint_right
   |})
→ ∏ i : IntervalAlgorithms R P, P0 i
```

### IntervalAlgorithms.IntervalAlgorithms_sind

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R) (P0 : IntervalAlgorithms R P → SProp),
(∏ (decide_lt : ∏ x y : R, Order.lt P x y + (Order.lt P x y → 0))
 (below above : R → R) (below_lt : ∏ x : R, Order.lt P (below x) x)
 (lt_above : ∏ x : R, Order.lt P x (above x)) (midpoint : R → R → R)
 (midpoint_left : ∏ x y : R, Order.lt P x y → Order.lt P x (midpoint x y))
 (midpoint_right : ∏ x y : R, Order.lt P x y → Order.lt P (midpoint x y) y),
 P0
   {|
     IntervalAlgorithms.decide_lt := decide_lt;
     IntervalAlgorithms.below := below;
     IntervalAlgorithms.above := above;
     IntervalAlgorithms.below_lt := below_lt;
     IntervalAlgorithms.lt_above := lt_above;
     IntervalAlgorithms.midpoint := midpoint;
     IntervalAlgorithms.midpoint_left := midpoint_left;
     IntervalAlgorithms.midpoint_right := midpoint_right
   |})
→ ∏ i : IntervalAlgorithms R P, P0 i
```

### IntervalAlgorithms.decide_lt

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ {R : CommutativeRing} {P : PositiveCone R},
IntervalAlgorithms R P → ∏ x y : R, Order.lt P x y + (Order.lt P x y → 0)
```

### IntervalAlgorithms.below

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ {R : CommutativeRing} {P : PositiveCone R}, IntervalAlgorithms R P → R → R
```

### IntervalAlgorithms.above

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ {R : CommutativeRing} {P : PositiveCone R}, IntervalAlgorithms R P → R → R
```

### IntervalAlgorithms.below_lt

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ {R : CommutativeRing} {P : PositiveCone R} (i : IntervalAlgorithms R P)
(x : R), Order.lt P (IntervalAlgorithms.below i x) x
```

### IntervalAlgorithms.lt_above

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ {R : CommutativeRing} {P : PositiveCone R} (i : IntervalAlgorithms R P)
(x : R), Order.lt P x (IntervalAlgorithms.above i x)
```

### IntervalAlgorithms.midpoint

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ {R : CommutativeRing} {P : PositiveCone R}, IntervalAlgorithms R P → R → R → R
```

### IntervalAlgorithms.midpoint_left

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ {R : CommutativeRing} {P : PositiveCone R} (i : IntervalAlgorithms R P)
(x y : R), Order.lt P x y → Order.lt P x (IntervalAlgorithms.midpoint i x y)
```

### IntervalAlgorithms.midpoint_right

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ {R : CommutativeRing} {P : PositiveCone R} (i : IntervalAlgorithms R P)
(x y : R), Order.lt P x y → Order.lt P (IntervalAlgorithms.midpoint i x y) y
```

### IntervalAlgorithms.decide_lt_pred

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R),
(∏ x y : R, Order.lt P x y + (Order.lt P x y → 0)) → Type
```

### IntervalAlgorithms.below_pred

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ R : CommutativeRing, PositiveCone R → (R → R) → Type
```

### IntervalAlgorithms.above_pred

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ R : CommutativeRing, PositiveCone R → (R → R) → Type
```

### IntervalAlgorithms.below_lt_pred

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R) (below : R → R),
(∏ x : R, Order.lt P (below x) x) → Type
```

### IntervalAlgorithms.lt_above_pred

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R) (above : R → R),
(∏ x : R, Order.lt P x (above x)) → Type
```

### IntervalAlgorithms.midpoint_pred

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ R : CommutativeRing, PositiveCone R → (R → R → R) → Type
```

### IntervalAlgorithms.midpoint_left_pred

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R) (midpoint : R → R → R),
(∏ x y : R, Order.lt P x y → Order.lt P x (midpoint x y)) → Type
```

### IntervalAlgorithms.pred

[Line 54](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L54) · definition

```text
∏ (R : CommutativeRing) (P : PositiveCone R) (midpoint : R → R → R),
(∏ x y : R, Order.lt P x y → Order.lt P (midpoint x y) y) → Type
```

## Notation in context

[Line 120](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L120) · `Infix "<" := lt : enclosure_scope.`

[Line 121](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Analysis/Precision.v#L121) · `Infix "≤" := le : enclosure_scope.`
