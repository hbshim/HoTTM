# Rings

[One set with two operations](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Algebra.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v)

```text
Require Import HoTTM.Mathematics.Algebra.Rings.
```

## Definitions and results

### underlying_ring

[Line 33](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L33) · definition

```text
CommutativeRing → Ring
```

### identity_hom

[Line 48](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L48) · definition

```text
∏ R : CommutativeRing, RingHom R R
```

### compose_hom

[Line 52](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L52) · definition

```text
∏ {R S T : CommutativeRing}, RingHom S T → RingHom R S → RingHom R T
```

### group_identity_hom

[Line 60](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L60) · definition

```text
∏ G : Group, GroupHom G G
```

### group_compose_hom

[Line 64](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L64) · definition

```text
∏ {G H K : Group}, GroupHom H K → GroupHom G H → GroupHom G K
```

## Structures and generated fields

### Semigroup.Semigroup

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L4) · inductive

```text
Type
```

### Semigroup.Build_Semigroup

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L4) · constructor

```text
∏ carrier : Type,
is_set carrier
→ ∏ multiply : carrier → carrier → carrier,
  (∏ a b c : carrier, multiply (multiply a b) c = multiply a (multiply b c))
  → Semigroup
```

### Semigroup.Semigroup_rect

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L4) · definition

```text
∏ P : Semigroup → Type,
(∏ (carrier : Type) (carrier_set : is_set carrier)
 (multiply : carrier → carrier → carrier)
 (associative : ∏ a b c : carrier,
                multiply (multiply a b) c = multiply a (multiply b c)),
 P
   {|
     Semigroup.carrier := carrier;
     Semigroup.carrier_set := carrier_set;
     Semigroup.multiply := multiply;
     Semigroup.associative := associative
   |})
→ ∏ s : Semigroup, P s
```

### Semigroup.Semigroup_ind

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L4) · definition

```text
∏ P : Semigroup → Prop,
(∏ (carrier : Type) (carrier_set : is_set carrier)
 (multiply : carrier → carrier → carrier)
 (associative : ∏ a b c : carrier,
                multiply (multiply a b) c = multiply a (multiply b c)),
 P
   {|
     Semigroup.carrier := carrier;
     Semigroup.carrier_set := carrier_set;
     Semigroup.multiply := multiply;
     Semigroup.associative := associative
   |})
→ ∏ s : Semigroup, P s
```

### Semigroup.Semigroup_rec

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L4) · definition

```text
∏ P : Semigroup → Set,
(∏ (carrier : Type) (carrier_set : is_set carrier)
 (multiply : carrier → carrier → carrier)
 (associative : ∏ a b c : carrier,
                multiply (multiply a b) c = multiply a (multiply b c)),
 P
   {|
     Semigroup.carrier := carrier;
     Semigroup.carrier_set := carrier_set;
     Semigroup.multiply := multiply;
     Semigroup.associative := associative
   |})
→ ∏ s : Semigroup, P s
```

### Semigroup.Semigroup_sind

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L4) · definition

```text
∏ P : Semigroup → SProp,
(∏ (carrier : Type) (carrier_set : is_set carrier)
 (multiply : carrier → carrier → carrier)
 (associative : ∏ a b c : carrier,
                multiply (multiply a b) c = multiply a (multiply b c)),
 P
   {|
     Semigroup.carrier := carrier;
     Semigroup.carrier_set := carrier_set;
     Semigroup.multiply := multiply;
     Semigroup.associative := associative
   |})
→ ∏ s : Semigroup, P s
```

### Semigroup.carrier

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L4) · definition

```text
Semigroup → Type
```

### Semigroup.carrier_set

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L4) · definition

```text
∏ s : Semigroup, is_set s
```

### Semigroup.multiply

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L4) · definition

```text
∏ s : Semigroup, s → s → s
```

### Semigroup.associative

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L4) · definition

```text
∏ (s : Semigroup) (a b c : s),
Semigroup.multiply s (Semigroup.multiply s a b) c =
Semigroup.multiply s a (Semigroup.multiply s b c)
```

### Semigroup.carrier_pred

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L4) · definition

```text
Type → Type
```

### Semigroup.carrier_set_pred

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L4) · definition

```text
∏ carrier : Type, is_set carrier → Type
```

### Semigroup.multiply_pred

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L4) · definition

```text
∏ carrier : Type, (carrier → carrier → carrier) → Type
```

### Semigroup.pred

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L4) · definition

```text
∏ (carrier : Type) (multiply : carrier → carrier → carrier),
(∏ a b c : carrier, multiply (multiply a b) c = multiply a (multiply b c)) → Type
```

### Monoid.Monoid

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · inductive

```text
Type
```

### Monoid.Build_Monoid

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · constructor

```text
∏ carrier : Type,
is_set carrier
→ ∏ multiply : carrier → carrier → carrier,
  (∏ a b c : carrier, multiply (multiply a b) c = multiply a (multiply b c))
  → ∏ identity : carrier,
    (∏ a : carrier, multiply identity a = a)
    → (∏ a : carrier, multiply a identity = a) → Monoid
```

### Monoid.Monoid_rect

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ P : Monoid → Type,
(∏ (carrier : Type) (carrier_set : is_set carrier)
 (multiply : carrier → carrier → carrier)
 (associative : ∏ a b c : carrier,
                multiply (multiply a b) c = multiply a (multiply b c))
 (identity : carrier) (identity_left : ∏ a : carrier, multiply identity a = a)
 (identity_right : ∏ a : carrier, multiply a identity = a),
 P
   {|
     Monoid.carrier := carrier;
     Monoid.carrier_set := carrier_set;
     Monoid.multiply := multiply;
     Monoid.associative := associative;
     Monoid.identity := identity;
     Monoid.identity_left := identity_left;
     Monoid.identity_right := identity_right
   |})
→ ∏ m : Monoid, P m
```

### Monoid.Monoid_ind

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ P : Monoid → Prop,
(∏ (carrier : Type) (carrier_set : is_set carrier)
 (multiply : carrier → carrier → carrier)
 (associative : ∏ a b c : carrier,
                multiply (multiply a b) c = multiply a (multiply b c))
 (identity : carrier) (identity_left : ∏ a : carrier, multiply identity a = a)
 (identity_right : ∏ a : carrier, multiply a identity = a),
 P
   {|
     Monoid.carrier := carrier;
     Monoid.carrier_set := carrier_set;
     Monoid.multiply := multiply;
     Monoid.associative := associative;
     Monoid.identity := identity;
     Monoid.identity_left := identity_left;
     Monoid.identity_right := identity_right
   |})
→ ∏ m : Monoid, P m
```

### Monoid.Monoid_rec

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ P : Monoid → Set,
(∏ (carrier : Type) (carrier_set : is_set carrier)
 (multiply : carrier → carrier → carrier)
 (associative : ∏ a b c : carrier,
                multiply (multiply a b) c = multiply a (multiply b c))
 (identity : carrier) (identity_left : ∏ a : carrier, multiply identity a = a)
 (identity_right : ∏ a : carrier, multiply a identity = a),
 P
   {|
     Monoid.carrier := carrier;
     Monoid.carrier_set := carrier_set;
     Monoid.multiply := multiply;
     Monoid.associative := associative;
     Monoid.identity := identity;
     Monoid.identity_left := identity_left;
     Monoid.identity_right := identity_right
   |})
→ ∏ m : Monoid, P m
```

### Monoid.Monoid_sind

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ P : Monoid → SProp,
(∏ (carrier : Type) (carrier_set : is_set carrier)
 (multiply : carrier → carrier → carrier)
 (associative : ∏ a b c : carrier,
                multiply (multiply a b) c = multiply a (multiply b c))
 (identity : carrier) (identity_left : ∏ a : carrier, multiply identity a = a)
 (identity_right : ∏ a : carrier, multiply a identity = a),
 P
   {|
     Monoid.carrier := carrier;
     Monoid.carrier_set := carrier_set;
     Monoid.multiply := multiply;
     Monoid.associative := associative;
     Monoid.identity := identity;
     Monoid.identity_left := identity_left;
     Monoid.identity_right := identity_right
   |})
→ ∏ m : Monoid, P m
```

### Monoid.carrier

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
Monoid → Type
```

### Monoid.carrier_set

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ m : Monoid, is_set m
```

### Monoid.multiply

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ m : Monoid, m → m → m
```

### Monoid.associative

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ (m : Monoid) (a b c : m),
Monoid.multiply m (Monoid.multiply m a b) c =
Monoid.multiply m a (Monoid.multiply m b c)
```

### Monoid.identity

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ m : Monoid, m
```

### Monoid.identity_left

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ (m : Monoid) (a : m), Monoid.multiply m (Monoid.identity m) a = a
```

### Monoid.identity_right

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ (m : Monoid) (a : m), Monoid.multiply m a (Monoid.identity m) = a
```

### Monoid.semigroup

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
Monoid → Semigroup
```

### Monoid.carrier_pred

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
Type → Type
```

### Monoid.carrier_set_pred

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ carrier : Type, is_set carrier → Type
```

### Monoid.multiply_pred

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ carrier : Type, (carrier → carrier → carrier) → Type
```

### Monoid.associative_pred

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ (carrier : Type) (multiply : carrier → carrier → carrier),
(∏ a b c : carrier, multiply (multiply a b) c = multiply a (multiply b c)) → Type
```

### Monoid.identity_pred

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ carrier : Type, carrier → Type
```

### Monoid.identity_left_pred

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ (carrier : Type) (multiply : carrier → carrier → carrier) (identity : carrier),
(∏ a : carrier, multiply identity a = a) → Type
```

### Monoid.pred

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ (carrier : Type) (multiply : carrier → carrier → carrier) (identity : carrier),
(∏ a : carrier, multiply a identity = a) → Type
```

### MonoidStructure.MonoidStructure

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · inductive

```text
Semigroup → Type
```

### MonoidStructure.Build_MonoidStructure

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · constructor

```text
∏ (semigroup : Semigroup) (identity : semigroup),
(∏ a : semigroup, Semigroup.multiply semigroup identity a = a)
→ (∏ a : semigroup, Semigroup.multiply semigroup a identity = a)
  → MonoidStructure semigroup
```

### MonoidStructure.MonoidStructure_rect

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ (semigroup : Semigroup) (P : MonoidStructure semigroup → Type),
(∏ (identity : semigroup)
 (identity_left : ∏ a : semigroup, Semigroup.multiply semigroup identity a = a)
 (identity_right : ∏ a : semigroup, Semigroup.multiply semigroup a identity = a),
 P
   {|
     MonoidStructure.identity := identity;
     MonoidStructure.identity_left := identity_left;
     MonoidStructure.identity_right := identity_right
   |})
→ ∏ m : MonoidStructure semigroup, P m
```

### MonoidStructure.MonoidStructure_ind

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ (semigroup : Semigroup) (P : MonoidStructure semigroup → Prop),
(∏ (identity : semigroup)
 (identity_left : ∏ a : semigroup, Semigroup.multiply semigroup identity a = a)
 (identity_right : ∏ a : semigroup, Semigroup.multiply semigroup a identity = a),
 P
   {|
     MonoidStructure.identity := identity;
     MonoidStructure.identity_left := identity_left;
     MonoidStructure.identity_right := identity_right
   |})
→ ∏ m : MonoidStructure semigroup, P m
```

### MonoidStructure.MonoidStructure_rec

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ (semigroup : Semigroup) (P : MonoidStructure semigroup → Set),
(∏ (identity : semigroup)
 (identity_left : ∏ a : semigroup, Semigroup.multiply semigroup identity a = a)
 (identity_right : ∏ a : semigroup, Semigroup.multiply semigroup a identity = a),
 P
   {|
     MonoidStructure.identity := identity;
     MonoidStructure.identity_left := identity_left;
     MonoidStructure.identity_right := identity_right
   |})
→ ∏ m : MonoidStructure semigroup, P m
```

### MonoidStructure.MonoidStructure_sind

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ (semigroup : Semigroup) (P : MonoidStructure semigroup → SProp),
(∏ (identity : semigroup)
 (identity_left : ∏ a : semigroup, Semigroup.multiply semigroup identity a = a)
 (identity_right : ∏ a : semigroup, Semigroup.multiply semigroup a identity = a),
 P
   {|
     MonoidStructure.identity := identity;
     MonoidStructure.identity_left := identity_left;
     MonoidStructure.identity_right := identity_right
   |})
→ ∏ m : MonoidStructure semigroup, P m
```

### MonoidStructure.identity

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ {semigroup : Semigroup}, MonoidStructure semigroup → semigroup
```

### MonoidStructure.identity_left

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ {semigroup : Semigroup} (m : MonoidStructure semigroup) (a : semigroup),
Semigroup.multiply semigroup (MonoidStructure.identity m) a = a
```

### MonoidStructure.identity_right

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ {semigroup : Semigroup} (m : MonoidStructure semigroup) (a : semigroup),
Semigroup.multiply semigroup a (MonoidStructure.identity m) = a
```

### MonoidStructure.identity_pred

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ semigroup : Semigroup, semigroup → Type
```

### MonoidStructure.identity_left_pred

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ (semigroup : Semigroup) (identity : semigroup),
(∏ a : semigroup, Semigroup.multiply semigroup identity a = a) → Type
```

### MonoidStructure.pred

[Line 10](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L10) · definition

```text
∏ (semigroup : Semigroup) (identity : semigroup),
(∏ a : semigroup, Semigroup.multiply semigroup a identity = a) → Type
```

### AbelianGroup.AbelianGroup

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · inductive

```text
Type
```

### AbelianGroup.Build_AbelianGroup

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · constructor

```text
∏ carrier : Type,
is_set carrier
→ ∏ (identity : carrier) (multiply : carrier → carrier → carrier)
  (inverse : carrier → carrier),
  (∏ x y z : carrier, multiply (multiply x y) z = multiply x (multiply y z))
  → (∏ x : carrier, multiply identity x = x)
    → (∏ x : carrier, multiply x identity = x)
      → (∏ x : carrier, multiply (inverse x) x = identity)
        → (∏ x : carrier, multiply x (inverse x) = identity)
          → (∏ x y : carrier, multiply x y = multiply y x) → AbelianGroup
```

### AbelianGroup.AbelianGroup_rect

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ P : AbelianGroup → Type,
(∏ (carrier : Type) (carrier_set : is_set carrier) (identity : carrier)
 (multiply : carrier → carrier → carrier) (inverse : carrier → carrier)
 (associative : ∏ x y z : carrier,
                multiply (multiply x y) z = multiply x (multiply y z))
 (identity_left : ∏ x : carrier, multiply identity x = x)
 (identity_right : ∏ x : carrier, multiply x identity = x)
 (inverse_left : ∏ x : carrier, multiply (inverse x) x = identity)
 (inverse_right : ∏ x : carrier, multiply x (inverse x) = identity)
 (commutative : ∏ x y : carrier, multiply x y = multiply y x),
 P
   {|
     AbelianGroup.carrier := carrier;
     AbelianGroup.carrier_set := carrier_set;
     AbelianGroup.identity := identity;
     AbelianGroup.multiply := multiply;
     AbelianGroup.inverse := inverse;
     AbelianGroup.associative := associative;
     AbelianGroup.identity_left := identity_left;
     AbelianGroup.identity_right := identity_right;
     AbelianGroup.inverse_left := inverse_left;
     AbelianGroup.inverse_right := inverse_right;
     AbelianGroup.commutative := commutative
   |})
→ ∏ a : AbelianGroup, P a
```

### AbelianGroup.AbelianGroup_ind

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ P : AbelianGroup → Prop,
(∏ (carrier : Type) (carrier_set : is_set carrier) (identity : carrier)
 (multiply : carrier → carrier → carrier) (inverse : carrier → carrier)
 (associative : ∏ x y z : carrier,
                multiply (multiply x y) z = multiply x (multiply y z))
 (identity_left : ∏ x : carrier, multiply identity x = x)
 (identity_right : ∏ x : carrier, multiply x identity = x)
 (inverse_left : ∏ x : carrier, multiply (inverse x) x = identity)
 (inverse_right : ∏ x : carrier, multiply x (inverse x) = identity)
 (commutative : ∏ x y : carrier, multiply x y = multiply y x),
 P
   {|
     AbelianGroup.carrier := carrier;
     AbelianGroup.carrier_set := carrier_set;
     AbelianGroup.identity := identity;
     AbelianGroup.multiply := multiply;
     AbelianGroup.inverse := inverse;
     AbelianGroup.associative := associative;
     AbelianGroup.identity_left := identity_left;
     AbelianGroup.identity_right := identity_right;
     AbelianGroup.inverse_left := inverse_left;
     AbelianGroup.inverse_right := inverse_right;
     AbelianGroup.commutative := commutative
   |})
→ ∏ a : AbelianGroup, P a
```

### AbelianGroup.AbelianGroup_rec

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ P : AbelianGroup → Set,
(∏ (carrier : Type) (carrier_set : is_set carrier) (identity : carrier)
 (multiply : carrier → carrier → carrier) (inverse : carrier → carrier)
 (associative : ∏ x y z : carrier,
                multiply (multiply x y) z = multiply x (multiply y z))
 (identity_left : ∏ x : carrier, multiply identity x = x)
 (identity_right : ∏ x : carrier, multiply x identity = x)
 (inverse_left : ∏ x : carrier, multiply (inverse x) x = identity)
 (inverse_right : ∏ x : carrier, multiply x (inverse x) = identity)
 (commutative : ∏ x y : carrier, multiply x y = multiply y x),
 P
   {|
     AbelianGroup.carrier := carrier;
     AbelianGroup.carrier_set := carrier_set;
     AbelianGroup.identity := identity;
     AbelianGroup.multiply := multiply;
     AbelianGroup.inverse := inverse;
     AbelianGroup.associative := associative;
     AbelianGroup.identity_left := identity_left;
     AbelianGroup.identity_right := identity_right;
     AbelianGroup.inverse_left := inverse_left;
     AbelianGroup.inverse_right := inverse_right;
     AbelianGroup.commutative := commutative
   |})
→ ∏ a : AbelianGroup, P a
```

### AbelianGroup.AbelianGroup_sind

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ P : AbelianGroup → SProp,
(∏ (carrier : Type) (carrier_set : is_set carrier) (identity : carrier)
 (multiply : carrier → carrier → carrier) (inverse : carrier → carrier)
 (associative : ∏ x y z : carrier,
                multiply (multiply x y) z = multiply x (multiply y z))
 (identity_left : ∏ x : carrier, multiply identity x = x)
 (identity_right : ∏ x : carrier, multiply x identity = x)
 (inverse_left : ∏ x : carrier, multiply (inverse x) x = identity)
 (inverse_right : ∏ x : carrier, multiply x (inverse x) = identity)
 (commutative : ∏ x y : carrier, multiply x y = multiply y x),
 P
   {|
     AbelianGroup.carrier := carrier;
     AbelianGroup.carrier_set := carrier_set;
     AbelianGroup.identity := identity;
     AbelianGroup.multiply := multiply;
     AbelianGroup.inverse := inverse;
     AbelianGroup.associative := associative;
     AbelianGroup.identity_left := identity_left;
     AbelianGroup.identity_right := identity_right;
     AbelianGroup.inverse_left := inverse_left;
     AbelianGroup.inverse_right := inverse_right;
     AbelianGroup.commutative := commutative
   |})
→ ∏ a : AbelianGroup, P a
```

### AbelianGroup.carrier

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
AbelianGroup → Type
```

### AbelianGroup.carrier_set

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ a : AbelianGroup, is_set a
```

### AbelianGroup.identity

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ a : AbelianGroup, a
```

### AbelianGroup.multiply

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ a : AbelianGroup, a → a → a
```

### AbelianGroup.inverse

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ a : AbelianGroup, a → a
```

### AbelianGroup.associative

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (a : AbelianGroup) (x y z : a),
AbelianGroup.multiply a (AbelianGroup.multiply a x y) z =
AbelianGroup.multiply a x (AbelianGroup.multiply a y z)
```

### AbelianGroup.identity_left

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (a : AbelianGroup) (x : a),
AbelianGroup.multiply a (AbelianGroup.identity a) x = x
```

### AbelianGroup.identity_right

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (a : AbelianGroup) (x : a),
AbelianGroup.multiply a x (AbelianGroup.identity a) = x
```

### AbelianGroup.inverse_left

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (a : AbelianGroup) (x : a),
AbelianGroup.multiply a (AbelianGroup.inverse a x) x = AbelianGroup.identity a
```

### AbelianGroup.inverse_right

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (a : AbelianGroup) (x : a),
AbelianGroup.multiply a x (AbelianGroup.inverse a x) = AbelianGroup.identity a
```

### AbelianGroup.commutative

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (a : AbelianGroup) (x y : a),
AbelianGroup.multiply a x y = AbelianGroup.multiply a y x
```

### AbelianGroup.group

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
AbelianGroup → Group
```

### AbelianGroup.carrier_pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
Type → Type
```

### AbelianGroup.carrier_set_pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ carrier : Type, is_set carrier → Type
```

### AbelianGroup.identity_pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ carrier : Type, carrier → Type
```

### AbelianGroup.multiply_pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ carrier : Type, (carrier → carrier → carrier) → Type
```

### AbelianGroup.inverse_pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ carrier : Type, (carrier → carrier) → Type
```

### AbelianGroup.associative_pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (carrier : Type) (multiply : carrier → carrier → carrier),
(∏ x y z : carrier, multiply (multiply x y) z = multiply x (multiply y z)) → Type
```

### AbelianGroup.identity_left_pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (carrier : Type) (identity : carrier) (multiply : carrier → carrier → carrier),
(∏ x : carrier, multiply identity x = x) → Type
```

### AbelianGroup.identity_right_pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (carrier : Type) (identity : carrier) (multiply : carrier → carrier → carrier),
(∏ x : carrier, multiply x identity = x) → Type
```

### AbelianGroup.inverse_left_pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (carrier : Type) (identity : carrier) (multiply : carrier → carrier → carrier)
(inverse : carrier → carrier),
(∏ x : carrier, multiply (inverse x) x = identity) → Type
```

### AbelianGroup.inverse_right_pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (carrier : Type) (identity : carrier) (multiply : carrier → carrier → carrier)
(inverse : carrier → carrier),
(∏ x : carrier, multiply x (inverse x) = identity) → Type
```

### AbelianGroup.pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (carrier : Type) (multiply : carrier → carrier → carrier),
(∏ x y : carrier, multiply x y = multiply y x) → Type
```

### AbelianGroupStructure.AbelianGroupStructure

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · inductive

```text
Group → Type
```

### AbelianGroupStructure.Build_AbelianGroupStructure

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · constructor

```text
∏ group : Group,
(∏ x y : group, Group.multiply group x y = Group.multiply group y x)
→ AbelianGroupStructure group
```

### AbelianGroupStructure.AbelianGroupStructure_rect

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (group : Group) (P : AbelianGroupStructure group → Type),
(∏
 commutative : ∏ x y : group, Group.multiply group x y = Group.multiply group y x,
 P {| AbelianGroupStructure.commutative := commutative |})
→ ∏ a : AbelianGroupStructure group, P a
```

### AbelianGroupStructure.AbelianGroupStructure_ind

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (group : Group) (P : AbelianGroupStructure group → Prop),
(∏
 commutative : ∏ x y : group, Group.multiply group x y = Group.multiply group y x,
 P {| AbelianGroupStructure.commutative := commutative |})
→ ∏ a : AbelianGroupStructure group, P a
```

### AbelianGroupStructure.AbelianGroupStructure_rec

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (group : Group) (P : AbelianGroupStructure group → Set),
(∏
 commutative : ∏ x y : group, Group.multiply group x y = Group.multiply group y x,
 P {| AbelianGroupStructure.commutative := commutative |})
→ ∏ a : AbelianGroupStructure group, P a
```

### AbelianGroupStructure.AbelianGroupStructure_sind

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ (group : Group) (P : AbelianGroupStructure group → SProp),
(∏
 commutative : ∏ x y : group, Group.multiply group x y = Group.multiply group y x,
 P {| AbelianGroupStructure.commutative := commutative |})
→ ∏ a : AbelianGroupStructure group, P a
```

### AbelianGroupStructure.commutative

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
∏ {group : Group},
AbelianGroupStructure group
→ ∏ x y : group, Group.multiply group x y = Group.multiply group y x
```

### AbelianGroupStructure.pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L16) · definition

```text
Group → Type
```

### Ring.Ring

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · inductive

```text
Type
```

### Ring.Build_Ring

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · constructor

```text
∏ carrier : Type,
is_set carrier
→ ∏ (zero : carrier) (add : carrier → carrier → carrier) (neg : carrier → carrier),
  (∏ x y z : carrier, add (add x y) z = add x (add y z))
  → (∏ x : carrier, add zero x = x)
    → (∏ x : carrier, add x zero = x)
      → (∏ x : carrier, add (neg x) x = zero)
        → (∏ x : carrier, add x (neg x) = zero)
          → (∏ x y : carrier, add x y = add y x)
            → ∏ mul : carrier → carrier → carrier,
              (∏ a b c : carrier, mul (mul a b) c = mul a (mul b c))
              → ∏ one : carrier,
                (∏ a : carrier, mul one a = a)
                → (∏ a : carrier, mul a one = a)
                  → (∏ x y z : carrier, mul x (add y z) = add (mul x y) (mul x z))
                    → (∏ x y z : carrier, mul (add x y) z = add (mul x z) (mul y z))
                      → Ring
```

### Ring.Ring_rect

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ P : Ring → Type,
(∏ (carrier : Type) (carrier_set : is_set carrier) (zero : carrier)
 (add : carrier → carrier → carrier) (neg : carrier → carrier)
 (add_assoc : ∏ x y z : carrier, add (add x y) z = add x (add y z))
 (zero_add : ∏ x : carrier, add zero x = x)
 (add_zero : ∏ x : carrier, add x zero = x)
 (neg_add : ∏ x : carrier, add (neg x) x = zero)
 (add_neg : ∏ x : carrier, add x (neg x) = zero)
 (add_comm : ∏ x y : carrier, add x y = add y x)
 (mul : carrier → carrier → carrier)
 (mul_assoc : ∏ a b c : carrier, mul (mul a b) c = mul a (mul b c)) (one : carrier)
 (one_mul : ∏ a : carrier, mul one a = a) (mul_one : ∏ a : carrier, mul a one = a)
 (distrib_left : ∏ x y z : carrier, mul x (add y z) = add (mul x y) (mul x z))
 (distrib_right : ∏ x y z : carrier, mul (add x y) z = add (mul x z) (mul y z)),
 P
   {|
     Ring.carrier := carrier;
     Ring.carrier_set := carrier_set;
     Ring.zero := zero;
     Ring.add := add;
     Ring.neg := neg;
     Ring.add_assoc := add_assoc;
     Ring.zero_add := zero_add;
     Ring.add_zero := add_zero;
     Ring.neg_add := neg_add;
     Ring.add_neg := add_neg;
     Ring.add_comm := add_comm;
     Ring.mul := mul;
     Ring.mul_assoc := mul_assoc;
     Ring.one := one;
     Ring.one_mul := one_mul;
     Ring.mul_one := mul_one;
     Ring.distrib_left := distrib_left;
     Ring.distrib_right := distrib_right
   |})
→ ∏ r : Ring, P r
```

### Ring.Ring_ind

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ P : Ring → Prop,
(∏ (carrier : Type) (carrier_set : is_set carrier) (zero : carrier)
 (add : carrier → carrier → carrier) (neg : carrier → carrier)
 (add_assoc : ∏ x y z : carrier, add (add x y) z = add x (add y z))
 (zero_add : ∏ x : carrier, add zero x = x)
 (add_zero : ∏ x : carrier, add x zero = x)
 (neg_add : ∏ x : carrier, add (neg x) x = zero)
 (add_neg : ∏ x : carrier, add x (neg x) = zero)
 (add_comm : ∏ x y : carrier, add x y = add y x)
 (mul : carrier → carrier → carrier)
 (mul_assoc : ∏ a b c : carrier, mul (mul a b) c = mul a (mul b c)) (one : carrier)
 (one_mul : ∏ a : carrier, mul one a = a) (mul_one : ∏ a : carrier, mul a one = a)
 (distrib_left : ∏ x y z : carrier, mul x (add y z) = add (mul x y) (mul x z))
 (distrib_right : ∏ x y z : carrier, mul (add x y) z = add (mul x z) (mul y z)),
 P
   {|
     Ring.carrier := carrier;
     Ring.carrier_set := carrier_set;
     Ring.zero := zero;
     Ring.add := add;
     Ring.neg := neg;
     Ring.add_assoc := add_assoc;
     Ring.zero_add := zero_add;
     Ring.add_zero := add_zero;
     Ring.neg_add := neg_add;
     Ring.add_neg := add_neg;
     Ring.add_comm := add_comm;
     Ring.mul := mul;
     Ring.mul_assoc := mul_assoc;
     Ring.one := one;
     Ring.one_mul := one_mul;
     Ring.mul_one := mul_one;
     Ring.distrib_left := distrib_left;
     Ring.distrib_right := distrib_right
   |})
→ ∏ r : Ring, P r
```

### Ring.Ring_rec

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ P : Ring → Set,
(∏ (carrier : Type) (carrier_set : is_set carrier) (zero : carrier)
 (add : carrier → carrier → carrier) (neg : carrier → carrier)
 (add_assoc : ∏ x y z : carrier, add (add x y) z = add x (add y z))
 (zero_add : ∏ x : carrier, add zero x = x)
 (add_zero : ∏ x : carrier, add x zero = x)
 (neg_add : ∏ x : carrier, add (neg x) x = zero)
 (add_neg : ∏ x : carrier, add x (neg x) = zero)
 (add_comm : ∏ x y : carrier, add x y = add y x)
 (mul : carrier → carrier → carrier)
 (mul_assoc : ∏ a b c : carrier, mul (mul a b) c = mul a (mul b c)) (one : carrier)
 (one_mul : ∏ a : carrier, mul one a = a) (mul_one : ∏ a : carrier, mul a one = a)
 (distrib_left : ∏ x y z : carrier, mul x (add y z) = add (mul x y) (mul x z))
 (distrib_right : ∏ x y z : carrier, mul (add x y) z = add (mul x z) (mul y z)),
 P
   {|
     Ring.carrier := carrier;
     Ring.carrier_set := carrier_set;
     Ring.zero := zero;
     Ring.add := add;
     Ring.neg := neg;
     Ring.add_assoc := add_assoc;
     Ring.zero_add := zero_add;
     Ring.add_zero := add_zero;
     Ring.neg_add := neg_add;
     Ring.add_neg := add_neg;
     Ring.add_comm := add_comm;
     Ring.mul := mul;
     Ring.mul_assoc := mul_assoc;
     Ring.one := one;
     Ring.one_mul := one_mul;
     Ring.mul_one := mul_one;
     Ring.distrib_left := distrib_left;
     Ring.distrib_right := distrib_right
   |})
→ ∏ r : Ring, P r
```

### Ring.Ring_sind

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ P : Ring → SProp,
(∏ (carrier : Type) (carrier_set : is_set carrier) (zero : carrier)
 (add : carrier → carrier → carrier) (neg : carrier → carrier)
 (add_assoc : ∏ x y z : carrier, add (add x y) z = add x (add y z))
 (zero_add : ∏ x : carrier, add zero x = x)
 (add_zero : ∏ x : carrier, add x zero = x)
 (neg_add : ∏ x : carrier, add (neg x) x = zero)
 (add_neg : ∏ x : carrier, add x (neg x) = zero)
 (add_comm : ∏ x y : carrier, add x y = add y x)
 (mul : carrier → carrier → carrier)
 (mul_assoc : ∏ a b c : carrier, mul (mul a b) c = mul a (mul b c)) (one : carrier)
 (one_mul : ∏ a : carrier, mul one a = a) (mul_one : ∏ a : carrier, mul a one = a)
 (distrib_left : ∏ x y z : carrier, mul x (add y z) = add (mul x y) (mul x z))
 (distrib_right : ∏ x y z : carrier, mul (add x y) z = add (mul x z) (mul y z)),
 P
   {|
     Ring.carrier := carrier;
     Ring.carrier_set := carrier_set;
     Ring.zero := zero;
     Ring.add := add;
     Ring.neg := neg;
     Ring.add_assoc := add_assoc;
     Ring.zero_add := zero_add;
     Ring.add_zero := add_zero;
     Ring.neg_add := neg_add;
     Ring.add_neg := add_neg;
     Ring.add_comm := add_comm;
     Ring.mul := mul;
     Ring.mul_assoc := mul_assoc;
     Ring.one := one;
     Ring.one_mul := one_mul;
     Ring.mul_one := mul_one;
     Ring.distrib_left := distrib_left;
     Ring.distrib_right := distrib_right
   |})
→ ∏ r : Ring, P r
```

### Ring.carrier

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
Ring → Type
```

### Ring.carrier_set

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ r : Ring, is_set r
```

### Ring.zero

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ r : Ring, r
```

### Ring.add

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ r : Ring, r → r → r
```

### Ring.neg

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ r : Ring, r → r
```

### Ring.add_assoc

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (r : Ring) (x y z : r),
Ring.add r (Ring.add r x y) z = Ring.add r x (Ring.add r y z)
```

### Ring.zero_add

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (r : Ring) (x : r), Ring.add r (Ring.zero r) x = x
```

### Ring.add_zero

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (r : Ring) (x : r), Ring.add r x (Ring.zero r) = x
```

### Ring.neg_add

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (r : Ring) (x : r), Ring.add r (Ring.neg r x) x = Ring.zero r
```

### Ring.add_neg

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (r : Ring) (x : r), Ring.add r x (Ring.neg r x) = Ring.zero r
```

### Ring.add_comm

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (r : Ring) (x y : r), Ring.add r x y = Ring.add r y x
```

### Ring.mul

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ r : Ring, r → r → r
```

### Ring.mul_assoc

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (r : Ring) (a b c : r),
Ring.mul r (Ring.mul r a b) c = Ring.mul r a (Ring.mul r b c)
```

### Ring.one

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ r : Ring, r
```

### Ring.one_mul

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (r : Ring) (a : r), Ring.mul r (Ring.one r) a = a
```

### Ring.mul_one

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (r : Ring) (a : r), Ring.mul r a (Ring.one r) = a
```

### Ring.distrib_left

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (r : Ring) (x y z : r),
Ring.mul r x (Ring.add r y z) = Ring.add r (Ring.mul r x y) (Ring.mul r x z)
```

### Ring.distrib_right

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (r : Ring) (x y z : r),
Ring.mul r (Ring.add r x y) z = Ring.add r (Ring.mul r x z) (Ring.mul r y z)
```

### Ring.additive

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
Ring → AbelianGroup
```

### Ring.multiplicative

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
Ring → Monoid
```

### Ring.carrier_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
Type → Type
```

### Ring.carrier_set_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ carrier : Type, is_set carrier → Type
```

### Ring.zero_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ carrier : Type, carrier → Type
```

### Ring.add_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ carrier : Type, (carrier → carrier → carrier) → Type
```

### Ring.neg_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ carrier : Type, (carrier → carrier) → Type
```

### Ring.add_assoc_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (carrier : Type) (add : carrier → carrier → carrier),
(∏ x y z : carrier, add (add x y) z = add x (add y z)) → Type
```

### Ring.zero_add_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (carrier : Type) (zero : carrier) (add : carrier → carrier → carrier),
(∏ x : carrier, add zero x = x) → Type
```

### Ring.add_zero_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (carrier : Type) (zero : carrier) (add : carrier → carrier → carrier),
(∏ x : carrier, add x zero = x) → Type
```

### Ring.neg_add_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (carrier : Type) (zero : carrier) (add : carrier → carrier → carrier)
(neg : carrier → carrier), (∏ x : carrier, add (neg x) x = zero) → Type
```

### Ring.add_neg_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (carrier : Type) (zero : carrier) (add : carrier → carrier → carrier)
(neg : carrier → carrier), (∏ x : carrier, add x (neg x) = zero) → Type
```

### Ring.add_comm_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (carrier : Type) (add : carrier → carrier → carrier),
(∏ x y : carrier, add x y = add y x) → Type
```

### Ring.mul_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ carrier : Type, (carrier → carrier → carrier) → Type
```

### Ring.mul_assoc_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (carrier : Type) (mul : carrier → carrier → carrier),
(∏ a b c : carrier, mul (mul a b) c = mul a (mul b c)) → Type
```

### Ring.one_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ carrier : Type, carrier → Type
```

### Ring.one_mul_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (carrier : Type) (mul : carrier → carrier → carrier) (one : carrier),
(∏ a : carrier, mul one a = a) → Type
```

### Ring.mul_one_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (carrier : Type) (mul : carrier → carrier → carrier) (one : carrier),
(∏ a : carrier, mul a one = a) → Type
```

### Ring.distrib_left_pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (carrier : Type) (add mul : carrier → carrier → carrier),
(∏ x y z : carrier, mul x (add y z) = add (mul x y) (mul x z)) → Type
```

### Ring.pred

[Line 23](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Rings.v#L23) · definition

```text
∏ (carrier : Type) (add mul : carrier → carrier → carrier),
(∏ x y z : carrier, mul (add x y) z = add (mul x z) (mul y z)) → Type
```
