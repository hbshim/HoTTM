# Groups

[One set with two operations](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Algebra.md) · [Subject index](https://github.com/hbshim/HoTTM/blob/main/docs/number-systems/Index.md) · [Source](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v)

```text
Require Import HoTTM.Mathematics.Algebra.Groups.
```

## Definitions and results

### subgroup_carrier

[Line 25](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L25) · definition

```text
∏ {G : Group}, Subgroup G → Type
```

### subgroup_group

[Line 27](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L27) · definition

```text
∏ {G : Group}, Subgroup G → Group
```

### subgroup_inclusion

[Line 46](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L46) · definition

```text
∏ {G : Group} (H : Subgroup G), GroupHom (subgroup_group H) G
```

### undo_left

[Line 60](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L60) · definition

```text
∏ (G : Group) (x y : G),
Group.multiply G (Group.inverse G x) (Group.multiply G x y) = y
```

### group_cancel_left

[Line 62](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L62) · definition

```text
∏ (G : Group) (a x y : G), Group.multiply G a x = Group.multiply G a y → x = y
```

### group_power

[Line 64](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L64) · definition

```text
∏ G : Group, G → N → G
```

### power_add

[Line 67](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L67) · definition

```text
∏ (G : Group) (x : G) (n m : N),
group_power G x (n + m) = Group.multiply G (group_power G x n) (group_power G x m)
```

### power_one

[Line 72](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L72) · definition

```text
∏ (G : Group) (x : G), group_power G x 1 = x
```

### power_multiply

[Line 73](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L73) · definition

```text
∏ (G : Group) (x : G) (n m : N),
group_power G x (n * m) = group_power G (group_power G x m) n
```

### power_identity

[Line 77](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L77) · definition

```text
∏ (G : Group) (n : N), group_power G (Group.identity G) n = Group.identity G
```

### power_of_multiple

[Line 79](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L79) · definition

```text
∏ (G : Group) (x : G) (m : N),
group_power G x m = Group.identity G
→ ∏ k : N, group_power G x (m * k) = Group.identity G
```

### hom_power

[Line 83](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L83) · definition

```text
∏ {G K : Group} (f : GroupHom G K) (x : G) (n : N),
f (group_power G x n) = group_power K (f x) n
```

### cyclic_subgroup

[Line 98](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L98) · definition

```text
∏ {G : Group}, G → Subgroup G
```

### cyclic_least

[Line 109](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L109) · definition

```text
∏ {G : Group} (x : G) (H : Subgroup G),
Subgroup.member H x
→ ∏ a : G, Subgroup.member (cyclic_subgroup x) a → Subgroup.member H a
```

### power_word

[Line 118](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L118) · definition

```text
∏ {G : Group} (x : G) (n : N), GeneratedBy x (group_power G x n)
```

## Structures and generated fields

### Group.Group

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · inductive

```text
Type
```

### Group.Build_Group

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · constructor

```text
∏ carrier : Type,
is_set carrier
→ ∏ (identity : carrier) (multiply : carrier → carrier → carrier)
  (inverse : carrier → carrier),
  (∏ x y z : carrier, multiply (multiply x y) z = multiply x (multiply y z))
  → (∏ x : carrier, multiply identity x = x)
    → (∏ x : carrier, multiply x identity = x)
      → (∏ x : carrier, multiply (inverse x) x = identity)
        → (∏ x : carrier, multiply x (inverse x) = identity) → Group
```

### Group.Group_rect

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ P : Group → Type,
(∏ (carrier : Type) (carrier_set : is_set carrier) (identity : carrier)
 (multiply : carrier → carrier → carrier) (inverse : carrier → carrier)
 (associative : ∏ x y z : carrier,
                multiply (multiply x y) z = multiply x (multiply y z))
 (identity_left : ∏ x : carrier, multiply identity x = x)
 (identity_right : ∏ x : carrier, multiply x identity = x)
 (inverse_left : ∏ x : carrier, multiply (inverse x) x = identity)
 (inverse_right : ∏ x : carrier, multiply x (inverse x) = identity),
 P
   {|
     Group.carrier := carrier;
     Group.carrier_set := carrier_set;
     Group.identity := identity;
     Group.multiply := multiply;
     Group.inverse := inverse;
     Group.associative := associative;
     Group.identity_left := identity_left;
     Group.identity_right := identity_right;
     Group.inverse_left := inverse_left;
     Group.inverse_right := inverse_right
   |})
→ ∏ g : Group, P g
```

### Group.Group_ind

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ P : Group → Prop,
(∏ (carrier : Type) (carrier_set : is_set carrier) (identity : carrier)
 (multiply : carrier → carrier → carrier) (inverse : carrier → carrier)
 (associative : ∏ x y z : carrier,
                multiply (multiply x y) z = multiply x (multiply y z))
 (identity_left : ∏ x : carrier, multiply identity x = x)
 (identity_right : ∏ x : carrier, multiply x identity = x)
 (inverse_left : ∏ x : carrier, multiply (inverse x) x = identity)
 (inverse_right : ∏ x : carrier, multiply x (inverse x) = identity),
 P
   {|
     Group.carrier := carrier;
     Group.carrier_set := carrier_set;
     Group.identity := identity;
     Group.multiply := multiply;
     Group.inverse := inverse;
     Group.associative := associative;
     Group.identity_left := identity_left;
     Group.identity_right := identity_right;
     Group.inverse_left := inverse_left;
     Group.inverse_right := inverse_right
   |})
→ ∏ g : Group, P g
```

### Group.Group_rec

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ P : Group → Set,
(∏ (carrier : Type) (carrier_set : is_set carrier) (identity : carrier)
 (multiply : carrier → carrier → carrier) (inverse : carrier → carrier)
 (associative : ∏ x y z : carrier,
                multiply (multiply x y) z = multiply x (multiply y z))
 (identity_left : ∏ x : carrier, multiply identity x = x)
 (identity_right : ∏ x : carrier, multiply x identity = x)
 (inverse_left : ∏ x : carrier, multiply (inverse x) x = identity)
 (inverse_right : ∏ x : carrier, multiply x (inverse x) = identity),
 P
   {|
     Group.carrier := carrier;
     Group.carrier_set := carrier_set;
     Group.identity := identity;
     Group.multiply := multiply;
     Group.inverse := inverse;
     Group.associative := associative;
     Group.identity_left := identity_left;
     Group.identity_right := identity_right;
     Group.inverse_left := inverse_left;
     Group.inverse_right := inverse_right
   |})
→ ∏ g : Group, P g
```

### Group.Group_sind

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ P : Group → SProp,
(∏ (carrier : Type) (carrier_set : is_set carrier) (identity : carrier)
 (multiply : carrier → carrier → carrier) (inverse : carrier → carrier)
 (associative : ∏ x y z : carrier,
                multiply (multiply x y) z = multiply x (multiply y z))
 (identity_left : ∏ x : carrier, multiply identity x = x)
 (identity_right : ∏ x : carrier, multiply x identity = x)
 (inverse_left : ∏ x : carrier, multiply (inverse x) x = identity)
 (inverse_right : ∏ x : carrier, multiply x (inverse x) = identity),
 P
   {|
     Group.carrier := carrier;
     Group.carrier_set := carrier_set;
     Group.identity := identity;
     Group.multiply := multiply;
     Group.inverse := inverse;
     Group.associative := associative;
     Group.identity_left := identity_left;
     Group.identity_right := identity_right;
     Group.inverse_left := inverse_left;
     Group.inverse_right := inverse_right
   |})
→ ∏ g : Group, P g
```

### Group.carrier

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
Group → Type
```

### Group.carrier_set

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ g : Group, is_set g
```

### Group.identity

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ g : Group, g
```

### Group.multiply

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ g : Group, g → g → g
```

### Group.inverse

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ g : Group, g → g
```

### Group.associative

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ (g : Group) (x y z : g),
Group.multiply g (Group.multiply g x y) z =
Group.multiply g x (Group.multiply g y z)
```

### Group.identity_left

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ (g : Group) (x : g), Group.multiply g (Group.identity g) x = x
```

### Group.identity_right

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ (g : Group) (x : g), Group.multiply g x (Group.identity g) = x
```

### Group.inverse_left

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ (g : Group) (x : g), Group.multiply g (Group.inverse g x) x = Group.identity g
```

### Group.inverse_right

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ (g : Group) (x : g), Group.multiply g x (Group.inverse g x) = Group.identity g
```

### Group.carrier_pred

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
Type → Type
```

### Group.carrier_set_pred

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ carrier : Type, is_set carrier → Type
```

### Group.identity_pred

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ carrier : Type, carrier → Type
```

### Group.multiply_pred

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ carrier : Type, (carrier → carrier → carrier) → Type
```

### Group.inverse_pred

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ carrier : Type, (carrier → carrier) → Type
```

### Group.associative_pred

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ (carrier : Type) (multiply : carrier → carrier → carrier),
(∏ x y z : carrier, multiply (multiply x y) z = multiply x (multiply y z)) → Type
```

### Group.identity_left_pred

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ (carrier : Type) (identity : carrier) (multiply : carrier → carrier → carrier),
(∏ x : carrier, multiply identity x = x) → Type
```

### Group.identity_right_pred

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ (carrier : Type) (identity : carrier) (multiply : carrier → carrier → carrier),
(∏ x : carrier, multiply x identity = x) → Type
```

### Group.inverse_left_pred

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ (carrier : Type) (identity : carrier) (multiply : carrier → carrier → carrier)
(inverse : carrier → carrier),
(∏ x : carrier, multiply (inverse x) x = identity) → Type
```

### Group.pred

[Line 8](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L8) · definition

```text
∏ (carrier : Type) (identity : carrier) (multiply : carrier → carrier → carrier)
(inverse : carrier → carrier),
(∏ x : carrier, multiply x (inverse x) = identity) → Type
```

### GroupHom.GroupHom

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L16) · inductive

```text
Group → Group → Type
```

### GroupHom.Build_GroupHom

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L16) · constructor

```text
∏ (G K : Group) (map : G → K),
map (Group.identity G) = Group.identity K
→ (∏ x y : G, map (Group.multiply G x y) = Group.multiply K (map x) (map y))
  → GroupHom G K
```

### GroupHom.GroupHom_rect

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L16) · definition

```text
∏ (G K : Group) (P : GroupHom G K → Type),
(∏ (map : G → K) (preserves_identity : map (Group.identity G) = Group.identity K)
 (preserves_product : ∏ x y : G,
                      map (Group.multiply G x y) = Group.multiply K (map x) (map y)),
 P
   {|
     GroupHom.map := map;
     GroupHom.preserves_identity := preserves_identity;
     GroupHom.preserves_product := preserves_product
   |})
→ ∏ g : GroupHom G K, P g
```

### GroupHom.GroupHom_ind

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L16) · definition

```text
∏ (G K : Group) (P : GroupHom G K → Prop),
(∏ (map : G → K) (preserves_identity : map (Group.identity G) = Group.identity K)
 (preserves_product : ∏ x y : G,
                      map (Group.multiply G x y) = Group.multiply K (map x) (map y)),
 P
   {|
     GroupHom.map := map;
     GroupHom.preserves_identity := preserves_identity;
     GroupHom.preserves_product := preserves_product
   |})
→ ∏ g : GroupHom G K, P g
```

### GroupHom.GroupHom_rec

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L16) · definition

```text
∏ (G K : Group) (P : GroupHom G K → Set),
(∏ (map : G → K) (preserves_identity : map (Group.identity G) = Group.identity K)
 (preserves_product : ∏ x y : G,
                      map (Group.multiply G x y) = Group.multiply K (map x) (map y)),
 P
   {|
     GroupHom.map := map;
     GroupHom.preserves_identity := preserves_identity;
     GroupHom.preserves_product := preserves_product
   |})
→ ∏ g : GroupHom G K, P g
```

### GroupHom.GroupHom_sind

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L16) · definition

```text
∏ (G K : Group) (P : GroupHom G K → SProp),
(∏ (map : G → K) (preserves_identity : map (Group.identity G) = Group.identity K)
 (preserves_product : ∏ x y : G,
                      map (Group.multiply G x y) = Group.multiply K (map x) (map y)),
 P
   {|
     GroupHom.map := map;
     GroupHom.preserves_identity := preserves_identity;
     GroupHom.preserves_product := preserves_product
   |})
→ ∏ g : GroupHom G K, P g
```

### GroupHom.map

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L16) · definition

```text
∏ {G K : Group}, GroupHom G K → G → K
```

### GroupHom.preserves_identity

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L16) · definition

```text
∏ {G K : Group} (g : GroupHom G K), g (Group.identity G) = Group.identity K
```

### GroupHom.preserves_product

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L16) · definition

```text
∏ {G K : Group} (g : GroupHom G K) (x y : G),
g (Group.multiply G x y) = Group.multiply K (g x) (g y)
```

### GroupHom.map_pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L16) · definition

```text
∏ G K : Group, (G → K) → Type
```

### GroupHom.preserves_identity_pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L16) · definition

```text
∏ (G K : Group) (map : G → K), map (Group.identity G) = Group.identity K → Type
```

### GroupHom.pred

[Line 16](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L16) · definition

```text
∏ (G K : Group) (map : G → K),
(∏ x y : G, map (Group.multiply G x y) = Group.multiply K (map x) (map y)) → Type
```

### Subgroup.Subgroup

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L21) · inductive

```text
Group → Type
```

### Subgroup.Build_Subgroup

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L21) · constructor

```text
∏ (G : Group) (member : G → HProp),
member (Group.identity G)
→ (∏ x y : G, member x → member y → member (Group.multiply G x y))
  → (∏ x : G, member x → member (Group.inverse G x)) → Subgroup G
```

### Subgroup.Subgroup_rect

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L21) · definition

```text
∏ (G : Group) (P : Subgroup G → Type),
(∏ (member : G → HProp) (contains_identity : member (Group.identity G))
 (closed_product : ∏ x y : G, member x → member y → member (Group.multiply G x y))
 (closed_inverse : ∏ x : G, member x → member (Group.inverse G x)),
 P
   {|
     Subgroup.member := member;
     Subgroup.contains_identity := contains_identity;
     Subgroup.closed_product := closed_product;
     Subgroup.closed_inverse := closed_inverse
   |})
→ ∏ s : Subgroup G, P s
```

### Subgroup.Subgroup_ind

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L21) · definition

```text
∏ (G : Group) (P : Subgroup G → Prop),
(∏ (member : G → HProp) (contains_identity : member (Group.identity G))
 (closed_product : ∏ x y : G, member x → member y → member (Group.multiply G x y))
 (closed_inverse : ∏ x : G, member x → member (Group.inverse G x)),
 P
   {|
     Subgroup.member := member;
     Subgroup.contains_identity := contains_identity;
     Subgroup.closed_product := closed_product;
     Subgroup.closed_inverse := closed_inverse
   |})
→ ∏ s : Subgroup G, P s
```

### Subgroup.Subgroup_rec

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L21) · definition

```text
∏ (G : Group) (P : Subgroup G → Set),
(∏ (member : G → HProp) (contains_identity : member (Group.identity G))
 (closed_product : ∏ x y : G, member x → member y → member (Group.multiply G x y))
 (closed_inverse : ∏ x : G, member x → member (Group.inverse G x)),
 P
   {|
     Subgroup.member := member;
     Subgroup.contains_identity := contains_identity;
     Subgroup.closed_product := closed_product;
     Subgroup.closed_inverse := closed_inverse
   |})
→ ∏ s : Subgroup G, P s
```

### Subgroup.Subgroup_sind

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L21) · definition

```text
∏ (G : Group) (P : Subgroup G → SProp),
(∏ (member : G → HProp) (contains_identity : member (Group.identity G))
 (closed_product : ∏ x y : G, member x → member y → member (Group.multiply G x y))
 (closed_inverse : ∏ x : G, member x → member (Group.inverse G x)),
 P
   {|
     Subgroup.member := member;
     Subgroup.contains_identity := contains_identity;
     Subgroup.closed_product := closed_product;
     Subgroup.closed_inverse := closed_inverse
   |})
→ ∏ s : Subgroup G, P s
```

### Subgroup.member

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L21) · definition

```text
∏ {G : Group}, Subgroup G → G → HProp
```

### Subgroup.contains_identity

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L21) · definition

```text
∏ {G : Group} (s : Subgroup G), Subgroup.member s (Group.identity G)
```

### Subgroup.closed_product

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L21) · definition

```text
∏ {G : Group} (s : Subgroup G) (x y : G),
Subgroup.member s x
→ Subgroup.member s y → Subgroup.member s (Group.multiply G x y)
```

### Subgroup.closed_inverse

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L21) · definition

```text
∏ {G : Group} (s : Subgroup G) (x : G),
Subgroup.member s x → Subgroup.member s (Group.inverse G x)
```

### Subgroup.member_pred

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L21) · definition

```text
∏ G : Group, (G → HProp) → Type
```

### Subgroup.contains_identity_pred

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L21) · definition

```text
∏ (G : Group) (member : G → HProp), member (Group.identity G) → Type
```

### Subgroup.closed_product_pred

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L21) · definition

```text
∏ (G : Group) (member : G → HProp),
(∏ x y : G, member x → member y → member (Group.multiply G x y)) → Type
```

### Subgroup.pred

[Line 21](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L21) · definition

```text
∏ (G : Group) (member : G → HProp),
(∏ x : G, member x → member (Group.inverse G x)) → Type
```

## Inductives and rules

### GeneratedBy

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L88) · inductive

```text
∏ {G : Group}, G → G → Type
```

### generator_word

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L88) · constructor

```text
∏ {G : Group} {x : G}, GeneratedBy x x
```

### identity_word

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L88) · constructor

```text
∏ {G : Group} {x : G}, GeneratedBy x (Group.identity G)
```

### product_word

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L88) · constructor

```text
∏ {G : Group} {x a b : G},
GeneratedBy x a → GeneratedBy x b → GeneratedBy x (Group.multiply G a b)
```

### inverse_word

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L88) · constructor

```text
∏ {G : Group} {x a : G}, GeneratedBy x a → GeneratedBy x (Group.inverse G a)
```

### GeneratedBy_rect

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L88) · definition

```text
∏ (G : Group) (x : G) (P : ∏ c : G, GeneratedBy x c → Type),
P x generator_word
→ P (Group.identity G) identity_word
  → (∏ (a b : G) (g : GeneratedBy x a),
     P a g
     → ∏ g0 : GeneratedBy x b,
       P b g0 → P (Group.multiply G a b) (product_word g g0))
    → (∏ (a : G) (g : GeneratedBy x a),
       P a g → P (Group.inverse G a) (inverse_word g))
      → ∏ (c : G) (g : GeneratedBy x c), P c g
```

### GeneratedBy_ind

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L88) · definition

```text
∏ (G : Group) (x : G) (P : ∏ c : G, GeneratedBy x c → Prop),
P x generator_word
→ P (Group.identity G) identity_word
  → (∏ (a b : G) (g : GeneratedBy x a),
     P a g
     → ∏ g0 : GeneratedBy x b,
       P b g0 → P (Group.multiply G a b) (product_word g g0))
    → (∏ (a : G) (g : GeneratedBy x a),
       P a g → P (Group.inverse G a) (inverse_word g))
      → ∏ (c : G) (g : GeneratedBy x c), P c g
```

### GeneratedBy_rec

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L88) · definition

```text
∏ (G : Group) (x : G) (P : ∏ c : G, GeneratedBy x c → Set),
P x generator_word
→ P (Group.identity G) identity_word
  → (∏ (a b : G) (g : GeneratedBy x a),
     P a g
     → ∏ g0 : GeneratedBy x b,
       P b g0 → P (Group.multiply G a b) (product_word g g0))
    → (∏ (a : G) (g : GeneratedBy x a),
       P a g → P (Group.inverse G a) (inverse_word g))
      → ∏ (c : G) (g : GeneratedBy x c), P c g
```

### GeneratedBy_sind

[Line 88](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L88) · definition

```text
∏ (G : Group) (x : G) (P : ∏ c : G, GeneratedBy x c → SProp),
P x generator_word
→ P (Group.identity G) identity_word
  → (∏ (a b : G) (g : GeneratedBy x a),
     P a g
     → ∏ g0 : GeneratedBy x b,
       P b g0 → P (Group.multiply G a b) (product_word g g0))
    → (∏ (a : G) (g : GeneratedBy x a),
       P a g → P (Group.inverse G a) (inverse_word g))
      → ∏ (c : G) (g : GeneratedBy x c), P c g
```

## Notation in context

[Line 2](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L2) · `Local Notation N := Nat.`

[Line 4](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L4) · `Local Infix "*" := nat_mul : nat_scope.`

[Line 57](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L57) · `Local Infix "⋆" := (Group.multiply G) : fermat_group_scope.`

[Line 59](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Algebra/Groups.v#L59) · `Local Notation e := (Group.identity G).`
