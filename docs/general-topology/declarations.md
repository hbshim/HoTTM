# General topology declaration index

[Guide](../general-topology.md) · [Choosing an interface](interfaces.md) · [Migration](interfaces.md#Migrating%20an%20earlier%20client)

Each subject links to a chapter and each declaration to its defining source line. Use the file name to qualify a short name if imports introduce a collision, for example `Attaching.cocone`. Generated names link to the field or declaration that generates them. The type after each mathematical name is the printed type with implicit parameters exposed. Use `Check` without `@` to see the ordinary calling convention. Source order is retained within each group.

Structure construction uses the named literal syntax. [Interface notes](interfaces.md) explain generated predicates, parent coercions and fixed-parent data. See [metric comparisons and addition](metrics.md#Distances%20and%20radii). For the three subset infixes see [inclusion](../../Mathematics/Subsets.v#L22), [intersection and union](../../Mathematics/Subsets.v#L42).

- [Subsets, topologies and bases](#Subsets%2C%20topologies%20and%20bases) · [Chapter 1](spaces.md)
- [Local and global operators](#Local%20and%20global%20operators) · [Chapter 2](operators.md)
- [Continuity and identity](#Continuity%20and%20identity) · [Chapter 3](maps.md)
- [Constructions](#Constructions) · [Chapter 4](constructions.md)
- [Convergence](#Convergence) · [Chapter 5](convergence.md)
- [Separation and compactness](#Separation%20and%20compactness) · [Chapter 6](compactness.md)
- [Connectedness](#Connectedness) · [Chapter 7](connectedness.md)
- [Categorical constructions](#Categorical%20constructions) · [Chapter 8](category.md)
- [Uniformities and proximity](#Uniformities%20and%20proximity) · [Chapter 9](uniformity.md)
- [Spaces of functions](#Spaces%20of%20functions) · [Chapter 10](functions.md)
- [Metric spaces](#Metric%20spaces) · [Chapter 11](metrics.md)

## Subsets, topologies and bases

[Read chapter 1](spaces.md) · [Contents](#General%20topology%20declaration%20index)

### Subsets

[Subsets.v](../../Mathematics/Subsets.v) · [Chapter 1](spaces.md)

- [`Subset`](../../Mathematics/Subsets.v#L5) has type `Type → Type`.
- [`subset_classifier_set`](../../Mathematics/Subsets.v#L7) has type `is_set HProp`.
- [`subset_points_set`](../../Mathematics/Subsets.v#L14) has type `∏ X : Type, is_set X → ∏ A : Subset X, is_set (∑ x : X, A x)`.
- [`included`](../../Mathematics/Subsets.v#L17) has type `∏ X : Type, Subset X → Subset X → HProp`.
- [`subset_ext`](../../Mathematics/Subsets.v#L25) has type `∏ (X : Type) (A B : Subset X), (A ⊆ B)%subset → (B ⊆ A)%subset → A = B`.
- [`empty`](../../Mathematics/Subsets.v#L29) has type `∏ X : Type, Subset X`.
- [`full`](../../Mathematics/Subsets.v#L30) has type `∏ X : Type, Subset X`.
- [`meet`](../../Mathematics/Subsets.v#L31) has type `∏ X : Type, Subset X → Subset X → Subset X`.
- [`join`](../../Mathematics/Subsets.v#L32) has type `∏ X : Type, Subset X → Subset X → Subset X`.
- [`complement`](../../Mathematics/Subsets.v#L33) has type `∏ X : Type, Subset X → Subset X`.
- [`indexed_union`](../../Mathematics/Subsets.v#L34) has type `∏ X I : Type, (I → Subset X) → Subset X`.
- [`indexed_intersection`](../../Mathematics/Subsets.v#L36) has type `∏ X I : Type, (I → Subset X) → Subset X`.
- [`preimage`](../../Mathematics/Subsets.v#L38) has type `∏ X Y : Type, (X → Y) → Subset Y → Subset X`.
- [`direct_image`](../../Mathematics/Subsets.v#L39) has type `∏ X Y : Type, (X → Y) → Subset X → Subset Y`.
- [`union_intro`](../../Mathematics/Subsets.v#L45) has type `∏ (X I : Type) (F : I → Subset X) (i : I), (F i ⊆ indexed_union F)%subset`.
- [`union_least`](../../Mathematics/Subsets.v#L48) has type `∏ (X I : Type) (F : I → Subset X) (A : Subset X), (∏ i : I, (F i ⊆ A)%subset) → (indexed_union F ⊆ A)%subset`.
- [`subset_refl`](../../Mathematics/Subsets.v#L52) has type `∏ (X : Type) (A : Subset X), (A ⊆ A)%subset`.
- [`complement_involution`](../../Mathematics/Subsets.v#L54) has type `∏ (X : Type) (A : Subset X), complement (complement A) = A`.
- [`complement_reverse`](../../Mathematics/Subsets.v#L58) has type `∏ (X : Type) (A B : Subset X), (A ⊆ B)%subset → (complement B ⊆ complement A)%subset`.
- [`not_join`](../../Mathematics/Subsets.v#L61) has type `∏ (X : Type) (A B : Subset X), complement (A ∪ B)%subset = (complement A ∩ complement B)%subset`.
- [`image_intro`](../../Mathematics/Subsets.v#L69) has type `∏ (X Y : Type) (f : X → Y) (A : Subset X) (x : X), A x → direct_image f A (f x)`.
- [`image_monotone`](../../Mathematics/Subsets.v#L72) has type `∏ (X Y : Type) (f : X → Y) (A B : Subset X), (A ⊆ B)%subset → (direct_image f A ⊆ direct_image f B)%subset`.
- [`image_preimage`](../../Mathematics/Subsets.v#L79) has type `∏ (X Y : Type) (f : X → Y) (A : Subset X) (B : Subset Y), (direct_image f A ⊆ B)%subset ↔ (A ⊆ preimage f B)%subset`.

### Spaces

[Spaces.v](../../Mathematics/Topology/Spaces.v) · [Chapter 1](spaces.md)

- [`local_member`](../../Mathematics/Topology/Spaces.v#L7) has type `∏ X : Type, (Subset X → HProp) → Subset X → X → HProp`.
- [`local_intro`](../../Mathematics/Topology/Spaces.v#L10) has type `∏ (X : Type) (B : Subset X → HProp) (U V : Subset X) (x : X), B V → V x → (V ⊆ U)%subset → local_member B U x`.
- [`local_rec`](../../Mathematics/Topology/Spaces.v#L14) has type `∏ (X : Type) (B : Subset X → HProp) (U : Subset X) (x : X) (H : HProp), (∏ V : Subset X, B V → V x → (V ⊆ U)%subset → H) → local_member B U x → H`.
- [`coarser`](../../Mathematics/Topology/Spaces.v#L49) has type `∏ X : Type, Topology X → Topology X → Type`.
- [`topology_ext`](../../Mathematics/Topology/Spaces.v#L50) has type `∏ (X : Type) (T S : Topology X), coarser T S → coarser S T → T = S`.
- [`open_family_unions`](../../Mathematics/Topology/Spaces.v#L73) has type `∏ X : Type, (Subset X → HProp) → Type`.
- [`open_family_of_topology`](../../Mathematics/Topology/Spaces.v#L77) has type `∏ (X : Type) (T : Topology X), open_family_unions (Topology.is_open T)`.
- [`topology_of_open_family`](../../Mathematics/Topology/Spaces.v#L85) has type `∏ (X : Type) (O : Subset X → HProp), O full → (∏ U V : Subset X, O U → O V → O (U ∩ V)%subset) → open_family_unions O → Topology X`.
- [`closed`](../../Mathematics/Topology/Spaces.v#L95) has type `∏ X : Type, Topology X → Subset X → HProp`.
- [`neighborhood`](../../Mathematics/Topology/Spaces.v#L96) has type `∏ X : Type, Topology X → X → Subset X → HProp`.
- [`open_neighborhood`](../../Mathematics/Topology/Spaces.v#L99) has type `∏ (X : Type) (T : Topology X) (U : Subset X), Topology.is_open T U → ∏ x : X, U x → neighborhood T x U`.
- [`neighborhood_point`](../../Mathematics/Topology/Spaces.v#L102) has type `∏ (X : Type) (T : Topology X) (x : X) (U : Subset X), neighborhood T x U → U x`.
- [`neighborhood_upward`](../../Mathematics/Topology/Spaces.v#L106) has type `∏ (X : Type) (T : Topology X) (x : X) (U V : Subset X), (U ⊆ V)%subset → neighborhood T x U → neighborhood T x V`.
- [`neighborhood_meet`](../../Mathematics/Topology/Spaces.v#L110) has type `∏ (X : Type) (T : Topology X) (x : X) (U V : Subset X), neighborhood T x U → neighborhood T x V → neighborhood T x (U ∩ V)%subset`.
- [`neighborhood_local`](../../Mathematics/Topology/Spaces.v#L118) has type `∏ (X : Type) (T : Topology X) (x : X) (U : Subset X), neighborhood T x U → PropTrunc (∑ V : Subset X, neighborhood T x V × (∏ y : X, V y → neighborhood T y U))`.
- [`open_iff_neighborhood`](../../Mathematics/Topology/Spaces.v#L128) has type `∏ (X : Type) (T : Topology X) (U : Subset X), Topology.is_open T U ↔ (∏ x : X, U x → neighborhood T x U)`.
- [`open_empty`](../../Mathematics/Topology/Spaces.v#L132) has type `∏ (X : Type) (T : Topology X), Topology.is_open T empty`.
- [`open_union`](../../Mathematics/Topology/Spaces.v#L135) has type `∏ (X I : Type) (T : Topology X) (F : I → Subset X), (∏ i : I, Topology.is_open T (F i)) → Topology.is_open T (indexed_union F)`.
- [`open_join`](../../Mathematics/Topology/Spaces.v#L140) has type `∏ (X : Type) (T : Topology X) (U V : Subset X), Topology.is_open T U → Topology.is_open T V → Topology.is_open T (U ∪ V)%subset`.
- [`discrete`](../../Mathematics/Topology/Spaces.v#L149) has type `∏ X : Type, Topology X`.
- [`discrete_finest`](../../Mathematics/Topology/Spaces.v#L153) has type `∏ (X : Type) (T : Topology X), coarser T (discrete X)`.
- [`indiscrete`](../../Mathematics/Topology/Spaces.v#L158) has type `∏ X : Type, Topology X`.
- [`indiscrete_coarsest`](../../Mathematics/Topology/Spaces.v#L167) has type `∏ (X : Type) (T : Topology X), coarser (indiscrete X) T`.
- [`indiscrete_classification`](../../Mathematics/Topology/Spaces.v#L170) has type `∏ (X : Type) (U : Subset X), Topology.is_open (indiscrete X) U ↔ merely ((U = empty) + (U = full))`.
- [`indiscrete_singleton_implies_lem`](../../Mathematics/Topology/Spaces.v#L186) has type `(∏ U : Subset 1, Topology.is_open (indiscrete 1) U → merely ((U = empty) + (U = full))) → LEM`.

**Topology** uses [`Topology.literal`](../../Mathematics/Topology/Spaces.v#L26) for named construction.

- Type, projections and parent views include [`Topology.Topology`](../../Mathematics/Topology/Spaces.v#L26), [`Topology.is_open`](../../Mathematics/Topology/Spaces.v#L27), [`Topology.open_full`](../../Mathematics/Topology/Spaces.v#L28), [`Topology.open_meet`](../../Mathematics/Topology/Spaces.v#L29), [`Topology.open_local`](../../Mathematics/Topology/Spaces.v#L30).
- Predicates and completions include [`Topology.is_open_pred`](../../Mathematics/Topology/Spaces.v#L26), [`Topology.open_full_pred`](../../Mathematics/Topology/Spaces.v#L26), [`Topology.open_meet_pred`](../../Mathematics/Topology/Spaces.v#L26), [`Topology.pred`](../../Mathematics/Topology/Spaces.v#L26).
- Constructor and eliminators include [`Topology.Topology_rect`](../../Mathematics/Topology/Spaces.v#L26), [`Topology.Topology_ind`](../../Mathematics/Topology/Spaces.v#L26), [`Topology.Topology_rec`](../../Mathematics/Topology/Spaces.v#L26), [`Topology.Topology_sind`](../../Mathematics/Topology/Spaces.v#L26), [`Topology.Build_Topology`](../../Mathematics/Topology/Spaces.v#L26).

Parsing aliases include [`is_open`](../../Mathematics/Topology/Spaces.v#L33), [`open_full`](../../Mathematics/Topology/Spaces.v#L34), [`open_meet`](../../Mathematics/Topology/Spaces.v#L35), [`open_local`](../../Mathematics/Topology/Spaces.v#L36), [`topology`](../../Mathematics/Topology/Spaces.v#L47).

**TopologicalSpace** uses [`TopologicalSpace.literal`](../../Mathematics/Topology/Spaces.v#L42) for named construction.

- Type, projections and parent views include [`TopologicalSpace.TopologicalSpace`](../../Mathematics/Topology/Spaces.v#L42), [`TopologicalSpace.carrier`](../../Mathematics/Topology/Spaces.v#L43), [`TopologicalSpace.carrier_set`](../../Mathematics/Topology/Spaces.v#L44), [`TopologicalSpace.topology`](../../Mathematics/Topology/Spaces.v#L45).
- Predicates and completions include [`TopologicalSpace.carrier_pred`](../../Mathematics/Topology/Spaces.v#L42), [`TopologicalSpace.carrier_set_pred`](../../Mathematics/Topology/Spaces.v#L42), [`TopologicalSpace.pred`](../../Mathematics/Topology/Spaces.v#L42).
- Constructor and eliminators include [`TopologicalSpace.TopologicalSpace_rect`](../../Mathematics/Topology/Spaces.v#L42), [`TopologicalSpace.TopologicalSpace_ind`](../../Mathematics/Topology/Spaces.v#L42), [`TopologicalSpace.TopologicalSpace_rec`](../../Mathematics/Topology/Spaces.v#L42), [`TopologicalSpace.TopologicalSpace_sind`](../../Mathematics/Topology/Spaces.v#L42), [`TopologicalSpace.Build_TopologicalSpace`](../../Mathematics/Topology/Spaces.v#L42).

### Bases

[Bases.v](../../Mathematics/Topology/Bases.v) · [Chapter 1](spaces.md)

- [`basic_neighborhood`](../../Mathematics/Topology/Bases.v#L5) has type `∏ X J : Type, (J → Subset X) → X → Subset X → HProp`.
- [`basic_intro`](../../Mathematics/Topology/Bases.v#L8) has type `∏ (X J : Type) (B : J → Subset X) (x : X) (U : Subset X) (i : J), B i x → (B i ⊆ U)%subset → basic_neighborhood B x U`.
- [`basic_open`](../../Mathematics/Topology/Bases.v#L12) has type `∏ X J : Type, (J → Subset X) → Subset X → HProp`.
- [`is_basis`](../../Mathematics/Topology/Bases.v#L15) has type `∏ X J : Type, Topology X → (J → Subset X) → Type`.
- [`union_of_basic_subsets`](../../Mathematics/Topology/Bases.v#L18) has type `∏ X J : Type, (J → Subset X) → Subset X → Subset X`.
- [`basic_union_spec`](../../Mathematics/Topology/Bases.v#L21) has type `∏ (X J : Type) (B : J → Subset X) (U : Subset X) (x : X), basic_neighborhood B x U ↔ union_of_basic_subsets B U x`.
- [`basis_union`](../../Mathematics/Topology/Bases.v#L30) has type `∏ (X J : Type) (T : Topology X) (B : J → Subset X), is_basis T B → ∏ U : Subset X, Topology.is_open T U ↔ (∏ x : X, U x ↔ union_of_basic_subsets B U x)`.
- [`member_basic_open`](../../Mathematics/Topology/Bases.v#L40) has type `∏ (X J : Type) (B : J → Subset X) (i : J), basic_open B (B i)`.
- [`basis_member_open`](../../Mathematics/Topology/Bases.v#L43) has type `∏ (X J : Type) (T : Topology X) (B : J → Subset X), is_basis T B → ∏ i : J, Topology.is_open T (B i)`.
- [`basis_topology`](../../Mathematics/Topology/Bases.v#L51) has type `∏ (X J : Type) (B : J → Subset X), (∏ x : X, exists_merely (λ i : J ↦ B i x)) → (∏ (i j : J) (x : X), B i x → B j x → basic_neighborhood B x (B i ∩ B j)%subset) → Topology X`.
- [`basis_generated`](../../Mathematics/Topology/Bases.v#L67) has type `∏ (X J : Type) (B : J → Subset X) (cover : ∏ x : X, exists_merely (λ i : J ↦ B i x)) (refine_meet : ∏ (i j : J) (x : X), B i x → B j x → basic_neighborhood B x (B i ∩ B j)%subset), is_basis (basis_topology B cover refine_meet) B`.
- [`basis_covers`](../../Mathematics/Topology/Bases.v#L70) has type `∏ (X J : Type) (T : Topology X) (B : J → Subset X), is_basis T B → ∏ x : X, exists_merely (λ i : J ↦ B i x)`.
- [`basis_refines_meet`](../../Mathematics/Topology/Bases.v#L77) has type `∏ (X J : Type) (T : Topology X) (B : J → Subset X), is_basis T B → ∏ (i j : J) (x : X), B i x → B j x → basic_neighborhood B x (B i ∩ B j)%subset`.
- [`basis_neighborhood`](../../Mathematics/Topology/Bases.v#L82) has type `∏ (X J : Type) (T : Topology X) (B : J → Subset X), is_basis T B → ∏ (x : X) (U : Subset X), neighborhood T x U ↔ basic_neighborhood B x U`.
- [`FiniteMeet`](../../Mathematics/Topology/Bases.v#L96) has type `Type → Type`.
- [`meet_unit`](../../Mathematics/Topology/Bases.v#L97) has type `∏ J : Type, FiniteMeet J`.
- [`meet_generator`](../../Mathematics/Topology/Bases.v#L98) has type `∏ J : Type, J → FiniteMeet J`.
- [`meet_pair`](../../Mathematics/Topology/Bases.v#L99) has type `∏ J : Type, FiniteMeet J → FiniteMeet J → FiniteMeet J`.
- [`finite_meet`](../../Mathematics/Topology/Bases.v#L104) has type `∏ X J : Type, (J → Subset X) → FiniteMeet J → Subset X`.
- [`generated_topology`](../../Mathematics/Topology/Bases.v#L111) has type `∏ X J : Type, (J → Subset X) → Topology X`.
- [`subbasis`](../../Mathematics/Topology/Bases.v#L118) has type `∏ X J : Type, Topology X → (J → Subset X) → Type`.
- [`subbasis_generated`](../../Mathematics/Topology/Bases.v#L120) has type `∏ (X J : Type) (S : J → Subset X), subbasis (generated_topology S) S`.
- [`generator_open`](../../Mathematics/Topology/Bases.v#L123) has type `∏ (X J : Type) (S : J → Subset X) (j : J), Topology.is_open (generated_topology S) (S j)`.
- [`finite_meet_open`](../../Mathematics/Topology/Bases.v#L126) has type `∏ (X J : Type) (T : Topology X) (S : J → Subset X), (∏ j : J, Topology.is_open T (S j)) → ∏ m : FiniteMeet J, Topology.is_open T (finite_meet S m)`.
- [`generated_least`](../../Mathematics/Topology/Bases.v#L135) has type `∏ (X J : Type) (T : Topology X) (S : J → Subset X), (∏ j : J, Topology.is_open T (S j)) → coarser (generated_topology S) T`.

Eliminators include [`FiniteMeet_rect`](../../Mathematics/Topology/Bases.v#L96), [`FiniteMeet_ind`](../../Mathematics/Topology/Bases.v#L96), [`FiniteMeet_rec`](../../Mathematics/Topology/Bases.v#L96), [`FiniteMeet_sind`](../../Mathematics/Topology/Bases.v#L96).

## Local and global operators

[Read chapter 2](operators.md) · [Contents](#General%20topology%20declaration%20index)

### Neighborhoods

[Neighborhoods.v](../../Mathematics/Topology/Neighborhoods.v) · [Chapter 2](operators.md)

- [`set_neighborhood`](../../Mathematics/Topology/Neighborhoods.v#L5) has type `∏ X : Type, Topology X → Subset X → Subset X → HProp`.
- [`neighborhood_of_subset`](../../Mathematics/Topology/Neighborhoods.v#L8) has type `∏ (X : Type) (T : Topology X), InteriorOn T → ∏ A N : Subset X, set_neighborhood T A N ↔ (∏ x : X, A x → neighborhood T x N)`.
- [`is_neighborhood_base`](../../Mathematics/Topology/Neighborhoods.v#L20) has type `∏ X J : Type, Topology X → X → (J → Subset X) → Type`.
- [`open_neighborhood_base`](../../Mathematics/Topology/Neighborhoods.v#L23) has type `∏ (X : Type) (T : Topology X) (x : X), is_neighborhood_base T x (λ i : ∑ U : Subset X, Topology.is_open T U × U x ↦ i.1)`.
- [`basis_at`](../../Mathematics/Topology/Neighborhoods.v#L33) has type `∏ (X J : Type) (B : J → Subset X) (x : X), (∑ j : J, B j x) → Subset X`.
- [`restrict_basic_neighborhood`](../../Mathematics/Topology/Neighborhoods.v#L35) has type `∏ (X J : Type) (B : J → Subset X) (x : X) (U : Subset X), basic_neighborhood B x U ↔ basic_neighborhood (basis_at B x) x U`.
- [`basis_iff_local_bases`](../../Mathematics/Topology/Neighborhoods.v#L45) has type `∏ (X J : Type) (T : Topology X) (B : J → Subset X), is_basis T B ↔ (∏ x : X, is_neighborhood_base T x (basis_at B x))`.
- [`interiors_from_basis`](../../Mathematics/Topology/Neighborhoods.v#L59) has type `∏ (X J : Type) (T : Topology X) (B : J → Subset X), is_basis T B → InteriorOn T`.
- [`local_base_member`](../../Mathematics/Topology/Neighborhoods.v#L64) has type `∏ (X J : Type) (T : Topology X) (x : X) (B : J → Subset X), is_neighborhood_base T x B → ∏ i : J, neighborhood T x (B i)`.
- [`local_base_inhabited`](../../Mathematics/Topology/Neighborhoods.v#L68) has type `∏ (X J : Type) (T : Topology X) (x : X) (B : J → Subset X), is_neighborhood_base T x B → PropTrunc J`.
- [`local_base_meet`](../../Mathematics/Topology/Neighborhoods.v#L75) has type `∏ (X J : Type) (T : Topology X) (x : X) (B : J → Subset X), is_neighborhood_base T x B → ∏ i j : J, basic_neighborhood B x (B i ∩ B j)%subset`.
- [`local_base_locality`](../../Mathematics/Topology/Neighborhoods.v#L79) has type `∏ (X : Type) (J : X → Type) (T : Topology X) (B : ∏ x : X, J x → Subset X), (∏ x : X, is_neighborhood_base T x (B x)) → ∏ (x : X) (i : J x), PropTrunc (∑ j : J x, ∏ y : X, B x j y → basic_neighborhood (B y) y (B x i))`.
- [`interior_local_base`](../../Mathematics/Topology/Neighborhoods.v#L88) has type `∏ (X J : Type) (T : Topology X) (x : X) (B : J → Subset X), is_neighborhood_base T x B → ∏ A : Subset X, interior T A x ↔ basic_neighborhood B x A`.
- [`closure_local_base`](../../Mathematics/Topology/Neighborhoods.v#L93) has type `∏ (X J : Type) (T : Topology X) (x : X) (B : J → Subset X), is_neighborhood_base T x B → ∏ A : Subset X, closure T A x ↔ (∏ i : J, (B i ∩ A ⊆ empty)%subset → 0)`.
- [`open_local_base`](../../Mathematics/Topology/Neighborhoods.v#L103) has type `∏ (X : Type) (T : Topology X) (J : X → Type) (B : ∏ x : X, J x → Subset X), (∏ x : X, is_neighborhood_base T x (B x)) → ∏ U : Subset X, Topology.is_open T U ↔ (∏ x : X, U x → basic_neighborhood (B x) x U)`.
- [`closed_local_base`](../../Mathematics/Topology/Neighborhoods.v#L109) has type `∏ (X : Type) (T : Topology X) (J : X → Type) (B : ∏ x : X, J x → Subset X), (∏ x : X, is_neighborhood_base T x (B x)) → ∏ V : Subset X, closed T V ↔ (∏ x : X, (V x → 0) → basic_neighborhood (B x) x (complement V))`.
- [`boundary_local_base`](../../Mathematics/Topology/Neighborhoods.v#L114) has type `∏ (X J : Type) (T : Topology X) (x : X) (B : J → Subset X), is_neighborhood_base T x B → ∏ A : Subset X, boundary T A x ↔ (∏ i : J, ((B i ∩ A ⊆ empty)%subset → 0) × ((B i ∩ complement A ⊆ empty)%subset → 0))`.
- [`topology_of_neighborhoods`](../../Mathematics/Topology/Neighborhoods.v#L130) has type `∏ (X : Type) (N : X → Subset X → HProp), (∏ x : X, N x full) → (∏ (x : X) (U V : Subset X), (U ⊆ V)%subset → N x U → N x V) → (∏ (x : X) (U V : Subset X), N x U → N x V → N x (U ∩ V)%subset) → Topology X`.
- [`recovered_neighborhoods`](../../Mathematics/Topology/Neighborhoods.v#L144) has type `∏ (X : Type) (N : X → Subset X → HProp) (whole : ∏ x : X, N x full) (up : ∏ (x : X) (U V : Subset X), (U ⊆ V)%subset → N x U → N x V) (inter : ∏ (x : X) (U V : Subset X), N x U → N x V → N x (U ∩ V)%subset), (∏ (x : X) (U : Subset X), N x U → U x) → (∏ (x : X) (U : Subset X), N x U → PropTrunc (∑ V : Subset X, N x V × (∏ y : X, V y → N y U))) → ∏ G : Subset X → Subset X, (∏ (U : Subset X) (x : X), G U x ↔ N x U) → ∏ (x : X) (U : Subset X), neighborhood (topology_of_neighborhoods N whole up inter) x U ↔ N x U`.
- [`topology_of_local_base`](../../Mathematics/Topology/Neighborhoods.v#L177) has type `∏ (X : Type) (J : X → Type) (B : ∏ x : X, J x → Subset X), (∏ x : X, PropTrunc (J x)) → (∏ (x : X) (i : J x), B x i x) → (∏ (x : X) (i j : J x), basic_neighborhood (B x) x (B x i ∩ B x j)%subset) → Topology X`.
- [`local_base_recovered_with`](../../Mathematics/Topology/Neighborhoods.v#L188) has type `∏ (X : Type) (J : X → Type) (B : ∏ x : X, J x → Subset X) (inhabited : ∏ x : X, PropTrunc (J x)) (center : ∏ (x : X) (i : J x), B x i x) (inter : ∏ (x : X) (i j : J x), basic_neighborhood (B x) x (B x i ∩ B x j)%subset), (∏ (x : X) (i : J x), PropTrunc (∑ j : J x, ∏ y : X, B x j y → basic_neighborhood (B y) y (B x i))) → ∏ G : Subset X → Subset X, (∏ (U : Subset X) (y : X), G U y ↔ basic_neighborhood (B y) y U) → ∏ x : X, is_neighborhood_base (topology_of_local_base B inhabited center inter) x (B x)`.
- [`local_base_recovered`](../../Mathematics/Topology/Neighborhoods.v#L192) has type `∏ (X : Type) (J : X → Type) (B : ∏ x : X, J x → Subset X) (inhabited : ∏ x : X, PropTrunc (J x)) (center : ∏ (x : X) (i : J x), B x i x) (inter : ∏ (x : X) (i j : J x), basic_neighborhood (B x) x (B x i ∩ B x j)%subset), (∏ (x : X) (i : J x), PropTrunc (∑ j : J x, ∏ y : X, B x j y → basic_neighborhood (B y) y (B x i))) → ∏ x : X, is_neighborhood_base (topology_of_local_base B inhabited center inter) x (B x)`.
- [`coarser_iff_local_refinement`](../../Mathematics/Topology/Neighborhoods.v#L197) has type `∏ (X : Type) (T S : Topology X) (J K : X → Type) (B : ∏ x : X, J x → Subset X) (C : ∏ x : X, K x → Subset X), (∏ x : X, is_neighborhood_base T x (B x)) → (∏ x : X, is_neighborhood_base S x (C x)) → coarser T S ↔ (∏ (x : X) (i : J x), basic_neighborhood (C x) x (B x i))`.
- [`singleton`](../../Mathematics/Topology/Neighborhoods.v#L211) has type `∏ X : Type, is_set X → X → Subset X`.
- [`derived_set`](../../Mathematics/Topology/Neighborhoods.v#L212) has type `∏ X : Type, is_set X → Topology X → Subset X → Subset X`.
- [`closure_derived`](../../Mathematics/Topology/Neighborhoods.v#L215) has type `∏ (X : Type) (s : is_set X) (T : Topology X) (A : Subset X), closure T A = (A ∪ derived_set s T A)%subset`.

### Interior

[Interior.v](../../Mathematics/Topology/Interior.v) · [Chapter 2](operators.md)

- [`interior`](../../Mathematics/Topology/Interior.v#L8) has type `∏ X : Type, Topology X → Subset X → Subset X`.
- [`interior_below`](../../Mathematics/Topology/Interior.v#L11) has type `∏ (X : Type) (T : Topology X) (A : Subset X), (interior T A ⊆ A)%subset`.
- [`interior_greatest`](../../Mathematics/Topology/Interior.v#L14) has type `∏ (X : Type) (T : Topology X) (U A : Subset X), Topology.is_open T U → (U ⊆ A)%subset → (U ⊆ interior T A)%subset`.
- [`interior_monotone`](../../Mathematics/Topology/Interior.v#L18) has type `∏ (X : Type) (T : Topology X) (A B : Subset X), (A ⊆ B)%subset → (interior T A ⊆ interior T B)%subset`.
- [`interior_fixed`](../../Mathematics/Topology/Interior.v#L22) has type `∏ (X : Type) (T : Topology X) (U : Subset X), Topology.is_open T U ↔ (U ⊆ interior T U)%subset`.
- [`interior_idempotent`](../../Mathematics/Topology/Interior.v#L25) has type `∏ (X : Type) (T : Topology X) (A : Subset X), interior T (interior T A) = interior T A`.
- [`interior_full`](../../Mathematics/Topology/Interior.v#L34) has type `∏ (X : Type) (T : Topology X), interior T full = full`.
- [`interior_meet`](../../Mathematics/Topology/Interior.v#L37) has type `∏ (X : Type) (T : Topology X) (A B : Subset X), interior T (A ∩ B)%subset = (interior T A ∩ interior T B)%subset`.
- [`interior_open`](../../Mathematics/Topology/Interior.v#L60) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (A : Subset X), Topology.is_open T (InteriorOn.interior I A)`.
- [`small_interior_below`](../../Mathematics/Topology/Interior.v#L68) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (A : Subset X), (InteriorOn.interior I A ⊆ A)%subset`.
- [`small_interior_greatest`](../../Mathematics/Topology/Interior.v#L71) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (U A : Subset X), Topology.is_open T U → (U ⊆ A)%subset → (U ⊆ InteriorOn.interior I A)%subset`.
- [`small_interior_monotone`](../../Mathematics/Topology/Interior.v#L75) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (A B : Subset X), (A ⊆ B)%subset → (InteriorOn.interior I A ⊆ InteriorOn.interior I B)%subset`.
- [`small_interior_fixed`](../../Mathematics/Topology/Interior.v#L79) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (U : Subset X), Topology.is_open T U ↔ InteriorOn.interior I U = U`.
- [`small_interior_idempotent`](../../Mathematics/Topology/Interior.v#L86) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (A : Subset X), InteriorOn.interior I (InteriorOn.interior I A) = InteriorOn.interior I A`.
- [`small_interior_full`](../../Mathematics/Topology/Interior.v#L89) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T), InteriorOn.interior I full = full`.
- [`small_interior_meet`](../../Mathematics/Topology/Interior.v#L92) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (A B : Subset X), InteriorOn.interior I (A ∩ B)%subset = (InteriorOn.interior I A ∩ InteriorOn.interior I B)%subset`.
- [`discrete_interiors`](../../Mathematics/Topology/Interior.v#L102) has type `∏ X : Type, InteriorOn (discrete X)`.
- [`interiors_from_small_neighborhoods`](../../Mathematics/Topology/Interior.v#L106) has type `∏ (X : Type) (T : Topology X), (∏ (A : Subset X) (x : X), SmallTypes.Small.Small (neighborhood T x A)) → InteriorOn T`.
- [`interiors_from_decisions`](../../Mathematics/Topology/Interior.v#L114) has type `∏ (X : Type) (T : Topology X), (∏ (A : Subset X) (x : X), decidability_prop (neighborhood T x A)) → InteriorOn T`.
- [`classical_interiors`](../../Mathematics/Topology/Interior.v#L119) has type `∏ (X : Type) (T : Topology X), InteriorOn T`.
- [`closed_join`](../../Mathematics/Topology/Interior.v#L122) has type `∏ (X : Type) (T : Topology X) (A B : Subset X), closed T A → closed T B → closed T (A ∪ B)%subset`.
- [`closed_complement`](../../Mathematics/Topology/Interior.v#L128) has type `∏ (X : Type) (T : Topology X) (U : Subset X), Topology.is_open T U → closed T (complement U)`.
- [`in_closure`](../../Mathematics/Topology/Interior.v#L133) has type `∏ X : Type, Topology X → Subset X → X → HProp`.
- [`negative_closure`](../../Mathematics/Topology/Interior.v#L138) has type `∏ (X : Type) (T : Topology X), InteriorOn T → Subset X → Subset X`.
- [`negative_closure_above`](../../Mathematics/Topology/Interior.v#L141) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (A : Subset X), (A ⊆ negative_closure I A)%subset`.
- [`negative_closure_monotone`](../../Mathematics/Topology/Interior.v#L144) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (A B : Subset X), (A ⊆ B)%subset → (negative_closure I A ⊆ negative_closure I B)%subset`.
- [`negative_closure_closed`](../../Mathematics/Topology/Interior.v#L148) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (A : Subset X), closed T (negative_closure I A)`.
- [`negative_closure_least`](../../Mathematics/Topology/Interior.v#L151) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (A V : Subset X), closed T V → (A ⊆ V)%subset → (negative_closure I A ⊆ V)%subset`.
- [`closure_as_intersection`](../../Mathematics/Topology/Interior.v#L155) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (A : Subset X) (x : X), negative_closure I A x ↔ in_closure T A x`.
- [`negative_closure_fixed`](../../Mathematics/Topology/Interior.v#L164) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (V : Subset X), closed T V ↔ negative_closure I V = V`.
- [`negative_closure_idempotent`](../../Mathematics/Topology/Interior.v#L171) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (A : Subset X), negative_closure I (negative_closure I A) = negative_closure I A`.
- [`negative_closure_join`](../../Mathematics/Topology/Interior.v#L180) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (A B : Subset X), negative_closure I (A ∪ B)%subset = (negative_closure I A ∪ negative_closure I B)%subset`.
- [`closed_empty`](../../Mathematics/Topology/Interior.v#L193) has type `∏ (X : Type) (T : Topology X), closed T empty`.
- [`closed_full`](../../Mathematics/Topology/Interior.v#L197) has type `∏ (X : Type) (T : Topology X), closed T full`.
- [`negative_closure_empty`](../../Mathematics/Topology/Interior.v#L200) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T), negative_closure I empty = empty`.
- [`closure`](../../Mathematics/Topology/Interior.v#L204) has type `∏ X : Type, Topology X → Subset X → Subset X`.
- [`closure_above`](../../Mathematics/Topology/Interior.v#L206) has type `∏ (X : Type) (T : Topology X) (A : Subset X), (A ⊆ closure T A)%subset`.
- [`closure_least`](../../Mathematics/Topology/Interior.v#L209) has type `∏ (X : Type) (T : Topology X) (A V : Subset X), closed T V → (A ⊆ V)%subset → (closure T A ⊆ V)%subset`.
- [`closure_monotone`](../../Mathematics/Topology/Interior.v#L212) has type `∏ (X : Type) (T : Topology X) (A B : Subset X), (A ⊆ B)%subset → (closure T A ⊆ closure T B)%subset`.
- [`closure_idempotent`](../../Mathematics/Topology/Interior.v#L216) has type `∏ (X : Type) (T : Topology X) (A : Subset X), closure T (closure T A) = closure T A`.
- [`closure_empty`](../../Mathematics/Topology/Interior.v#L220) has type `∏ (X : Type) (T : Topology X), closure T empty = empty`.
- [`closure_of_closed`](../../Mathematics/Topology/Interior.v#L223) has type `∏ (X : Type) (T : Topology X) (V : Subset X), closed T V → (closure T V ⊆ V)%subset`.
- [`closure_negative`](../../Mathematics/Topology/Interior.v#L228) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x : X), closure T A x ↔ (interior T (complement A) x → 0)`.
- [`exterior_of_not_closure`](../../Mathematics/Topology/Interior.v#L239) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x : X), (closure T A x → 0) → interior T (complement A) x`.
- [`closure_fixed`](../../Mathematics/Topology/Interior.v#L243) has type `∏ (X : Type) (T : Topology X) (V : Subset X), closed T V ↔ (closure T V ⊆ V)%subset`.
- [`closure_join`](../../Mathematics/Topology/Interior.v#L248) has type `∏ (X : Type) (T : Topology X) (A B : Subset X), closure T (A ∪ B)%subset = (closure T A ∪ closure T B)%subset`.
- [`boundary`](../../Mathematics/Topology/Interior.v#L264) has type `∏ X : Type, Topology X → Subset X → Subset X`.

**InteriorOn** uses [`InteriorOn.literal`](../../Mathematics/Topology/Interior.v#L50) for named construction.

- Type, projections and parent views include [`InteriorOn.InteriorOn`](../../Mathematics/Topology/Interior.v#L50), [`InteriorOn.interior`](../../Mathematics/Topology/Interior.v#L51), [`InteriorOn.interior_spec`](../../Mathematics/Topology/Interior.v#L52).
- Predicates and completions include [`InteriorOn.interior_pred`](../../Mathematics/Topology/Interior.v#L50), [`InteriorOn.pred`](../../Mathematics/Topology/Interior.v#L50).
- Constructor and eliminators include [`InteriorOn.InteriorOn_rect`](../../Mathematics/Topology/Interior.v#L50), [`InteriorOn.InteriorOn_ind`](../../Mathematics/Topology/Interior.v#L50), [`InteriorOn.InteriorOn_rec`](../../Mathematics/Topology/Interior.v#L50), [`InteriorOn.InteriorOn_sind`](../../Mathematics/Topology/Interior.v#L50), [`InteriorOn.Build_InteriorOn`](../../Mathematics/Topology/Interior.v#L50).

Parsing aliases include [`small_interior`](../../Mathematics/Topology/Interior.v#L55), [`interior_spec`](../../Mathematics/Topology/Interior.v#L56).

### Operators

[Operators.v](../../Mathematics/Topology/Operators.v) · [Chapter 2](operators.md)

- [`mem_eq`](../../Mathematics/Topology/Operators.v#L5) has type `∏ (X : Type) (A B : Subset X), A = B → (A ⊆ B)%subset`.
- [`not_full`](../../Mathematics/Topology/Operators.v#L8) has type `∏ X : Type, complement full = empty`.
- [`not_empty`](../../Mathematics/Topology/Operators.v#L10) has type `∏ X : Type, complement empty = full`.
- [`not_meet`](../../Mathematics/Topology/Operators.v#L13) has type `∏ (X : Type) (A B : Subset X), complement (A ∩ B)%subset = (complement A ∪ complement B)%subset`.
- [`closed_meet`](../../Mathematics/Topology/Operators.v#L26) has type `∏ (X : Type) (T : Topology X) (A B : Subset X), closed T A → closed T B → closed T (A ∩ B)%subset`.
- [`open_difference`](../../Mathematics/Topology/Operators.v#L30) has type `∏ (X : Type) (T : Topology X) (U V : Subset X), Topology.is_open T U → closed T V → Topology.is_open T (U ∩ complement V)%subset`.
- [`closed_difference`](../../Mathematics/Topology/Operators.v#L33) has type `∏ (X : Type) (T : Topology X) (V U : Subset X), closed T V → Topology.is_open T U → closed T (V ∩ complement U)%subset`.
- [`closed_intersection`](../../Mathematics/Topology/Operators.v#L37) has type `∏ (X J : Type) (T : Topology X) (F : J → Subset X), (∏ j : J, closed T (F j)) → closed T (indexed_intersection F)`.
- [`closed_family_intersections`](../../Mathematics/Topology/Operators.v#L49) has type `∏ X : Type, (Subset X → HProp) → Type`.
- [`closed_family_of_topology`](../../Mathematics/Topology/Operators.v#L53) has type `∏ (X : Type) (T : Topology X), closed_family_intersections (closed T)`.
- [`topology_of_closed_family`](../../Mathematics/Topology/Operators.v#L63) has type `∏ (X : Type) (C : Subset X → HProp), C empty → (∏ U V : Subset X, C U → C V → C (U ∪ V)%subset) → closed_family_intersections C → Topology X`.
- [`closed_family_recovered`](../../Mathematics/Topology/Operators.v#L76) has type `∏ (X : Type) (C : Subset X → HProp) (e : C empty) (unions : ∏ U V : Subset X, C U → C V → C (U ∪ V)%subset) (intersections : closed_family_intersections C) (V : Subset X), closed (topology_of_closed_family C e unions intersections) V ↔ C V`.
- [`topology_interior_operator`](../../Mathematics/Topology/Operators.v#L99) has type `∏ (X : Type) (T : Topology X), InteriorOn T → InteriorOperator X`.
- [`int_monotone`](../../Mathematics/Topology/Operators.v#L103) has type `∏ (X : Type) (I : InteriorOperator X) (A B : Subset X), (A ⊆ B)%subset → (InteriorOperator.int_op I A ⊆ InteriorOperator.int_op I B)%subset`.
- [`topology_of_interior`](../../Mathematics/Topology/Operators.v#L110) has type `∏ X : Type, InteriorOperator X → Topology X`.
- [`interiors_of_operator`](../../Mathematics/Topology/Operators.v#L119) has type `∏ (X : Type) (I : InteriorOperator X), InteriorOn (topology_of_interior I)`.
- [`interior_topology_recovered`](../../Mathematics/Topology/Operators.v#L127) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (U : Subset X), Topology.is_open (topology_of_interior (topology_interior_operator I)) U ↔ Topology.is_open T U`.
- [`topology_closure_operator`](../../Mathematics/Topology/Operators.v#L152) has type `∏ (X : Type) (T : Topology X), InteriorOn T → ClosureOperator X`.
- [`dual_interior`](../../Mathematics/Topology/Operators.v#L156) has type `∏ X : Type, ClosureOperator X → InteriorOperator X`.
- [`topology_of_closure`](../../Mathematics/Topology/Operators.v#L168) has type `∏ X : Type, ClosureOperator X → Topology X`.
- [`closure_recovered`](../../Mathematics/Topology/Operators.v#L171) has type `∏ (X : Type) (K : ClosureOperator X) (A : Subset X), negative_closure (interiors_of_operator (dual_interior K)) A = ClosureOperator.cl_op K A`.
- [`closure_topology_recovered`](../../Mathematics/Topology/Operators.v#L175) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (U : Subset X), Topology.is_open (topology_of_closure (topology_closure_operator I)) U ↔ Topology.is_open T U`.
- [`closure_neighborhood`](../../Mathematics/Topology/Operators.v#L185) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x : X), closure T A x ↔ (∏ N : Subset X, neighborhood T x N → (N ∩ A ⊆ empty)%subset → 0)`.
- [`open_meets_closure`](../../Mathematics/Topology/Operators.v#L196) has type `∏ (X : Type) (T : Topology X) (U A : Subset X), Topology.is_open T U → ((U ∩ closure T A ⊆ empty)%subset → 0) → (U ∩ A ⊆ empty)%subset → 0`.
- [`boundary_closed`](../../Mathematics/Topology/Operators.v#L200) has type `∏ (X : Type) (T : Topology X) (A : Subset X), closure T (boundary T A) = boundary T A`.
- [`closure_union_boundary`](../../Mathematics/Topology/Operators.v#L210) has type `∏ (X : Type) (T : Topology X) (A : Subset X), closure T A = (A ∪ boundary T A)%subset`.
- [`interior_excludes_boundary`](../../Mathematics/Topology/Operators.v#L221) has type `∏ (X : Type) (T : Topology X) (A : Subset X), (interior T A ∩ boundary T A ⊆ empty)%subset`.
- [`interior_diff_boundary`](../../Mathematics/Topology/Operators.v#L226) has type `∏ (X : Type) (T : Topology X) (A : Subset X), interior T A = (A ∩ complement (boundary T A))%subset`.
- [`boundary_trichotomy`](../../Mathematics/Topology/Operators.v#L236) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x : X), interior T A x + (boundary T A x + interior T (complement A) x)`.
- [`boundary_pieces_disjoint`](../../Mathematics/Topology/Operators.v#L248) has type `∏ (X : Type) (T : Topology X) (A : Subset X), (interior T A ∩ boundary T A ⊆ empty)%subset × ((interior T A ∩ interior T (complement A) ⊆ empty)%subset × (boundary T A ∩ interior T (complement A) ⊆ empty)%subset)`.

**InteriorOperator** uses [`InteriorOperator.literal`](../../Mathematics/Topology/Operators.v#L81) for named construction.

- Type, projections and parent views include [`InteriorOperator.InteriorOperator`](../../Mathematics/Topology/Operators.v#L81), [`InteriorOperator.int_op`](../../Mathematics/Topology/Operators.v#L82), [`InteriorOperator.int_below`](../../Mathematics/Topology/Operators.v#L83), [`InteriorOperator.int_idem`](../../Mathematics/Topology/Operators.v#L84), [`InteriorOperator.int_meet`](../../Mathematics/Topology/Operators.v#L85), [`InteriorOperator.int_full`](../../Mathematics/Topology/Operators.v#L86).
- Predicates and completions include [`InteriorOperator.int_op_pred`](../../Mathematics/Topology/Operators.v#L81), [`InteriorOperator.int_below_pred`](../../Mathematics/Topology/Operators.v#L81), [`InteriorOperator.int_idem_pred`](../../Mathematics/Topology/Operators.v#L81), [`InteriorOperator.int_meet_pred`](../../Mathematics/Topology/Operators.v#L81), [`InteriorOperator.pred`](../../Mathematics/Topology/Operators.v#L81).
- Constructor and eliminators include [`InteriorOperator.InteriorOperator_rect`](../../Mathematics/Topology/Operators.v#L81), [`InteriorOperator.InteriorOperator_ind`](../../Mathematics/Topology/Operators.v#L81), [`InteriorOperator.InteriorOperator_rec`](../../Mathematics/Topology/Operators.v#L81), [`InteriorOperator.InteriorOperator_sind`](../../Mathematics/Topology/Operators.v#L81), [`InteriorOperator.Build_InteriorOperator`](../../Mathematics/Topology/Operators.v#L81).

Parsing aliases include [`int_op`](../../Mathematics/Topology/Operators.v#L88), [`int_below`](../../Mathematics/Topology/Operators.v#L89), [`int_idem`](../../Mathematics/Topology/Operators.v#L90), [`int_meet`](../../Mathematics/Topology/Operators.v#L91), [`int_full`](../../Mathematics/Topology/Operators.v#L92), [`cl_op`](../../Mathematics/Topology/Operators.v#L141), [`cl_above`](../../Mathematics/Topology/Operators.v#L142), [`cl_idem`](../../Mathematics/Topology/Operators.v#L143), [`cl_join`](../../Mathematics/Topology/Operators.v#L144), [`cl_empty`](../../Mathematics/Topology/Operators.v#L145).

**ClosureOperator** uses [`ClosureOperator.literal`](../../Mathematics/Topology/Operators.v#L133) for named construction.

- Type, projections and parent views include [`ClosureOperator.ClosureOperator`](../../Mathematics/Topology/Operators.v#L133), [`ClosureOperator.cl_op`](../../Mathematics/Topology/Operators.v#L134), [`ClosureOperator.cl_above`](../../Mathematics/Topology/Operators.v#L135), [`ClosureOperator.cl_idem`](../../Mathematics/Topology/Operators.v#L136), [`ClosureOperator.cl_join`](../../Mathematics/Topology/Operators.v#L137), [`ClosureOperator.cl_empty`](../../Mathematics/Topology/Operators.v#L138).
- Predicates and completions include [`ClosureOperator.cl_op_pred`](../../Mathematics/Topology/Operators.v#L133), [`ClosureOperator.cl_above_pred`](../../Mathematics/Topology/Operators.v#L133), [`ClosureOperator.cl_idem_pred`](../../Mathematics/Topology/Operators.v#L133), [`ClosureOperator.cl_join_pred`](../../Mathematics/Topology/Operators.v#L133), [`ClosureOperator.pred`](../../Mathematics/Topology/Operators.v#L133).
- Constructor and eliminators include [`ClosureOperator.ClosureOperator_rect`](../../Mathematics/Topology/Operators.v#L133), [`ClosureOperator.ClosureOperator_ind`](../../Mathematics/Topology/Operators.v#L133), [`ClosureOperator.ClosureOperator_rec`](../../Mathematics/Topology/Operators.v#L133), [`ClosureOperator.ClosureOperator_sind`](../../Mathematics/Topology/Operators.v#L133), [`ClosureOperator.Build_ClosureOperator`](../../Mathematics/Topology/Operators.v#L133).

## Continuity and identity

[Read chapter 3](maps.md) · [Contents](#General%20topology%20declaration%20index)

### Maps

[Maps.v](../../Mathematics/Topology/Maps.v) · [Chapter 3](maps.md)

- [`continuous`](../../Mathematics/Topology/Maps.v#L6) has type `∏ X Y : Type, Topology X → Topology Y → (X → Y) → Type`.
- [`continuous_at`](../../Mathematics/Topology/Maps.v#L9) has type `∏ X Y : Type, Topology X → Topology Y → (X → Y) → X → Type`.
- [`continuity_at_points`](../../Mathematics/Topology/Maps.v#L12) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), continuous T S f ↔ (∏ x : X, continuous_at T S f x)`.
- [`continuous_at_iff_images`](../../Mathematics/Topology/Maps.v#L21) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y) (x : X), continuous_at T S f x ↔ (∏ V : Subset Y, neighborhood S (f x) V → PropTrunc (∑ U : Subset X, neighborhood T x U × (direct_image f U ⊆ V)%subset))`.
- [`cocontinuous_at`](../../Mathematics/Topology/Maps.v#L32) has type `∏ X Y : Type, Topology X → Topology Y → (X → Y) → X → Type`.
- [`cocontinuous_reflects_open`](../../Mathematics/Topology/Maps.v#L35) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), surjective f → (∏ x : X, cocontinuous_at T S f x) → ∏ U : Subset Y, Topology.is_open T (preimage f U) → Topology.is_open S U`.
- [`reflect_open_cocontinuous`](../../Mathematics/Topology/Maps.v#L48) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), injective f → (∏ V : Subset Y, Topology.is_open T (preimage f V) → Topology.is_open S V) → ∏ x : X, cocontinuous_at T S f x`.
- [`continuous_id`](../../Mathematics/Topology/Maps.v#L64) has type `∏ (X : Type) (T : Topology X), continuous T T (id X)`.
- [`continuous_compose`](../../Mathematics/Topology/Maps.v#L65) has type `∏ (X Y Z : Type) (T : Topology X) (S : Topology Y) (R : Topology Z) (f : X → Y) (g : Y → Z), continuous T S f → continuous S R g → continuous T R (g ∘ f)`.
- [`continuous_of_pt_eq`](../../Mathematics/Topology/Maps.v#L69) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f g : X → Y), f ∼ g → continuous T S f → continuous T S g`.
- [`continuous_constant`](../../Mathematics/Topology/Maps.v#L73) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (y : Y), continuous T S (λ _ : X ↦ y)`.
- [`closed_preimages`](../../Mathematics/Topology/Maps.v#L78) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), continuous T S f → ∏ V : Subset Y, closed S V → closed T (preimage f V)`.
- [`continuous_of_closed_preimages`](../../Mathematics/Topology/Maps.v#L82) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), (∏ V : Subset Y, closed S V → closed T (preimage f V)) → continuous T S f`.
- [`open_map`](../../Mathematics/Topology/Maps.v#L89) has type `∏ X Y : Type, Topology X → Topology Y → (X → Y) → Type`.
- [`closed_map`](../../Mathematics/Topology/Maps.v#L91) has type `∏ X Y : Type, Topology X → Topology Y → (X → Y) → Type`.
- [`final_topology`](../../Mathematics/Topology/Maps.v#L110) has type `∏ X Y : Type, Topology X → (X → Y) → Topology Y`.
- [`final_continuous`](../../Mathematics/Topology/Maps.v#L119) has type `∏ (X Y : Type) (T : Topology X) (f : X → Y), continuous T (final_topology T f) f`.
- [`final_universal`](../../Mathematics/Topology/Maps.v#L122) has type `∏ (X Y Z : Type) (T : Topology X) (R : Topology Z) (f : X → Y) (g : Y → Z), continuous (final_topology T f) R g ↔ continuous T R (g ∘ f)`.
- [`continuous_generated`](../../Mathematics/Topology/Maps.v#L125) has type `∏ (X Y J : Type) (T : Topology X) (S : J → Subset Y) (f : X → Y), continuous T (generated_topology S) f ↔ (∏ j : J, Topology.is_open T (preimage f (S j)))`.
- [`continuous_on_basis`](../../Mathematics/Topology/Maps.v#L130) has type `∏ (X Y J : Type) (T : Topology X) (S : Topology Y) (B : J → Subset Y), is_basis S B → ∏ f : X → Y, continuous T S f ↔ (∏ i : J, Topology.is_open T (preimage f (B i)))`.
- [`open_on_basis`](../../Mathematics/Topology/Maps.v#L139) has type `∏ (X Y J : Type) (T : Topology X) (S : Topology Y) (B : J → Subset X), is_basis T B → ∏ f : X → Y, open_map T S f ↔ (∏ i : J, Topology.is_open S (direct_image f (B i)))`.
- [`trace_basis`](../../Mathematics/Topology/Maps.v#L151) has type `∏ (X Y : Type) (S : Topology Y), (X → Y) → (∑ V : Subset Y, Topology.is_open S V) → Subset X`.
- [`induced_topology`](../../Mathematics/Topology/Maps.v#L154) has type `∏ X Y : Type, Topology Y → (X → Y) → Topology X`.
- [`induced_continuous`](../../Mathematics/Topology/Maps.v#L164) has type `∏ (X Y : Type) (S : Topology Y) (f : X → Y), continuous (induced_topology S f) S f`.
- [`induced_universal`](../../Mathematics/Topology/Maps.v#L167) has type `∏ (W X Y : Type) (R : Topology W) (S : Topology Y) (f : X → Y) (g : W → X), continuous R (induced_topology S f) g ↔ continuous R S (f ∘ g)`.
- [`subspace`](../../Mathematics/Topology/Maps.v#L176) has type `∏ X : Type, Topology X → ∏ A : Subset X, Topology (∑ x : X, A x)`.
- [`continuous_restriction`](../../Mathematics/Topology/Maps.v#L179) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), continuous T S f → ∏ A : Subset X, continuous (subspace T A) S (f ∘ Sig.pr1)`.
- [`embedding`](../../Mathematics/Topology/Maps.v#L183) has type `∏ X Y : Type, Topology X → Topology Y → (X → Y) → Type`.
- [`initial_subbasis`](../../Mathematics/Topology/Maps.v#L186) has type `∏ (X J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)), (∏ j : J, X → Y j) → (∑ (j : J) (V : Subset (Y j)), Topology.is_open (S j) V) → Subset X`.
- [`initial_topology`](../../Mathematics/Topology/Maps.v#L189) has type `∏ (X J : Type) (Y : J → Type), (∏ j : J, Topology (Y j)) → (∏ j : J, X → Y j) → Topology X`.
- [`initial_maps_continuous`](../../Mathematics/Topology/Maps.v#L192) has type `∏ (X J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)) (f : ∏ j : J, X → Y j) (j : J), continuous (initial_topology S f) (S j) (f j)`.
- [`initial_universal`](../../Mathematics/Topology/Maps.v#L196) has type `∏ (W X J : Type) (Y : J → Type) (R : Topology W) (S : ∏ j : J, Topology (Y j)) (f : ∏ j : J, X → Y j) (g : W → X), continuous R (initial_topology S f) g ↔ (∏ j : J, continuous R (S j) (f j ∘ g))`.
- [`initial_weakest`](../../Mathematics/Topology/Maps.v#L205) has type `∏ (X J : Type) (Y : J → Type) (T : Topology X) (S : ∏ j : J, Topology (Y j)) (f : ∏ j : J, X → Y j), (∏ j : J, continuous T (S j) (f j)) → coarser (initial_topology S f) T`.
- [`product_topology`](../../Mathematics/Topology/Maps.v#L209) has type `∏ (J : Type) (Y : J → Type), (∏ j : J, Topology (Y j)) → Topology (∏ i : J, Y i)`.
- [`product_universal`](../../Mathematics/Topology/Maps.v#L212) has type `∏ (W J : Type) (Y : J → Type) (R : Topology W) (S : ∏ j : J, Topology (Y j)) (g : W → ∏ j : J, Y j), continuous R (product_topology S) g ↔ (∏ j : J, continuous R (S j) (λ w : W ↦ g w j))`.

**Homeomorphism** uses [`Homeomorphism.literal`](../../Mathematics/Topology/Maps.v#L95) for named construction.

- Type, projections and parent views include [`Homeomorphism.Homeomorphism`](../../Mathematics/Topology/Maps.v#L95), [`Homeomorphism.homeo_equiv`](../../Mathematics/Topology/Maps.v#L96), [`Homeomorphism.homeo_continuous`](../../Mathematics/Topology/Maps.v#L97), [`Homeomorphism.homeo_inverse_continuous`](../../Mathematics/Topology/Maps.v#L98).
- Predicates and completions include [`Homeomorphism.homeo_equiv_pred`](../../Mathematics/Topology/Maps.v#L95), [`Homeomorphism.homeo_continuous_pred`](../../Mathematics/Topology/Maps.v#L95), [`Homeomorphism.pred`](../../Mathematics/Topology/Maps.v#L95).
- Constructor and eliminators include [`Homeomorphism.Homeomorphism_rect`](../../Mathematics/Topology/Maps.v#L95), [`Homeomorphism.Homeomorphism_ind`](../../Mathematics/Topology/Maps.v#L95), [`Homeomorphism.Homeomorphism_rec`](../../Mathematics/Topology/Maps.v#L95), [`Homeomorphism.Homeomorphism_sind`](../../Mathematics/Topology/Maps.v#L95), [`Homeomorphism.Build_Homeomorphism`](../../Mathematics/Topology/Maps.v#L95).

Parsing aliases include [`homeo_equiv`](../../Mathematics/Topology/Maps.v#L100), [`homeo_continuous`](../../Mathematics/Topology/Maps.v#L101), [`homeo_inverse_continuous`](../../Mathematics/Topology/Maps.v#L102).

### Subspaces

[Subspaces.v](../../Mathematics/Topology/Subspaces.v) · [Chapter 3](maps.md)

- [`continuous_closure`](../../Mathematics/Topology/Subspaces.v#L5) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), continuous T S f → ∏ A : Subset X, (closure T A ⊆ preimage f (closure S (direct_image f A)))%subset`.
- [`closure_image`](../../Mathematics/Topology/Subspaces.v#L10) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), continuous T S f → ∏ A : Subset X, (direct_image f (closure T A) ⊆ closure S (direct_image f A))%subset`.
- [`continuous_of_closure_image`](../../Mathematics/Topology/Subspaces.v#L15) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), (∏ A : Subset X, (direct_image f (closure T A) ⊆ closure S (direct_image f A))%subset) → continuous T S f`.
- [`closure_of_closure_image`](../../Mathematics/Topology/Subspaces.v#L23) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), continuous T S f → ∏ A : Subset X, closure S (direct_image f (closure T A)) = closure S (direct_image f A)`.
- [`dense_image`](../../Mathematics/Topology/Subspaces.v#L29) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), continuous T S f → ∏ A B : Subset X, (B ⊆ closure T A)%subset → (direct_image f B ⊆ closure S (direct_image f A))%subset`.
- [`continuous_into_subspace`](../../Mathematics/Topology/Subspaces.v#L34) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (A : Subset Y) (f : X → ∑ y : Y, A y), continuous T (subspace S A) f ↔ continuous T S (Sig.pr1 ∘ f)`.
- [`relative_extension`](../../Mathematics/Topology/Subspaces.v#L44) has type `∏ (X : Type) (A : Subset X), Subset (∑ x : X, A x) → Subset X`.
- [`extension_trace`](../../Mathematics/Topology/Subspaces.v#L47) has type `∏ (X : Type) (A : Subset X) (U : Subset (∑ x : X, A x)), preimage Sig.pr1 (relative_extension A U) = U`.
- [`relative_open_trace`](../../Mathematics/Topology/Subspaces.v#L54) has type `∏ (X : Type) (T : Topology X) (A : Subset X), InteriorOn T → ∏ U : Subset (∑ x : X, A x), Topology.is_open (subspace T A) U ↔ PropTrunc (∑ V : Subset X, Topology.is_open T V × (preimage Sig.pr1 V = U))`.
- [`relative_closed_trace`](../../Mathematics/Topology/Subspaces.v#L68) has type `∏ (X : Type) (T : Topology X) (A : Subset X), InteriorOn T → ∏ U : Subset (∑ x : X, A x), closed (subspace T A) U ↔ PropTrunc (∑ V : Subset X, closed T V × (preimage Sig.pr1 V = U))`.
- [`relative_neighborhood`](../../Mathematics/Topology/Subspaces.v#L79) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (z : ∑ x : X, A x) (U : Subset (∑ x : X, A x)), neighborhood (subspace T A) z U ↔ neighborhood T z.1 (relative_extension A U)`.
- [`relative_closure`](../../Mathematics/Topology/Subspaces.v#L90) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (U : Subset (∑ x : X, A x)), closure (subspace T A) U = preimage Sig.pr1 (closure T (direct_image Sig.pr1 U))`.
- [`relative_basis`](../../Mathematics/Topology/Subspaces.v#L105) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (J : Type) (B : J → Subset X), is_basis T B → is_basis (subspace T A) (preimage Sig.pr1 ∘ B)`.
- [`relative_local_base`](../../Mathematics/Topology/Subspaces.v#L117) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (J : Type) (z : ∑ x : X, A x) (B : J → Subset X), (∏ V : Subset X, neighborhood T z.1 V ↔ basic_neighborhood B z.1 V) → ∏ U : Subset (∑ x : X, A x), neighborhood (subspace T A) z U ↔ basic_neighborhood (preimage Sig.pr1 ∘ B) z U`.
- [`relative_neighborhood_base`](../../Mathematics/Topology/Subspaces.v#L129) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (J : Type) (z : ∑ x : X, A x) (B : J → Subset X), is_neighborhood_base T z.1 B → is_neighborhood_base (subspace T A) z (preimage Sig.pr1 ∘ B)`.
- [`open_in_open_subspace`](../../Mathematics/Topology/Subspaces.v#L134) has type `∏ (X : Type) (T : Topology X) (A U : Subset X), Topology.is_open T A → Topology.is_open (subspace T A) (preimage Sig.pr1 U) → Topology.is_open T (A ∩ U)%subset`.
- [`cover_join`](../../Mathematics/Topology/Subspaces.v#L142) has type `∏ (X : Type) (A B U : Subset X), (∏ x : X, (A ∪ B)%subset x) → (A ∩ U ∪ B ∩ U)%subset = U`.
- [`paste_open`](../../Mathematics/Topology/Subspaces.v#L152) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y) (A B : Subset X), Topology.is_open T A → Topology.is_open T B → (∏ x : X, (A ∪ B)%subset x) → continuous (subspace T A) S (f ∘ Sig.pr1) → continuous (subspace T B) S (f ∘ Sig.pr1) → continuous T S f`.
- [`closed_in_closed_subspace`](../../Mathematics/Topology/Subspaces.v#L159) has type `∏ (X : Type) (T : Topology X) (A U : Subset X), closed T A → closed (subspace T A) (preimage Sig.pr1 U) → closed T (A ∩ U)%subset`.
- [`paste_closed`](../../Mathematics/Topology/Subspaces.v#L169) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y) (A B : Subset X), closed T A → closed T B → (∏ x : X, (A ∪ B)%subset x) → continuous (subspace T A) S (f ∘ Sig.pr1) → continuous (subspace T B) S (f ∘ Sig.pr1) → continuous T S f`.

### Homeomorphisms

[Homeomorphisms.v](../../Mathematics/Topology/Homeomorphisms.v) · [Chapter 3](maps.md)

- [`equiv_image`](../../Mathematics/Topology/Homeomorphisms.v#L6) has type `∏ (X Y : Type) (e : X ≃ Y) (A : Subset X), direct_image e A = preimage (Equiv.inverse e) A`.
- [`inverse_continuous_iff_open`](../../Mathematics/Topology/Homeomorphisms.v#L14) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (e : X ≃ Y), continuous S T (Equiv.inverse e) ↔ open_map T S e`.
- [`closed_of_inverse_continuous`](../../Mathematics/Topology/Homeomorphisms.v#L22) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (e : X ≃ Y), continuous S T (Equiv.inverse e) → closed_map T S e`.
- [`inverse_continuous_iff_closed`](../../Mathematics/Topology/Homeomorphisms.v#L26) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (e : X ≃ Y), continuous S T (Equiv.inverse e) ↔ closed_map T S e`.
- [`equiv_subsets`](../../Mathematics/Topology/Homeomorphisms.v#L35) has type `∏ X Y : Type, X ≃ Y → Subset X ≃ Subset Y`.
- [`homeomorphism_iff_opens`](../../Mathematics/Topology/Homeomorphisms.v#L49) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (e : X ≃ Y), continuous T S e × continuous S T (Equiv.inverse e) ↔ (∏ U : Subset X, Topology.is_open T U ↔ Topology.is_open S (direct_image e U))`.
- [`homeomorphism_iff_closed`](../../Mathematics/Topology/Homeomorphisms.v#L61) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (e : X ≃ Y), continuous T S e × continuous S T (Equiv.inverse e) ↔ (∏ V : Subset X, closed T V ↔ closed S (direct_image e V))`.
- [`homeomorphism_opens`](../../Mathematics/Topology/Homeomorphisms.v#L74) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y), Homeomorphism T S → (∑ U : Subset X, Topology.is_open T U) ≃ (∑ V : Subset Y, Topology.is_open S V)`.
- [`homeomorphism_open_sets_identity`](../../Mathematics/Topology/Homeomorphisms.v#L81) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y), Homeomorphism T S → (∑ U : Subset X, Topology.is_open T U) = (∑ V : Subset Y, Topology.is_open S V)`.
- [`homeomorphism_closed_sets`](../../Mathematics/Topology/Homeomorphisms.v#L85) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y), Homeomorphism T S → (∑ U : Subset X, closed T U) ≃ (∑ V : Subset Y, closed S V)`.
- [`homeomorphism_closure`](../../Mathematics/Topology/Homeomorphisms.v#L95) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (e : X ≃ Y), continuous T S e → continuous S T (Equiv.inverse e) → ∏ A : Subset X, direct_image e (closure T A) = closure S (direct_image e A)`.
- [`homeomorphism_iff_closure`](../../Mathematics/Topology/Homeomorphisms.v#L107) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (e : X ≃ Y), continuous T S e × continuous S T (Equiv.inverse e) ↔ (∏ A : Subset X, direct_image e (closure T A) = closure S (direct_image e A))`.
- [`equiv_onto_image`](../../Mathematics/Topology/Homeomorphisms.v#L124) has type `∏ X Y : Type, is_set Y → ∏ f : X → Y, injective f → X ≃ image f`.
- [`embedding_onto_image`](../../Mathematics/Topology/Homeomorphisms.v#L134) has type `∏ X Y : Type, is_set Y → ∏ (T : Topology X) (S : Topology Y) (f : X → Y), embedding T S f → Homeomorphism T (subspace S (image_pred f))`.
- [`embedding_from_image`](../../Mathematics/Topology/Homeomorphisms.v#L147) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y) (H : Homeomorphism T (subspace S (image_pred f))), Homeomorphism.homeo_equiv H ∼ corestrict_image f → embedding T S f`.

### SpaceIdentity

[SpaceIdentity.v](../../Mathematics/Topology/SpaceIdentity.v) · [Chapter 3](maps.md)

- [`continuous_is_prop`](../../Mathematics/Topology/SpaceIdentity.v#L16) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), is_prop (continuous T S f)`.
- [`continuous_map_eq`](../../Mathematics/Topology/SpaceIdentity.v#L23) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f g : ContinuousMap T S), f = g → f = g`.
- [`continuous_maps_set`](../../Mathematics/Topology/SpaceIdentity.v#L33) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y), is_set Y → is_set (ContinuousMap T S)`.
- [`homeomorphism_id`](../../Mathematics/Topology/SpaceIdentity.v#L39) has type `∏ (X : Type) (T : Topology X), Homeomorphism T T`.
- [`homeomorphism_compose`](../../Mathematics/Topology/SpaceIdentity.v#L43) has type `∏ (X Y Z : Type) (T : Topology X) (S : Topology Y) (R : Topology Z), Homeomorphism S R → Homeomorphism T S → Homeomorphism T R`.
- [`topology_eq_of_basis`](../../Mathematics/Topology/SpaceIdentity.v#L52) has type `∏ (X J : Type) (T S : Topology X) (B : J → Subset X), is_basis T B → is_basis S B → T = S`.
- [`topology_eq_of_neighborhoods`](../../Mathematics/Topology/SpaceIdentity.v#L56) has type `∏ (X : Type) (T S : Topology X), (∏ (x : X) (U : Subset X), neighborhood T x U ↔ neighborhood S x U) → T = S`.
- [`transport_topology`](../../Mathematics/Topology/SpaceIdentity.v#L64) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (e : X ≃ Y), continuous T S e → continuous S T (Equiv.inverse e) → transport Topology (ua e) T = S`.
- [`space_at`](../../Mathematics/Topology/SpaceIdentity.v#L74) has type `∏ X : Type, is_set X → Topology X → TopologicalSpace`.
- [`space_eq`](../../Mathematics/Topology/SpaceIdentity.v#L77) has type `∏ (X Y : Type) (s : is_set X) (t : is_set Y) (T : Topology X) (S : Topology Y) (p : X = Y), transport Topology p T = S → space_at s T = space_at t S`.
- [`homeomorphism_space_eq`](../../Mathematics/Topology/SpaceIdentity.v#L87) has type `∏ X Y : TopologicalSpace, Homeomorphism (TopologicalSpace.topology X) (TopologicalSpace.topology Y) → X = Y`.
- [`space_eq_homeomorphism`](../../Mathematics/Topology/SpaceIdentity.v#L96) has type `∏ X Y : TopologicalSpace, X = Y → Homeomorphism (TopologicalSpace.topology X) (TopologicalSpace.topology Y)`.
- [`discrete_space`](../../Mathematics/Topology/SpaceIdentity.v#L100) has type `∏ X : Type, is_set X → TopologicalSpace`.
- [`indiscrete_space`](../../Mathematics/Topology/SpaceIdentity.v#L101) has type `∏ X : Type, is_set X → TopologicalSpace`.
- [`inverse_homeomorphism`](../../Mathematics/Topology/SpaceIdentity.v#L104) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y), Homeomorphism T S → Homeomorphism S T`.

**ContinuousMap** uses [`ContinuousMap.literal`](../../Mathematics/Topology/SpaceIdentity.v#L8) for named construction.

- Type, projections and parent views include [`ContinuousMap.ContinuousMap`](../../Mathematics/Topology/SpaceIdentity.v#L8), [`ContinuousMap.map`](../../Mathematics/Topology/SpaceIdentity.v#L9), [`ContinuousMap.witness`](../../Mathematics/Topology/SpaceIdentity.v#L10).
- Predicates and completions include [`ContinuousMap.map_pred`](../../Mathematics/Topology/SpaceIdentity.v#L8), [`ContinuousMap.pred`](../../Mathematics/Topology/SpaceIdentity.v#L8).
- Constructor and eliminators include [`ContinuousMap.ContinuousMap_rect`](../../Mathematics/Topology/SpaceIdentity.v#L8), [`ContinuousMap.ContinuousMap_ind`](../../Mathematics/Topology/SpaceIdentity.v#L8), [`ContinuousMap.ContinuousMap_rec`](../../Mathematics/Topology/SpaceIdentity.v#L8), [`ContinuousMap.ContinuousMap_sind`](../../Mathematics/Topology/SpaceIdentity.v#L8), [`ContinuousMap.Build_ContinuousMap`](../../Mathematics/Topology/SpaceIdentity.v#L8).

## Constructions

[Read chapter 4](constructions.md) · [Contents](#General%20topology%20declaration%20index)

### Products

[Products.v](../../Mathematics/Topology/Products.v) · [Chapter 4](constructions.md)

- [`rectangle`](../../Mathematics/Topology/Products.v#L6) has type `∏ X Y : Type, Subset X → Subset Y → Subset (X × Y)`.
- [`binary_product`](../../Mathematics/Topology/Products.v#L13) has type `∏ X Y : Type, Topology X → Topology Y → Topology (X × Y)`.
- [`rectangle_open`](../../Mathematics/Topology/Products.v#L24) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (U : Subset X) (V : Subset Y), Topology.is_open T U → Topology.is_open S V → Topology.is_open (binary_product T S) (rectangle U V)`.
- [`binary_product_universal`](../../Mathematics/Topology/Products.v#L30) has type `∏ (X Y W : Type) (T : Topology X) (S : Topology Y) (R : Topology W) (f : W → X × Y), continuous R (binary_product T S) f ↔ continuous R T (Sig.pr1 ∘ f) × continuous R S (Sig.pr2 ∘ f)`.
- [`projection_continuous`](../../Mathematics/Topology/Products.v#L49) has type `∏ (J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)) (j : J), continuous (product_topology S) (S j) (λ y : ∏ j0 : J, Y j0 ↦ y j)`.
- [`box`](../../Mathematics/Topology/Products.v#L52) has type `∏ (J : Type) (Y : J → Type), (∏ j : J, Subset (Y j)) → Subset (∏ j : J, Y j)`.
- [`box_topology`](../../Mathematics/Topology/Products.v#L53) has type `∏ (J : Type) (Y : J → Type), (∏ j : J, Topology (Y j)) → Topology (∏ j : J, Y j)`.
- [`box_open`](../../Mathematics/Topology/Products.v#L67) has type `∏ (J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)) (U : ∏ j : J, Subset (Y j)), (∏ j : J, Topology.is_open (S j) (U j)) → Topology.is_open (box_topology S) (box U)`.
- [`coordinate_update`](../../Mathematics/Topology/Products.v#L77) has type `∏ (J : Type) (Y : J → Type) (j : J), (∏ i : J, (j = i) + (j = i → 0)) → (∏ j0 : J, Y j0) → Y j → ∏ i : J, Y i`.
- [`coordinate_update_at`](../../Mathematics/Topology/Products.v#L79) has type `∏ (J : Type) (Y : J → Type) (j : J), is_set J → ∏ (dec : ∏ i : J, (j = i) + (j = i → 0)) (z : ∏ j0 : J, Y j0) (v : Y j), coordinate_update j dec z v j = v`.
- [`coordinate_update_original`](../../Mathematics/Topology/Products.v#L85) has type `∏ (J : Type) (Y : J → Type) (j : J) (dec : ∏ i : J, (j = i) + (j = i → 0)) (z : ∏ j0 : J, Y j0), coordinate_update j dec z (z j) = z`.
- [`change_coordinate`](../../Mathematics/Topology/Products.v#L91) has type `∏ (J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)) (j : J) (dec : ∏ i : J, (j = i) + (j = i → 0)) (z : ∏ j0 : J, Y j0), continuous (S j) (product_topology S) (coordinate_update j dec z)`.
- [`projection_open`](../../Mathematics/Topology/Products.v#L98) has type `∏ (J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)) (j : J), is_set J → (∏ i : J, (j = i) + (j = i → 0)) → open_map (product_topology S) (S j) (λ z : ∏ j0 : J, Y j0 ↦ z j)`.
- [`projection_open_classical`](../../Mathematics/Topology/Products.v#L109) has type `∏ (J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)), is_set J → ∏ j : J, open_map (product_topology S) (S j) (λ z : ∏ j0 : J, Y j0 ↦ z j)`.
- [`evaluation`](../../Mathematics/Topology/Products.v#L114) has type `∏ (X J : Type) (Y : J → Type), (∏ j : J, X → Y j) → X → ∏ j : J, Y j`.
- [`evaluation_induced`](../../Mathematics/Topology/Products.v#L123) has type `∏ (X J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)) (f : ∏ j : J, X → Y j), coarser (induced_topology (product_topology S) (evaluation f)) (initial_topology S f) × coarser (initial_topology S f) (induced_topology (product_topology S) (evaluation f))`.
- [`evaluation_embedding`](../../Mathematics/Topology/Products.v#L133) has type `∏ (X J : Type) (Y : J → Type) (T : Topology X) (S : ∏ j : J, Topology (Y j)) (f : ∏ j : J, X → Y j), embedding T (product_topology S) (evaluation f) ↔ injective (evaluation f) × (coarser T (initial_topology S f) × coarser (initial_topology S f) T)`.
- [`separates_points`](../../Mathematics/Topology/Products.v#L143) has type `∏ (X J : Type) (Y : J → Type), (∏ j : J, X → Y j) → Type`.
- [`separates_iff_injective`](../../Mathematics/Topology/Products.v#L146) has type `∏ (X J : Type) (Y : J → Type) (f : ∏ j : J, X → Y j), is_set X → (∏ j : J, is_set (Y j)) → separates_points f ↔ injective (evaluation f)`.
- [`separates_closed_sets`](../../Mathematics/Topology/Products.v#L158) has type `∏ (X J : Type) (Y : J → Type), Topology X → (∏ j : J, Topology (Y j)) → (∏ j : J, X → Y j) → Type`.
- [`separates_closed_iff_basis`](../../Mathematics/Topology/Products.v#L163) has type `∏ (X J : Type) (Y : J → Type) (T : Topology X) (S : ∏ j : J, Topology (Y j)) (f : ∏ j : J, X → Y j), (∏ j : J, continuous T (S j) (f j)) → separates_closed_sets T S f ↔ is_basis T (initial_subbasis S f)`.
- [`separating_initial`](../../Mathematics/Topology/Products.v#L185) has type `∏ (X J : Type) (Y : J → Type) (T : Topology X) (S : ∏ j : J, Topology (Y j)) (f : ∏ j : J, X → Y j), (∏ j : J, continuous T (S j) (f j)) → separates_closed_sets T S f → coarser T (initial_topology S f) × coarser (initial_topology S f) T`.
- [`separating_evaluation_embedding`](../../Mathematics/Topology/Products.v#L196) has type `∏ (X J : Type) (Y : J → Type) (T : Topology X) (S : ∏ j : J, Topology (Y j)) (f : ∏ j : J, X → Y j), (∏ j : J, continuous T (S j) (f j)) → ∏ sx : is_set X, (∏ z : X, closed T (singleton sx z)) → separates_closed_sets T S f → embedding T (product_topology S) (evaluation f)`.

### ProductBases

[ProductBases.v](../../Mathematics/Topology/ProductBases.v) · [Chapter 4](constructions.md)

- [`cylinder`](../../Mathematics/Topology/ProductBases.v#L9) has type `∏ (J : Type) (Y K : J → Type), (∏ j : J, K j → Subset (Y j)) → (∑ j : J, K j) → Subset (∏ j : J, Y j)`.
- [`product_subbasis`](../../Mathematics/Topology/ProductBases.v#L11) has type `∏ (J : Type) (Y : J → Type) (T : ∏ j : J, Topology (Y j)) (K : J → Type) (B : ∏ j : J, K j → Subset (Y j)), (∏ j : J, is_basis (T j) (B j)) → subbasis (product_topology T) (cylinder B)`.
- [`product_neighborhood_base`](../../Mathematics/Topology/ProductBases.v#L49) has type `∏ (J : Type) (Y : J → Type) (T : ∏ j : J, Topology (Y j)) (K : J → Type) (B : ∏ j : J, K j → Subset (Y j)) (x : ∏ j : J, Y j), (∏ j : J, is_neighborhood_base (T j) (x j) (B j)) → is_neighborhood_base (product_topology T) x (finite_meet (cylinder B))`.
- [`finite_intersection_open`](../../Mathematics/Topology/ProductBases.v#L75) has type `∏ (X : Type) (T : Topology X) (n : ℕ) (U : Fin n → Subset X), (∏ i : Fin n, Topology.is_open T (U i)) → Topology.is_open T (indexed_intersection U)`.
- [`finite_product_box`](../../Mathematics/Topology/ProductBases.v#L111) has type `∏ (n : ℕ) (Y : Fin n → Type) (T : ∏ i : Fin n, Topology (Y i)), product_topology T = box_topology T`.

### ProjectionExample

[ProjectionExample.v](../../Mathematics/Topology/ProjectionExample.v) · [Chapter 4](constructions.md)

- [`product_projection_not_closed`](../../Mathematics/Topology/ProjectionExample.v#L92) has type `closed_map (binary_product ProjectionExample.T ProjectionExample.D) ProjectionExample.T Sig.pr1 → 0`.

### Quotients

[Quotients.v](../../Mathematics/Topology/Quotients.v) · [Chapter 4](constructions.md)

- [`is_quotient_map`](../../Mathematics/Topology/Quotients.v#L5) has type `∏ X Y : Type, Topology X → Topology Y → (X → Y) → Type`.
- [`quotient_space`](../../Mathematics/Topology/Quotients.v#L8) has type `∏ (X Y : Type) (T : Topology X) (f : X → Y), surjective f → is_quotient_map T (final_topology T f) f`.
- [`quotient_universal`](../../Mathematics/Topology/Quotients.v#L11) has type `∏ (X Y Z : Type) (T : Topology X) (S : Topology Y) (R : Topology Z) (f : X → Y), is_quotient_map T S f → ∏ g : Y → Z, continuous S R g ↔ continuous T R (g ∘ f)`.
- [`image_of_preimage`](../../Mathematics/Topology/Quotients.v#L16) has type `∏ (X Y : Type) (f : X → Y), surjective f → ∏ V : Subset Y, direct_image f (preimage f V) = V`.
- [`open_surjection_quotient`](../../Mathematics/Topology/Quotients.v#L26) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), surjective f → continuous T S f → open_map T S f → is_quotient_map T S f`.
- [`closed_surjection_quotient`](../../Mathematics/Topology/Quotients.v#L31) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), surjective f → continuous T S f → closed_map T S f → is_quotient_map T S f`.
- [`decomposition_map`](../../Mathematics/Topology/Quotients.v#L57) has type `∏ X J : Type, Decomposition X J → X → J`.
- [`block_fiber`](../../Mathematics/Topology/Quotients.v#L59) has type `∏ (X J : Type) (D : Decomposition X J) (j : J) (x : X), Decomposition.block D j x ↔ decomposition_map D x = j`.
- [`decomposition_surjective`](../../Mathematics/Topology/Quotients.v#L64) has type `∏ (X J : Type) (D : Decomposition X J), surjective (decomposition_map D)`.
- [`decomposition_topology`](../../Mathematics/Topology/Quotients.v#L70) has type `∏ X J : Type, Topology X → Decomposition X J → Topology J`.
- [`decomposition_preimage`](../../Mathematics/Topology/Quotients.v#L73) has type `∏ (X J : Type) (D : Decomposition X J) (U : Subset J), preimage (decomposition_map D) U = indexed_union (Decomposition.block D ∘ Sig.pr1)`.
- [`image_meets_block`](../../Mathematics/Topology/Quotients.v#L83) has type `∏ (X J : Type) (D : Decomposition X J) (A : Subset X) (j : J), direct_image (decomposition_map D) A j ↔ exists_merely (λ x : X ↦ A x × Decomposition.block D j x)`.
- [`fiber_decomposition`](../../Mathematics/Topology/Quotients.v#L93) has type `∏ X Y : Type, is_set Y → ∏ f : X → Y, surjective f → Decomposition X Y`.
- [`identification_topology`](../../Mathematics/Topology/Quotients.v#L103) has type `∏ X : Type, Topology X → ∏ R : EndoRelation X, Topology (SetQuotient R)`.
- [`identification_quotient`](../../Mathematics/Topology/Quotients.v#L106) has type `∏ (X : Type) (T : Topology X) (R : EndoRelation X), is_quotient_map T (identification_topology T R) quot`.
- [`final_homeomorphism`](../../Mathematics/Topology/Quotients.v#L111) has type `∏ (X Y Z : Type) (T : Topology X) (p : X → Y) (q : X → Z) (e : Y ≃ Z), e ∘ p ∼ q → Homeomorphism (final_topology T p) (final_topology T q)`.
- [`fiber_decomposition_equiv`](../../Mathematics/Topology/Quotients.v#L139) has type `∏ X Y : Type, is_set Y → ∏ f : X → Y, surjective f → SetQuotient (λ x x' : X ↦ f x = f x') ≃ Y`.
- [`fiber_decomposition_homeomorphism`](../../Mathematics/Topology/Quotients.v#L142) has type `∏ X Y : Type, is_set Y → ∏ f : X → Y, surjective f → ∏ T : Topology X, Homeomorphism (identification_topology T (λ x x' : X ↦ f x = f x')) (final_topology T f)`.
- [`saturated`](../../Mathematics/Topology/Quotients.v#L147) has type `∏ X Y : Type, (X → Y) → Subset X → Type`.
- [`contains_fiber`](../../Mathematics/Topology/Quotients.v#L150) has type `∏ X Y : Type, (X → Y) → Y → Subset X → Type`.
- [`saturated_fiber`](../../Mathematics/Topology/Quotients.v#L153) has type `∏ (X Y : Type) (f : X → Y) (A : Subset X), saturated f A → ∏ y : Y, contains_fiber f y A + contains_fiber f y (complement A)`.
- [`saturated_image_meet`](../../Mathematics/Topology/Quotients.v#L162) has type `∏ (X Y : Type) (f : X → Y) (S : Subset X), saturated f S → ∏ A : Subset X, direct_image f (S ∩ A)%subset = (direct_image f S ∩ direct_image f A)%subset`.
- [`upper_semicontinuous`](../../Mathematics/Topology/Quotients.v#L173) has type `∏ X Y : Type, Topology X → (X → Y) → Type`.
- [`closed_iff_upper_semicontinuous`](../../Mathematics/Topology/Quotients.v#L177) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), is_quotient_map T S f → closed_map T S f ↔ upper_semicontinuous T f`.
- [`sum_topology`](../../Mathematics/Topology/Quotients.v#L200) has type `∏ (J : Type) (X : J → Type), (∏ j : J, Topology (X j)) → Topology (∑ j : J, X j)`.
- [`sum_universal`](../../Mathematics/Topology/Quotients.v#L210) has type `∏ (J : Type) (X : J → Type) (T : ∏ j : J, Topology (X j)) (Z : Type) (S : Topology Z) (f : (∑ j : J, X j) → Z), continuous (sum_topology T) S f ↔ (∏ j : J, continuous (T j) S (f ∘ Sig.pair j))`.

**Decomposition** uses [`Decomposition.literal`](../../Mathematics/Topology/Quotients.v#L44) for named construction.

- Type, projections and parent views include [`Decomposition.Decomposition`](../../Mathematics/Topology/Quotients.v#L44), [`Decomposition.block`](../../Mathematics/Topology/Quotients.v#L45), [`Decomposition.block_inhabited`](../../Mathematics/Topology/Quotients.v#L46), [`Decomposition.unique_block`](../../Mathematics/Topology/Quotients.v#L47).
- Predicates and completions include [`Decomposition.block_pred`](../../Mathematics/Topology/Quotients.v#L44), [`Decomposition.block_inhabited_pred`](../../Mathematics/Topology/Quotients.v#L44), [`Decomposition.pred`](../../Mathematics/Topology/Quotients.v#L44).
- Constructor and eliminators include [`Decomposition.Decomposition_rect`](../../Mathematics/Topology/Quotients.v#L44), [`Decomposition.Decomposition_ind`](../../Mathematics/Topology/Quotients.v#L44), [`Decomposition.Decomposition_rec`](../../Mathematics/Topology/Quotients.v#L44), [`Decomposition.Decomposition_sind`](../../Mathematics/Topology/Quotients.v#L44), [`Decomposition.Build_Decomposition`](../../Mathematics/Topology/Quotients.v#L44).

Parsing aliases include [`block`](../../Mathematics/Topology/Quotients.v#L50), [`block_inhabited`](../../Mathematics/Topology/Quotients.v#L51), [`unique_block`](../../Mathematics/Topology/Quotients.v#L52).

### Attaching

[Attaching.v](../../Mathematics/Topology/Attaching.v) · [Chapter 4](constructions.md)

- [`binary_sum_topology`](../../Mathematics/Topology/Attaching.v#L6) has type `∏ X Y : Type, Topology X → Topology Y → Topology (X + Y)`.
- [`attaching_relation`](../../Mathematics/Topology/Attaching.v#L18) has type `∏ (X Y : Type) (A : Subset X), ((∑ x : X, A x) → Y) → X + Y → X + Y → Type`.
- [`attach_edge`](../../Mathematics/Topology/Attaching.v#L20) has type `∏ (X Y : Type) (A : Subset X) (f : (∑ x : X, A x) → Y) (a : ∑ x : X, A x), attaching_relation f (Sum.inl a.1) (Sum.inr (f a))`.
- [`attaching_space`](../../Mathematics/Topology/Attaching.v#L25) has type `∏ (X Y : Type) (A : Subset X), ((∑ x : X, A x) → Y) → Type`.
- [`attaching_topology`](../../Mathematics/Topology/Attaching.v#L27) has type `∏ X Y : Type, Topology X → Topology Y → ∏ (A : Subset X) (f : (∑ x : X, A x) → Y), Topology (attaching_space A f)`.
- [`inl`](../../Mathematics/Topology/Attaching.v#L29) has type `∏ (X Y : Type) (A : Subset X) (f : (∑ x : X, A x) → Y), X → attaching_space A f`.
- [`inr`](../../Mathematics/Topology/Attaching.v#L30) has type `∏ (X Y : Type) (A : Subset X) (f : (∑ x : X, A x) → Y), Y → attaching_space A f`.
- [`cocone`](../../Mathematics/Topology/Attaching.v#L32) has type `∏ (X Y : Type) (A : Subset X) (f : (∑ x : X, A x) → Y) (a : ∑ x : X, A x), inl A f a.1 = inr A f (f a)`.
- [`attach_outside`](../../Mathematics/Topology/Attaching.v#L34) has type `∏ (X Y : Type) (A : Subset X) (f : (∑ x : X, A x) → Y), (∑ x : X, complement A x) → attaching_space A f`.
- [`attached_subset`](../../Mathematics/Topology/Attaching.v#L38) has type `∏ (X Y : Type) (A : Subset X) (f : (∑ x : X, A x) → Y) (U : Subset X) (V : Subset Y), (∏ a : ∑ x : X, A x, U a.1 ↔ V (f a)) → Subset (attaching_space A f)`.
- [`right_injective`](../../Mathematics/Topology/Attaching.v#L45) has type `∏ (X Y : Type) (A : Subset X) (f : (∑ x : X, A x) → Y), is_set Y → injective (inr A f)`.
- [`outside_injective`](../../Mathematics/Topology/Attaching.v#L58) has type `∏ (X Y : Type) (A : Subset X) (f : (∑ x : X, A x) → Y), is_set X → injective (attach_outside A f)`.
- [`right_continuous`](../../Mathematics/Topology/Attaching.v#L68) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (A : Subset X) (f : (∑ x : X, A x) → Y), continuous S (attaching_topology T S A f) (inr A f)`.
- [`left_continuous`](../../Mathematics/Topology/Attaching.v#L69) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (A : Subset X) (f : (∑ x : X, A x) → Y), continuous T (attaching_topology T S A f) (inl A f)`.
- [`right_image_closed`](../../Mathematics/Topology/Attaching.v#L71) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (A : Subset X) (f : (∑ x : X, A x) → Y), closed T A → closed (attaching_topology T S A f) (image_pred (inr A f))`.
- [`outside_image_open`](../../Mathematics/Topology/Attaching.v#L85) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (A : Subset X) (f : (∑ x : X, A x) → Y), closed T A → Topology.is_open (attaching_topology T S A f) (image_pred (attach_outside A f))`.
- [`right_embedding`](../../Mathematics/Topology/Attaching.v#L99) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (A : Subset X) (f : (∑ x : X, A x) → Y), is_set Y → InteriorOn T → continuous (subspace T A) S f → embedding S (attaching_topology T S A f) (inr A f)`.
- [`outside_embedding`](../../Mathematics/Topology/Attaching.v#L110) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (A : Subset X) (f : (∑ x : X, A x) → Y), is_set X → closed T A → embedding (subspace T (complement A)) (attaching_topology T S A f) (attach_outside A f)`.
- [`right_homeomorphism`](../../Mathematics/Topology/Attaching.v#L128) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (A : Subset X) (f : (∑ x : X, A x) → Y), is_set Y → InteriorOn T → continuous (subspace T A) S f → Homeomorphism S (subspace (attaching_topology T S A f) (image_pred (inr A f)))`.
- [`outside_homeomorphism`](../../Mathematics/Topology/Attaching.v#L130) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (A : Subset X) (f : (∑ x : X, A x) → Y), is_set X → closed T A → Homeomorphism (subspace T (complement A)) (subspace (attaching_topology T S A f) (image_pred (attach_outside A f)))`.

Eliminators include [`attaching_relation_rect`](../../Mathematics/Topology/Attaching.v#L18), [`attaching_relation_ind`](../../Mathematics/Topology/Attaching.v#L18), [`attaching_relation_rec`](../../Mathematics/Topology/Attaching.v#L18), [`attaching_relation_sind`](../../Mathematics/Topology/Attaching.v#L18).

### GeneralTopology

[GeneralTopology.v](../../Mathematics/GeneralTopology.v) · [Chapter 4](constructions.md)

- [`subspace_of`](../../Mathematics/GeneralTopology.v#L11) has type `∏ X : TopologicalSpace, Subset (TopologicalSpace.carrier X) → TopologicalSpace`.
- [`product_space`](../../Mathematics/GeneralTopology.v#L14) has type `∏ J : Type, (J → TopologicalSpace) → TopologicalSpace`.
- [`sum_space`](../../Mathematics/GeneralTopology.v#L18) has type `∏ J : Type, is_set J → (J → TopologicalSpace) → TopologicalSpace`.
- [`identification_space`](../../Mathematics/GeneralTopology.v#L22) has type `∏ X : TopologicalSpace, (TopologicalSpace.carrier X → TopologicalSpace.carrier X → Type) → TopologicalSpace`.
- [`attached_space`](../../Mathematics/GeneralTopology.v#L26) has type `∏ (X Y : TopologicalSpace) (A : Subset (TopologicalSpace.carrier X)), ((∑ x : TopologicalSpace.carrier X, A x) → TopologicalSpace.carrier Y) → TopologicalSpace`.

## Convergence

[Read chapter 5](convergence.md) · [Contents](#General%20topology%20declaration%20index)

### Filters

[Filters.v](../../Mathematics/Topology/Filters.v) · [Chapter 5](convergence.md)

- [`inhabited`](../../Mathematics/Topology/Filters.v#L5) has type `∏ X : Type, Subset X → HProp`.
- [`meets`](../../Mathematics/Topology/Filters.v#L6) has type `∏ X : Type, Subset X → Subset X → HProp`.
- [`closure_meets`](../../Mathematics/Topology/Filters.v#L8) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x : X), closure T A x ↔ (∏ U : Subset X, neighborhood T x U → meets U A)`.
- [`finer`](../../Mathematics/Topology/Filters.v#L35) has type `∏ X : Type, Filter X → Filter X → Type`.
- [`filter_limit`](../../Mathematics/Topology/Filters.v#L36) has type `∏ X : Type, Topology X → Filter X → X → Type`.
- [`filter_cluster`](../../Mathematics/Topology/Filters.v#L38) has type `∏ X : Type, Topology X → Filter X → X → Type`.
- [`filter_limit_cluster`](../../Mathematics/Topology/Filters.v#L41) has type `∏ (X : Type) (T : Topology X) (F : Filter X) (x : X), filter_limit T F x → filter_cluster T F x`.
- [`neighborhood_filter`](../../Mathematics/Topology/Filters.v#L45) has type `∏ X : Type, Topology X → X → Filter X`.
- [`principal_filter`](../../Mathematics/Topology/Filters.v#L52) has type `∏ (X : Type) (A : Subset X), inhabited A → Filter X`.
- [`map_filter`](../../Mathematics/Topology/Filters.v#L60) has type `∏ X Y : Type, (X → Y) → Filter X → Filter Y`.
- [`filter_continuity`](../../Mathematics/Topology/Filters.v#L69) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y) (x : X), continuous_at T S f x ↔ (∏ F : Filter X, filter_limit T F x → filter_limit S (map_filter f F) (f x))`.
- [`generated_filter`](../../Mathematics/Topology/Filters.v#L82) has type `∏ (X J : Type) (B : J → Subset X), PropTrunc J → (∏ i : J, inhabited (B i)) → (∏ i j : J, exists_merely (λ k : J ↦ (B k ⊆ B i ∩ B j)%subset)) → Filter X`.
- [`filter_generator`](../../Mathematics/Topology/Filters.v#L99) has type `∏ (X J : Type) (B : J → Subset X) (j0 : PropTrunc J) (inh : ∏ i : J, inhabited (B i)) (refines : ∏ i j : J, exists_merely (λ k : J ↦ (B k ⊆ B i ∩ B j)%subset)) (i : J), Filter.member (generated_filter B j0 inh refines) (B i)`.
- [`common_filter`](../../Mathematics/Topology/Filters.v#L108) has type `∏ (X : Type) (F G : Filter X), (∏ U : Subset X, Filter.member F U → ∏ V : Subset X, Filter.member G V → meets U V) → Filter X`.
- [`common_left`](../../Mathematics/Topology/Filters.v#L117) has type `∏ (X : Type) (F G : Filter X) (compatible : ∏ U : Subset X, Filter.member F U → ∏ V : Subset X, Filter.member G V → meets U V), finer F (common_filter F G compatible)`.
- [`common_right`](../../Mathematics/Topology/Filters.v#L122) has type `∏ (X : Type) (F G : Filter X) (compatible : ∏ U : Subset X, Filter.member F U → ∏ V : Subset X, Filter.member G V → meets U V), finer G (common_filter F G compatible)`.
- [`filter_cluster_iff`](../../Mathematics/Topology/Filters.v#L129) has type `∏ (X : Type) (T : Topology X) (F : Filter X) (x : X), filter_cluster T F x ↔ exists_merely (λ G : Filter X ↦ finer F G × filter_limit T G x)`.
- [`closure_filter`](../../Mathematics/Topology/Filters.v#L139) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x : X), closure T A x ↔ exists_merely (λ F : Filter X ↦ Filter.member F A × filter_limit T F x)`.
- [`filter_generated_limit`](../../Mathematics/Topology/Filters.v#L158) has type `∏ (X J : Type) (B : J → Subset X) (F : Filter X) (x : X), filter_limit (generated_topology B) F x ↔ (∏ i : J, B i x → Filter.member F (B i))`.
- [`filter_initial_limit`](../../Mathematics/Topology/Filters.v#L170) has type `∏ (X J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)) (f : ∏ j : J, X → Y j) (F : Filter X) (x : X), filter_limit (initial_topology S f) F x ↔ (∏ j : J, filter_limit (S j) (map_filter (f j) F) (f j x))`.
- [`filter_product_limit`](../../Mathematics/Topology/Filters.v#L181) has type `∏ (J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)) (F : Filter (∏ j : J, Y j)) (x : ∏ j : J, Y j), filter_limit (product_topology S) F x ↔ (∏ j : J, filter_limit (S j) (map_filter (λ y : ∏ x0 : J, Y x0 ↦ y j) F) (x j))`.
- [`ultrafilter`](../../Mathematics/Topology/Filters.v#L188) has type `∏ X : Type, Filter X → Type`.
- [`ultra_maximal`](../../Mathematics/Topology/Filters.v#L190) has type `∏ (X : Type) (F : Filter X), ultrafilter F → ∏ G : Filter X, finer F G → finer G F`.
- [`maximal_ultra`](../../Mathematics/Topology/Filters.v#L199) has type `∏ (X : Type) (F : Filter X), (∏ G : Filter X, finer F G → finer G F) → ultrafilter F`.
- [`map_ultra`](../../Mathematics/Topology/Filters.v#L219) has type `∏ (X Y : Type) (f : X → Y) (F : Filter X), ultrafilter F → ultrafilter (map_filter f F)`.
- [`ultra_cluster_limit`](../../Mathematics/Topology/Filters.v#L222) has type `∏ (X : Type) (T : Topology X) (F : Filter X), ultrafilter F → ∏ x : X, filter_cluster T F x → filter_limit T F x`.

**Filter** uses [`Filter.literal`](../../Mathematics/Topology/Filters.v#L20) for named construction.

- Type, projections and parent views include [`Filter.Filter`](../../Mathematics/Topology/Filters.v#L20), [`Filter.member`](../../Mathematics/Topology/Filters.v#L21), [`Filter.whole`](../../Mathematics/Topology/Filters.v#L22), [`Filter.upward`](../../Mathematics/Topology/Filters.v#L23), [`Filter.inter`](../../Mathematics/Topology/Filters.v#L24), [`Filter.proper`](../../Mathematics/Topology/Filters.v#L25).
- Predicates and completions include [`Filter.member_pred`](../../Mathematics/Topology/Filters.v#L20), [`Filter.whole_pred`](../../Mathematics/Topology/Filters.v#L20), [`Filter.upward_pred`](../../Mathematics/Topology/Filters.v#L20), [`Filter.inter_pred`](../../Mathematics/Topology/Filters.v#L20), [`Filter.pred`](../../Mathematics/Topology/Filters.v#L20).
- Constructor and eliminators include [`Filter.Filter_rect`](../../Mathematics/Topology/Filters.v#L20), [`Filter.Filter_ind`](../../Mathematics/Topology/Filters.v#L20), [`Filter.Filter_rec`](../../Mathematics/Topology/Filters.v#L20), [`Filter.Filter_sind`](../../Mathematics/Topology/Filters.v#L20), [`Filter.Build_Filter`](../../Mathematics/Topology/Filters.v#L20).

Parsing aliases include [`belongs`](../../Mathematics/Topology/Filters.v#L33).

### MaximalFilters

[MaximalFilters.v](../../Mathematics/Topology/MaximalFilters.v) · [Chapter 5](convergence.md)

- [`refinement`](../../Mathematics/Topology/MaximalFilters.v#L9) has type `∏ X : Type, Filter X → Type`.
- [`refines`](../../Mathematics/Topology/MaximalFilters.v#L10) has type `∏ (X : Type) (F : Filter X), refinement F → refinement F → Type`.
- [`chain_bound`](../../Mathematics/Topology/MaximalFilters.v#L47) has type `∏ (X : Type) (F : Filter X) (C : Subset (refinement F)), (∏ p q : refinement F, C p → C q → refines F p q + refines F q p) → exists_merely (λ t : refinement F ↦ ∏ p : refinement F, C p → refines F p t)`.
- [`ultrafilter_extension`](../../Mathematics/Topology/MaximalFilters.v#L57) has type `∏ (X : Type) (F : Filter X), exists_merely (λ p : refinement F ↦ ∏ q : refinement F, refines F p q → refines F q p) → exists_merely (λ G : Filter X ↦ finer F G × ultrafilter G)`.

### Nets

[Nets.v](../../Mathematics/Topology/Nets.v) · [Chapter 5](convergence.md)

- [`eventually`](../../Mathematics/Topology/Nets.v#L23) has type `∏ J X : Type, Direction J → (J → X) → Subset X → HProp`.
- [`frequently`](../../Mathematics/Topology/Nets.v#L25) has type `∏ J X : Type, Direction J → (J → X) → Subset X → Type`.
- [`tail_filter`](../../Mathematics/Topology/Nets.v#L28) has type `∏ J X : Type, Direction J → (J → X) → Filter X`.
- [`net_limit`](../../Mathematics/Topology/Nets.v#L44) has type `∏ J X : Type, Topology X → Direction J → (J → X) → X → Type`.
- [`net_cluster`](../../Mathematics/Topology/Nets.v#L46) has type `∏ J X : Type, Topology X → Direction J → (J → X) → X → Type`.
- [`ultranet`](../../Mathematics/Topology/Nets.v#L48) has type `∏ J X : Type, Direction J → (J → X) → Type`.
- [`map_ultranet`](../../Mathematics/Topology/Nets.v#L49) has type `∏ (J X Y : Type) (D : Direction J) (p : J → X) (f : X → Y), ultranet D p → ultranet D (f ∘ p)`.
- [`net_cluster_filter`](../../Mathematics/Topology/Nets.v#L52) has type `∏ (J X : Type) (T : Topology X) (D : Direction J) (p : J → X) (x : X), net_cluster T D p x ↔ filter_cluster T (tail_filter D p) x`.
- [`net_limit_cluster`](../../Mathematics/Topology/Nets.v#L67) has type `∏ (J X : Type) (T : Topology X) (D : Direction J) (p : J → X) (x : X), net_limit T D p x → net_cluster T D p x`.
- [`subnet`](../../Mathematics/Topology/Nets.v#L71) has type `∏ J K : Type, Direction J → Direction K → (K → J) → Type`.
- [`subnet_limit`](../../Mathematics/Topology/Nets.v#L75) has type `∏ (J K X : Type) (T : Topology X) (D : Direction J) (E : Direction K) (f : K → J), subnet D E f → ∏ (p : J → X) (x : X), net_limit T D p x → net_limit T E (p ∘ f) x`.
- [`subnet_cluster`](../../Mathematics/Topology/Nets.v#L84) has type `∏ (J K X : Type) (T : Topology X) (D : Direction J) (E : Direction K) (f : K → J), subnet D E f → ∏ (p : J → X) (x : X), net_cluster T E (p ∘ f) x → net_cluster T D p x`.
- [`visit`](../../Mathematics/Topology/Nets.v#L98) has type `∏ J X : Type, Topology X → (J → X) → X → Type`.
- [`visit_index`](../../Mathematics/Topology/Nets.v#L99) has type `∏ (J X : Type) (T : Topology X) (p : J → X) (x : X), visit → J`.
- [`visit_direction`](../../Mathematics/Topology/Nets.v#L101) has type `∏ (J X : Type) (T : Topology X) (D : Direction J) (p : J → X) (x : X), net_cluster T D p x → Direction visit`.
- [`visit_subnet`](../../Mathematics/Topology/Nets.v#L117) has type `∏ (J X : Type) (T : Topology X) (D : Direction J) (p : J → X) (x : X) (h : net_cluster T D p x), subnet D (visit_direction h) visit_index`.
- [`visit_limit`](../../Mathematics/Topology/Nets.v#L126) has type `∏ (J X : Type) (T : Topology X) (D : Direction J) (p : J → X) (x : X) (h : net_cluster T D p x), net_limit T (visit_direction h) (p ∘ visit_index) x`.
- [`sample`](../../Mathematics/Topology/Nets.v#L136) has type `∏ X : Type, Filter X → Type`.
- [`sampled`](../../Mathematics/Topology/Nets.v#L137) has type `∏ (X : Type) (F : Filter X), sample F → X`.
- [`sample_direction`](../../Mathematics/Topology/Nets.v#L138) has type `∏ (X : Type) (F : Filter X), Direction (sample F)`.
- [`sampled_eventually`](../../Mathematics/Topology/Nets.v#L150) has type `∏ (X : Type) (F : Filter X) (U : Subset X), Filter.member F U ↔ eventually (sample_direction F) (sampled F) U`.
- [`sampled_limit`](../../Mathematics/Topology/Nets.v#L160) has type `∏ (X : Type) (F : Filter X) (T : Topology X) (x : X), filter_limit T F x ↔ net_limit T (sample_direction F) (sampled F) x`.
- [`sampled_cluster`](../../Mathematics/Topology/Nets.v#L165) has type `∏ (X : Type) (F : Filter X) (T : Topology X) (x : X), filter_cluster T F x ↔ net_cluster T (sample_direction F) (sampled F) x`.
- [`net_continuity`](../../Mathematics/Topology/Nets.v#L178) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y) (x : X), continuous_at T S f x ↔ (∏ (J : Type) (D : Direction J) (p : J → X), net_limit T D p x → net_limit S D (f ∘ p) (f x))`.
- [`net_product_limit`](../../Mathematics/Topology/Nets.v#L188) has type `∏ (J K : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)) (D : Direction K) (p : K → ∏ j : J, Y j) (x : ∏ j : J, Y j), net_limit (product_topology S) D p x ↔ (∏ j : J, net_limit (S j) D (λ k : K ↦ p k j) (x j))`.
- [`cluster_in_closure`](../../Mathematics/Topology/Nets.v#L193) has type `∏ (J X : Type) (T : Topology X) (D : Direction J) (p : J → X) (x : X), net_cluster T D p x → ∏ A : Subset X, (∏ i : J, A (p i)) → closure T A x`.
- [`approach`](../../Mathematics/Topology/Nets.v#L204) has type `∏ X : Type, Topology X → Subset X → X → Type`.
- [`approach_point`](../../Mathematics/Topology/Nets.v#L205) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x : X), approach → X`.
- [`approach_direction`](../../Mathematics/Topology/Nets.v#L206) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x : X), closure T A x → Direction approach`.
- [`approach_limit`](../../Mathematics/Topology/Nets.v#L217) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x : X) (h : closure T A x), net_limit T (approach_direction h) approach_point x`.
- [`closure_net`](../../Mathematics/Topology/Nets.v#L224) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x : X), closure T A x ↔ PropTrunc (∑ (J : Type) (D : Direction J) (p : J → X), (∏ i : J, A (p i)) × net_limit T D p x)`.

**Direction** uses [`Direction.literal`](../../Mathematics/Topology/Nets.v#L8) for named construction.

- Type, projections and parent views include [`Direction.Direction`](../../Mathematics/Topology/Nets.v#L8), [`Direction.le`](../../Mathematics/Topology/Nets.v#L9), [`Direction.reflexive`](../../Mathematics/Topology/Nets.v#L10), [`Direction.transitive`](../../Mathematics/Topology/Nets.v#L11), [`Direction.nonempty`](../../Mathematics/Topology/Nets.v#L12), [`Direction.directed`](../../Mathematics/Topology/Nets.v#L13).
- Predicates and completions include [`Direction.le_pred`](../../Mathematics/Topology/Nets.v#L8), [`Direction.reflexive_pred`](../../Mathematics/Topology/Nets.v#L8), [`Direction.transitive_pred`](../../Mathematics/Topology/Nets.v#L8), [`Direction.nonempty_pred`](../../Mathematics/Topology/Nets.v#L8), [`Direction.pred`](../../Mathematics/Topology/Nets.v#L8).
- Constructor and eliminators include [`Direction.Direction_rect`](../../Mathematics/Topology/Nets.v#L8), [`Direction.Direction_ind`](../../Mathematics/Topology/Nets.v#L8), [`Direction.Direction_rec`](../../Mathematics/Topology/Nets.v#L8), [`Direction.Direction_sind`](../../Mathematics/Topology/Nets.v#L8), [`Direction.Build_Direction`](../../Mathematics/Topology/Nets.v#L8).

Parsing aliases include [`later`](../../Mathematics/Topology/Nets.v#L21).

### Sequences

[Sequences.v](../../Mathematics/Topology/Sequences.v) · [Chapter 5](convergence.md)

- [`sequence_direction`](../../Mathematics/Topology/Sequences.v#L7) has type `Direction ℕ`.
- [`prefix_meet`](../../Mathematics/Topology/Sequences.v#L22) has type `∏ X : Type, (ℕ → Subset X) → ℕ → Subset X`.
- [`prefix_below`](../../Mathematics/Topology/Sequences.v#L25) has type `∏ (X : Type) (B : ℕ → Subset X) (i j : ℕ), Direction.le sequence_direction i j → (prefix_meet B j ⊆ B i)%subset`.
- [`sequence_limit`](../../Mathematics/Topology/Sequences.v#L38) has type `∏ X : Type, Topology X → (ℕ → X) → X → Type`.
- [`first_countable`](../../Mathematics/Topology/Sequences.v#L40) has type `∏ X : Type, Topology X → Type`.
- [`sequential_closure`](../../Mathematics/Topology/Sequences.v#L42) has type `∏ X : Type, Topology X → Subset X → Subset X`.
- [`sequential_below_closure`](../../Mathematics/Topology/Sequences.v#L45) has type `∏ (X : Type) (T : Topology X) (A : Subset X), (sequential_closure T A ⊆ closure T A)%subset`.
- [`samples_traces`](../../Mathematics/Topology/Sequences.v#L54) has type `∏ X : Type, Subset X → Type`.
- [`first_countable_closure`](../../Mathematics/Topology/Sequences.v#L59) has type `∏ (X : Type) (T : Topology X), first_countable T → ∏ A : Subset X, samples_traces A → (closure T A ⊆ sequential_closure T A)%subset`.
- [`sequentially_open`](../../Mathematics/Topology/Sequences.v#L74) has type `∏ X : Type, Topology X → Subset X → Type`.
- [`sequence_closed`](../../Mathematics/Topology/Sequences.v#L80) has type `∏ (X : Type) (T : Topology X), first_countable T → (∏ A : Subset X, samples_traces A) → ∏ A : Subset X, closed T A ↔ (sequential_closure T A ⊆ A)%subset`.
- [`sequence_open`](../../Mathematics/Topology/Sequences.v#L87) has type `∏ (X : Type) (T : Topology X), first_countable T → (∏ A : Subset X, samples_traces A) → ∏ U : Subset X, Topology.is_open T U ↔ sequentially_open T U`.
- [`sequence_continuity`](../../Mathematics/Topology/Sequences.v#L100) has type `∏ (X : Type) (T : Topology X), first_countable T → (∏ A : Subset X, samples_traces A) → ∏ (Y : Type) (S : Topology Y) (f : X → Y), continuous T S f ↔ (∏ (p : ℕ → X) (x : X), sequence_limit T p x → sequence_limit S (f ∘ p) (f x))`.

## Separation and compactness

[Read chapter 6](compactness.md) · [Contents](#General%20topology%20declaration%20index)

### Separation

[Separation.v](../../Mathematics/Topology/Separation.v) · [Chapter 6](compactness.md)

- [`disjoint`](../../Mathematics/Topology/Separation.v#L6) has type `∏ X : Type, Subset X → Subset X → HProp`.
- [`distinguishes`](../../Mathematics/Topology/Separation.v#L7) has type `∏ X : Type, Topology X → X → X → HProp`.
- [`t0`](../../Mathematics/Topology/Separation.v#L9) has type `∏ X : Type, Topology X → Type`.
- [`t1`](../../Mathematics/Topology/Separation.v#L11) has type `∏ X : Type, Topology X → Type`.
- [`separates`](../../Mathematics/Topology/Separation.v#L12) has type `∏ X : Type, Topology X → X → X → HProp`.
- [`hausdorff`](../../Mathematics/Topology/Separation.v#L15) has type `∏ X : Type, Topology X → Type`.
- [`t1_t0`](../../Mathematics/Topology/Separation.v#L17) has type `∏ (X : Type) (T : Topology X), t1 T → t0 T`.
- [`hausdorff_t1`](../../Mathematics/Topology/Separation.v#L19) has type `∏ (X : Type) (T : Topology X), hausdorff T → t1 T`.
- [`t1_singletons`](../../Mathematics/Topology/Separation.v#L26) has type `∏ (X : Type) (s : is_set X) (T : Topology X), t1 T ↔ (∏ x : X, closed T (singleton s x))`.
- [`t1_open_intersection`](../../Mathematics/Topology/Separation.v#L38) has type `∏ X : Type, is_set X → ∏ T : Topology X, t1 T ↔ (∏ (A : Subset X) (x : X), (∏ U : Subset X, Topology.is_open T U → (A ⊆ U)%subset → U x) → A x)`.
- [`separate_preimage`](../../Mathematics/Topology/Separation.v#L51) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), continuous T S f → ∏ x y : X, separates S (f x) (f y) → separates T x y`.
- [`hausdorff_injection`](../../Mathematics/Topology/Separation.v#L59) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), continuous T S f → injective f → hausdorff S → hausdorff T`.
- [`hausdorff_subspace`](../../Mathematics/Topology/Separation.v#L63) has type `∏ (X : Type) (T : Topology X), hausdorff T → ∏ A : Subset X, hausdorff (subspace T A)`.
- [`hausdorff_product`](../../Mathematics/Topology/Separation.v#L68) has type `∏ (J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)), (∏ j : J, is_set (Y j)) → (∏ j : J, hausdorff (S j)) → hausdorff (product_topology S)`.
- [`filter_unique`](../../Mathematics/Topology/Separation.v#L76) has type `∏ X : Type, is_set X → ∏ T : Topology X, hausdorff T → ∏ (F : Filter X) (x y : X), filter_limit T F x → filter_limit T F y → x = y`.
- [`hausdorff_limit`](../../Mathematics/Topology/Separation.v#L88) has type `∏ X : Type, is_set X → ∏ T : Topology X, hausdorff T → ∏ F : Filter X, exists_merely (filter_limit T F) → ∑ x : X, filter_limit T F x`.
- [`net_unique`](../../Mathematics/Topology/Separation.v#L98) has type `∏ X : Type, is_set X → ∏ T : Topology X, hausdorff T → ∏ (J : Type) (D : Direction J) (p : J → X) (x y : X), net_limit T D p x → net_limit T D p y → x = y`.
- [`hausdorff_of_filter_unique`](../../Mathematics/Topology/Separation.v#L102) has type `∏ (X : Type) (T : Topology X), (∏ (F : Filter X) (x y : X), filter_limit T F x → filter_limit T F y → x = y) → hausdorff T`.
- [`hausdorff_of_net_unique`](../../Mathematics/Topology/Separation.v#L117) has type `∏ (X : Type) (T : Topology X), (∏ (J : Type) (D : Direction J) (p : J → X) (x y : X), net_limit T D p x → net_limit T D p y → x = y) → hausdorff T`.
- [`equalizer`](../../Mathematics/Topology/Separation.v#L123) has type `∏ X Y : Type, is_set Y → (X → Y) → (X → Y) → Subset X`.
- [`equalizer_closed`](../../Mathematics/Topology/Separation.v#L126) has type `∏ (X Y : Type) (s : is_set Y) (T : Topology X) (S : Topology Y), hausdorff S → ∏ f g : X → Y, continuous T S f → continuous T S g → closed T (equalizer s f g)`.
- [`dense`](../../Mathematics/Topology/Separation.v#L136) has type `∏ X : Type, Topology X → Subset X → Type`.
- [`dense_agreement`](../../Mathematics/Topology/Separation.v#L138) has type `∏ X Y : Type, is_set Y → ∏ (T : Topology X) (S : Topology Y), hausdorff S → ∏ f g : X → Y, continuous T S f → continuous T S g → ∏ A : Subset X, dense T A → (∏ x : X, A x → f x = g x) → f = g`.
- [`kernel_pair`](../../Mathematics/Topology/Separation.v#L143) has type `∏ X Y : Type, is_set Y → (X → Y) → Subset (X × X)`.
- [`kernel_pair_closed`](../../Mathematics/Topology/Separation.v#L146) has type `∏ (X Y : Type) (s : is_set Y) (T : Topology X) (S : Topology Y), hausdorff S → ∏ f : X → Y, continuous T S f → closed (binary_product T T) (kernel_pair s f)`.
- [`hausdorff_of_closed_kernel`](../../Mathematics/Topology/Separation.v#L153) has type `∏ (X Y : Type) (s : is_set Y) (T : Topology X) (S : Topology Y) (f : X → Y), surjective f → open_map T S f → closed (binary_product T T) (kernel_pair s f) → hausdorff S`.

### Regularity

[Regularity.v](../../Mathematics/Topology/Regularity.v) · [Chapter 6](compactness.md)

- [`separated_opens`](../../Mathematics/Topology/Regularity.v#L6) has type `∏ X : Type, Topology X → Subset X → Subset X → HProp`.
- [`regular`](../../Mathematics/Topology/Regularity.v#L9) has type `∏ X : Type, Topology X → Type`.
- [`normal`](../../Mathematics/Topology/Regularity.v#L13) has type `∏ X : Type, Topology X → Type`.
- [`t3`](../../Mathematics/Topology/Regularity.v#L15) has type `∏ X : Type, Topology X → Type`.
- [`t4`](../../Mathematics/Topology/Regularity.v#L16) has type `∏ X : Type, Topology X → Type`.
- [`t4_t3`](../../Mathematics/Topology/Regularity.v#L18) has type `∏ X : Type, is_set X → ∏ T : Topology X, t4 T → t3 T`.
- [`t3_hausdorff`](../../Mathematics/Topology/Regularity.v#L27) has type `∏ X : Type, is_set X → ∏ T : Topology X, t3 T → hausdorff T`.
- [`closed_neighborhood`](../../Mathematics/Topology/Regularity.v#L34) has type `∏ X : Type, Topology X → X → Subset X → HProp`.
- [`regular_closed_base`](../../Mathematics/Topology/Regularity.v#L37) has type `∏ (X : Type) (T : Topology X), regular T ↔ (∏ U : Subset X, Topology.is_open T U → ∏ x : X, U x → closed_neighborhood T x U)`.
- [`regular_shrink`](../../Mathematics/Topology/Regularity.v#L53) has type `∏ (X : Type) (T : Topology X), regular T ↔ (∏ U : Subset X, Topology.is_open T U → ∏ x : X, U x → exists_merely (λ G : Subset X ↦ Topology.is_open T G × (G x × (closure T G ⊆ U)%subset)))`.
- [`normal_shrink`](../../Mathematics/Topology/Regularity.v#L70) has type `∏ (X : Type) (T : Topology X), normal T → ∏ A U : Subset X, closed T A → Topology.is_open T U → (A ⊆ U)%subset → exists_merely (λ G : Subset X ↦ Topology.is_open T G × ((A ⊆ G)%subset × (closure T G ⊆ U)%subset))`.
- [`induced_regular`](../../Mathematics/Topology/Regularity.v#L80) has type `∏ (X Y : Type) (S : Topology Y), regular S → ∏ f : X → Y, regular (induced_topology S f)`.
- [`regular_product`](../../Mathematics/Topology/Regularity.v#L91) has type `∏ (J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)), (∏ j : J, regular (S j)) → regular (product_topology S)`.
- [`regular_open_closed_image`](../../Mathematics/Topology/Regularity.v#L115) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y), regular T → ∏ f : X → Y, continuous T S f → open_map T S f → closed_map T S f → surjective f → regular S`.
- [`normal_closed_image`](../../Mathematics/Topology/Regularity.v#L131) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), normal T → continuous T S f → closed_map T S f → surjective f → normal S`.
- [`normal_closed_subspace`](../../Mathematics/Topology/Regularity.v#L152) has type `∏ (X : Type) (T : Topology X), normal T → ∏ A : Subset X, closed T A → normal (subspace T A)`.

### Covers

[Covers.v](../../Mathematics/Topology/Covers.v) · [Chapter 6](compactness.md)

- [`covers`](../../Mathematics/Topology/Covers.v#L6) has type `∏ X J : Type, Subset X → (J → Subset X) → HProp`.
- [`cover`](../../Mathematics/Topology/Covers.v#L7) has type `∏ X J : Type, (J → Subset X) → Type`.
- [`open_cover`](../../Mathematics/Topology/Covers.v#L8) has type `∏ X J : Type, Topology X → (J → Subset X) → Type`.
- [`refines_cover`](../../Mathematics/Topology/Covers.v#L10) has type `∏ X I J : Type, (I → Subset X) → (J → Subset X) → Type`.
- [`finite_join`](../../Mathematics/Topology/Covers.v#L14) has type `∏ X J : Type, (J → Subset X) → FiniteMeet J → Subset X`.
- [`finite_subcover`](../../Mathematics/Topology/Covers.v#L21) has type `∏ X J : Type, Subset X → (J → Subset X) → HProp`.
- [`finite_intersection_property`](../../Mathematics/Topology/Covers.v#L23) has type `∏ X J : Type, (J → Subset X) → Type`.
- [`point_finite`](../../Mathematics/Topology/Covers.v#L25) has type `∏ X J : Type, (J → Subset X) → Type`.
- [`locally_finite`](../../Mathematics/Topology/Covers.v#L27) has type `∏ X J : Type, Topology X → (J → Subset X) → Type`.
- [`shrinking`](../../Mathematics/Topology/Covers.v#L30) has type `∏ X J : Type, Topology X → (J → Subset X) → (J → Subset X) → Type`.
- [`finite_join_open`](../../Mathematics/Topology/Covers.v#L33) has type `∏ (X J : Type) (T : Topology X) (B : J → Subset X), (∏ j : J, Topology.is_open T (B j)) → ∏ m : FiniteMeet J, Topology.is_open T (finite_join B m)`.
- [`finite_join_map`](../../Mathematics/Topology/Covers.v#L42) has type `∏ (X Y J : Type) (f : X → Y) (B : J → Subset Y) (m : FiniteMeet J), (finite_join (preimage f ∘ B) m ⊆ preimage f (finite_join B m))%subset`.
- [`finite_join_complement`](../../Mathematics/Topology/Covers.v#L53) has type `∏ (X J : Type) (B : J → Subset X) (m : FiniteMeet J), complement (finite_join B m) = finite_meet (complement ∘ B) m`.
- [`finite_refinement`](../../Mathematics/Topology/Covers.v#L62) has type `∏ (X I J : Type) (B : I → Subset X) (C : J → Subset X), refines_cover B C → ∏ m : FiniteMeet I, exists_merely (λ n : FiniteMeet J ↦ (finite_join B m ⊆ finite_join C n)%subset)`.
- [`finite_refinement_cover`](../../Mathematics/Topology/Covers.v#L78) has type `∏ (X I J : Type) (B : I → Subset X) (C : J → Subset X), refines_cover B C → ∏ A : Subset X, finite_subcover A B → finite_subcover A C`.
- [`countably_covered`](../../Mathematics/Topology/Covers.v#L86) has type `∏ X J : Type, (J → Subset X) → HProp`.
- [`lindelof`](../../Mathematics/Topology/Covers.v#L88) has type `∏ X : Type, Topology X → Type`.
- [`second_countable`](../../Mathematics/Topology/Covers.v#L90) has type `∏ X : Type, Topology X → HProp`.
- [`separable`](../../Mathematics/Topology/Covers.v#L92) has type `∏ X : Type, Topology X → HProp`.
- [`second_subspace`](../../Mathematics/Topology/Covers.v#L95) has type `∏ (X : Type) (T : Topology X), second_countable T → ∏ A : Subset X, second_countable (subspace T A)`.
- [`second_open_image`](../../Mathematics/Topology/Covers.v#L102) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), second_countable T → continuous T S f → open_map T S f → surjective f → second_countable S`.
- [`lindelof_image`](../../Mathematics/Topology/Covers.v#L116) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), lindelof T → continuous T S f → surjective f → lindelof S`.
- [`separable_image`](../../Mathematics/Topology/Covers.v#L126) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), separable T → continuous T S f → surjective f → separable S`.
- [`second_separable`](../../Mathematics/Topology/Covers.v#L140) has type `∏ (X : Type) (T : Topology X) (B : ℕ → Subset X), is_basis T B → (∏ i : ∑ n : ℕ, inhabited (B n), ∑ x : X, B i.1 x) → separable T`.
- [`second_lindelof`](../../Mathematics/Topology/Covers.v#L153) has type `∏ (X : Type) (T : Topology X) (B : ℕ → Subset X), is_basis T B → (∏ (J : Type) (U : J → Subset X), open_cover T U → ∏ i : ∑ n : ℕ, exists_merely (λ j : J ↦ (B n ⊆ U j)%subset), ∑ j : J, (B i.1 ⊆ U j)%subset) → lindelof T`.

### Compactness

[Compactness.v](../../Mathematics/Topology/Compactness.v) · [Chapter 6](compactness.md)

- [`compact`](../../Mathematics/Topology/Compactness.v#L6) has type `∏ X : Type, Topology X → Subset X → Type`.
- [`compact_space`](../../Mathematics/Topology/Compactness.v#L8) has type `∏ X : Type, Topology X → Type`.
- [`countably_compact`](../../Mathematics/Topology/Compactness.v#L9) has type `∏ X : Type, Topology X → Type`.
- [`filter_compact`](../../Mathematics/Topology/Compactness.v#L11) has type `∏ X : Type, Topology X → Type`.
- [`ultra_compact`](../../Mathematics/Topology/Compactness.v#L13) has type `∏ X : Type, Topology X → Type`.
- [`compact_empty`](../../Mathematics/Topology/Compactness.v#L16) has type `∏ (X : Type) (T : Topology X), compact T empty`.
- [`compact_singleton`](../../Mathematics/Topology/Compactness.v#L19) has type `∏ (X : Type) (s : is_set X) (T : Topology X) (x : X), compact T (singleton s x)`.
- [`compact_join`](../../Mathematics/Topology/Compactness.v#L27) has type `∏ (X : Type) (T : Topology X) (A B : Subset X), compact T A → compact T B → compact T (A ∪ B)%subset`.
- [`compact_image`](../../Mathematics/Topology/Compactness.v#L38) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), continuous T S f → ∏ A : Subset X, compact T A → compact S (direct_image f A)`.
- [`compact_surjection`](../../Mathematics/Topology/Compactness.v#L46) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), continuous T S f → surjective f → compact_space T → compact_space S`.
- [`compact_of_closure_fixed`](../../Mathematics/Topology/Compactness.v#L58) has type `∏ (X : Type) (T : Topology X) (A B : Subset X), compact T A → (closure T B ⊆ B)%subset → (B ⊆ A)%subset → compact T B`.
- [`compact_closed_subset`](../../Mathematics/Topology/Compactness.v#L89) has type `∏ (X : Type) (T : Topology X) (A B : Subset X), compact T A → closed T B → (B ⊆ A)%subset → compact T B`.
- [`compact_closure_in`](../../Mathematics/Topology/Compactness.v#L93) has type `∏ (X : Type) (T : Topology X) (A K : Subset X), compact T K → (closure T A ⊆ K)%subset → compact T (closure T A)`.
- [`closed_compact`](../../Mathematics/Topology/Compactness.v#L97) has type `∏ (X : Type) (T : Topology X), compact_space T → ∏ B : Subset X, closed T B → compact T B`.
- [`compact_filter`](../../Mathematics/Topology/Compactness.v#L100) has type `∏ (X : Type) (T : Topology X), compact_space T → filter_compact T`.
- [`fip_filter`](../../Mathematics/Topology/Compactness.v#L122) has type `∏ (X J : Type) (B : J → Subset X), finite_intersection_property B → Filter X`.
- [`fip_member`](../../Mathematics/Topology/Compactness.v#L127) has type `∏ (X J : Type) (B : J → Subset X) (h : finite_intersection_property B) (i : J), Filter.member (fip_filter B h) (B i)`.
- [`filter_fip`](../../Mathematics/Topology/Compactness.v#L131) has type `∏ (X : Type) (T : Topology X), filter_compact T → ∏ (J : Type) (B : J → Subset X), (∏ i : J, closed T (B i)) → finite_intersection_property B → inhabited (indexed_intersection B)`.
- [`fip_compact`](../../Mathematics/Topology/Compactness.v#L140) has type `∏ (X : Type) (T : Topology X), (∏ (J : Type) (B : J → Subset X), (∏ i : J, closed T (B i)) → finite_intersection_property B → inhabited (indexed_intersection B)) → compact_space T`.
- [`filter_to_compact`](../../Mathematics/Topology/Compactness.v#L155) has type `∏ (X : Type) (T : Topology X), filter_compact T → compact_space T`.
- [`compact_ultra`](../../Mathematics/Topology/Compactness.v#L158) has type `∏ (X : Type) (T : Topology X), compact_space T → ultra_compact T`.
- [`ultra_to_compact`](../../Mathematics/Topology/Compactness.v#L164) has type `∏ (X : Type) (T : Topology X), ultra_compact T → (∏ F : Filter X, exists_merely (λ G : Filter X ↦ finer F G × ultrafilter G)) → compact_space T`.
- [`compact_net`](../../Mathematics/Topology/Compactness.v#L173) has type `∏ (X : Type) (T : Topology X), compact_space T → ∏ (J : Type) (D : Direction J) (p : J → X), exists_merely (λ x : X ↦ net_cluster T D p x)`.
- [`compact_of_net`](../../Mathematics/Topology/Compactness.v#L180) has type `∏ (X : Type) (T : Topology X), (∏ (J : Type) (D : Direction J) (p : J → X), exists_merely (λ x : X ↦ net_cluster T D p x)) → compact_space T`.
- [`ultra_product`](../../Mathematics/Topology/Compactness.v#L190) has type `∏ (J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)), (∏ j : J, is_set (Y j)) → (∏ j : J, hausdorff (S j)) → (∏ j : J, ultra_compact (S j)) → ultra_compact (product_topology S)`.
- [`compact_product`](../../Mathematics/Topology/Compactness.v#L201) has type `∏ (J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)), (∏ j : J, is_set (Y j)) → (∏ j : J, hausdorff (S j)) → (∏ j : J, compact_space (S j)) → (∏ F : Filter (∏ j : J, Y j), exists_merely (λ G : Filter (∏ j : J, Y j) ↦ finer F G × ultrafilter G)) → compact_space (product_topology S)`.

### CompactSubsets

[CompactSubsets.v](../../Mathematics/Topology/CompactSubsets.v) · [Chapter 6](compactness.md)

- [`compact_separation`](../../Mathematics/Topology/CompactSubsets.v#L6) has type `∏ (X : Type) (T : Topology X) (A B : Subset X), compact T A → (∏ x : X, A x → exists_merely (λ U : Subset X ↦ ∑ V : Subset X, Topology.is_open T U × U x × (Topology.is_open T V × (B ⊆ V)%subset × disjoint U V))) → separated_opens T A B`.
- [`point_compact_separation`](../../Mathematics/Topology/CompactSubsets.v#L32) has type `∏ (X : Type) (T : Topology X), hausdorff T → ∏ A : Subset X, compact T A → ∏ x : X, (A x → 0) → exists_merely (λ U : Subset X ↦ ∑ V : Subset X, Topology.is_open T U × U x × (Topology.is_open T V × (A ⊆ V)%subset × disjoint U V))`.
- [`compact_closed`](../../Mathematics/Topology/CompactSubsets.v#L49) has type `∏ (X : Type) (T : Topology X), hausdorff T → ∏ A : Subset X, compact T A → closed T A`.
- [`disjoint_compact_separation`](../../Mathematics/Topology/CompactSubsets.v#L57) has type `∏ (X : Type) (T : Topology X), hausdorff T → ∏ A B : Subset X, compact T A → compact T B → disjoint A B → separated_opens T A B`.
- [`compact_hausdorff_normal`](../../Mathematics/Topology/CompactSubsets.v#L61) has type `∏ (X : Type) (T : Topology X), compact_space T → hausdorff T → normal T`.
- [`compact_closed_map`](../../Mathematics/Topology/CompactSubsets.v#L64) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y), compact_space T → hausdorff S → ∏ f : X → Y, continuous T S f → closed_map T S f`.
- [`compact_homeomorphism`](../../Mathematics/Topology/CompactSubsets.v#L68) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y), compact_space T → hausdorff S → ∏ e : X ≃ Y, continuous T S e → Homeomorphism T S`.
- [`pull_finite_join`](../../Mathematics/Topology/CompactSubsets.v#L73) has type `∏ (X Y J : Type) (f : X → Y) (B : J → Subset Y) (m : FiniteMeet J), (preimage f (finite_join B m) ⊆ finite_join (preimage f ∘ B) m)%subset`.
- [`compact_trace`](../../Mathematics/Topology/CompactSubsets.v#L86) has type `∏ (X : Type) (T : Topology X) (A K : Subset X), compact T K → (K ⊆ A)%subset → compact (subspace T A) (preimage Sig.pr1 K)`.
- [`compact_subspace`](../../Mathematics/Topology/CompactSubsets.v#L104) has type `∏ (X : Type) (T : Topology X) (A : Subset X), compact T A ↔ compact_space (subspace T A)`.
- [`locally_compact`](../../Mathematics/Topology/CompactSubsets.v#L117) has type `∏ X : Type, Topology X → Type`.
- [`locally_compact_image`](../../Mathematics/Topology/CompactSubsets.v#L120) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), continuous T S f → open_map T S f → surjective f → locally_compact T → locally_compact S`.
- [`compact_neighborhoods`](../../Mathematics/Topology/CompactSubsets.v#L134) has type `∏ (X : Type) (T : Topology X), hausdorff T → locally_compact T ↔ (∏ x : X, exists_merely (λ K : Subset X ↦ compact T K × neighborhood T x K))`.
- [`compact_locally_compact`](../../Mathematics/Topology/CompactSubsets.v#L153) has type `∏ (X : Type) (T : Topology X), compact_space T → hausdorff T → locally_compact T`.
- [`locally_compact_open`](../../Mathematics/Topology/CompactSubsets.v#L160) has type `∏ (X : Type) (T : Topology X), locally_compact T → ∏ A : Subset X, Topology.is_open T A → locally_compact (subspace T A)`.
- [`locally_compact_closed`](../../Mathematics/Topology/CompactSubsets.v#L172) has type `∏ (X : Type) (T : Topology X), hausdorff T → locally_compact T → ∏ A : Subset X, closed T A → locally_compact (subspace T A)`.

### BundledSpaces

[BundledSpaces.v](../../Mathematics/Topology/BundledSpaces.v) · [Chapter 6](compactness.md)

- [`HausdorffSpace.space`](../../Mathematics/Topology/BundledSpaces.v#L6) has type `HausdorffSpace → TopologicalSpace`.
- [`CompactHausdorffSpace.hausdorff_space`](../../Mathematics/Topology/BundledSpaces.v#L12) has type `CompactHausdorffSpace → HausdorffSpace`.
- [`forget_compact`](../../Mathematics/Topology/BundledSpaces.v#L18) has type `CompactHausdorffSpace → TopologicalSpace`.
- [`TopologicalPair.space`](../../Mathematics/Topology/BundledSpaces.v#L24) has type `TopologicalPair → TopologicalSpace`.
- [`PointedSpace.space`](../../Mathematics/Topology/BundledSpaces.v#L28) has type `PointedSpace → TopologicalSpace`.
- [`map_of_pairs`](../../Mathematics/Topology/BundledSpaces.v#L31) has type `∏ X Y : TopologicalPair, ContinuousMap (TopologicalPair.topology X) (TopologicalPair.topology Y) → HProp`.
- [`pointed_map`](../../Mathematics/Topology/BundledSpaces.v#L35) has type `∏ X Y : PointedSpace, ContinuousMap (PointedSpace.topology X) (PointedSpace.topology Y) → Type`.
- [`retraction`](../../Mathematics/Topology/BundledSpaces.v#L42) has type `∏ (X : Type) (T : Topology X) (A : Subset X), ContinuousMap T (subspace T A) → Type`.
- [`retract`](../../Mathematics/Topology/BundledSpaces.v#L44) has type `∏ X : Type, Topology X → Subset X → HProp`.
- [`retract_closed`](../../Mathematics/Topology/BundledSpaces.v#L47) has type `∏ (X : Type) (T : Topology X) (A : Subset X), is_set X → hausdorff T → retract T A → closed T A`.

**HausdorffSpace** uses [`HausdorffSpace.literal`](../../Mathematics/Topology/BundledSpaces.v#L5) for named construction.

- Type, projections and parent views include [`HausdorffSpace.HausdorffSpace`](../../Mathematics/Topology/BundledSpaces.v#L5), [`HausdorffSpace.carrier`](../../Mathematics/Topology/BundledSpaces.v#L6), [`HausdorffSpace.carrier_set`](../../Mathematics/Topology/BundledSpaces.v#L6), [`HausdorffSpace.topology`](../../Mathematics/Topology/BundledSpaces.v#L6), [`HausdorffSpace.separation`](../../Mathematics/Topology/BundledSpaces.v#L7).
- Predicates and completions include [`HausdorffSpace.carrier_pred`](../../Mathematics/Topology/BundledSpaces.v#L5), [`HausdorffSpace.carrier_set_pred`](../../Mathematics/Topology/BundledSpaces.v#L5), [`HausdorffSpace.topology_pred`](../../Mathematics/Topology/BundledSpaces.v#L5), [`HausdorffSpace.pred`](../../Mathematics/Topology/BundledSpaces.v#L5).
- Constructor and eliminators include [`HausdorffSpace.HausdorffSpace_rect`](../../Mathematics/Topology/BundledSpaces.v#L5), [`HausdorffSpace.HausdorffSpace_ind`](../../Mathematics/Topology/BundledSpaces.v#L5), [`HausdorffSpace.HausdorffSpace_rec`](../../Mathematics/Topology/BundledSpaces.v#L5), [`HausdorffSpace.HausdorffSpace_sind`](../../Mathematics/Topology/BundledSpaces.v#L5), [`HausdorffSpace.Build_HausdorffSpace`](../../Mathematics/Topology/BundledSpaces.v#L5).

**HausdorffSpaceStructure** uses [`HausdorffSpaceStructure.literal`](../../Mathematics/Topology/BundledSpaces.v#L5) for named construction.

- Type, projections and parent views include [`HausdorffSpaceStructure.separation`](../../Mathematics/Topology/BundledSpaces.v#L7), [`HausdorffSpaceStructure.HausdorffSpaceStructure`](../../Mathematics/Topology/BundledSpaces.v#L5).
- Predicates and completions include [`HausdorffSpaceStructure.pred`](../../Mathematics/Topology/BundledSpaces.v#L5).
- Constructor and eliminators include [`HausdorffSpaceStructure.Build_HausdorffSpaceStructure`](../../Mathematics/Topology/BundledSpaces.v#L5), [`HausdorffSpaceStructure.HausdorffSpaceStructure_rect`](../../Mathematics/Topology/BundledSpaces.v#L5), [`HausdorffSpaceStructure.HausdorffSpaceStructure_ind`](../../Mathematics/Topology/BundledSpaces.v#L5), [`HausdorffSpaceStructure.HausdorffSpaceStructure_rec`](../../Mathematics/Topology/BundledSpaces.v#L5), [`HausdorffSpaceStructure.HausdorffSpaceStructure_sind`](../../Mathematics/Topology/BundledSpaces.v#L5).

**CompactHausdorffSpace** uses [`CompactHausdorffSpace.literal`](../../Mathematics/Topology/BundledSpaces.v#L11) for named construction.

- Type, projections and parent views include [`CompactHausdorffSpace.CompactHausdorffSpace`](../../Mathematics/Topology/BundledSpaces.v#L11), [`CompactHausdorffSpace.carrier`](../../Mathematics/Topology/BundledSpaces.v#L12), [`CompactHausdorffSpace.carrier_set`](../../Mathematics/Topology/BundledSpaces.v#L12), [`CompactHausdorffSpace.topology`](../../Mathematics/Topology/BundledSpaces.v#L12), [`CompactHausdorffSpace.separation`](../../Mathematics/Topology/BundledSpaces.v#L12), [`CompactHausdorffSpace.witness`](../../Mathematics/Topology/BundledSpaces.v#L13).
- Predicates and completions include [`CompactHausdorffSpace.carrier_pred`](../../Mathematics/Topology/BundledSpaces.v#L11), [`CompactHausdorffSpace.carrier_set_pred`](../../Mathematics/Topology/BundledSpaces.v#L11), [`CompactHausdorffSpace.topology_pred`](../../Mathematics/Topology/BundledSpaces.v#L11), [`CompactHausdorffSpace.separation_pred`](../../Mathematics/Topology/BundledSpaces.v#L11), [`CompactHausdorffSpace.pred`](../../Mathematics/Topology/BundledSpaces.v#L11).
- Constructor and eliminators include [`CompactHausdorffSpace.CompactHausdorffSpace_rect`](../../Mathematics/Topology/BundledSpaces.v#L11), [`CompactHausdorffSpace.CompactHausdorffSpace_ind`](../../Mathematics/Topology/BundledSpaces.v#L11), [`CompactHausdorffSpace.CompactHausdorffSpace_rec`](../../Mathematics/Topology/BundledSpaces.v#L11), [`CompactHausdorffSpace.CompactHausdorffSpace_sind`](../../Mathematics/Topology/BundledSpaces.v#L11), [`CompactHausdorffSpace.Build_CompactHausdorffSpace`](../../Mathematics/Topology/BundledSpaces.v#L11).

**CompactHausdorffSpaceStructure** uses [`CompactHausdorffSpaceStructure.literal`](../../Mathematics/Topology/BundledSpaces.v#L11) for named construction.

- Type, projections and parent views include [`CompactHausdorffSpaceStructure.witness`](../../Mathematics/Topology/BundledSpaces.v#L13), [`CompactHausdorffSpaceStructure.CompactHausdorffSpaceStructure`](../../Mathematics/Topology/BundledSpaces.v#L11).
- Predicates and completions include [`CompactHausdorffSpaceStructure.pred`](../../Mathematics/Topology/BundledSpaces.v#L11).
- Constructor and eliminators include [`CompactHausdorffSpaceStructure.Build_CompactHausdorffSpaceStructure`](../../Mathematics/Topology/BundledSpaces.v#L11), [`CompactHausdorffSpaceStructure.CompactHausdorffSpaceStructure_rect`](../../Mathematics/Topology/BundledSpaces.v#L11), [`CompactHausdorffSpaceStructure.CompactHausdorffSpaceStructure_ind`](../../Mathematics/Topology/BundledSpaces.v#L11), [`CompactHausdorffSpaceStructure.CompactHausdorffSpaceStructure_rec`](../../Mathematics/Topology/BundledSpaces.v#L11), [`CompactHausdorffSpaceStructure.CompactHausdorffSpaceStructure_sind`](../../Mathematics/Topology/BundledSpaces.v#L11).

**TopologicalPair** uses [`TopologicalPair.literal`](../../Mathematics/Topology/BundledSpaces.v#L23) for named construction.

- Type, projections and parent views include [`TopologicalPair.TopologicalPair`](../../Mathematics/Topology/BundledSpaces.v#L23), [`TopologicalPair.carrier`](../../Mathematics/Topology/BundledSpaces.v#L24), [`TopologicalPair.carrier_set`](../../Mathematics/Topology/BundledSpaces.v#L24), [`TopologicalPair.topology`](../../Mathematics/Topology/BundledSpaces.v#L24), [`TopologicalPair.subset`](../../Mathematics/Topology/BundledSpaces.v#L25).
- Predicates and completions include [`TopologicalPair.carrier_pred`](../../Mathematics/Topology/BundledSpaces.v#L23), [`TopologicalPair.carrier_set_pred`](../../Mathematics/Topology/BundledSpaces.v#L23), [`TopologicalPair.topology_pred`](../../Mathematics/Topology/BundledSpaces.v#L23), [`TopologicalPair.pred`](../../Mathematics/Topology/BundledSpaces.v#L23).
- Constructor and eliminators include [`TopologicalPair.TopologicalPair_rect`](../../Mathematics/Topology/BundledSpaces.v#L23), [`TopologicalPair.TopologicalPair_ind`](../../Mathematics/Topology/BundledSpaces.v#L23), [`TopologicalPair.TopologicalPair_rec`](../../Mathematics/Topology/BundledSpaces.v#L23), [`TopologicalPair.TopologicalPair_sind`](../../Mathematics/Topology/BundledSpaces.v#L23), [`TopologicalPair.Build_TopologicalPair`](../../Mathematics/Topology/BundledSpaces.v#L23).

**TopologicalPairStructure** uses [`TopologicalPairStructure.literal`](../../Mathematics/Topology/BundledSpaces.v#L23) for named construction.

- Type, projections and parent views include [`TopologicalPairStructure.subset`](../../Mathematics/Topology/BundledSpaces.v#L25), [`TopologicalPairStructure.TopologicalPairStructure`](../../Mathematics/Topology/BundledSpaces.v#L23).
- Predicates and completions include [`TopologicalPairStructure.pred`](../../Mathematics/Topology/BundledSpaces.v#L23).
- Constructor and eliminators include [`TopologicalPairStructure.Build_TopologicalPairStructure`](../../Mathematics/Topology/BundledSpaces.v#L23), [`TopologicalPairStructure.TopologicalPairStructure_rect`](../../Mathematics/Topology/BundledSpaces.v#L23), [`TopologicalPairStructure.TopologicalPairStructure_ind`](../../Mathematics/Topology/BundledSpaces.v#L23), [`TopologicalPairStructure.TopologicalPairStructure_rec`](../../Mathematics/Topology/BundledSpaces.v#L23), [`TopologicalPairStructure.TopologicalPairStructure_sind`](../../Mathematics/Topology/BundledSpaces.v#L23).

**PointedSpace** uses [`PointedSpace.literal`](../../Mathematics/Topology/BundledSpaces.v#L27) for named construction.

- Type, projections and parent views include [`PointedSpace.PointedSpace`](../../Mathematics/Topology/BundledSpaces.v#L27), [`PointedSpace.carrier`](../../Mathematics/Topology/BundledSpaces.v#L28), [`PointedSpace.carrier_set`](../../Mathematics/Topology/BundledSpaces.v#L28), [`PointedSpace.topology`](../../Mathematics/Topology/BundledSpaces.v#L28), [`PointedSpace.point`](../../Mathematics/Topology/BundledSpaces.v#L29).
- Predicates and completions include [`PointedSpace.carrier_pred`](../../Mathematics/Topology/BundledSpaces.v#L27), [`PointedSpace.carrier_set_pred`](../../Mathematics/Topology/BundledSpaces.v#L27), [`PointedSpace.topology_pred`](../../Mathematics/Topology/BundledSpaces.v#L27), [`PointedSpace.pred`](../../Mathematics/Topology/BundledSpaces.v#L27).
- Constructor and eliminators include [`PointedSpace.PointedSpace_rect`](../../Mathematics/Topology/BundledSpaces.v#L27), [`PointedSpace.PointedSpace_ind`](../../Mathematics/Topology/BundledSpaces.v#L27), [`PointedSpace.PointedSpace_rec`](../../Mathematics/Topology/BundledSpaces.v#L27), [`PointedSpace.PointedSpace_sind`](../../Mathematics/Topology/BundledSpaces.v#L27), [`PointedSpace.Build_PointedSpace`](../../Mathematics/Topology/BundledSpaces.v#L27).

**PointedSpaceStructure** uses [`PointedSpaceStructure.literal`](../../Mathematics/Topology/BundledSpaces.v#L27) for named construction.

- Type, projections and parent views include [`PointedSpaceStructure.point`](../../Mathematics/Topology/BundledSpaces.v#L29), [`PointedSpaceStructure.PointedSpaceStructure`](../../Mathematics/Topology/BundledSpaces.v#L27).
- Predicates and completions include [`PointedSpaceStructure.pred`](../../Mathematics/Topology/BundledSpaces.v#L27).
- Constructor and eliminators include [`PointedSpaceStructure.Build_PointedSpaceStructure`](../../Mathematics/Topology/BundledSpaces.v#L27), [`PointedSpaceStructure.PointedSpaceStructure_rect`](../../Mathematics/Topology/BundledSpaces.v#L27), [`PointedSpaceStructure.PointedSpaceStructure_ind`](../../Mathematics/Topology/BundledSpaces.v#L27), [`PointedSpaceStructure.PointedSpaceStructure_rec`](../../Mathematics/Topology/BundledSpaces.v#L27), [`PointedSpaceStructure.PointedSpaceStructure_sind`](../../Mathematics/Topology/BundledSpaces.v#L27).

### Compactifications

[Compactifications.v](../../Mathematics/Topology/Compactifications.v) · [Chapter 6](compactness.md)

- [`dense_range`](../../Mathematics/Topology/Compactifications.v#L6) has type `∏ X Y : Type, Topology Y → (X → Y) → Type`.
- [`compactification`](../../Mathematics/Topology/Compactifications.v#L7) has type `∏ X Y : Type, Topology X → Topology Y → (X → Y) → Type`.
- [`dominates`](../../Mathematics/Topology/Compactifications.v#L9) has type `∏ X Y Z : Type, Topology Y → Topology Z → (X → Y) → (X → Z) → HProp`.
- [`extension_unique`](../../Mathematics/Topology/Compactifications.v#L12) has type `∏ (X Y Z : Type) (S : Topology Y) (R : Topology Z) (f : X → Y), is_set Z → dense_range S f → hausdorff R → ∏ p q : Y → Z, continuous S R p → continuous S R q → p ∘ f ∼ q ∘ f → p = q`.
- [`equivalent_compactifications`](../../Mathematics/Topology/Compactifications.v#L20) has type `∏ (X Y Z : Type) (S : Topology Y) (R : Topology Z) (f : X → Y) (g : X → Z), is_set Y → is_set Z → dense_range S f → dense_range R g → hausdorff S → hausdorff R → ∏ (p : Y → Z) (q : Z → Y), continuous S R p → continuous R S q → p ∘ f ∼ g → q ∘ g ∼ f → (q ∘ p = id Y) × (p ∘ q = id Z)`.
- [`enlarged`](../../Mathematics/Topology/Compactifications.v#L37) has type `∏ X : Type, Subset X → HProp → Subset (X + 1)`.
- [`at_infinity`](../../Mathematics/Topology/Compactifications.v#L40) has type `∏ X : Type, Topology X → Subset (X + 1) → HProp`.
- [`one_point`](../../Mathematics/Topology/Compactifications.v#L43) has type `∏ X : Type, Topology X → Topology (X + 1)`.
- [`one_point_embedding`](../../Mathematics/Topology/Compactifications.v#L62) has type `∏ (X : Type) (T : Topology X), embedding T (one_point T) Sum.inl`.
- [`one_point_compact`](../../Mathematics/Topology/Compactifications.v#L71) has type `∏ (X : Type) (T : Topology X), compact_space (one_point T)`.
- [`one_point_dense`](../../Mathematics/Topology/Compactifications.v#L84) has type `∏ (X : Type) (T : Topology X), (compact_space T → 0) → dense_range (one_point T) Sum.inl`.
- [`separates_infinity`](../../Mathematics/Topology/Compactifications.v#L95) has type `∏ (X : Type) (T : Topology X), hausdorff T → locally_compact T → ∏ x : X, separates (one_point T) (Sum.inl x) (Sum.inr One.pt)`.
- [`one_point_hausdorff`](../../Mathematics/Topology/Compactifications.v#L109) has type `∏ (X : Type) (T : Topology X), hausdorff T → locally_compact T → hausdorff (one_point T)`.
- [`one_point_compactification`](../../Mathematics/Topology/Compactifications.v#L125) has type `∏ (X : Type) (T : Topology X), hausdorff T → locally_compact T → (compact_space T → 0) → compactification T (one_point T) Sum.inl`.

### Paracompactness

[Paracompactness.v](../../Mathematics/Topology/Paracompactness.v) · [Chapter 6](compactness.md)

- [`locally_finite_refinement`](../../Mathematics/Topology/Paracompactness.v#L5) has type `∏ X J : Type, Topology X → (J → Subset X) → Type`.
- [`paracompact`](../../Mathematics/Topology/Paracompactness.v#L7) has type `∏ X : Type, Topology X → Type`.
- [`countably_paracompact`](../../Mathematics/Topology/Paracompactness.v#L9) has type `∏ X : Type, Topology X → Type`.
- [`binormal`](../../Mathematics/Topology/Paracompactness.v#L11) has type `∏ X : Type, Topology X → Type`.
- [`star`](../../Mathematics/Topology/Paracompactness.v#L12) has type `∏ X J : Type, (J → Subset X) → Subset X → Subset X`.
- [`star_refinement`](../../Mathematics/Topology/Paracompactness.v#L14) has type `∏ X I J : Type, (I → Subset X) → (J → Subset X) → Type`.
- [`barycentric_refinement`](../../Mathematics/Topology/Paracompactness.v#L16) has type `∏ X I J : Type, (I → Subset X) → (J → Subset X) → Type`.
- [`finite_neighborhoods`](../../Mathematics/Topology/Paracompactness.v#L19) has type `∏ (X J : Type) (T : Topology X) (x : X) (B : J → Subset X), (∏ j : J, neighborhood T x (B j)) → ∏ m : FiniteMeet J, neighborhood T x (finite_meet B m)`.
- [`finite_member`](../../Mathematics/Topology/Paracompactness.v#L28) has type `∏ (X J : Type) (B : J → Subset X) (m : FiniteMeet J) (j : J), finite_join (λ i k : J ↦ merely (k = i)) m j → (finite_meet B m ⊆ B j)%subset`.
- [`locally_finite_closure`](../../Mathematics/Topology/Paracompactness.v#L40) has type `∏ (X J : Type) (T : Topology X) (B : J → Subset X), locally_finite T B → closure T (indexed_union B) = indexed_union (closure T ∘ B)`.
- [`locally_finite_closed`](../../Mathematics/Topology/Paracompactness.v#L59) has type `∏ (X J : Type) (T : Topology X) (B : J → Subset X), locally_finite T B → (∏ j : J, closed T (B j)) → closed T (indexed_union B)`.
- [`locally_finite_restrict`](../../Mathematics/Topology/Paracompactness.v#L67) has type `∏ (X J : Type) (T : Topology X) (B C : J → Subset X), locally_finite T B → (∏ j : J, (C j ⊆ B j)%subset) → locally_finite T C`.
- [`paracompact_separate`](../../Mathematics/Topology/Paracompactness.v#L79) has type `∏ (X : Type) (T : Topology X), paracompact T → ∏ A B : Subset X, closed T B → (∏ x : X, B x → exists_merely (λ G : Subset X ↦ Topology.is_open T G × (G x × disjoint A (closure T G)))) → separated_opens T A B`.
- [`paracompact_regular`](../../Mathematics/Topology/Paracompactness.v#L113) has type `∏ X : Type, is_set X → ∏ T : Topology X, paracompact T → regular T`.
- [`paracompact_normal`](../../Mathematics/Topology/Paracompactness.v#L126) has type `∏ X : Type, is_set X → ∏ T : Topology X, paracompact T → normal T`.

### Baire

[Baire.v](../../Mathematics/Topology/Baire.v) · [Chapter 6](compactness.md)

- [`baire`](../../Mathematics/Topology/Baire.v#L5) has type `∏ X : Type, Topology X → Type`.
- [`nowhere_dense`](../../Mathematics/Topology/Baire.v#L7) has type `∏ X : Type, Topology X → Subset X → HProp`.
- [`meager`](../../Mathematics/Topology/Baire.v#L9) has type `∏ X : Type, Topology X → Subset X → HProp`.
- [`g_delta`](../../Mathematics/Topology/Baire.v#L11) has type `∏ X : Type, Topology X → Subset X → HProp`.
- [`nested_fip`](../../Mathematics/Topology/Baire.v#L14) has type `∏ (X : Type) (F : ℕ → Subset X), (∏ n : ℕ, inhabited (F n)) → (∏ n : ℕ, (F (Nat.succ n) ⊆ F n)%subset) → finite_intersection_property F`.
- [`closed_stage`](../../Mathematics/Topology/Baire.v#L40) has type `∏ X : Type, Topology X → Subset X → Type`.
- [`g_delta_baire`](../../Mathematics/Topology/Baire.v#L53) has type `∏ (X : Type) (T : Topology X) (A : Subset X), regular T → compact_space T → g_delta T A → (∏ V : Subset X, exists_merely (λ q : closed_stage T A ↦ (q.1 ⊆ V)%subset) → ∑ q : closed_stage T A, (q.1 ⊆ V)%subset) → baire (subspace T A)`.
- [`second_category`](../../Mathematics/Topology/Baire.v#L91) has type `∏ X : Type, Topology X → Type`.
- [`nowhere_dense_complement`](../../Mathematics/Topology/Baire.v#L93) has type `∏ (X : Type) (T : Topology X) (U : Subset X), Topology.is_open T U → dense T U → nowhere_dense T (complement U)`.
- [`dense_exterior`](../../Mathematics/Topology/Baire.v#L100) has type `∏ (X : Type) (T : Topology X) (I : InteriorOn T) (A : Subset X), nowhere_dense T A → dense T (InteriorOn.interior I (complement A))`.
- [`second_category_iff`](../../Mathematics/Topology/Baire.v#L110) has type `∏ (X : Type) (T : Topology X), second_category T ↔ (∏ G : ℕ → Subset X, (∏ n : ℕ, Topology.is_open T (G n)) → (∏ n : ℕ, dense T (G n)) → inhabited (indexed_intersection G))`.
- [`nested_compact`](../../Mathematics/Topology/Baire.v#L134) has type `∏ (X : Type) (T : Topology X) (F : ℕ → Subset X), compact T (F 0x0%hexnat) → (∏ n : ℕ, closed T (F n)) → (∏ n : ℕ, inhabited (F n)) → (∏ n : ℕ, (F (Nat.succ n) ⊆ F n)%subset) → inhabited (indexed_intersection F)`.
- [`locally_compact_baire`](../../Mathematics/Topology/Baire.v#L156) has type `∏ (X : Type) (T : Topology X), locally_compact T → hausdorff T → (∏ V : Subset X, exists_merely (λ q : closed_stage T full ↦ (q.1 ⊆ V)%subset) → ∑ q : closed_stage T full, (q.1 ⊆ V)%subset) → baire T`.

## Connectedness

[Read chapter 7](connectedness.md) · [Contents](#General%20topology%20declaration%20index)

### Connectedness module

[Connectedness.v](../../Mathematics/Topology/Connectedness.v) · [Chapter 7](connectedness.md)

- [`connected`](../../Mathematics/Topology/Connectedness.v#L7) has type `∏ X : Type, Topology X → Subset X → Type`.
- [`connected_space`](../../Mathematics/Topology/Connectedness.v#L10) has type `∏ X : Type, Topology X → Type`.
- [`mutually_separated`](../../Mathematics/Topology/Connectedness.v#L11) has type `∏ X : Type, Topology X → Subset X → Subset X → Type`.
- [`connected_singleton`](../../Mathematics/Topology/Connectedness.v#L14) has type `∏ (X : Type) (s : is_set X) (T : Topology X) (x : X), connected T (singleton s x)`.
- [`connected_image`](../../Mathematics/Topology/Connectedness.v#L19) has type `∏ (X Y : Type) (T : Topology X) (S : Topology Y) (f : X → Y), continuous T S f → ∏ A : Subset X, connected T A → connected S (direct_image f A)`.
- [`connected_subspace`](../../Mathematics/Topology/Connectedness.v#L31) has type `∏ (X : Type) (T : Topology X) (A : Subset X), connected T A ↔ connected_space (subspace T A)`.
- [`connected_between`](../../Mathematics/Topology/Connectedness.v#L49) has type `∏ (X : Type) (T : Topology X) (A B : Subset X), connected T A → (A ⊆ B)%subset → (B ⊆ closure T A)%subset → connected T B`.
- [`connected_closure`](../../Mathematics/Topology/Connectedness.v#L60) has type `∏ (X : Type) (T : Topology X) (A : Subset X), connected T A → connected T (closure T A)`.
- [`connected_union`](../../Mathematics/Topology/Connectedness.v#L63) has type `∏ (X J : Type) (T : Topology X) (B : J → Subset X), (∏ j : J, connected T (B j)) → ∏ z : X, (∏ j : J, B j z) → connected T (indexed_union B)`.
- [`connected_join`](../../Mathematics/Topology/Connectedness.v#L76) has type `∏ (X : Type) (T : Topology X) (A B : Subset X), connected T A → connected T B → meets A B → connected T (A ∪ B)%subset`.
- [`connected_separated`](../../Mathematics/Topology/Connectedness.v#L95) has type `∏ (X : Type) (T : Topology X) (A B E : Subset X), connected T E → mutually_separated T A B → (E ⊆ A ∪ B)%subset → (E ⊆ A)%subset + (E ⊆ B)%subset`.
- [`component_in`](../../Mathematics/Topology/Connectedness.v#L124) has type `∏ X : Type, Topology X → Subset X → X → Subset X`.
- [`component`](../../Mathematics/Topology/Connectedness.v#L126) has type `∏ X : Type, Topology X → X → Subset X`.
- [`component_intro`](../../Mathematics/Topology/Connectedness.v#L128) has type `∏ (X : Type) (T : Topology X) (A B : Subset X) (x : X), connected T B → (B ⊆ A)%subset → B x → (B ⊆ component_in T A x)%subset`.
- [`component_below`](../../Mathematics/Topology/Connectedness.v#L132) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x : X), (component_in T A x ⊆ A)%subset`.
- [`component_connected`](../../Mathematics/Topology/Connectedness.v#L137) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x : X), connected T (component_in T A x)`.
- [`connected_product`](../../Mathematics/Topology/Connectedness.v#L186) has type `∏ (J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)), is_set J → (∏ j : J, connected_space (S j)) → connected_space (product_topology S)`.

### Components

[Components.v](../../Mathematics/Topology/Components.v) · [Chapter 7](connectedness.md)

- [`component_member`](../../Mathematics/Topology/Components.v#L5) has type `∏ X : Type, is_set X → ∏ (T : Topology X) (A : Subset X) (x : X), A x → component_in T A x x`.
- [`connected_inclusions`](../../Mathematics/Topology/Components.v#L10) has type `∏ (X : Type) (T : Topology X) (A B : Subset X), connected T A → (A ⊆ B)%subset → (B ⊆ A)%subset → connected T B`.
- [`component_set`](../../Mathematics/Topology/Components.v#L17) has type `∏ X : Type, Topology X → Subset X → X → Subset X`.
- [`component_spec`](../../Mathematics/Topology/Components.v#L19) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x y : X), component_set T A x y ↔ component_in T A x y`.
- [`component_set_connected`](../../Mathematics/Topology/Components.v#L21) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x : X), connected T (component_set T A x)`.
- [`component_closed`](../../Mathematics/Topology/Components.v#L26) has type `∏ X : Type, is_set X → ∏ (T : Topology X) (x : X), closed T (component_set T full x)`.
- [`component_transitive`](../../Mathematics/Topology/Components.v#L42) has type `∏ (X : Type) (T : Topology X) (A : Subset X) (x y z : X), component_in T A x y → component_in T A y z → component_in T A x z`.
- [`locally_connected`](../../Mathematics/Topology/Components.v#L54) has type `∏ X : Type, Topology X → Type`.
- [`connected_im_kleinen`](../../Mathematics/Topology/Components.v#L57) has type `∏ X : Type, Topology X → X → Type`.
- [`locally_connected_component`](../../Mathematics/Topology/Components.v#L60) has type `∏ (X : Type) (T : Topology X), locally_connected T → ∏ U : Subset X, Topology.is_open T U → ∏ x : X, Topology.is_open T (component_set T U x)`.
- [`clopen`](../../Mathematics/Topology/Components.v#L69) has type `∏ X : Type, Topology X → Subset X → Type`.
- [`component_clopen`](../../Mathematics/Topology/Components.v#L71) has type `∏ X : Type, is_set X → ∏ T : Topology X, locally_connected T → ∏ x : X, clopen T (component_set T full x)`.
- [`finitely_many_components`](../../Mathematics/Topology/Components.v#L75) has type `∏ X : Type, is_set X → ∏ T : Topology X, compact_space T → locally_connected T → finite_subcover full (component_set T full)`.
- [`locally_connected_of_components`](../../Mathematics/Topology/Components.v#L83) has type `∏ X : Type, is_set X → ∏ T : Topology X, (∏ U : Subset X, Topology.is_open T U → ∏ x : X, Topology.is_open T (component_set T U x)) → locally_connected T`.
- [`locally_connected_of_kleinen`](../../Mathematics/Topology/Components.v#L92) has type `∏ X : Type, is_set X → ∏ T : Topology X, (∏ x : X, connected_im_kleinen T x) → locally_connected T`.
- [`locally_connected_quotient`](../../Mathematics/Topology/Components.v#L101) has type `∏ X Y : Type, is_set Y → ∏ (T : Topology X) (S : Topology Y) (f : X → Y), is_quotient_map T S f → locally_connected T → locally_connected S`.
- [`zero_dimensional`](../../Mathematics/Topology/Components.v#L113) has type `∏ X : Type, Topology X → Type`.
- [`totally_disconnected`](../../Mathematics/Topology/Components.v#L115) has type `∏ X : Type, Topology X → Type`.
- [`perfect`](../../Mathematics/Topology/Components.v#L117) has type `∏ X : Type, is_set X → Topology X → Subset X → Type`.
- [`clopen_constant`](../../Mathematics/Topology/Components.v#L120) has type `∏ (X : Type) (T : Topology X) (A V : Subset X), connected T A → clopen T V → ∏ x : X, A x → V x → (A ⊆ V)%subset`.
- [`zero_totally_disconnected`](../../Mathematics/Topology/Components.v#L128) has type `∏ X : Type, is_set X → ∏ T : Topology X, zero_dimensional T → t1 T → totally_disconnected T`.
- [`totally_disconnected_product`](../../Mathematics/Topology/Components.v#L137) has type `∏ (J : Type) (Y : J → Type) (S : ∏ j : J, Topology (Y j)), (∏ j : J, totally_disconnected (S j)) → totally_disconnected (product_topology S)`.

### Continua

[Continua.v](../../Mathematics/Topology/Continua.v) · [Chapter 7](connectedness.md)

- [`continuum`](../../Mathematics/Topology/Continua.v#L5) has type `∏ X : Type, Topology X → Type`.
- [`subcontinuum`](../../Mathematics/Topology/Continua.v#L8) has type `∏ X : Type, Topology X → Subset X → Type`.
- [`irreducible_about`](../../Mathematics/Topology/Continua.v#L11) has type `∏ X : Type, Topology X → Subset X → Subset X → Type`.
- [`directed_inside`](../../Mathematics/Topology/Continua.v#L23) has type `∏ (X J : Type) (T : Topology X) (K : J → Subset X) (base : J), (∏ i j : J, exists_merely (λ l : J ↦ (K l ⊆ K i ∩ K j)%subset)) → (∏ j : J, closed T (K j)) → compact T (K base) → ∏ U : Subset X, Topology.is_open T U → (indexed_intersection K ⊆ U)%subset → exists_merely (λ i : J ↦ (K i ⊆ U)%subset)`.
- [`directed_inhabited`](../../Mathematics/Topology/Continua.v#L54) has type `∏ (X J : Type) (T : Topology X) (K : J → Subset X) (base : J), (∏ i j : J, exists_merely (λ l : J ↦ (K l ⊆ K i ∩ K j)%subset)) → (∏ j : J, closed T (K j)) → compact T (K base) → (∏ j : J, inhabited (K j)) → inhabited (indexed_intersection K)`.
- [`directed_connected`](../../Mathematics/Topology/Continua.v#L74) has type `∏ (X J : Type) (T : Topology X), hausdorff T → ∏ (K : J → Subset X) (base : J), (∏ i j : J, exists_merely (λ l : J ↦ (K l ⊆ K i ∩ K j)%subset)) → (∏ j : J, closed T (K j)) → compact T (K base) → (∏ (i : J) (G H : Subset X), Topology.is_open T G → Topology.is_open T H → (K i ⊆ G ∪ H)%subset → disjoint G H → ∏ x y : X, indexed_intersection K x → indexed_intersection K y → G x → H y → 0) → connected T (indexed_intersection K)`.
- [`directed_subcontinuum`](../../Mathematics/Topology/Continua.v#L94) has type `∏ (X J : Type) (T : Topology X), hausdorff T → ∏ (K : J → Subset X) (base : J), (∏ i j : J, exists_merely (λ l : J ↦ (K l ⊆ K i ∩ K j)%subset)) → (∏ j : J, closed T (K j)) → compact T (K base) → (∏ j : J, connected T (K j)) → subcontinuum T (indexed_intersection K)`.
- [`cut_point`](../../Mathematics/Topology/Continua.v#L104) has type `∏ X : Type, is_set X → Topology X → X → Type`.
- [`cutting`](../../Mathematics/Topology/Continua.v#L106) has type `∏ X : Type, is_set X → Topology X → X → Subset X → Subset X → Type`.
- [`separates_at`](../../Mathematics/Topology/Continua.v#L109) has type `∏ X : Type, is_set X → Topology X → X → X → X → HProp`.
- [`subcontinuum_space`](../../Mathematics/Topology/Continua.v#L113) has type `∏ (X : Type) (T : Topology X), hausdorff T → ∏ A : Subset X, subcontinuum T A → continuum (subspace T A)`.
- [`intersection_of_continua`](../../Mathematics/Topology/Continua.v#L117) has type `∏ (X J : Type) (T : Topology X), hausdorff T → ∏ K : J → Subset X, J → (∏ i j : J, exists_merely (λ l : J ↦ (K l ⊆ K i ∩ K j)%subset)) → (∏ j : J, subcontinuum T (K j)) → (∏ j : J, inhabited (K j)) → inhabited (indexed_intersection K) × subcontinuum T (indexed_intersection K)`.
- [`connected_with_boundary_point`](../../Mathematics/Topology/Continua.v#L129) has type `∏ (X : Type) (s : is_set X) (T : Topology X), connected_space T → ∏ U : Subset X, Topology.is_open T U → ∏ p : X, closed T (U ∪ singleton s p)%subset → connected T (U ∪ singleton s p)%subset`.
- [`cutting_left`](../../Mathematics/Topology/Continua.v#L162) has type `∏ (X : Type) (s : is_set X) (T : Topology X), continuum T → ∏ (p : X) (U V : Subset X), cutting s T p U V → subcontinuum T (U ∪ singleton s p)%subset`.
- [`cutting_sym`](../../Mathematics/Topology/Continua.v#L178) has type `∏ (X : Type) (s : is_set X) (T : Topology X) (p : X) (U V : Subset X), cutting s T p U V → cutting s T p V U`.
- [`cutting_right`](../../Mathematics/Topology/Continua.v#L192) has type `∏ (X : Type) (s : is_set X) (T : Topology X), continuum T → ∏ (p : X) (U V : Subset X), cutting s T p U V → subcontinuum T (V ∪ singleton s p)%subset`.

### ClopenBases

[ClopenBases.v](../../Mathematics/Topology/ClopenBases.v) · [Chapter 7](connectedness.md)

- [`clopen_intersection_connected`](../../Mathematics/Topology/ClopenBases.v#L37) has type `∏ (X : Type) (T : Topology X) (x : X), compact_space T → hausdorff T → connected T (indexed_intersection (λ j : ∑ V : Subset X, clopen T V × V x ↦ j.1))`.
- [`compact_clopen_neighborhood`](../../Mathematics/Topology/ClopenBases.v#L50) has type `∏ (X : Type) (T : Topology X) (x : X), compact_space T → hausdorff T → totally_disconnected T → ∏ U : Subset X, Topology.is_open T U → U x → exists_merely (λ V : Subset X ↦ clopen T V × (V x × (V ⊆ U)%subset))`.
- [`compact_zero_dimensional`](../../Mathematics/Topology/ClopenBases.v#L62) has type `∏ (X : Type) (T : Topology X), compact_space T → hausdorff T → totally_disconnected T → zero_dimensional T`.
- [`clopen_separation`](../../Mathematics/Topology/ClopenBases.v#L66) has type `∏ X : Type, Topology X → Type`.
- [`compact_clopen_separation`](../../Mathematics/Topology/ClopenBases.v#L69) has type `∏ X : Type, is_set X → ∏ T : Topology X, compact_space T → hausdorff T → totally_disconnected T ↔ clopen_separation T`.

## Categorical constructions

[Read chapter 8](category.md) · [Contents](#General%20topology%20declaration%20index)

### TopologicalSpaces

[TopologicalSpaces.v](../../Mathematics/CategoryTheory/TopologicalSpaces.v) · [Chapter 8](category.md)

- [`continuous_maps`](../../Mathematics/CategoryTheory/TopologicalSpaces.v#L10) has type `TopologicalSpace → TopologicalSpace → Type`.
- [`morphism`](../../Mathematics/CategoryTheory/TopologicalSpaces.v#L13) has type `∏ (A B : Type) (T : Topology A) (S : Topology B) (f : A → B), continuous T S f → ContinuousMap T S`.
- [`topological_spaces`](../../Mathematics/CategoryTheory/TopologicalSpaces.v#L17) has type `Category`.
- [`topological_spaces_have_hom_sets`](../../Mathematics/CategoryTheory/TopologicalSpaces.v#L34) has type `has_hom_sets topological_spaces`.
- [`underlying_set_functor`](../../Mathematics/CategoryTheory/TopologicalSpaces.v#L37) has type `Functor topological_spaces FunctorCategories.set_category`.
- [`discrete_space_functor`](../../Mathematics/CategoryTheory/TopologicalSpaces.v#L49) has type `Functor FunctorCategories.set_category topological_spaces`.
- [`discrete_space_adjunction`](../../Mathematics/CategoryTheory/TopologicalSpaces.v#L60) has type `Adjunctions.Adjunction.Adjunction discrete_space_functor underlying_set_functor`.
- [`indiscrete_space_functor`](../../Mathematics/CategoryTheory/TopologicalSpaces.v#L78) has type `Functor FunctorCategories.set_category topological_spaces`.
- [`indiscrete_space_adjunction`](../../Mathematics/CategoryTheory/TopologicalSpaces.v#L89) has type `Adjunctions.Adjunction.Adjunction underlying_set_functor indiscrete_space_functor`.
- [`homeomorphism_isomorphism`](../../Mathematics/CategoryTheory/TopologicalSpaces.v#L110) has type `∏ X Y : TopologicalSpace, Homeomorphism (TopologicalSpace.topology X) (TopologicalSpace.topology Y) → Isomorphism topological_spaces X Y`.
- [`isomorphism_homeomorphism`](../../Mathematics/CategoryTheory/TopologicalSpaces.v#L122) has type `∏ X Y : TopologicalSpace, Isomorphism topological_spaces X Y → Homeomorphism (TopologicalSpace.topology X) (TopologicalSpace.topology Y)`.

### TopologicalLimits

[TopologicalLimits.v](../../Mathematics/CategoryTheory/TopologicalLimits.v) · [Chapter 8](category.md)

- [`inverse_limit_space`](../../Mathematics/CategoryTheory/TopologicalLimits.v#L24) has type `∏ J : Category, Functor J topological_spaces → TopologicalSpace`.
- [`inverse_limit_cone`](../../Mathematics/CategoryTheory/TopologicalLimits.v#L29) has type `∏ (J : Category) (F : Functor J topological_spaces), Limits.cones F`.
- [`inverse_limit_universal`](../../Mathematics/CategoryTheory/TopologicalLimits.v#L37) has type `∏ (J : Category) (F : Functor J topological_spaces), Limits.is_limit F topological_spaces_have_hom_sets (inverse_limit_cone F)`.
- [`forget_limit`](../../Mathematics/CategoryTheory/TopologicalLimits.v#L56) has type `∏ (J : Category) (F : Functor J topological_spaces) (l : Limits.cones F), Limits.is_limit F topological_spaces_have_hom_sets l → Limits.is_limit (Functoriality.compose underlying_set_functor F) FunctorCategories.set_category_has_hom_sets (Limits.map_cone underlying_set_functor l)`.
- [`hausdorff_spaces`](../../Mathematics/CategoryTheory/TopologicalLimits.v#L62) has type `Category`.
- [`dense_epimorphism`](../../Mathematics/CategoryTheory/TopologicalLimits.v#L64) has type `∏ (X Y : hausdorff_spaces) (f : continuous_maps X Y), dense_range (HausdorffSpace.topology Y) f → Kernels.is_epimorphism f`.
- [`compact_hausdorff_inclusion`](../../Mathematics/CategoryTheory/TopologicalLimits.v#L74) has type `Functor (induce_category topological_spaces forget_compact) topological_spaces`.
- [`universal_compactification`](../../Mathematics/CategoryTheory/TopologicalLimits.v#L78) has type `∏ (X : TopologicalSpace) (K : CompactHausdorffSpace), continuous_maps X (forget_compact K) → Type`.
- [`unique_extension`](../../Mathematics/CategoryTheory/TopologicalLimits.v#L81) has type `∏ (X : TopologicalSpace) (K : CompactHausdorffSpace) (i : continuous_maps X (forget_compact K)), universal_compactification i → ∏ (Y : CompactHausdorffSpace) (f : continuous_maps X (forget_compact Y)), PtEq.is_contractible (∑ g : continuous_maps (forget_compact K) (forget_compact Y), (g ∘ i)%cat = f)`.
- [`universal_of_extensions`](../../Mathematics/CategoryTheory/TopologicalLimits.v#L88) has type `∏ (X : TopologicalSpace) (K : CompactHausdorffSpace) (i : continuous_maps X (forget_compact K)), dense_range (TopologicalSpace.topology (forget_compact K)) i → (∏ (Y : CompactHausdorffSpace) (f : continuous_maps X (forget_compact Y)), exists_merely (λ g : continuous_maps (forget_compact K) (forget_compact Y) ↦ g ∘ i ∼ f)) → universal_compactification i`.

## Uniformities and proximity

[Read chapter 9](uniformity.md) · [Contents](#General%20topology%20declaration%20index)

### Uniformities

[Uniformities.v](../../Mathematics/Topology/Uniformities.v) · [Chapter 9](uniformity.md)

- [`converse`](../../Mathematics/Topology/Uniformities.v#L5) has type `∏ X : Type, Subset (X × X) → Subset (X × X)`.
- [`ball`](../../Mathematics/Topology/Uniformities.v#L6) has type `∏ X : Type, Subset (X × X) → X → Subset X`.
- [`twice_below`](../../Mathematics/Topology/Uniformities.v#L7) has type `∏ X : Type, Subset (X × X) → Subset (X × X) → Type`.
- [`pair_map`](../../Mathematics/Topology/Uniformities.v#L9) has type `∏ X Y : Type, (X → Y) → X × X → ∑ _ : Y, Y`.
- [`entourage_filter`](../../Mathematics/Topology/Uniformities.v#L33) has type `∏ X : Type, Uniformity X → X → Filter (X × X)`.
- [`symmetric_square`](../../Mathematics/Topology/Uniformities.v#L40) has type `∏ (X : Type) (D : Uniformity X) (E : Subset (X × X)), Uniformity.entourage D E → exists_merely (λ F : Subset (X × X) ↦ Uniformity.entourage D F × (twice_below F E × (∏ x y : X, F (x, y) → F (y, x))))`.
- [`entourages`](../../Mathematics/Topology/Uniformities.v#L52) has type `∏ X : Type, Uniformity X → Type`.
- [`balls`](../../Mathematics/Topology/Uniformities.v#L53) has type `∏ (X : Type) (D : Uniformity X), X → entourages D → Subset X`.
- [`uniform_topology`](../../Mathematics/Topology/Uniformities.v#L69) has type `∏ X : Type, Uniformity X → Topology X`.
- [`ball_base`](../../Mathematics/Topology/Uniformities.v#L71) has type `∏ (X : Type) (D : Uniformity X) (x : X), is_neighborhood_base (uniform_topology D) x (balls D x)`.
- [`ball_neighborhood`](../../Mathematics/Topology/Uniformities.v#L76) has type `∏ (X : Type) (D : Uniformity X) (E : Subset (X × X)), Uniformity.entourage D E → ∏ x : X, neighborhood (uniform_topology D) x (ball E x)`.
- [`uniform_separated`](../../Mathematics/Topology/Uniformities.v#L79) has type `∏ X : Type, Uniformity X → Type`.
- [`uniform_hausdorff`](../../Mathematics/Topology/Uniformities.v#L81) has type `∏ (X : Type) (D : Uniformity X), is_set X → uniform_separated D ↔ hausdorff (uniform_topology D)`.
- [`uniformly_continuous`](../../Mathematics/Topology/Uniformities.v#L97) has type `∏ X Y : Type, Uniformity X → Uniformity Y → (X → Y) → Type`.
- [`uniform_continuous`](../../Mathematics/Topology/Uniformities.v#L100) has type `∏ (X Y : Type) (D : Uniformity X) (E : Uniformity Y) (f : X → Y), uniformly_continuous D E f → continuous (uniform_topology D) (uniform_topology E) f`.
- [`uniform_cover`](../../Mathematics/Topology/Uniformities.v#L108) has type `∏ X I : Type, Uniformity X → (I → Subset X) → HProp`.
- [`uniform_cover_covers`](../../Mathematics/Topology/Uniformities.v#L111) has type `∏ (X I : Type) (D : Uniformity X) (B : I → Subset X), uniform_cover D B → cover B`.
- [`ball_cover`](../../Mathematics/Topology/Uniformities.v#L119) has type `∏ (X : Type) (D : Uniformity X) (E : Subset (X × X)), Uniformity.entourage D E → uniform_cover D (ball E)`.
- [`uniform_cover_test`](../../Mathematics/Topology/Uniformities.v#L125) has type `∏ (X Y : Type) (D : Uniformity X) (E : Uniformity Y) (f : X → Y), uniformly_continuous D E f ↔ (∏ (J : Type) (B : J → Subset Y), uniform_cover E B → uniform_cover D (preimage f ∘ B))`.
- [`compact_uniform_continuity`](../../Mathematics/Topology/Uniformities.v#L144) has type `∏ (X Y : Type) (D : Uniformity X) (E : Uniformity Y), compact_space (uniform_topology D) → ∏ f : X → Y, continuous (uniform_topology D) (uniform_topology E) f → uniformly_continuous D E f`.
- [`uniform_regular`](../../Mathematics/Topology/Uniformities.v#L178) has type `∏ (X : Type) (D : Uniformity X), regular (uniform_topology D)`.

**Uniformity** uses [`Uniformity.literal`](../../Mathematics/Topology/Uniformities.v#L14) for named construction.

- Type, projections and parent views include [`Uniformity.Uniformity`](../../Mathematics/Topology/Uniformities.v#L14), [`Uniformity.entourage`](../../Mathematics/Topology/Uniformities.v#L15), [`Uniformity.whole`](../../Mathematics/Topology/Uniformities.v#L16), [`Uniformity.upward`](../../Mathematics/Topology/Uniformities.v#L17), [`Uniformity.inter`](../../Mathematics/Topology/Uniformities.v#L18), [`Uniformity.diagonal`](../../Mathematics/Topology/Uniformities.v#L19), [`Uniformity.inverse`](../../Mathematics/Topology/Uniformities.v#L20), [`Uniformity.square`](../../Mathematics/Topology/Uniformities.v#L21).
- Predicates and completions include [`Uniformity.entourage_pred`](../../Mathematics/Topology/Uniformities.v#L14), [`Uniformity.whole_pred`](../../Mathematics/Topology/Uniformities.v#L14), [`Uniformity.upward_pred`](../../Mathematics/Topology/Uniformities.v#L14), [`Uniformity.inter_pred`](../../Mathematics/Topology/Uniformities.v#L14), [`Uniformity.diagonal_pred`](../../Mathematics/Topology/Uniformities.v#L14), [`Uniformity.inverse_pred`](../../Mathematics/Topology/Uniformities.v#L14), [`Uniformity.pred`](../../Mathematics/Topology/Uniformities.v#L14).
- Constructor and eliminators include [`Uniformity.Uniformity_rect`](../../Mathematics/Topology/Uniformities.v#L14), [`Uniformity.Uniformity_ind`](../../Mathematics/Topology/Uniformities.v#L14), [`Uniformity.Uniformity_rec`](../../Mathematics/Topology/Uniformities.v#L14), [`Uniformity.Uniformity_sind`](../../Mathematics/Topology/Uniformities.v#L14), [`Uniformity.Build_Uniformity`](../../Mathematics/Topology/Uniformities.v#L14).

Parsing aliases include [`entourage`](../../Mathematics/Topology/Uniformities.v#L31).

### UniformBases

[UniformBases.v](../../Mathematics/Topology/UniformBases.v) · [Chapter 9](uniformity.md)

- [`generated_uniformity`](../../Mathematics/Topology/UniformBases.v#L39) has type `∏ (X I : Type) (B : I → Subset (X × X)), (∏ (i : I) (x : X), B i (x, x)) → (∏ i : I, exists_merely (λ j : I ↦ (B j ⊆ converse (B i))%subset)) → (∏ i : I, exists_merely (λ j : I ↦ twice_below (B j) (B i))) → Uniformity X`.
- [`generator_entourage`](../../Mathematics/Topology/UniformBases.v#L60) has type `∏ (X I : Type) (B : I → Subset (X × X)) (diag : ∏ (i : I) (x : X), B i (x, x)) (inv : ∏ i : I, exists_merely (λ j : I ↦ (B j ⊆ converse (B i))%subset)) (sq : ∏ i : I, exists_merely (λ j : I ↦ twice_below (B j) (B i))) (i : I), Uniformity.entourage (generated_uniformity B diag inv sq) (B i)`.
- [`uniform_generated_test`](../../Mathematics/Topology/UniformBases.v#L63) has type `∏ (X I : Type) (B : I → Subset (X × X)) (diag : ∏ (i : I) (x : X), B i (x, x)) (inv : ∏ i : I, exists_merely (λ j : I ↦ (B j ⊆ converse (B i))%subset)) (sq : ∏ i : I, exists_merely (λ j : I ↦ twice_below (B j) (B i))) (Z : Type) (D : Uniformity Z) (f : Z → X), uniformly_continuous D (generated_uniformity B diag inv sq) f ↔ (∏ i : I, Uniformity.entourage D (preimage (pair_map f) (B i)))`.
- [`uniform_cylinder`](../../Mathematics/Topology/UniformBases.v#L80) has type `∏ (X J : Type) (Y : J → Type) (D : ∏ j : J, Uniformity (Y j)), (∏ j : J, X → Y j) → (∑ j : J, entourages (D j)) → Subset (X × X)`.
- [`weak_uniformity`](../../Mathematics/Topology/UniformBases.v#L97) has type `∏ (X J : Type) (Y : J → Type), (∏ j : J, Uniformity (Y j)) → (∏ j : J, X → Y j) → Uniformity X`.
- [`weak_uniform_test`](../../Mathematics/Topology/UniformBases.v#L98) has type `∏ (X J : Type) (Y : J → Type) (D : ∏ j : J, Uniformity (Y j)) (f : ∏ j : J, X → Y j) (Z : Type) (E : Uniformity Z) (g : Z → X), uniformly_continuous E (weak_uniformity D f) g ↔ (∏ j : J, uniformly_continuous E (D j) (f j ∘ g))`.
- [`weak_uniform_projections`](../../Mathematics/Topology/UniformBases.v#L107) has type `∏ (X J : Type) (Y : J → Type) (D : ∏ j : J, Uniformity (Y j)) (f : ∏ j : J, X → Y j) (j : J), uniformly_continuous (weak_uniformity D f) (D j) (f j)`.
- [`weak_uniform_topology`](../../Mathematics/Topology/UniformBases.v#L110) has type `∏ (X J : Type) (Y : J → Type) (D : ∏ j : J, Uniformity (Y j)) (f : ∏ j : J, X → Y j), coarser (uniform_topology (weak_uniformity D f)) (initial_topology (λ j : J ↦ uniform_topology (D j)) f) × coarser (initial_topology (λ j : J ↦ uniform_topology (D j)) f) (uniform_topology (weak_uniformity D f))`.
- [`product_uniformity`](../../Mathematics/Topology/UniformBases.v#L130) has type `∏ (J : Type) (Y : J → Type), (∏ j : J, Uniformity (Y j)) → Uniformity (∏ i : J, Y i)`.
- [`subspace_uniformity`](../../Mathematics/Topology/UniformBases.v#L132) has type `∏ X : Type, Uniformity X → ∏ A : Subset X, Uniformity (∑ x : X, A x)`.
- [`weak_uniform_limit`](../../Mathematics/Topology/UniformBases.v#L135) has type `∏ (X J : Type) (Y : J → Type) (D : ∏ j : J, Uniformity (Y j)) (f : ∏ j : J, X → Y j) (F : Filter X) (x : X), filter_limit (uniform_topology (weak_uniformity D f)) F x ↔ (∏ j : J, filter_limit (uniform_topology (D j)) (map_filter (f j) F) (f j x))`.
- [`uniform_product_test`](../../Mathematics/Topology/UniformBases.v#L150) has type `∏ (X J : Type) (Y : J → Type) (E : Uniformity X) (D : ∏ j : J, Uniformity (Y j)) (f : X → ∏ j : J, Y j), uniformly_continuous E (product_uniformity D) f ↔ (∏ j : J, uniformly_continuous E (D j) (λ x : X ↦ f x j))`.
- [`weak_uniform_eq`](../../Mathematics/Topology/UniformBases.v#L156) has type `∏ (X J : Type) (Y : J → Type) (D : ∏ j : J, Uniformity (Y j)) (f : ∏ j : J, X → Y j), uniform_topology (weak_uniformity D f) = initial_topology (λ j : J ↦ uniform_topology (D j)) f`.

### Completeness

[Completeness.v](../../Mathematics/Topology/Completeness.v) · [Chapter 9](uniformity.md)

- [`small_diameter`](../../Mathematics/Topology/Completeness.v#L5) has type `∏ X : Type, Subset (X × X) → Subset X → Type`.
- [`cauchy`](../../Mathematics/Topology/Completeness.v#L7) has type `∏ X : Type, Uniformity X → Filter X → Type`.
- [`cauchy_net`](../../Mathematics/Topology/Completeness.v#L9) has type `∏ X J : Type, Uniformity X → Direction J → (J → X) → Type`.
- [`complete`](../../Mathematics/Topology/Completeness.v#L11) has type `∏ X : Type, Uniformity X → Type`.
- [`totally_bounded`](../../Mathematics/Topology/Completeness.v#L13) has type `∏ X : Type, Uniformity X → Type`.
- [`uniform_filter_limit`](../../Mathematics/Topology/Completeness.v#L16) has type `∏ (X : Type) (D : Uniformity X) (F : Filter X) (x : X), filter_limit (uniform_topology D) F x ↔ (∏ E : Subset (X × X), Uniformity.entourage D E → Filter.member F (ball E x))`.
- [`uniform_net_limit`](../../Mathematics/Topology/Completeness.v#L26) has type `∏ (X J : Type) (D : Uniformity X) (L : Direction J) (p : J → X) (x : X), net_limit (uniform_topology D) L p x ↔ (∏ E : Subset (X × X), Uniformity.entourage D E → eventually L p (ball E x))`.
- [`convergent_cauchy`](../../Mathematics/Topology/Completeness.v#L30) has type `∏ (X : Type) (D : Uniformity X) (F : Filter X) (x : X), filter_limit (uniform_topology D) F x → cauchy D F`.
- [`cauchy_cluster_limit`](../../Mathematics/Topology/Completeness.v#L38) has type `∏ (X : Type) (D : Uniformity X) (F : Filter X), cauchy D F → ∏ x : X, filter_cluster (uniform_topology D) F x → filter_limit (uniform_topology D) F x`.
- [`compact_complete`](../../Mathematics/Topology/Completeness.v#L49) has type `∏ (X : Type) (D : Uniformity X), compact_space (uniform_topology D) → complete D`.
- [`compact_totally_bounded`](../../Mathematics/Topology/Completeness.v#L55) has type `∏ (X : Type) (D : Uniformity X), compact_space (uniform_topology D) → totally_bounded D`.
- [`ultra_finite`](../../Mathematics/Topology/Completeness.v#L68) has type `∏ (X J : Type) (F : Filter X), ultrafilter F → ∏ (B : J → Subset X) (m : FiniteMeet J), Filter.member F (finite_join B m) → exists_merely (λ j : J ↦ Filter.member F (B j))`.
- [`totally_bounded_cauchy`](../../Mathematics/Topology/Completeness.v#L82) has type `∏ (X : Type) (D : Uniformity X), totally_bounded D → ∏ F : Filter X, ultrafilter F → cauchy D F`.
- [`complete_totally_bounded_compact`](../../Mathematics/Topology/Completeness.v#L93) has type `∏ (X : Type) (D : Uniformity X), complete D → totally_bounded D → (∏ F : Filter X, exists_merely (λ G : Filter X ↦ finer F G × ultrafilter G)) → compact_space (uniform_topology D)`.
- [`uniform_cauchy_map`](../../Mathematics/Topology/Completeness.v#L98) has type `∏ (X Y : Type) (D : Uniformity X) (E : Uniformity Y) (f : X → Y), uniformly_continuous D E f → ∏ F : Filter X, cauchy D F → cauchy E (map_filter f F)`.
- [`weak_cauchy`](../../Mathematics/Topology/Completeness.v#L112) has type `∏ (X J : Type) (Y : J → Type) (D : ∏ j : J, Uniformity (Y j)) (f : ∏ j : J, X → Y j) (F : Filter X), cauchy (weak_uniformity D f) F ↔ (∏ j : J, cauchy (D j) (map_filter (f j) F))`.
- [`complete_product`](../../Mathematics/Topology/Completeness.v#L133) has type `∏ (J : Type) (Y : J → Type) (D : ∏ j : J, Uniformity (Y j)), (∏ j : J, complete (D j)) → (∏ j : J, is_set (Y j)) → (∏ j : J, uniform_separated (D j)) → complete (product_uniformity D)`.
- [`closed_complete`](../../Mathematics/Topology/Completeness.v#L145) has type `∏ (X : Type) (D : Uniformity X), complete D → ∏ A : Subset X, closed (uniform_topology D) A → complete (subspace_uniformity D A)`.

### Proximity

[Proximity.v](../../Mathematics/Topology/Proximity.v) · [Chapter 9](uniformity.md)

- [`strong_inclusion`](../../Mathematics/Topology/Proximity.v#L26) has type `∏ X : Type, Proximity X → Subset X → Subset X → HProp`.
- [`proximity_separated`](../../Mathematics/Topology/Proximity.v#L27) has type `∏ X : Type, is_set X → Proximity X → Type`.
- [`near_up_right`](../../Mathematics/Topology/Proximity.v#L32) has type `∏ (X : Type) (D : Proximity X) (A B C : Subset X), (B ⊆ C)%subset → Proximity.near D A B → Proximity.near D A C`.
- [`near_up`](../../Mathematics/Topology/Proximity.v#L41) has type `∏ (X : Type) (D : Proximity X) (A B C E : Subset X), (A ⊆ C)%subset → (B ⊆ E)%subset → Proximity.near D A B → Proximity.near D C E`.
- [`strong_below`](../../Mathematics/Topology/Proximity.v#L43) has type `∏ (X : Type) (D : Proximity X) (A B : Subset X), strong_inclusion D A B → (A ⊆ B)%subset`.
- [`strong_up`](../../Mathematics/Topology/Proximity.v#L48) has type `∏ (X : Type) (D : Proximity X) (A B C : Subset X), strong_inclusion D A B → (B ⊆ C)%subset → strong_inclusion D A C`.
- [`strong_interpolate`](../../Mathematics/Topology/Proximity.v#L51) has type `∏ (X : Type) (D : Proximity X) (A B : Subset X), strong_inclusion D A B → exists_merely (λ V : Subset X ↦ strong_inclusion D A V × strong_inclusion D V B)`.
- [`strong_meet`](../../Mathematics/Topology/Proximity.v#L59) has type `∏ (X : Type) (D : Proximity X) (A B C : Subset X), strong_inclusion D A B → strong_inclusion D A C → strong_inclusion D A (B ∩ C)%subset`.
- [`proximity_topology`](../../Mathematics/Topology/Proximity.v#L68) has type `∏ X : Type, Proximity X → is_set X → Topology X`.
- [`proximity_neighborhood`](../../Mathematics/Topology/Proximity.v#L76) has type `∏ (X : Type) (D : Proximity X) (s : is_set X) (x : X) (U : Subset X), neighborhood (proximity_topology D s) x U ↔ strong_inclusion D (singleton s x) U`.
- [`proximity_closure`](../../Mathematics/Topology/Proximity.v#L94) has type `∏ (X : Type) (D : Proximity X) (s : is_set X) (A : Subset X) (x : X), closure (proximity_topology D s) A x ↔ Proximity.near D (singleton s x) A`.
- [`proximity_map`](../../Mathematics/Topology/Proximity.v#L107) has type `∏ X Y : Type, Proximity X → Proximity Y → (X → Y) → Type`.
- [`proximity_preimages`](../../Mathematics/Topology/Proximity.v#L110) has type `∏ (X Y : Type) (D : Proximity X) (E : Proximity Y) (f : X → Y), proximity_map D E f → ∏ A B : Subset Y, strong_inclusion E A B → strong_inclusion D (preimage f A) (preimage f B)`.
- [`proximity_continuous`](../../Mathematics/Topology/Proximity.v#L116) has type `∏ (X Y : Type) (s : is_set X) (t : is_set Y) (D : Proximity X) (E : Proximity Y) (f : X → Y), proximity_map D E f → continuous (proximity_topology D s) (proximity_topology E t) f`.
- [`proximity_cover`](../../Mathematics/Topology/Proximity.v#L124) has type `∏ X J : Type, Proximity X → (J → Subset X) → HProp`.

**Proximity** uses [`Proximity.literal`](../../Mathematics/Topology/Proximity.v#L8) for named construction.

- Type, projections and parent views include [`Proximity.Proximity`](../../Mathematics/Topology/Proximity.v#L8), [`Proximity.near`](../../Mathematics/Topology/Proximity.v#L9), [`Proximity.empty_far`](../../Mathematics/Topology/Proximity.v#L10), [`Proximity.overlap`](../../Mathematics/Topology/Proximity.v#L11), [`Proximity.symmetric`](../../Mathematics/Topology/Proximity.v#L12), [`Proximity.additive`](../../Mathematics/Topology/Proximity.v#L13), [`Proximity.separate`](../../Mathematics/Topology/Proximity.v#L14).
- Predicates and completions include [`Proximity.near_pred`](../../Mathematics/Topology/Proximity.v#L8), [`Proximity.empty_far_pred`](../../Mathematics/Topology/Proximity.v#L8), [`Proximity.overlap_pred`](../../Mathematics/Topology/Proximity.v#L8), [`Proximity.symmetric_pred`](../../Mathematics/Topology/Proximity.v#L8), [`Proximity.additive_pred`](../../Mathematics/Topology/Proximity.v#L8), [`Proximity.pred`](../../Mathematics/Topology/Proximity.v#L8).
- Constructor and eliminators include [`Proximity.Proximity_rect`](../../Mathematics/Topology/Proximity.v#L8), [`Proximity.Proximity_ind`](../../Mathematics/Topology/Proximity.v#L8), [`Proximity.Proximity_rec`](../../Mathematics/Topology/Proximity.v#L8), [`Proximity.Proximity_sind`](../../Mathematics/Topology/Proximity.v#L8), [`Proximity.Build_Proximity`](../../Mathematics/Topology/Proximity.v#L8).

Parsing aliases include [`near`](../../Mathematics/Topology/Proximity.v#L24).

### UniformProximity

[UniformProximity.v](../../Mathematics/Topology/UniformProximity.v) · [Chapter 9](uniformity.md)

- [`close_pair`](../../Mathematics/Topology/UniformProximity.v#L5) has type `∏ X : Type, Subset (X × X) → Subset X → Subset X → HProp`.
- [`thickening`](../../Mathematics/Topology/UniformProximity.v#L7) has type `∏ X : Type, Subset (X × X) → Subset X → Subset X`.
- [`uniformly_near`](../../Mathematics/Topology/UniformProximity.v#L12) has type `∏ X : Type, Uniformity X → Subset X → Subset X → HProp`.
- [`uniformly_far`](../../Mathematics/Topology/UniformProximity.v#L15) has type `∏ (X : Type) (D : Uniformity X) (A B : Subset X), (uniformly_near D A B → 0) → exists_merely (λ E : Subset (X × X) ↦ Uniformity.entourage D E × (close_pair E A B → 0))`.
- [`uniform_proximity`](../../Mathematics/Topology/UniformProximity.v#L50) has type `∏ X : Type, Uniformity X → Proximity X`.
- [`induced_proximity_topology`](../../Mathematics/Topology/UniformProximity.v#L69) has type `∏ (X : Type) (D : Uniformity X) (s : is_set X) (U : Subset X), Topology.is_open (uniform_topology D) U ↔ Topology.is_open (proximity_topology (uniform_proximity D) s) U`.
- [`uniform_proximity_map`](../../Mathematics/Topology/UniformProximity.v#L83) has type `∏ (X Y : Type) (D : Uniformity X) (E : Uniformity Y) (f : X → Y), uniformly_continuous D E f → proximity_map (uniform_proximity D) (uniform_proximity E) f`.

### CompactProximity

[CompactProximity.v](../../Mathematics/Topology/CompactProximity.v) · [Chapter 9](uniformity.md)

- [`elementary_near`](../../Mathematics/Topology/CompactProximity.v#L5) has type `∏ X : Type, Topology X → Subset X → Subset X → HProp`.
- [`elementary_proximity`](../../Mathematics/Topology/CompactProximity.v#L7) has type `∏ X : Type, is_set X → ∏ T : Topology X, compact_space T → hausdorff T → Proximity X`.
- [`elementary_compatible`](../../Mathematics/Topology/CompactProximity.v#L42) has type `∏ (X : Type) (s : is_set X) (T : Topology X) (k : compact_space T) (h : hausdorff T) (U : Subset X), Topology.is_open T U ↔ Topology.is_open (proximity_topology (elementary_proximity s T k h) s) U`.
- [`compact_proximity_unique`](../../Mathematics/Topology/CompactProximity.v#L55) has type `∏ (X : Type) (s : is_set X) (D : Proximity X), compact_space (proximity_topology D s) → ∏ A B : Subset X, Proximity.near D A B ↔ elementary_near (proximity_topology D s) A B`.

## Spaces of functions

[Read chapter 10](functions.md) · [Contents](#General%20topology%20declaration%20index)

### FunctionTopologies

[FunctionTopologies.v](../../Mathematics/Topology/FunctionTopologies.v) · [Chapter 10](functions.md)

- [`pointwise_topology`](../../Mathematics/Topology/FunctionTopologies.v#L8) has type `∏ X Y I : Type, Topology Y → (I → X → Y) → Topology I`.
- [`pointwise_uniformity`](../../Mathematics/Topology/FunctionTopologies.v#L10) has type `∏ X Y I : Type, Uniformity Y → (I → X → Y) → Uniformity I`.
- [`pointwise_limit`](../../Mathematics/Topology/FunctionTopologies.v#L13) has type `∏ (X Y I J : Type) (S : Topology Y) (f : I → X → Y) (L : Direction J) (p : J → I) (i : I), net_limit (pointwise_topology S f) L p i ↔ (∏ x : X, net_limit S L (λ j : J ↦ f (p j) x) (f i x))`.
- [`pointwise_cauchy`](../../Mathematics/Topology/FunctionTopologies.v#L17) has type `∏ (X Y I J : Type) (D : Uniformity Y) (f : I → X → Y) (L : Direction J) (p : J → I), cauchy_net (pointwise_uniformity D f) L p ↔ (∏ x : X, cauchy_net D L (λ j : J ↦ f (p j) x))`.
- [`close_on`](../../Mathematics/Topology/FunctionTopologies.v#L23) has type `∏ X Y I : Type, (I → X → Y) → Subset X → Subset (Y × Y) → Subset (I × I)`.
- [`uniform_on`](../../Mathematics/Topology/FunctionTopologies.v#L26) has type `∏ X Y I : Type, Uniformity Y → (I → X → Y) → Subset X → Uniformity I`.
- [`close_entourage`](../../Mathematics/Topology/FunctionTopologies.v#L49) has type `∏ (X Y I : Type) (D : Uniformity Y) (f : I → X → Y) (A : Subset X) (E : Subset (Y × Y)), Uniformity.entourage D E → Uniformity.entourage (uniform_on D f A) (close_on f A E)`.
- [`evaluation_uniform`](../../Mathematics/Topology/FunctionTopologies.v#L52) has type `∏ (X Y I : Type) (D : Uniformity Y) (f : I → X → Y) (A : Subset X) (x : X), A x → uniformly_continuous (uniform_on D f A) D (λ i : I ↦ f i x)`.
- [`uniform_approximation`](../../Mathematics/Topology/FunctionTopologies.v#L60) has type `∏ (X Y I : Type) (D : Uniformity Y) (f : I → X → Y) (A : Subset X) (F : Filter I) (g : X → Y), cauchy (uniform_on D f A) F → (∏ x : X, A x → filter_limit (uniform_topology D) (map_filter (λ j : I ↦ f j x) F) (g x)) → ∏ E : Subset (Y × Y), Uniformity.entourage D E → Filter.member F (λ j : I ↦ forall_hprop (λ x : X ↦ forall_hprop (λ _ : A x ↦ E (g x, f j x))))`.
- [`uniform_limit_iff`](../../Mathematics/Topology/FunctionTopologies.v#L75) has type `∏ (X Y I : Type) (D : Uniformity Y) (f : I → X → Y) (A : Subset X) (F : Filter I) (i : I), filter_limit (uniform_topology (uniform_on D f A)) F i ↔ cauchy (uniform_on D f A) F × (∏ x : X, A x → filter_limit (uniform_topology D) (map_filter (λ j : I ↦ f j x) F) (f i x))`.
- [`uniform_convergence`](../../Mathematics/Topology/FunctionTopologies.v#L91) has type `∏ X Y I : Type, Uniformity Y → (I → X → Y) → Uniformity I`.
- [`uniform_limit_continuous`](../../Mathematics/Topology/FunctionTopologies.v#L93) has type `∏ (X Y I : Type) (T : Topology X) (D : Uniformity Y) (f : I → X → Y) (F : Filter I) (g : X → Y), (∏ j : I, continuous T (uniform_topology D) (f j)) → (∏ E : Subset (Y × Y), Uniformity.entourage D E → Filter.member F (λ j : I ↦ forall_hprop (λ x : X ↦ E (g x, f j x)))) → continuous T (uniform_topology D) g`.
- [`complete_functions`](../../Mathematics/Topology/FunctionTopologies.v#L111) has type `∏ (X Y : Type) (D : Uniformity Y), complete D → is_set Y → uniform_separated D → complete (uniform_convergence D (id (X → Y)))`.
- [`complete_pointwise`](../../Mathematics/Topology/FunctionTopologies.v#L125) has type `∏ (X Y I : Type) (D : Uniformity Y), is_set Y → uniform_separated D → complete D → ∏ f : I → X → Y, closed (product_topology (λ _ : X ↦ uniform_topology D)) (direct_image f full) → complete (pointwise_uniformity D f)`.
- [`complete_continuous_functions`](../../Mathematics/Topology/FunctionTopologies.v#L152) has type `∏ (X Y : Type) (T : Topology X) (D : Uniformity Y), is_set Y → uniform_separated D → complete D → complete (uniform_convergence D ContinuousMap.map)`.

### CompactOpen

[CompactOpen.v](../../Mathematics/Topology/CompactOpen.v) · [Chapter 10](functions.md)

- [`compact_sets`](../../Mathematics/Topology/CompactOpen.v#L6) has type `∏ X : Type, Topology X → Type`.
- [`compact_open_generator`](../../Mathematics/Topology/CompactOpen.v#L7) has type `∏ (X Y I : Type) (T : Topology X) (S : Topology Y), (I → X → Y) → compact_sets T × (∑ V : Subset Y, Topology.is_open S V) → Subset I`.
- [`compact_open`](../../Mathematics/Topology/CompactOpen.v#L10) has type `∏ X Y I : Type, Topology X → Topology Y → (I → X → Y) → Topology I`.
- [`compact_convergence`](../../Mathematics/Topology/CompactOpen.v#L12) has type `∏ X Y I : Type, Topology X → Uniformity Y → (I → X → Y) → Uniformity I`.
- [`compact_convergence_limit`](../../Mathematics/Topology/CompactOpen.v#L15) has type `∏ (X Y I J : Type) (T : Topology X) (D : Uniformity Y) (f : I → X → Y) (L : Direction J) (p : J → I) (i : I), net_limit (uniform_topology (compact_convergence T D f)) L p i ↔ (∏ K : Subset X, compact T K → net_limit (uniform_topology (uniform_on D f K)) L p i)`.
- [`compact_open_evaluation`](../../Mathematics/Topology/CompactOpen.v#L26) has type `∏ X Y I : Type, is_set X → ∏ (T : Topology X) (S : Topology Y) (f : I → X → Y) (x : X), continuous (compact_open T S f) S (λ i : I ↦ f i x)`.
- [`pointwise_below_compact_open`](../../Mathematics/Topology/CompactOpen.v#L38) has type `∏ X Y I : Type, is_set X → ∏ (T : Topology X) (S : Topology Y) (f : I → X → Y), coarser (pointwise_topology S f) (compact_open T S f)`.
- [`compact_open_hausdorff`](../../Mathematics/Topology/CompactOpen.v#L42) has type `∏ X Y I : Type, is_set X → is_set Y → ∏ (T : Topology X) (S : Topology Y), hausdorff S → ∏ f : I → X → Y, injective f → hausdorff (compact_open T S f)`.
- [`k_space`](../../Mathematics/Topology/CompactOpen.v#L51) has type `∏ X : Type, Topology X → Type`.
- [`locally_compact_k_space`](../../Mathematics/Topology/CompactOpen.v#L54) has type `∏ (X : Type) (T : Topology X), locally_compact T → k_space T`.
- [`k_continuity`](../../Mathematics/Topology/CompactOpen.v#L64) has type `∏ (X Y : Type) (T : Topology X), k_space T → ∏ (S : Topology Y) (f : X → Y), continuous T S f ↔ (∏ K : Subset X, compact T K → continuous (subspace T K) S (f ∘ Sig.pr1))`.
- [`equicontinuous_at`](../../Mathematics/Topology/CompactOpen.v#L72) has type `∏ X Y I : Type, Topology X → Uniformity Y → (I → X → Y) → X → Type`.
- [`equicontinuous`](../../Mathematics/Topology/CompactOpen.v#L74) has type `∏ X Y I : Type, Topology X → Uniformity Y → (I → X → Y) → Type`.
- [`equicontinuous_members`](../../Mathematics/Topology/CompactOpen.v#L77) has type `∏ (X Y I : Type) (T : Topology X) (D : Uniformity Y) (f : I → X → Y), equicontinuous T D f → ∏ i : I, continuous T (uniform_topology D) (f i)`.
- [`compact_control`](../../Mathematics/Topology/CompactOpen.v#L87) has type `∏ (X I J : Type) (T : Topology X) (S : Topology I) (K : Subset X), compact T K → ∏ G : J → Subset X, (∏ j : J, Topology.is_open T (G j)) → covers K G → ∏ (V : J → Subset I) (i : I), (∏ j : J, neighborhood S i (V j)) → ∏ P : X → Subset I, (∏ (j : J) (x : X), G j x → (V j ⊆ P x)%subset) → neighborhood S i (λ l : I ↦ forall_hprop (λ x : X ↦ forall_hprop (λ _ : K x ↦ P x l)))`.
- [`compact_open_tube`](../../Mathematics/Topology/CompactOpen.v#L106) has type `∏ (X Y I : Type) (T : Topology X) (S : Topology Y), regular S → ∏ (f : I → X → Y) (i : I), continuous T S (f i) → ∏ K : Subset X, compact T K → ∏ x : X, K x → ∏ V : Subset Y, Topology.is_open S V → V (f i x) → exists_merely (λ U : Subset X ↦ ∑ W : Subset I, Topology.is_open T U × U x × (Topology.is_open (compact_open T S f) W × W i × (∏ y : X, U y → K y → ∏ j : I, W j → V (f j y))))`.
- [`compact_open_subbasic`](../../Mathematics/Topology/CompactOpen.v#L133) has type `∏ (X Y I : Type) (T : Topology X) (D : Uniformity Y) (f : I → X → Y), (∏ i : I, continuous T (uniform_topology D) (f i)) → ∏ K : Subset X, compact T K → ∏ V : Subset Y, Topology.is_open (uniform_topology D) V → Topology.is_open (uniform_topology (uniform_on D f K)) (λ i : I ↦ (K ⊆ preimage (f i) V)%subset)`.
- [`compact_open_uniform`](../../Mathematics/Topology/CompactOpen.v#L155) has type `∏ (X Y I : Type) (T : Topology X) (D : Uniformity Y) (f : I → X → Y), (∏ i : I, continuous T (uniform_topology D) (f i)) → ∏ K : Subset X, compact T K → coarser (uniform_topology (uniform_on D f K)) (compact_open T (uniform_topology D) f)`.
- [`compact_open_comparison`](../../Mathematics/Topology/CompactOpen.v#L183) has type `∏ (X Y I : Type) (T : Topology X) (D : Uniformity Y) (f : I → X → Y), (∏ i : I, continuous T (uniform_topology D) (f i)) → coarser (compact_open T (uniform_topology D) f) (uniform_topology (compact_convergence T D f)) × coarser (uniform_topology (compact_convergence T D f)) (compact_open T (uniform_topology D) f)`.
- [`compact_open_eq`](../../Mathematics/Topology/CompactOpen.v#L199) has type `∏ (X Y I : Type) (T : Topology X) (D : Uniformity Y) (f : I → X → Y), (∏ i : I, continuous T (uniform_topology D) (f i)) → compact_open T (uniform_topology D) f = uniform_topology (compact_convergence T D f)`.
- [`complete_compact_convergence`](../../Mathematics/Topology/CompactOpen.v#L216) has type `∏ (X Y : Type) (T : Topology X) (D : Uniformity Y), is_set X → is_set Y → k_space T → uniform_separated D → complete D → complete (compact_convergence T D ContinuousMap.map)`.

### FunctionCompactness

[FunctionCompactness.v](../../Mathematics/Topology/FunctionCompactness.v) · [Chapter 10](functions.md)

- [`relatively_compact`](../../Mathematics/Topology/FunctionCompactness.v#L6) has type `∏ X : Type, Topology X → Subset X → HProp`.
- [`compact_closure`](../../Mathematics/Topology/FunctionCompactness.v#L9) has type `∏ (X : Type) (T : Topology X), hausdorff T → ∏ A : Subset X, relatively_compact T A → compact T (closure T A)`.
- [`compact_range_limit`](../../Mathematics/Topology/FunctionCompactness.v#L18) has type `∏ (X I : Type) (S : Topology X) (f : I → X), relatively_compact S (direct_image f full) → ∏ F : Filter I, ultrafilter F → exists_merely (λ x : X ↦ filter_limit S (map_filter f F) x)`.
- [`range_closed`](../../Mathematics/Topology/FunctionCompactness.v#L30) has type `∏ (X Y I : Type) (T : Topology I) (S : Topology Y), is_set Y → hausdorff S → ∏ f : I → X → Y, compact_space T → (∏ x : X, continuous T S (λ i : I ↦ f i x)) → closed (product_topology (λ _ : X ↦ S)) (direct_image f full)`.
- [`compact_pointwise_ranges`](../../Mathematics/Topology/FunctionCompactness.v#L39) has type `∏ (X Y I : Type) (T : Topology I) (S : Topology Y) (f : I → X → Y), compact_space T → (∏ x : X, continuous T S (λ i : I ↦ f i x)) → ∏ x : X, relatively_compact S (direct_image (λ i : I ↦ f i x) full)`.
- [`pointwise_ultra_compact`](../../Mathematics/Topology/FunctionCompactness.v#L47) has type `∏ (X Y I : Type) (S : Topology Y) (f : I → X → Y), closed (product_topology (λ _ : X ↦ S)) (direct_image f full) → (∏ x : X, relatively_compact S (direct_image (λ i : I ↦ f i x) full)) → is_set Y → hausdorff S → ultra_compact (pointwise_topology S f)`.
- [`pointwise_compact`](../../Mathematics/Topology/FunctionCompactness.v#L68) has type `∏ (X Y I : Type) (S : Topology Y) (f : I → X → Y), closed (product_topology (λ _ : X ↦ S)) (direct_image f full) → (∏ x : X, relatively_compact S (direct_image (λ i : I ↦ f i x) full)) → is_set Y → hausdorff S → (∏ F : Filter I, exists_merely (λ G : Filter I ↦ finer F G × ultrafilter G)) → compact_space (pointwise_topology S f)`.
- [`equicontinuous_on_compacts`](../../Mathematics/Topology/FunctionCompactness.v#L75) has type `∏ X Y I : Type, Topology X → Uniformity Y → (I → X → Y) → Type`.
- [`compact_equicontinuous_test`](../../Mathematics/Topology/FunctionCompactness.v#L79) has type `∏ (X Y I : Type) (T : Topology X) (D : Uniformity Y) (f : I → X → Y), equicontinuous_on_compacts T D f → coarser (compact_open T (uniform_topology D) f) (pointwise_topology (uniform_topology D) f)`.
- [`equicontinuous_compact_open`](../../Mathematics/Topology/FunctionCompactness.v#L102) has type `∏ (X Y I : Type) (T : Topology X) (D : Uniformity Y) (f : I → X → Y), equicontinuous T D f → coarser (compact_open T (uniform_topology D) f) (pointwise_topology (uniform_topology D) f)`.
- [`ascoli_sufficient`](../../Mathematics/Topology/FunctionCompactness.v#L111) has type `∏ (X Y I : Type) (T : Topology X) (D : Uniformity Y) (f : I → X → Y), closed (product_topology (λ _ : X ↦ uniform_topology D)) (direct_image f full) → (∏ x : X, relatively_compact (uniform_topology D) (direct_image (λ i : I ↦ f i x) full)) → equicontinuous_on_compacts T D f → is_set Y → hausdorff (uniform_topology D) → (∏ F : Filter I, exists_merely (λ G : Filter I ↦ finer F G × ultrafilter G)) → compact_space (compact_open T (uniform_topology D) f)`.
- [`compact_open_equicontinuous`](../../Mathematics/Topology/FunctionCompactness.v#L122) has type `∏ (X Y I : Type) (T : Topology X) (D : Uniformity Y) (f : I → X → Y), (∏ i : I, continuous T (uniform_topology D) (f i)) → compact_space (compact_open T (uniform_topology D) f) → equicontinuous_on_compacts T D f`.
- [`ascoli_necessary`](../../Mathematics/Topology/FunctionCompactness.v#L147) has type `∏ (X Y I : Type) (T : Topology X) (D : Uniformity Y), is_set X → is_set Y → hausdorff (uniform_topology D) → ∏ f : I → X → Y, (∏ i : I, continuous T (uniform_topology D) (f i)) → compact_space (compact_open T (uniform_topology D) f) → closed (product_topology (λ _ : X ↦ uniform_topology D)) (direct_image f full) × ((∏ x : X, relatively_compact (uniform_topology D) (direct_image (λ i : I ↦ f i x) full)) × equicontinuous_on_compacts T D f)`.

## Metric spaces

[Read chapter 11](metrics.md) · [Contents](#General%20topology%20declaration%20index)

### Metrics

[Metrics.v](../../Mathematics/Topology/Metrics.v) · [Chapter 11](metrics.md)

- [`Radius`](../../Mathematics/Topology/Metrics.v#L20) has type `Type`.
- [`unit_radius`](../../Mathematics/Topology/Metrics.v#L21) has type `Radius`.
- [`remaining_radius`](../../Mathematics/Topology/Metrics.v#L24) has type `∏ x y : Dedekind.Real.Real, (x < y)%metric → Radius`.
- [`within_remaining`](../../Mathematics/Topology/Metrics.v#L27) has type `∏ (x y : Dedekind.Real.Real) (p : (x < y)%metric) (z : Dedekind.Real.Real), (z < (remaining_radius p).1)%metric → (x + z < y)%metric`.
- [`intermediate_radius`](../../Mathematics/Topology/Metrics.v#L33) has type `∏ r : Radius, exists_merely (λ a : Radius ↦ (a.1 < r.1)%metric)`.
- [`common_radius`](../../Mathematics/Topology/Metrics.v#L44) has type `∏ r s : Radius, exists_merely (λ t : Radius ↦ (t.1 < r.1)%metric × (t.1 < s.1)%metric)`.
- [`radius_for_two_steps`](../../Mathematics/Topology/Metrics.v#L65) has type `∏ r : Radius, exists_merely (λ t : Radius ↦ ∏ a b : Dedekind.Real.Real, (a < t.1)%metric → (b < t.1)%metric → (a + b < r.1)%metric)`.
- [`Metric.pseudometric`](../../Mathematics/Topology/Metrics.v#L95) has type `∏ X : Type, Metric X → Pseudometric X`.
- [`metric_relation`](../../Mathematics/Topology/Metrics.v#L104) has type `∏ X : Type, Pseudometric X → Radius → Subset (X × X)`.
- [`metric_ball`](../../Mathematics/Topology/Metrics.v#L106) has type `∏ X : Type, Pseudometric X → X → Radius → Subset X`.
- [`ball_center`](../../Mathematics/Topology/Metrics.v#L108) has type `∏ (X : Type) (d : Pseudometric X) (x : X) (r : Radius), metric_ball d x r x`.
- [`ball_symmetry`](../../Mathematics/Topology/Metrics.v#L111) has type `∏ (X : Type) (d : Pseudometric X) (r : Radius) (x y : X), metric_ball d x r y → metric_ball d y r x`.
- [`ball_inside`](../../Mathematics/Topology/Metrics.v#L114) has type `∏ (X : Type) (d : Pseudometric X) (x y : X) (r : Radius) (p : metric_ball d x r y), (metric_ball d y (remaining_radius p) ⊆ metric_ball d x r)%subset`.
- [`contains_ball`](../../Mathematics/Topology/Metrics.v#L122) has type `∏ X : Type, Pseudometric X → X → Subset X → HProp`.
- [`metric_topology`](../../Mathematics/Topology/Metrics.v#L145) has type `∏ X : Type, Pseudometric X → Topology X`.
- [`metric_open`](../../Mathematics/Topology/Metrics.v#L148) has type `∏ (X : Type) (d : Pseudometric X) (U : Subset X), Topology.is_open (metric_topology d) U ↔ (∏ x : X, U x → contains_ball d x U)`.
- [`metric_ball_open`](../../Mathematics/Topology/Metrics.v#L151) has type `∏ (X : Type) (d : Pseudometric X) (x : X) (r : Radius), Topology.is_open (metric_topology d) (metric_ball d x r)`.
- [`metric_neighborhood`](../../Mathematics/Topology/Metrics.v#L156) has type `∏ (X : Type) (d : Pseudometric X) (x : X) (U : Subset X), neighborhood (metric_topology d) x U ↔ contains_ball d x U`.
- [`metric_ball_base`](../../Mathematics/Topology/Metrics.v#L166) has type `∏ (X : Type) (d : Pseudometric X) (x : X), is_neighborhood_base (metric_topology d) x (metric_ball d x)`.
- [`metric_uniformity`](../../Mathematics/Topology/Metrics.v#L181) has type `∏ X : Type, Pseudometric X → Uniformity X`.
- [`metric_entourage`](../../Mathematics/Topology/Metrics.v#L206) has type `∏ (X : Type) (d : Pseudometric X) (r : Radius), Uniformity.entourage (metric_uniformity d) (metric_relation d r)`.
- [`metric_uniform_topology`](../../Mathematics/Topology/Metrics.v#L209) has type `∏ (X : Type) (d : Pseudometric X), metric_topology d = uniform_topology (metric_uniformity d)`.
- [`is_metrizable`](../../Mathematics/Topology/Metrics.v#L221) has type `∏ X : Type, Topology X → HProp`.
- [`metric_separated`](../../Mathematics/Topology/Metrics.v#L224) has type `∏ (X : Type) (d : Metric X), uniform_separated (metric_uniformity d)`.
- [`metric_carrier_set`](../../Mathematics/Topology/Metrics.v#L235) has type `∏ X : Type, Metric X → is_set X`.
- [`metric_hausdorff`](../../Mathematics/Topology/Metrics.v#L239) has type `∏ (X : Type) (d : Metric X), hausdorff (metric_topology d)`.
- [`underlying_space`](../../Mathematics/Topology/Metrics.v#L248) has type `MetricSpace → TopologicalSpace`.

**Pseudometric** uses [`Pseudometric.literal`](../../Mathematics/Topology/Metrics.v#L80) for named construction.

- Type, projections and parent views include [`Pseudometric.Pseudometric`](../../Mathematics/Topology/Metrics.v#L80), [`Pseudometric.distance`](../../Mathematics/Topology/Metrics.v#L81), [`Pseudometric.nonnegative`](../../Mathematics/Topology/Metrics.v#L82), [`Pseudometric.diagonal`](../../Mathematics/Topology/Metrics.v#L83), [`Pseudometric.symmetric`](../../Mathematics/Topology/Metrics.v#L84), [`Pseudometric.triangle`](../../Mathematics/Topology/Metrics.v#L85).
- Predicates and completions include [`Pseudometric.distance_pred`](../../Mathematics/Topology/Metrics.v#L80), [`Pseudometric.nonnegative_pred`](../../Mathematics/Topology/Metrics.v#L80), [`Pseudometric.diagonal_pred`](../../Mathematics/Topology/Metrics.v#L80), [`Pseudometric.symmetric_pred`](../../Mathematics/Topology/Metrics.v#L80), [`Pseudometric.pred`](../../Mathematics/Topology/Metrics.v#L80).
- Constructor and eliminators include [`Pseudometric.Pseudometric_rect`](../../Mathematics/Topology/Metrics.v#L80), [`Pseudometric.Pseudometric_ind`](../../Mathematics/Topology/Metrics.v#L80), [`Pseudometric.Pseudometric_rec`](../../Mathematics/Topology/Metrics.v#L80), [`Pseudometric.Pseudometric_sind`](../../Mathematics/Topology/Metrics.v#L80), [`Pseudometric.Build_Pseudometric`](../../Mathematics/Topology/Metrics.v#L80).

Parsing aliases include [`distance`](../../Mathematics/Topology/Metrics.v#L92).

**Metric** uses [`Metric.literal`](../../Mathematics/Topology/Metrics.v#L94) for named construction.

- Type, projections and parent views include [`Metric.Metric`](../../Mathematics/Topology/Metrics.v#L94), [`Metric.distance`](../../Mathematics/Topology/Metrics.v#L95), [`Metric.nonnegative`](../../Mathematics/Topology/Metrics.v#L95), [`Metric.diagonal`](../../Mathematics/Topology/Metrics.v#L95), [`Metric.symmetric`](../../Mathematics/Topology/Metrics.v#L95), [`Metric.triangle`](../../Mathematics/Topology/Metrics.v#L95), [`Metric.separated`](../../Mathematics/Topology/Metrics.v#L96).
- Predicates and completions include [`Metric.distance_pred`](../../Mathematics/Topology/Metrics.v#L94), [`Metric.nonnegative_pred`](../../Mathematics/Topology/Metrics.v#L94), [`Metric.diagonal_pred`](../../Mathematics/Topology/Metrics.v#L94), [`Metric.symmetric_pred`](../../Mathematics/Topology/Metrics.v#L94), [`Metric.triangle_pred`](../../Mathematics/Topology/Metrics.v#L94), [`Metric.pred`](../../Mathematics/Topology/Metrics.v#L94).
- Constructor and eliminators include [`Metric.Metric_rect`](../../Mathematics/Topology/Metrics.v#L94), [`Metric.Metric_ind`](../../Mathematics/Topology/Metrics.v#L94), [`Metric.Metric_rec`](../../Mathematics/Topology/Metrics.v#L94), [`Metric.Metric_sind`](../../Mathematics/Topology/Metrics.v#L94), [`Metric.Build_Metric`](../../Mathematics/Topology/Metrics.v#L94).

**MetricStructure** uses [`MetricStructure.literal`](../../Mathematics/Topology/Metrics.v#L94) for named construction.

- Type, projections and parent views include [`MetricStructure.separated`](../../Mathematics/Topology/Metrics.v#L96), [`MetricStructure.MetricStructure`](../../Mathematics/Topology/Metrics.v#L94).
- Predicates and completions include [`MetricStructure.pred`](../../Mathematics/Topology/Metrics.v#L94).
- Constructor and eliminators include [`MetricStructure.Build_MetricStructure`](../../Mathematics/Topology/Metrics.v#L94), [`MetricStructure.MetricStructure_rect`](../../Mathematics/Topology/Metrics.v#L94), [`MetricStructure.MetricStructure_ind`](../../Mathematics/Topology/Metrics.v#L94), [`MetricStructure.MetricStructure_rec`](../../Mathematics/Topology/Metrics.v#L94), [`MetricStructure.MetricStructure_sind`](../../Mathematics/Topology/Metrics.v#L94).

**MetricSpace** uses [`MetricSpace.literal`](../../Mathematics/Topology/Metrics.v#L243) for named construction.

- Type, projections and parent views include [`MetricSpace.MetricSpace`](../../Mathematics/Topology/Metrics.v#L243), [`MetricSpace.carrier`](../../Mathematics/Topology/Metrics.v#L244), [`MetricSpace.metric`](../../Mathematics/Topology/Metrics.v#L245).
- Predicates and completions include [`MetricSpace.carrier_pred`](../../Mathematics/Topology/Metrics.v#L243), [`MetricSpace.pred`](../../Mathematics/Topology/Metrics.v#L243).
- Constructor and eliminators include [`MetricSpace.MetricSpace_rect`](../../Mathematics/Topology/Metrics.v#L243), [`MetricSpace.MetricSpace_ind`](../../Mathematics/Topology/Metrics.v#L243), [`MetricSpace.MetricSpace_rec`](../../Mathematics/Topology/Metrics.v#L243), [`MetricSpace.MetricSpace_sind`](../../Mathematics/Topology/Metrics.v#L243), [`MetricSpace.Build_MetricSpace`](../../Mathematics/Topology/Metrics.v#L243).

### MetricConvergence

[MetricConvergence.v](../../Mathematics/Topology/MetricConvergence.v) · [Chapter 11](metrics.md)

- [`controls_at`](../../Mathematics/Topology/MetricConvergence.v#L16) has type `∏ X Y : Type, Pseudometric X → Pseudometric Y → (X → Y) → X → Radius → Radius → HProp`.
- [`metric_continuous_at`](../../Mathematics/Topology/MetricConvergence.v#L19) has type `∏ X Y : Type, Pseudometric X → Pseudometric Y → (X → Y) → X → Type`.
- [`metric_continuity_at`](../../Mathematics/Topology/MetricConvergence.v#L22) has type `∏ (X Y : Type) (d : Pseudometric X) (e : Pseudometric Y) (f : X → Y) (x : X), continuous_at (metric_topology d) (metric_topology e) f x ↔ metric_continuous_at d e f x`.
- [`metric_continuity`](../../Mathematics/Topology/MetricConvergence.v#L33) has type `∏ (X Y : Type) (d : Pseudometric X) (e : Pseudometric Y) (f : X → Y), continuous (metric_topology d) (metric_topology e) f ↔ (∏ x : X, metric_continuous_at d e f x)`.
- [`metric_uniformly_continuous`](../../Mathematics/Topology/MetricConvergence.v#L37) has type `∏ X Y : Type, Pseudometric X → Pseudometric Y → (X → Y) → Type`.
- [`metric_uniform_continuity`](../../Mathematics/Topology/MetricConvergence.v#L40) has type `∏ (X Y : Type) (d : Pseudometric X) (e : Pseudometric Y) (f : X → Y), uniformly_continuous (metric_uniformity d) (metric_uniformity e) f ↔ metric_uniformly_continuous d e f`.
- [`modulus_at`](../../Mathematics/Topology/MetricConvergence.v#L52) has type `∏ X Y : Type, Pseudometric X → Pseudometric Y → (X → Y) → X → Type`.
- [`uniform_modulus`](../../Mathematics/Topology/MetricConvergence.v#L53) has type `∏ X Y : Type, Pseudometric X → Pseudometric Y → (X → Y) → Type`.
- [`continuous_with_modulus`](../../Mathematics/Topology/MetricConvergence.v#L55) has type `∏ (X Y : Type) (d : Pseudometric X) (e : Pseudometric Y) (f : X → Y), (∏ x : X, modulus_at d e f x) → continuous (metric_topology d) (metric_topology e) f`.
- [`specialize_modulus`](../../Mathematics/Topology/MetricConvergence.v#L61) has type `∏ (X Y : Type) (d : Pseudometric X) (e : Pseudometric Y) (f : X → Y), uniform_modulus d e f → ∏ x : X, modulus_at d e f x`.
- [`uniform_with_modulus`](../../Mathematics/Topology/MetricConvergence.v#L64) has type `∏ (X Y : Type) (d : Pseudometric X) (e : Pseudometric Y) (f : X → Y), uniform_modulus d e f → uniformly_continuous (metric_uniformity d) (metric_uniformity e) f`.
- [`compose_moduli`](../../Mathematics/Topology/MetricConvergence.v#L75) has type `∏ (X Y Z : Type) (d : Pseudometric X) (e : Pseudometric Y) (h : Pseudometric Z) (f : X → Y) (g : Y → Z), uniform_modulus d e f → uniform_modulus e h g → uniform_modulus d h (g ∘ f)`.
- [`metric_filter_limit`](../../Mathematics/Topology/MetricConvergence.v#L86) has type `∏ (X : Type) (d : Pseudometric X) (F : Filter X) (x : X), filter_limit (metric_topology d) F x ↔ (∏ r : Radius, Filter.member F (metric_ball d x r))`.
- [`metric_limit`](../../Mathematics/Topology/MetricConvergence.v#L96) has type `∏ X : Type, Pseudometric X → ∏ J : Type, Direction J → (J → X) → X → Type`.
- [`metric_net_limit`](../../Mathematics/Topology/MetricConvergence.v#L99) has type `∏ (X : Type) (d : Pseudometric X) (J : Type) (I : Direction J) (p : J → X) (x : X), net_limit (metric_topology d) I p x ↔ metric_limit d I p x`.
- [`metric_sequence_limit`](../../Mathematics/Topology/MetricConvergence.v#L102) has type `∏ (X : Type) (d : Pseudometric X) (p : ℕ → X) (x : X), sequence_limit (metric_topology d) p x ↔ metric_limit d sequence_direction p x`.
- [`metric_cauchy`](../../Mathematics/Topology/MetricConvergence.v#L106) has type `∏ X : Type, Pseudometric X → ∏ J : Type, Direction J → (J → X) → Type`.
- [`metric_cauchy_iff`](../../Mathematics/Topology/MetricConvergence.v#L110) has type `∏ (X : Type) (d : Pseudometric X) (J : Type) (I : Direction J) (p : J → X), cauchy_net (metric_uniformity d) I p ↔ metric_cauchy d I p`.
- [`metric_complete`](../../Mathematics/Topology/MetricConvergence.v#L126) has type `∏ X : Type, Pseudometric X → Type`.
- [`complete_metric_sequences`](../../Mathematics/Topology/MetricConvergence.v#L129) has type `∏ (X : Type) (d : Pseudometric X), complete (metric_uniformity d) → metric_complete d`.
- [`metric_complete_nets`](../../Mathematics/Topology/MetricConvergence.v#L140) has type `∏ (X : Type) (d : Pseudometric X), complete (metric_uniformity d) ↔ (∏ (J : Type) (I : Direction J) (p : J → X), metric_cauchy d I p → exists_merely (metric_limit d I p))`.
- [`metric_rate`](../../Mathematics/Topology/MetricConvergence.v#L161) has type `∏ X : Type, Pseudometric X → (ℕ → X) → X → Type`.
- [`sequence_limit_with_rate`](../../Mathematics/Topology/MetricConvergence.v#L164) has type `∏ (X : Type) (d : Pseudometric X) (p : ℕ → X) (x : X), metric_rate d p x → sequence_limit (metric_topology d) p x`.
- [`map_metric_rate`](../../Mathematics/Topology/MetricConvergence.v#L172) has type `∏ (X Y : Type) (d : Pseudometric X) (e : Pseudometric Y) (f : X → Y) (p : ℕ → X) (x : X), modulus_at d e f x → metric_rate d p x → metric_rate e (f ∘ p) (f x)`.
- [`identity_modulus`](../../Mathematics/Topology/MetricConvergence.v#L180) has type `∏ (X : Type) (d : Pseudometric X), uniform_modulus d d (id X)`.
- [`isometry`](../../Mathematics/Topology/MetricConvergence.v#L183) has type `∏ X Y : Type, Pseudometric X → Pseudometric Y → (X → Y) → Type`.
- [`isometry_modulus`](../../Mathematics/Topology/MetricConvergence.v#L186) has type `∏ (X Y : Type) (d : Pseudometric X) (e : Pseudometric Y) (f : X → Y), isometry d e f → uniform_modulus d e f`.
- [`isometry_continuous`](../../Mathematics/Topology/MetricConvergence.v#L193) has type `∏ (X Y : Type) (d : Pseudometric X) (e : Pseudometric Y) (f : X → Y), isometry d e f → continuous (metric_topology d) (metric_topology e) f`.
- [`isometry_homeomorphism`](../../Mathematics/Topology/MetricConvergence.v#L197) has type `∏ (X Y : Type) (d : Pseudometric X) (e : Pseudometric Y) (f : X ≃ Y), isometry d e f → Homeomorphism (metric_topology d) (metric_topology e)`.
- [`isometry_space_eq`](../../Mathematics/Topology/MetricConvergence.v#L207) has type `∏ (X Y : MetricSpace) (f : MetricSpace.carrier X ≃ MetricSpace.carrier Y), isometry (MetricSpace.metric X) (MetricSpace.metric Y) f → underlying_space X = underlying_space Y`.

### MetricSubspaces

[MetricSubspaces.v](../../Mathematics/Topology/MetricSubspaces.v) · [Chapter 11](metrics.md)

- [`subspace_metric`](../../Mathematics/Topology/MetricSubspaces.v#L17) has type `∏ X : Type, Metric X → ∏ A : Subset X, Metric (∑ x : X, A x)`.
- [`subspace_isometry`](../../Mathematics/Topology/MetricSubspaces.v#L30) has type `∏ (X : Type) (d : Metric X) (A : Subset X), isometry (subspace_metric d A) d Sig.pr1`.
- [`metric_subspace`](../../Mathematics/Topology/MetricSubspaces.v#L33) has type `∏ (X : Type) (d : Metric X) (A : Subset X), metric_topology (subspace_metric d A) = subspace (metric_topology d) A`.
- [`closed_metric_complete`](../../Mathematics/Topology/MetricSubspaces.v#L43) has type `∏ (X : Type) (d : Metric X) (A : Subset X), metric_complete d → closed (metric_topology d) A → metric_complete (subspace_metric d A)`.
- [`discrete_distance`](../../Mathematics/Topology/MetricSubspaces.v#L62) has type `∏ X : Type, equality_decision X → X → X → RealRing.ring`.
- [`discrete_metric`](../../Mathematics/Topology/MetricSubspaces.v#L77) has type `∏ X : Type, equality_decision X → Metric X`.
- [`discrete_metric_topology`](../../Mathematics/Topology/MetricSubspaces.v#L103) has type `∏ (X : Type) (dec : equality_decision X), metric_topology (discrete_metric dec) = discrete X`.
- [`discrete_metric_complete`](../../Mathematics/Topology/MetricSubspaces.v#L113) has type `∏ (X : Type) (dec : equality_decision X), complete (metric_uniformity (discrete_metric dec))`.

### MetricSequences

[MetricSequences.v](../../Mathematics/Topology/MetricSequences.v) · [Chapter 11](metrics.md)

- [`dyadic`](../../Mathematics/Topology/MetricSequences.v#L28) has type `ℕ → RationalScale.Q`.
- [`dyadic_positive`](../../Mathematics/Topology/MetricSequences.v#L29) has type `∏ n : ℕ, RationalScale.lt Ground.zero (dyadic n)`.
- [`dyadic_small`](../../Mathematics/Topology/MetricSequences.v#L30) has type `∏ q : RationalScale.Q, RationalScale.lt Ground.zero q → exists_merely (λ n : ℕ ↦ RationalScale.lt (dyadic n) q)`.
- [`dyadic_decrease`](../../Mathematics/Topology/MetricSequences.v#L32) has type `∏ n : ℕ, RationalScale.lt (dyadic (Nat.succ n)) (dyadic n)`.
- [`rational_radius`](../../Mathematics/Topology/MetricSequences.v#L38) has type `∏ q : RationalScale.Q, RationalScale.lt Ground.zero q → Radius`.
- [`dyadic_radius`](../../Mathematics/Topology/MetricSequences.v#L42) has type `ℕ → Radius`.
- [`dyadic_refinement`](../../Mathematics/Topology/MetricSequences.v#L44) has type `∏ r : Radius, exists_merely (λ n : ℕ ↦ ((dyadic_radius n).1 < r.1)%metric)`.
- [`dyadic_base`](../../Mathematics/Topology/MetricSequences.v#L56) has type `∏ (X : Type) (d : Pseudometric X) (x : X), is_neighborhood_base (metric_topology d) x (metric_ball d x ∘ dyadic_radius)`.
- [`metric_first_countable`](../../Mathematics/Topology/MetricSequences.v#L68) has type `∏ (X : Type) (d : Pseudometric X), first_countable (metric_topology d)`.
- [`dyadic_tail`](../../Mathematics/Topology/MetricSequences.v#L71) has type `∏ r : Radius, exists_merely (λ i : ℕ ↦ ∏ j : ℕ, Direction.le sequence_direction i j → ((dyadic_radius j).1 < r.1)%metric)`.
- [`metric_samples`](../../Mathematics/Topology/MetricSequences.v#L92) has type `∏ X : Type, Pseudometric X → Filter X → (ℕ → X) → Type`.
- [`samples_cauchy`](../../Mathematics/Topology/MetricSequences.v#L95) has type `∏ (X : Type) (d : Pseudometric X) (F : Filter X) (p : ℕ → X), metric_samples d F p → metric_cauchy d sequence_direction p`.
- [`samples_limit`](../../Mathematics/Topology/MetricSequences.v#L107) has type `∏ (X : Type) (d : Pseudometric X) (F : Filter X) (p : ℕ → X), metric_samples d F p → ∏ x : X, metric_limit d sequence_direction p x → filter_limit (metric_topology d) F x`.
- [`metric_completeness`](../../Mathematics/Topology/MetricSequences.v#L121) has type `∏ (X : Type) (d : Pseudometric X), complete (metric_uniformity d) ↔ metric_complete d × (∏ F : Filter X, cauchy (metric_uniformity d) F → exists_merely (metric_samples d F))`.

### RealMetric

[RealMetric.v](../../Mathematics/Topology/RealMetric.v) · [Chapter 11](metrics.md)

- [`RealDistance.absolute`](../../Mathematics/Topology/RealMetric.v#L19) has type `Dedekind.Real.Real → Dedekind.Real.Real`.
- [`RealDistance.nonnegative`](../../Mathematics/Topology/RealMetric.v#L26) has type `∏ x : Dedekind.Real.Real, (CommutativeRing.zero RealRing.ring ≤ RealDistance.absolute x)%metric`.
- [`RealDistance.above`](../../Mathematics/Topology/RealMetric.v#L29) has type `∏ x : Dedekind.Real.Real, (x ≤ RealDistance.absolute x)%metric`.
- [`RealDistance.positive_branch`](../../Mathematics/Topology/RealMetric.v#L32) has type `∏ x : Dedekind.Real.Real, Dedekind.le (CommutativeRing.zero RealRing.ring) x → RealDistance.absolute x = x`.
- [`RealDistance.opposite`](../../Mathematics/Topology/RealMetric.v#L35) has type `∏ x : Dedekind.Real.Real, RealDistance.absolute (CommutativeRing.neg RealRing.ring x) = RealDistance.absolute x`.
- [`RealDistance.zero`](../../Mathematics/Topology/RealMetric.v#L43) has type `RealDistance.absolute (CommutativeRing.zero RealRing.ring) = CommutativeRing.zero RealRing.ring`.
- [`RealDistance.definite`](../../Mathematics/Topology/RealMetric.v#L45) has type `∏ x : Dedekind.Real.Real, RealDistance.absolute x = CommutativeRing.zero RealRing.ring → x = CommutativeRing.zero RealRing.ring`.
- [`RealDistance.triangle`](../../Mathematics/Topology/RealMetric.v#L48) has type `∏ x y : Dedekind.Real.Real, (RealDistance.absolute (x + y) ≤ RealDistance.absolute x + RealDistance.absolute y)%metric`.
- [`RealDistance.bounded`](../../Mathematics/Topology/RealMetric.v#L59) has type `∏ a b : Dedekind.Real.Real, (RealDistance.absolute a ≤ b)%metric ↔ (a ≤ b)%metric × (CommutativeRing.neg RealRing.ring a ≤ b)%metric`.
- [`real_metric`](../../Mathematics/Topology/RealMetric.v#L88) has type `Metric Dedekind.Real.Real`.
- [`real_distance`](../../Mathematics/Topology/RealMetric.v#L89) has type `Dedekind.Real.Real → Dedekind.Real.Real → Dedekind.Real.Real`.

### RealMetricLimits

[RealMetricLimits.v](../../Mathematics/Topology/RealMetricLimits.v) · [Chapter 11](metrics.md)

- [`error_size`](../../Mathematics/Topology/RealMetricLimits.v#L17) has type `RationalScale.E → RationalScale.Q`.
- [`error_radius`](../../Mathematics/Topology/RealMetricLimits.v#L25) has type `RationalScale.E → Radius`.
- [`error_refinement`](../../Mathematics/Topology/RealMetricLimits.v#L29) has type `∏ r : Radius, exists_merely (λ e : RationalScale.E ↦ ((error_radius e).1 < r.1)%metric)`.
- [`real_within`](../../Mathematics/Topology/RealMetricLimits.v#L76) has type `∏ (e : RationalScale.E) (x y : Dedekind.Real.Real), Completeness.RealLimits.within e x y ↔ (Order.difference x y ≤ (error_radius e).1)%metric`.
- [`real_distance_bound`](../../Mathematics/Topology/RealMetricLimits.v#L105) has type `∏ (e : RationalScale.E) (x y : Dedekind.Real.Real), Completeness.RealLimits.close_at e x y ↔ (real_distance x y ≤ (error_radius e).1)%metric`.
- [`real_metric_cauchy`](../../Mathematics/Topology/RealMetricLimits.v#L160) has type `∏ p : ℕ → Dedekind.Real.Real, metric_cauchy real_metric sequence_direction p ↔ Completeness.RealLimits.cauchy p`.
- [`real_metric_limit`](../../Mathematics/Topology/RealMetricLimits.v#L164) has type `∏ (p : ℕ → Dedekind.Real.Real) (x : Dedekind.Real.Real), metric_limit real_metric sequence_direction p x ↔ Completeness.RealLimits.converges p x`.
- [`real_sequence_limit`](../../Mathematics/Topology/RealMetricLimits.v#L168) has type `∏ (p : ℕ → Dedekind.Real.Real) (x : Dedekind.Real.Real), sequence_limit (metric_topology real_metric) p x ↔ Completeness.RealLimits.converges p x`.
- [`real_metric_complete`](../../Mathematics/Topology/RealMetricLimits.v#L172) has type `metric_complete real_metric`.
- [`real_metric_error`](../../Mathematics/Topology/RealMetricLimits.v#L176) has type `∏ (p : ℕ → Dedekind.Real.Real) (c : Completeness.RealLimits.cauchy p) (e : RationalScale.E) (n : ℕ), Completeness.RealLimits.tail p e n → ∏ i : ℕ, (n ≤ i)%nat → (real_distance (p i) (Completeness.RealLimits.limit p c) ≤ (error_radius e).1)%metric`.
