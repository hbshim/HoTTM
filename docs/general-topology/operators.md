# 2. Neighborhoods, interior and closure

[Previous chapter](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/spaces.md) · [Guide](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology.md) · [Next chapter](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/maps.md)

## Local descriptions

A neighborhood $N$ of $x$ contains an open $V$ with $x\in V$. The witness is truncated. `open_neighborhood` introduces it using an open set itself. `neighborhood_point` forgets everything except membership. `neighborhood_upward` and `neighborhood_meet` make neighborhoods a [filter](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/convergence.md).

One can start with a proposed family $N(x,U)$. Declare $U$ open when it is a neighborhood at every one of its points. The three filter laws suffice to construct a topology. To recover the proposed system one also uses membership, locality and a representative for the locus of points at which $U$ is a neighborhood. Here the locus is $U$ itself.

```rocq
From HoTTM.Mathematics.Topology Require Import Neighborhoods.
Local Open Scope subset_scope.

Definition point_test {X : Type} (x : X) (U : Subset X) := U x.

Definition point_topology (X : Type) : Topology X :=
  topology_of_neighborhoods (@point_test X)
    (λ x ↦ One.pt) (λ x U V s ↦ s x) (λ x U V a b ↦ (a,b)).

Example point_topology_is_discrete (X : Type) :
  point_topology X = discrete X.
Proof.
  apply topology_ext.
  - exact (discrete_finest _).
  - exact (λ U u x a ↦ a).
Defined.
```

For bases depending on a point use `topology_of_local_base`. The indices can vary with $x$. `local_base_recovered_with` exposes the representation data and `local_base_recovered` gives the classical version. `basis_iff_local_bases` connects these local tests to an ordinary basis. `open_local_base` and `closed_local_base` give tests using just the indicated neighborhoods.

## Two large predicates

Write $\mathcal O$ for the given family of opens and $\mathcal C$ for the closed subsets. Closed means that the complement is open. The primary definitions are
$$
x\in A^\circ \ \Longleftrightarrow\
\left\|\sum_{V\in\mathcal O}(x\in V)\times(V\subseteq A)\right\|,
\qquad
x\in\overline A \ \Longleftrightarrow\
\prod_{F\in\mathcal C} ((A\subseteq F)\to x\in F).
$$
The first expression is a neighborhood test. The second is an intersection. A term of the latter type is immediately usable against a closed superset.

```rocq
Section Calculus.
  Context {X : Type} (T : Topology X) (A : Subset X).

  Example evaluate_closed_test (F : Subset X) (d : closed T F) (s : A ⊆ F)
    (x : X) (p : closure T A x) : F x := p F d s.

  Example no_new_points_on_second_pass :
    closure T (closure T A) ⊆ closure T A :=
    λ x h F d s ↦ h F d (closure_least T d s).

  Example take_interior_twice :
    interior T (interior T A) = interior T A := interior_idempotent T A.

  Example boundary_fixed :
    closure T (boundary T A) = boundary T A := boundary_closed T A.
End Calculus.
```

For a second interior, every open $V\subseteq A$ also satisfies $V\subseteq A^\circ$. Thus the same witness works twice. For a second closure each test against $F$ extends by `closure_least`. This proof uses neither complements nor a decision on membership. `interior_greatest` and `closure_least` express the universal properties. `interior_fixed` tests openness on an input in the powerset. The forward direction for closed sets is `closure_of_closed`. Recovering an open exterior from failure of the large intersection test uses `exterior_of_not_closure`.

## Where size matters

In `Subset@{x p} X`, the type of points and the propositions used for membership have independent levels. Quantifying over all predicates with truth level $p$ ranges over a type containing `HProp` at that level. This type can live strictly above $p$. Truncating existence makes it a proposition while retaining its universe bound. The quantified implication defining closure has a similar issue. Both predicates can still be compared by inclusion and tested against further small open or closed subsets.

The expression `is_open T U` fixes the membership universe of `U`. Feeding the raw interior back into this particular slot is a stronger request. `InteriorOn T` packages a representative in that powerset together with a pointwise logical equivalence. Use `small_interior I` for its operation. A suitable small basis gives representatives via `interiors_from_basis`. Other sources are `interiors_from_small_neighborhoods`, explicit decisions and finally `classical_interiors`.

```rocq
Example open_representative {X} {T : Topology X}
  (I : InteriorOn T) (A : Subset X) :
  is_open T (small_interior I A) := interior_open I A.

Example compute_discrete {X} (A : Subset X) :
  small_interior (discrete_interiors X) A = A := refl _.

Example discrete_closure {X} (A : Subset X) (x : X) :
  closure (discrete X) A x ↔ A x :=
  (λ h ↦ h A One.pt (subset_refl A), λ a F d s ↦ s x a).

Example discrete_dual {X} (A : Subset X) (x : X) :
  negative_closure (discrete_interiors X) A x ↔ (¬ ¬ A x) :=
  (id _,id _).
```

The last two computations locate the logical issue. The complement of the interior of the complement returns a double negation in the discrete example. `closure_as_intersection` compares that small operation with the intersection formula. `closure_negative` gives the comparison at the predicate level. `closure_neighborhood` expresses the impossibility of a disjoint neighborhood, while `closure_meets` in [Filters](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Filters.v) supplies merely existing intersection points.

## Boundaries and operators

`boundary T A` is $\overline A\cap\overline{X\setminus A}$. Its fixed-point equation above remains meaningful when its membership universe grows. `boundary_local_base` tests each basic neighborhood on both sides. `closure_union_boundary`, `interior_diff_boundary` and `boundary_trichotomy` give the usual decompositions. `derived_set s T A` tests the closure after deleting the point under consideration. The sethood witness `s` makes the singleton proposition-valued.

Starting with an operation has a different purpose. `InteriorOperator` records an operation below the identity preserving finite meets and the whole set, with idempotence. The fixed points form `topology_of_interior`. `ClosureOperator` records the extensive, idempotent, finite-join and empty-set laws. `dual_interior` constructs its dual, and `closure_recovered` identifies the resulting small closure. These operators require endomorphisms of one powerset.

```rocq
Definition identity_interior (X : Type) : InteriorOperator X :=
  InteriorOperator.literal {|
    int_op := id (Subset X);
    int_below := subset_refl;
    int_idem := λ A ↦ refl _;
    int_meet := λ A B ↦ refl _;
    int_full := refl _ |}.

Example identity_opens {X} (U : Subset X) :
  is_open (topology_of_interior (identity_interior X)) U := subset_refl U.
```

`topology_of_closed_family` starts instead with the empty set, closure under binary unions and the closed-family intersection property. Use `closed_family_recovered` to compare the result with the original family. The [universe tests](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Tests/Integration/GeneralTopology.v) include an expected failure for an unrestricted small interior.

[Interior and closure](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Interior.v) · [Operators and boundary](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Operators.v) · [Neighborhood systems](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Neighborhoods.v)
