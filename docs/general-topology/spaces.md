# 1. Subsets, opens and bases

[Guide](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology.md) · [Next chapter](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/operators.md) · [Index](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/declarations.md)

## Membership before equality

An element of `Subset X` is a function $X\to\mathsf{HProp}$. For `A : Subset X` the expression `A x` can be used as a type. Its terms are all equal. The type of the elements of $A$ is $\sum_{x:X}A(x)$. Projection to the first coordinate includes this type in $X$. For a set $X$, `subset_points_set` proves that this total space is again a set.

```rocq
From HoTTM.Mathematics Require Import GeneralTopology.
Local Open Scope subset_scope.

Example meet_twice {X} (A : Subset X) : A ∩ A = A :=
  subset_ext (A ∩ A) A (λ x w ↦ w.1) (λ x a ↦ (a,a)).

Example pull_meet {X Y} (f : X → Y) (A B : Subset Y) :
  preimage f (A ∩ B) = preimage f A ∩ preimage f B := refl _.
```

Both statements are equalities of predicates. The second pair of expressions unfolds to the same function. The first proof has to turn implications into an equality. `subset_ext` does this by propositional and function extensionality.

Intersection supplies a pair. Union supplies a truncated sum because the same point can lie on both sides. Similarly `indexed_union B x` merely asserts that some `B i` contains `x`. Use `union_intro` to insert a witness and `union_least` to establish an inclusion. `indexed_intersection B x` is a function taking an index to a membership proof. The direct image uses the truncated fiber of the restriction of the map to $A$. The adjunction `image_preimage` turns $f[A]\subseteq B$ into $A\subseteq f^{-1}[B]$ and back. Its backward implication avoids choosing a preimage.

## A topology with a distinguished point

Fix $p:X$. Declare $U$ open when every witness that it contains a point gives a witness that it contains $p$. In particular the empty set qualifies. If $x\in U$ lies in some such open $V\subseteq U$, then $p\in V$ and hence $p\in U$. That observation is the local axiom of a topology.

```rocq
Definition particular {X : Type} (p : X) : Topology X.
Proof.
  refine 'Topology.literal {|
    is_open := λ U ↦ forall_hprop (λ x ↦ forall_hprop (λ _ : U x ↦ U p));
    open_full := λ x a ↦ One.pt;
    open_meet := λ U V u v x a ↦ (u x a.1,v x a.2);
    open_local := _ |}.
  intros U h x a.
  refine '(local_rec (U p) _ (h x a)).
  intros V v b s. exact (s p (v x b)).
Defined.

Example particular_open {X} (p : X) (U : Subset X) (a : U p) :
  is_open (particular p) U := λ x b ↦ a.

Definition marked_space {X} (s : is_set X) (p : X) : TopologicalSpace :=
  TopologicalSpace.literal {|
    carrier := X;
    carrier_set := s;
    topology := particular p |}.

Definition one_point_example : TopologicalSpace :=
  marked_space (prop_is_set (HProp.witness unit_prop)) One.pt.
```

The fields of `Topology` are the predicate `is_open`, evidence for the whole space, closure under binary intersection and the local axiom. For the last field `local_member O U x` means that some $V$ in the family $O$ contains $x$ and lies in $U$. Its elimination rule `local_rec` asks for a proposition as target. Above, that proposition is `U p`. There is no function selecting a neighborhood at every point.

Open families satisfying the usual union axiom can be entered through `topology_of_open_family`. The local formulation accepts every cover for which the result is represented by the given subset. It avoids a global size bound on all covers. `open_empty`, `open_join` and `open_union` recover the expected instances. The closed-family constructor is in [Chapter 2](https://github.com/hbshim/HoTTM/blob/main/docs/general-topology/operators.md).

## Three topologies on one carrier

```rocq
Example comparison {X} (p : X) :
  coarser (indiscrete X) (particular p) × coarser (particular p) (discrete X) :=
  (indiscrete_coarsest _,discrete_finest _).

Example singleton_space (T : Topology One) : T = discrete One.
Proof.
  apply topology_ext.
  - exact (discrete_finest T).
  - intros U u. apply (open_local T). intros x a.
    refine '(local_intro (U := U) (open_full T) One.pt _).
    intros y b. exact (transport (λ z ↦ HProp.carrier (U z))
      (HProp.witness unit_prop x y) a).
Defined.
```

`coarser T S` means that every $T$-open is $S$-open. The indiscrete topology takes openness to mean $U(x)\Rightarrow U(y)$ for any two points. The classical description as either empty or full is `indiscrete_classification`. On a singleton an arbitrary proposition gives a constant open predicate. Deciding which of these two subsets it equals decides that proposition. This is the precise reason for `indiscrete_singleton_implies_lem`. The equality of topologies just proved requires no such decision.

## Generating a topology

For a basis $B:J\to\mathcal P(X)$ one needs a cover and a pointwise refinement of binary intersections. The latter asks for a basic neighborhood at a specified point, so it also handles empty intersections. A subbasis needs neither datum. Its formal finite intersections include the empty intersection.

```rocq
Section Generators.
  Context {X J : Type} (B : J → Subset X).
  Definition generated := generated_topology B.

  Example basic_pair (i j : J) : is_open generated (B i ∩ B j) :=
    open_meet generated (generator_open B i) (generator_open B j).

  Example finite_test (i j : J) :
    finite_meet B (meet_pair (meet_generator i) (meet_generator j)) =
    B i ∩ B j := refl _.

  Context (cover_B : ∏ x, exists_merely (λ i ↦ B i x))
    (refine_B : ∏ i j x, B i x → B j x → basic_neighborhood B x (B i ∩ B j)).
  Definition from_basis := basis_topology B cover_B refine_B.

  Example basis_is_enough : from_basis = generated.
  Proof.
    pose (b := basis_generated B cover_B refine_B).
    apply topology_ext.
    - intros U u. apply (open_local generated). intros x a.
      refine '(PropTrunc_rec prop_trunc_is_prop _ ((b U).1 u x a)).
      intros [i [v s]]. exact (local_intro (generator_open B i) v s).
    - exact (generated_least from_basis B (basis_member_open b)).
  Defined.
End Generators.
```

`FiniteMeet J` is a tree with constructors `meet_unit`, `meet_generator` and `meet_pair`. Its eliminator is useful when a proof must combine finitely many local witnesses. No order, list of distinct indices or cardinality bound is required. `generated_least` characterizes the result among topologies containing the generators. For an existing topology `is_basis T B` identifies its opens with the pointwise basic-open criterion. `basis_neighborhood` gives the local form.

[Subsets](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Subsets.v) · [Topology and bundled spaces](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Spaces.v) · [Bases](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Bases.v) · [Neighborhood systems](https://github.com/hbshim/HoTTM/blob/585cc63b23030745b73e4e009c343cc60e482c53/Mathematics/Topology/Neighborhoods.v)
