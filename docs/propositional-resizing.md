# Propositional resizing

Import [PropositionalResizing](../Mathematics/PropositionalResizing.v) explicitly.
For a proposition `P : Prop@{u}`, a decision gives either a witness
`p : P` or a refutation `n : P → Zero@{0}`. In the first case the
representative is `One@{0}`. Send everything to its point and send the
point back to `p`. In the second case the representative is `Zero@{0}`.
Use `n` and empty elimination. Both composites are identities up to
equality because both carriers are propositions.

`decision_value` and `decision_iff` take that decision as an argument.
`truth_value` supplies it using [propositional excluded middle](../Foundation/Logic.v).
`small_prop` decodes the resulting bit as a bundle at level 0.
`small_prop_equiv P` identifies the carriers by an equivalence. The
representative of a decided proposition computes by case analysis. Even
on the unit proposition, the axiom `lem` supplies no constructor to reduce.

## The canonical lift

For `i <= j`, `lift_prop@{i j}` retains both fields. Repacking makes its
carrier projection compute on a variable input. `lift_prop_inclusion`
compares this map with cumulative inclusion by a path. For `j < h`,

```rocq
From HoTTM.Mathematics Require Import PropositionalResizing.
Section Example.
  Universes i j h k. Constraint i <= j, j < h, h < k.
  Context (P : Prop@{i}) (Q : Prop@{j}) (A : Type@{i}).
  Check propositional_resizing@{i j h}.
  Example lifted : HProp.carrier@{j} (propositional_resizing@{i j h} P) =
    HProp.carrier@{i} P := refl _.
  Example down_up : P = resize_prop@{j i h} (lift_prop@{i j} P) :=
    resize_unit@{i j h} P.
  Example up_down : lift_prop@{i j} (resize_prop@{j i h} Q) = Q :=
    resize_counit@{i j h} Q.
  Check predicate_classifier@{i j h k} A.
End Example.
```

The inverse first resizes to level 0, then lifts to `i`. The two laws
apply [extensionality for bundled propositions](../Foundation/Truncation.v)
to the carrier implications. In particular the unit uses the decision
made on the lifted proposition. It needs no comparison between choices
of `lem` at different levels. These paths make the canonical lift an
equivalence `Prop@{i} ≃ Prop@{j}`, including at equal levels.

## A small classifier

`prop_equiv_two@{u h}` takes `Prop@{u}` to `Two@{0}` for `u < h`. Its
inverse decodes and lifts. The unit uses resizing. The counit follows
by ruling out a witness of the empty type and a refutation of the unit type.
`prop_eq_two@{u h k}` gives equality of these types in `Type@{h}` by
univalence for `h < k`. Transport along this equality has the propositional
computation rule of univalence.

For `A : Type@{a}`, `predicate_classifier@{a u h k} A` gives
`(A → Prop@{u}) ≃ (A → Two@{0})`. The right side as a type of functions
lives at `a`. The equivalence lives at a common bound `h` with `a <= h`
and `u < h`. Function extensionality uses `h < k`. There is no required
ordering between `a` and `u`. Both maps compute pointwise on open functions.

## Assumptions and checks

| Declarations | Transitive assumptions |
| --- | --- |
| `lift_prop_inclusion`, `decision_iff` | None |
| `small_prop_equiv` | `lem` |
| `propositional_resizing`, `prop_equiv_two`, `predicate_classifier`, `prop_eq_two` | `lem`, `ua`, `ua_counit` |

The [fresh client](../Tests/Integration/Resizing.v) checks the bottom
level, equal and strictly ordered levels, the failed reverse order,
open computation and the assumptions. The constructive set reflection
and quotient still use their original implementation.
