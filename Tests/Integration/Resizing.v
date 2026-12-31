From HoTTM.Mathematics Require Import PropositionalResizing.

Definition bottom@{h | 0 < h} := propositional_resizing@{0 0 h}.
Definition equal_levels@{i h | i < h} := propositional_resizing@{i i h}.
Definition higher@{i j h | i < j, j < h} := propositional_resizing@{i j h}.
Definition from_bottom@{j h | 0 < j, j < h} := propositional_resizing@{0 j h}.
Fail Definition reversed@{i j h | i < j, j < h} := propositional_resizing@{j i h}.

Section Classifier.
  Universes i j h k. Constraint 0 < i, i < j, j < h, h < k.
  Context (P : Prop@{i}) (Q : Prop@{j}) (A : Type@{i}).
  Example lift_open : HProp.carrier@{j} (propositional_resizing@{i j h} P) =
    HProp.carrier@{i} P := refl _.
  Example down_open : Equiv.inverse propositional_resizing@{i j h} Q =
    resize_prop@{j i h} Q := refl _.
  Example up_down : lift_prop@{i j} (resize_prop@{j i h} Q) = Q :=
    resize_counit@{i j h} Q.
  Example down_up : P = resize_prop@{j i h} (lift_prop@{i j} P) :=
    resize_unit@{i j h} P.
  Example forward (F : A → Prop@{j}) (x : A) :
    predicate_classifier@{i j h k} A F x = truth_value@{j h} (F x) := refl _.
  Example backward (f : A → Two@{0}) (x : A) :
    Equiv.inverse (predicate_classifier@{i j h k} A) f x =
      lift_prop@{0 j} (decode_prop (f x)) := refl _.
  Definition larger_domain := predicate_classifier@{j i h k}.
  Definition bottom_domain := predicate_classifier@{0 0 i j}.
  Check prop_eq_two@{j h k}.
  Check small_prop_equiv@{j h} Q.
  Fail Definition classical_reduction :
    truth_value@{0 i} unit_prop@{0} = Two.one@{0} := refl _.
End Classifier.

Example yes : decision_value (P := unit_prop@{0}) (Sum.inl One.pt) = Two.one@{0} := refl _.
Example no : decision_value (P := empty_prop@{0}) (Sum.inr (λ x ↦ x)) = Two.zero@{0} := refl _.
Example decode_yes : HProp.carrier (decode_prop Two.one) = One@{0} := refl _.
Example decode_no : HProp.carrier (decode_prop Two.zero) = Zero@{0} := refl _.

Print Assumptions lift_prop_inclusion.
Print Assumptions decision_iff.
Print Assumptions small_prop_equiv.
Print Assumptions propositional_resizing.
Print Assumptions prop_equiv_two.
Print Assumptions predicate_classifier.
Print Assumptions prop_eq_two.
Print Assumptions SetTrunc_rect.
