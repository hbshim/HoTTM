From HoTTM.Mathematics.Analysis Require Import SquareRootTwo LocatorSearch.
Local Open Scope rational_scope.
Local Notation pos1 := (RationalOrder.intro (Fractions.integral 1%Z) One.pt).
Definition gap01 : (0 // 1) < (1 // 1) := pos1.
Definition gap12 : (1 // 1) < (2 // 1) := pos1.
Definition gap23 : (2 // 1) < (3 // 1) := pos1.
Example root_left : Locators.answer (SquareRootTwo.locator _ _ gap01) = 0%nat := refl _.
Example root_right : Locators.answer (SquareRootTwo.locator _ _ gap23) = 1%nat := refl _.
Example overlap : Locators.answer (SquareRootTwo.locator _ _ gap12) = 1%nat := refl _.
Example bound : SquareRootTwo.index RationalScale.unit = 1%nat := refl _.
Example rational_left : Locators.answer (Locators.rational_locator (3 // 2) _ _ gap12) = 0%nat := refl _.
Example rational_right : Locators.answer (Locators.rational_locator (1 // 1) _ _ gap12) = 1%nat := refl _.
Example over_rationals (q : ℚ) :
  RealComparison.compare (Cauchy.rational q) = Dedekind.rational q := RealComparison.rational q.
Example comparison : Cauchy.Real.Real ≃ Dedekind.Real.Real := LocatorSearch.comparison.
Example same_root : RealComparison.compare SquareRootTwo.cauchy = SquareRootTwo.dedekind :=
  SquareRootTwo.comparison.

(** Both overlap answers have proofs. The executable locator chooses the right. *)

Definition start : Dedekind.Real.lower SquareRootTwo.dedekind (1 // 1).
Proof.
  apply ptr. exists 2%nat.
  exact (RationalOrder.intro (Fraction.Build_Fraction 1%Z 4%Z One.pt) One.pt).
Defined.
Definition root_above_one := Locators.from_lower _ _ start.
Definition root_below_two : Dedekind.lt SquareRootTwo.dedekind (Dedekind.rational (2 // 1)).
Proof.
  apply Locators.from_upper. apply (Dedekind.upper_intro (r := SquareRootTwo.upper 1%nat)).
  - exact (RationalOrder.intro (Fraction.Build_Fraction 1%Z 2%Z One.pt) One.pt).
  - intro w. refine '(PropTrunc_rec (HProp.witness empty_prop) _ w). intros [n h].
    exact (SquareRootTwo.coherent n 1%nat h).
Defined.
Definition refined := LocatorSearch.refine_before _ SquareRootTwo.locator (1 // 1)
  RationalScale.unit start 2%nat (refl 1%nat).
Example refined_lower : RealComparison.Interval.lower refined = 5 // 4 := refl _.
Example refined_upper : RealComparison.Interval.upper refined = 112 // 64 := refl _.
Example refined_error :
    RealComparison.Interval.upper refined < RealComparison.Interval.lower refined + Rational.one :=
  RealComparison.Interval.thin refined.
