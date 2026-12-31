(* Public exports and their judgmental computation rules. *)
From HoTTM Require Import Foundation.
Fail Require HoTTM.Equivalence.
Fail Require HoTTM.Logic.
(* The short names belong to the current libraries. The former file paths stay retired. *)
Fail Locate Library HoTTM.Foundation.EqSquare.
Fail Locate Library HoTTM.Foundation.EqCube.
Check HoTTM.Foundation.Equality.is_prop.
Fail Import Homotopy.
Fail Check Homotopy.happly.
Fail Check homotopy.
Fail Check HoTTM.Foundation.PointwiseEquality.PointwiseEquality.contraction.
Check HoTTM.Foundation.PointwiseEquality.PointwiseEquality.ContractibleType.pred.
Check @PointwiseEquality.unit.
Check @PtEq.unit.
Check @PtEq.counit.
Check @PtEq.inv.
Check @pt_eq.
Check @pointwise_equality.
Check (Logic.maps_from_empty_contractible : forall A : Type, ContractibleType).
Check (Logic.maps_to_unit_contractible : forall A : Type, ContractibleType).
Check (fun (A B : Type) (e : A ≃ B) =>
  refl (ua e) : ua e = HoTTM.Foundation.Equivalence.ua e).
Check (Equality.refl Logic.lem_eq_dne :
  Equality.eq Logic.lem_eq_dne (HoTTM.Foundation.Equivalence.ua Logic.lem_eq_dne_equiv)).

Module ExistingProducts.
  Import HoTTM.Foundation.Logic.
  Definition bundled_map {A B} (s : QuasiInvertibleMap A B) : A → B := QuasiInvertibleMap.map s.
  Example existing_inverse {A B} (f : A → B) (g : B → A) (h : unit f g) :
    PointwiseEquality.LeftInverse.unit f {| PointwiseEquality.LeftInverse.inverse := g; PointwiseEquality.LeftInverse.unit := h |} = h := refl _.
  Example proposition_witness (P : HProp) : is_prop (HProp.carrier P) := HProp.witness P.
  Example proposition_predicate (A : Type) : HProp.carrier_pred A = is_prop A := refl _.
  Example equality_of_sections {X : Type} {P : X → Type} (h : ∏ x, is_prop (P x)) (f g : ∏ x, P x) :
    prop_valued_pi_is_prop h f g = funext_equiv f g (λ x ↦ h x (f x) (g x)) := refl _.
End ExistingProducts.

Module TacticExports.
  Import HoTTM.Foundation.Logic.

  Ltac2 Check Equality.refl0.
  Ltac2 Check Equality.EqNotations.lhs0.
  Ltac2 Check Equality.EqNotations.rhs0.
  Ltac2 Check Equality.EqNotations.inverse0.
  Ltac2 Check Equality.cancel_concat0.
  Ltac2 Check Equality.simplify_concat0.
  Ltac2 Check PointwiseEquality.construct0.
  Ltac2 Check Equivalence.pathelim0.
  Ltac2 Check Logic.contradiction0.

  Example reverse_concat {A : Type} (a b c : A) (p : a = b) (q : b = c) : c = a.
  Proof. inverse. rhs b. exact q. exact p. Defined.

  Example cancel_right {A : Type} (x y z : A) (a b : x = y) (c : y = z)
    (h : a = b) : (a · c)%_eq = (b · c)%_eq.
  Proof. cancel_concat. exact h. Defined.

  Example from_empty (A : Type) (p : 0) : A.
  Proof. contradiction. exact p. Defined.

  Import HoTTM.Infra.TrocqBridge.
  Example classic_ua (A B : Type) (e : A ≃ B) : A = B.
  Proof. ua. exact e. Defined.
End TacticExports.
