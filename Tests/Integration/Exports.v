(* Public exports and their judgmental computation rules. *)
Require HoTTM.Equivalence HoTTM.Foundation.Logic.
Fail Require HoTTM.Logic.
Check HoTTM.Foundation.Logic.isProp.
Fail Check HoTTM.Foundation.Homotopy.contraction.
Check (Logic.InitialMap : forall A : Type, Homotopy.Contr.Contr).
Check (Logic.TerminalMap : forall A : Type, Homotopy.Contr.Contr).
Check (fun (A B : Type) (e : HoTTM.Foundation.Equivalence.Equiv A B) =>
  Equality.refl (HoTTM.Equivalence.ua e) :
    Equality.eq (HoTTM.Equivalence.ua e) (HoTTM.Foundation.Equivalence.ua e)).
Check (Equality.refl Logic.lemEqDne :
  Equality.eq Logic.lemEqDne (HoTTM.Equivalence.ua Logic.lemEqDne_equiv)).

Module ExistingProducts.
  Import HoTTM.Foundation.Logic.
  Definition bundled_map {A B} (s : QuasiInvertibleMap A B) : A → B := QuasiInvertibleMap.map s.
  Example existing_inverse {A B} (f : A → B) (g : B → A) (h : unit f g) :
    Homotopy.islinv f {| Homotopy.linv := g; Homotopy.islinv := h |} = h := refl _.
  Example proposition_witness (P : hProp) : isProp (hProp.type P) := hProp.witness P.
  Example proposition_predicate (A : Type) : hProp.type_pred A = isProp A := refl _.
  Example equality_of_sections {X : Type} {P : X → Type} (h : ∏ x, isProp (P x)) (f g : ∏ x, P x) :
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
  Ltac2 Check Homotopy.construct0.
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
  Proof. ltac1:(ua). exact e. Defined.
End TacticExports.
