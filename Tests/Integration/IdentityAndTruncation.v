From HoTTM.Foundation Require Import Truncation.

Section Equality.
  Context {A : Type} (x y : A).
  Example fixed_end_computes (P : ∏ t, t = y → Type) (d : P y (refl y)) :
    eq_cod_based_rect y P d y (refl y) = d := refl _.
  Example translation_computes : eq_translation (refl x) (refl y) = refl (x = y) := refl _.
  Example inversion_map (p : x = y) : eq_inversion_equiv x y p = p⁻¹%_eq := refl _.
  Example inversion_back (p : y = x) : Equiv.inverse (eq_inversion_equiv x y) p = p⁻¹%_eq := refl _.
End Equality.

Example translation_action {A : Type} {a b c d : A} (l : a = b) (r : c = d) :
  idtoequiv (eq_translation l r) = eq_translation_equiv l r.
Proof.
  elim l using eq_rect. intro x. elim r using eq_rect. intro y. exact (refl _).
Defined.

Definition square_rect_levels@{u m |} := @EqualitySquare_rect@{u m}.
Definition square_boundary_level@{u |} := @EqualitySquare.of_boundary@{u}.
Definition square_map_levels@{i j k | i <= k, j <= k} := @EqualitySquare.map@{i j k}.
Definition square_product_levels@{i j k | i <= k, j <= k} := @EqualitySquare.product@{i j k}.
Definition dependent_square_levels@{i j k | i <= k, j <= k} := @DependentEqualitySquare@{i j k}.
Definition dependent_cube_levels@{i j k | i <= k, j <= k} := @DependentEqualityCube@{i j k}.
Definition cube_boundary_levels@{i |} := @EqualityCube.of_boundary@{i}.
Definition square_truncation_level@{u |} := @truncated_square@{Set u}.

Section DiagramAbbreviations.
  Universes i j k. Constraint i <= k. Constraint j <= k.

  (* Check the actual reference and universe instance before any reduction.
     The recursors retain both parameters even though their motive is small. *)
  Local Ltac2 check_spelling short full printed :=
    Control.assert_true (Constr.equal short full);
    Control.assert_true (String.equal (Message.to_string (Message.of_constr short)) printed).

  Ltac2 Eval
    check_spelling '(@EqSq@{i k}) '(@EqualitySquare@{i k}) "@EqualitySquare";
    check_spelling '(@EqSqD@{i j k}) '(@DependentEqualitySquare@{i j k}) "@DependentEqualitySquare";
    check_spelling '(@EqSq_rect@{i j}) '(@EqualitySquare_rect@{i j}) "EqualitySquare_rect";
    check_spelling '(@EqSq_rec@{i j}) '(@EqualitySquare_rec@{i j}) "EqualitySquare_rec";
    check_spelling '(@EqSq_ind@{i}) '(@EqualitySquare_ind@{i}) "EqualitySquare_ind";
    check_spelling '(@EqSq_sind@{i}) '(@EqualitySquare_sind@{i}) "EqualitySquare_sind".
  Ltac2 Eval
    check_spelling '(@EqCube@{i k}) '(@EqualityCube@{i k}) "@EqualityCube";
    check_spelling '(@EqCubeD@{i j k}) '(@DependentEqualityCube@{i j k}) "@DependentEqualityCube";
    check_spelling '(@EqCube_rect@{i j}) '(@EqualityCube_rect@{i j}) "EqualityCube_rect";
    check_spelling '(@EqCube_rec@{i j}) '(@EqualityCube_rec@{i j}) "EqualityCube_rec";
    check_spelling '(@EqCube_ind@{i}) '(@EqualityCube_ind@{i}) "EqualityCube_ind";
    check_spelling '(@EqCube_sind@{i}) '(@EqualityCube_sind@{i}) "EqualityCube_sind".

  (* Module aliases may print their own qualifier. Compare canonical heads. *)
  Local Ltac2 check_operation short full :=
    Control.assert_true (Option.is_some (TacticEnv.application full short)).
  Ltac2 Eval
    check_operation '(@EqSq.transpose) reference:(EqualitySquare.transpose);
    check_operation '(@EqSqD.constant) reference:(DependentEqualitySquare.constant);
    check_operation '(@EqCube.fill_left) reference:(EqualityCube.fill_left);
    check_operation '(@EqCubeD.constant) reference:(DependentEqualityCube.constant).

  Context {A : Type@{i}} (a : A).
  Local Notation e := (refl a).
  Local Notation s := (@refl_sq A a).
  Example transpose_refl : EqSq.transpose s = s := refl _.
  Example left_face_refl : (EqCube.fill_left s s s s s).1 = s := refl _.
  Example constant_square (u : EqSq e e e e) :
    (EqSqD.constant (s:=s) u : EqSqD (λ _ : A ↦ A) s e e e e) = u := refl _.
  Example constant_cube (u : EqCube s s s s s s) :
    (EqCubeD.constant (cube:=refl_cube a) u :
      EqCubeD (λ _ : A ↦ A) (refl_cube a) s s s s s s) = u := refl _.
End DiagramAbbreviations.

Section SquareBoundary.
  Context {A : Type} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}.

  Example boundary_round_trip (α : (p · p0)%_eq = (p' · p1)%_eq) :
    α = EqualitySquare.boundary (EqualitySquare.of_boundary α) := Equiv.unit EqualitySquare.of_boundary α.
  Example square_round_trip (s : EqualitySquare p p' p0 p1) :
    EqualitySquare.of_boundary (EqualitySquare.boundary s) = s := Equiv.counit EqualitySquare.of_boundary s.
  Example open_boundary_inverse (s : EqualitySquare p p' p0 p1) :
    Equiv.inverse EqualitySquare.of_boundary s = EqualitySquare.boundary s := refl (EqualitySquare.boundary s).
  Example boundary_at_refl : EqualitySquare.boundary (@refl_sq A a) = refl (refl a) := refl (refl (refl a)).
  Example fill_at_refl : EqualitySquare.of_boundary (p:=refl a) (p':=refl a) (p0:=refl a) (p1:=refl a)
    (refl (refl a)) = @refl_sq A a := refl refl_sq.
  Example unchanged_edges (s : EqualitySquare p p' p0 p1) :
    EqualitySquare.change_edges (refl p) (refl p') (refl p0) (refl p1) s = s := refl s.
  Example paste_at_refl {r : a1 = a0} (s : EqualitySquare p p' (refl a0) r) :
    EqualitySquare.paste_horizontal s refl_sq =
      EqualitySquare.change_edges (Eq.counit p) (refl p') (refl (refl a0)) (Eq.counit r) s := refl _.
  Example fiber_at_refl :
    DependentEqualitySquare (λ _ : A ↦ A) (@refl_sq A a) p p' p0 p1 = EqualitySquare p p' p0 p1 := refl (EqualitySquare p p' p0 p1).
  Fail Definition square_numeral : EqualitySquare (refl a) (refl a) (refl a) (refl a) := 1%square.
End SquareBoundary.

Section ProductComputation.
  Universes i j k. Constraint i <= k. Constraint j <= k.
  Context {A : Type@{i}} {B : Type@{j}} (a : A) (b : B).
  Let e := @EqualitySquare.product@{i j k} A B a a a a (refl a) (refl a) (refl a) (refl a)
    b b b b (refl b) (refl b) (refl b) (refl b).
  Let origin : EqualitySquare (refl a) (refl a) (refl a) (refl a) × EqualitySquare (refl b) (refl b) (refl b) (refl b) :=
    (refl_sq (x:=a), refl_sq (x:=b)).
  Example product_forward_at_refl : e origin = refl_sq (x:=(a,b)) := refl _.
  Example product_inverse_at_refl : Equiv.inverse e (refl_sq (x:=(a,b))) = origin := refl _.
End ProductComputation.

Section SquareElimination.
  Universes u m.
  Context {A : Type@{u}} (P : ∏ (a a0 a1 a2 : A) (p : a = a0) (p' : a = a1)
    (p0 : a0 = a2) (p1 : a1 = a2), EqualitySquare p p' p0 p1 → Type@{m})
    (d : ∏ a, P a a a a (refl a) (refl a) (refl a) (refl a) refl_sq).
  Example square_rect_at_refl (a : A) :
    EqualitySquare_rect@{u m} A P d a a a a (refl a) (refl a) (refl a) (refl a) refl_sq = d a :=
    refl (d a).
End SquareElimination.

(* Moving the cut along two consecutive edges of a boundary uses associativity. *)
Example reassociate_square {A} {a a0 a1 a2 a3 : A}
  (p : a = a0) (p' : a = a1) (p0 : a0 = a3) (p1 : a1 = a2) (p2 : a2 = a3) :
  EqualitySquare p p' p0 (p1 · p2)%_eq ≃ EqualitySquare p (p' · p1)%_eq p0 p2 :=
  (EqualitySquare.of_boundary ∘ eq_translation_equiv (refl (p · p0)%_eq) (Eq.assoc p' p1 p2)
    ∘ EqualitySquare.of_boundary⁻¹)%_equiv.

Section Contractions.
  Context (C : ContractibleType) (x y : C) (p : x = y) (r : ∑ B : Type, SplitEpi C B).
  Example identity_carrier : ContractibleType.carrier (equality_in_contractible_type x y) = (x = y) := refl _.
  Example identity_center :
    ContractibleType.center (equality_in_contractible_type x y) = ((ContractibleType.contraction C x)⁻¹ · ContractibleType.contraction C y)%_eq := refl _.
  Example retract_carrier : ContractibleType.carrier (@retract_contr C r) = r.1 := refl _.
  Example retract_center : ContractibleType.center (@retract_contr C r) = SplitEpi.map r.2 (ContractibleType.center C) := refl _.
  Example retract_contraction (z : r.1) :
    ContractibleType.contraction (@retract_contr C r) z =
      (ap (SplitEpi.map r.2) (ContractibleType.contraction C (SplitEpi.inverse r.2 z)) · SplitEpi.counit r.2 z)%_eq := refl _.
  Example proposition_carrier : HProp.carrier (contractible_type_prop C) = ContractibleType.carrier C := refl _.
  Example contraction_predicate (A : Type) : HProp.carrier (contractibility_prop A) = is_contractible A := refl _.
  Example all_paths_predicate (A : Type) : HProp.carrier (propositionality_prop A) = (∏ x y : A, x=y) := refl _.
End Contractions.

Section Identifications.
  Context {A B C D : Type} (e : A ≃ B) (d : C ≃ D) (x y : A).
  Example path_identification : (x = y) = (e x = e y) := equiv_ap e x y.
  Example path_map (p : x = y) : equiv_ap_equiv e x y p = ap (Equiv.map e) p := refl _.
  Example path_inverse_map (q : e x = e y) :
    Equiv.inverse (equiv_ap_equiv e x y) q = equiv_injective e q := refl _.
  Example transferred_map : idtoequiv (equiv_ap e x y) = equiv_ap_equiv e x y := ua_counit _.
  Example product_identification : (A × C) = (B × D) := prod_eq e d.
  Context (P : B → Type) (s : ∏ a, P (e a)) (b : B).
  Example dependent_section : equiv_rect e P s b = transport P (Equiv.counit e b) (s (Equiv.inverse e b)) := refl _.
  Example dependent_beta : equiv_rect e P s (e x) = s x := equiv_rect_beta e P s x.
End Identifications.

Definition independent_products@{a b c d t s | a <= t, b <= t, c <= t, d <= t, t < s}
  {A : Type@{a}} {B : Type@{b}} {C : Type@{c}} {D : Type@{d}}
  (e : Equiv@{a c t} A C) (f : Equiv@{b d t} B D) :
  @eq@{s} Type@{t} (Sig@{t} A (λ _ ↦ B)) (Sig@{t} C (λ _ ↦ D)) :=
  prod_eq@{a b c d s t t t t t} e f.

Definition independent_fibers@{a p q t s h | a <= t, p <= t, q <= t, t < s, s < h}
  {A : Type@{a}} {P : A → Type@{p}} {Q : A → Type@{q}}
  (e : ∏ x, Equiv@{p q t} (P x) (Q x)) :
  @eq@{s} Type@{t} (Sig@{t} A P) (Sig@{t} A Q) :=
  sigma_fiber_eq@{a p q s t t t s h t} e.

Section Families.
  Context {A : Type} {P Q : A → Type} (e : ∏ x, P x ≃ Q x) (f g : ∏ x, P x).
  Example total_spaces : (∑ x, P x) = (∑ x, Q x) := sigma_fiber_eq e.
  Example fiber_map (s : ∑ x, P x) :
    sigma_fiber_equiv e s = (s.1, e s.1 s.2) := refl _.
  Example fiber_inverse (s : ∑ x, Q x) :
    Equiv.inverse (sigma_fiber_equiv e) s = (s.1, Equiv.inverse (e s.1) s.2) := refl _.
  Example extensionality : (f ∼ g) = (f = g) := funext f g.
  Example extensionality_inverse (p : f = g) : Equiv.inverse (funext_equiv f g) p = happly p := refl _.
  Fail Definition extensionality_transport (h : f ∼ g) :
    idtoequiv (funext f g) h = funext_equiv f g h := refl _.
  Example extensionality_transport_path (h : f ∼ g) :
    idtoequiv (funext f g) h = funext_equiv f g h :=
    ap (λ E : (f ∼ g) ≃ (f = g) ↦ E h) (ua_counit (funext_equiv f g)).
End Families.

Section Truncation.
  Definition independent_carriers@{i j k | i <= k, j <= k} := @truncated_equiv@{Set i j k k i j}.
  Context {A B : Type} (e : A ≃ B) (c : is_contractible A).
  Example mapped_center : (truncated_equiv minus_two e c).1 = e c.1 := refl _.
  Example mapped_contraction (b : B) : (truncated_equiv minus_two e c).2 b =
    (ap (Equiv.map e) (c.2 (Equiv.inverse e b)) · Equiv.counit e b)%_eq := refl _.
  Context (P Q : HProp) (d : P ↔ Q).
  Example proposition_types : HProp.carrier P = HProp.carrier Q := iff_hprop_eq P Q d.
  Example forward_implication : Equiv.map (iff_hprop_eq_equiv P Q d) = d.1 := refl _.
  Example reverse_implication : Equiv.inverse (iff_hprop_eq_equiv P Q d) = d.2 := refl _.
End Truncation.

(* Compare the earlier two inductions with the general Sigma construction. *)
Module ProductIdentityComparison.
Local Definition previous_pair {A B} {x x' : A} {y y' : B} (p : x=x') (q : y=y') :
  (x,y) = (x',y') :> (A × B).
Proof.
  elim p using eq_rect. clear p x. intro x.
  elim q using eq_rect. intro y0. exact (refl _).
Defined.
Section PairComparison.
  Context {A B : Type} {a a' : A} {b b' : B} (p : a = a') (q : b = b').
  Local Notation general := (Sig.eq_of_lift (P:=λ _ : A ↦ B) p (Sig.lift_const (p:=p) q)).
  Example constant_family_component :
    Sig.lift_const (p:=p) q = (transportconst p b · q)%_eq.
  Proof. elim p using eq_rect. intro x. exact (Eq.unit q)⁻¹%_eq. Defined.
  Fail Definition open_pair_conversion : previous_pair p q = general := refl _.
  Example compare_pairs : previous_pair p q = general.
  Proof.
    elim p using eq_rect. intro x. elim q using eq_rect. intro y. exact (refl _).
  Defined.
End PairComparison.
Example point_pair {A B : Type} (a : A) (b : B) :
  previous_pair (refl a) (refl b) = Sig.eq_of_lift (P:=λ _ : A ↦ B) (refl a) (Sig.lift_const (p:=refl a) (refl b)) := refl _.

End ProductIdentityComparison.

Example neutral_identity_section {A : Type} (P : A → Type) (s : ∏ a, P a) (a : A) :
  equiv_rect (id_equiv A) P s a = s a := refl _.
Example general_beta {A : Type} (a : A) {X : A → Type} (E : ∏ b, (a=b) ≃ X b)
  (P : ∏ b, X b → Type) (d : P a (E a (refl a))) :
  equiv_based_rect a E P d a (E a (refl a)) = d :=
  equiv_rect_beta (E a) (P a) (eq_dom_rect a (λ b p ↦ P b (E b p)) d a) (refl a).
