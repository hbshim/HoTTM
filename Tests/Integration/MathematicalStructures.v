From HoTTM.Foundation Require Import Relation.

Section RelatedEndpoints.
  Context {A B : Type} (R : Relation A B) (x : A) (y : B) (w : R x y).
  Let pair := rel_pair.make A B R x y w.
  Example domain_computes : rel_pair.dom pair = x := refl _.
  Example codomain_computes : rel_pair.cod pair = y := refl _.
  Example witness_computes : rel_pair.witness pair = w := refl _.
  Example pair_condition : rel_pair.pred A B R x y = R x y := refl _.
End RelatedEndpoints.

Fail Print Instances hProp.
Fail Print Instances Reflexive.
Fail Print Instances Irreflexive.
Fail Print Instances LeftQuasiReflexive.
Fail Print Instances RightQuasiReflexive.
Fail Print Instances QuasiReflexive.
Fail Print Instances CoReflexive.
Fail Print Instances BiReflexive.
Fail Print Instances Symmetric.
Fail Print Instances Transitive.
Fail Print Instances Relation.Equivalence.

Example contr_cumulative@{u v | u < v} (C : Contr@{u}) : Contr@{v} := C.

Section Contractibility.
  Context (A : Type) (a : A) (h : ∏ x : A, a = x).

  Example contr_pred_computes : contr_pred A = (∑ c : A, ∏ x : A, c = x) := refl _.
  Example contr_base_pred_computes : contr_base_pred A a = (∏ x : A, a = x) := refl _.
  Example contraction_final_condition : Contr.pred A a = (∏ x : A, a = x) := refl _.

  Let C := Build_Contr A a h.
  Example contr_carrier_computes : (C : Type) = A := refl _.
  Example contr_center_computes : contr_base C = a := refl _.
  Example contr_witness_computes : iscontr C = h := refl _.
  Example contr_is_hprop_computes (x y : A) :
    isprop (contr_is_hprop C) x y = ((h x)⁻¹ · h y)%_eq := refl _.
End Contractibility.

Section CanonicalMaps.
  Context (A : Type).
  Example initial_space_computes : (InitialMap A : Type) = (0 → A) := refl _.
  Example terminal_space_computes : (TerminalMap A : Type) = (A → 1) := refl _.
  Example initial_to_computes (z : 0) :
    initial_to A z = Zero_rect (λ _ ↦ A) z := refl _.
  Example terminal_to_computes (a : A) : terminal_to A a = One.pt := refl _.
  Example initial_unique (f : 0 → A) : initial_to A = f := iscontr (InitialMap A) f.
  Example terminal_unique (f : A → 1) : terminal_to A = f := iscontr (TerminalMap A) f.

  Local Definition contradiction_goal (z : 0) : A.
  Proof. contradiction. exact z. Defined.
  Local Definition contradiction_witness (z : 0) : A.
  Proof. contradiction z. Defined.
  Example contradiction_goal_computes (z : 0) : contradiction_goal z = initial_to A z := refl _.
  Example contradiction_witness_computes (z : 0) : contradiction_witness z = initial_to A z := refl _.
End CanonicalMaps.

Example hprop_carrier_computes@{u v | u < v} (A : Type@{u}) (p : hprop_pred A) :
  @Equality.eq@{v} Type@{u} (hprop@{u} (Build_hProp@{u} A p)) A := refl _.

Example hprop_cumulative@{u v | u < v} (P : hProp@{u}) : hProp@{v} := P.

Example hprop_pred_computes@{u v | u < v} (A : Type@{u}) :
  @Equality.eq@{v} Type@{u} (hprop_pred@{u} A) (∏ (x y : A), x = y) := refl _.

Example hprop_final_condition@{u v | u < v} (A : Type@{u}) :
  @Equality.eq@{v} Type@{u} (hProp.pred@{u} A) (∏ (x y : A), x = y) := refl _.

Example hprop_witness_computes (A : Type) (p : hProp.pred A) :
  isprop (Build_hProp A p) = p := refl _.

Example hprop_rebuild (P : hProp) : Build_hProp (hprop P) (isprop P) = P.
Proof. elim P using hProp.hProp_rect. intros X h. exact (refl _). Defined.

Example hprop_eliminator_computes (F : hProp → Type)
    (k : ∏ (A : Type) (p : hProp.pred A), F (Build_hProp A p)) (A : Type) (p : hProp.pred A) :
  hProp_rect F k (Build_hProp A p) = k A p := refl _.

Example neg_zero_carrier_computes : ((¬ 0) : Type) = (0 → 0) := refl _.
Example zero_carrier_computes : (hPropZero : Type) = 0 := refl _.
Example one_carrier_computes : (hPropOne : Type) = 1 := refl _.
Example and_carrier_computes (P Q : hProp) : (and P Q : Type) = (P × Q) := refl _.
Example decision_carrier_computes (P : hProp) : (isDec P : Type) = (P + (¬ P)) := refl _.

Example lem_dne_path_computes : lemEqDne = ua lemEqDne_equiv := refl _.

Example lem_dne_forward_computes (lem : LEM) (P : hProp) :
  eqv lemEqDne_equiv lem P =
    match lem P return (¬ ¬ P) → P with
    | Sum.inl p => fun _ => p
    | Sum.inr np => fun nnp => initial_to P (nnp np)
    end := refl _.

Example lem_dne_inverse_computes (dne : DNE) (P : hProp) :
  eqvInv lemEqDne_equiv dne P =
    dne (isDec P) (fun denied => denied (Sum.inr (fun p => denied (Sum.inl p)))) := refl _.

(* Use the companion registered by the production proof on both endpoints. *)
Definition zero_to_not_one (z : 0) : ¬ 1.
Proof. trocq_path eq_zero_not_one in z as f. exact f. Defined.

Definition not_one_to_zero (f : ¬ 1) : 0.
Proof. trocq_path eq_zero_not_one in f as z. exact z. Defined.

Example zero_to_not_one_computes (z : 0) :
  zero_to_not_one z = Zero_rect (λ _ ↦ ((¬ 1) : Type)) z := refl _.

Example not_one_to_zero_computes (f : ¬ 1) : not_one_to_zero f = f One.pt := refl _.

Example zero_not_one_path_computes : eq_zero_not_one = ua eq_zero_not_one_equiv := refl _.

Section DeMorganRetraction.
  Context (A : hProp) (B : Type) (lem : LEM).
  Let N : Type := ¬ (A × B).
  Let S : Type := (¬ A) + (¬ B).
  Let e := prop_SumNeg_eq_NegProd lem A B.
  Let m := split_epi_to_mono e.
  Let f := sepi_inv e.
  Let g := SumNeg_to_NegProd A B.

  Example deMorgan_decision_computes :
    f = (λ n ↦ match lem A return S with
               | Sum.inl a => Sum.inr (λ b ↦ n (a, b))
               | Sum.inr na => Sum.inl na
               end) := refl _.
  Example deMorgan_decision_branches :
    f = match lem A return N → S with
        | Sum.inl a => λ n ↦ Sum.inr (λ b ↦ n (a, b))
        | Sum.inr na => λ _ ↦ Sum.inl na
        end.
  Proof.
    refine '(deMorgan_decision_computes · _)%_eq.
    elim (lem A) using Sum.Sum_rect; intro choice; exact (refl _).
  Defined.
  Example deMorgan_left_computes (na : ¬ A) (p : A × B) : g (Sum.inl na) p = na p.1 := refl _.
  Example deMorgan_right_computes (nb : ¬ B) (p : A × B) : g (Sum.inr nb) p = nb p.2 := refl _.
  Fail Check prop_SumNeg_eq_NegProd_equiv.

  Example deMorgan_witness_computes :
    split_mono_left_inverse m =
      {| linv := g; islinv := λ n ↦ (sepi_counit e n)⁻¹%_eq |} := refl _.
  Example deMorgan_dual_computes :
    m = {| smono_map := f; smono_inv := g; smono_unit := λ n ↦ (sepi_counit e n)⁻¹%_eq |} := refl _.
  Example deMorgan_dual_roundtrip : split_mono_to_epi m = e := split_epi_roundtrip e.
  Let r : Param42b.Rel N S := SplitInj.toParam (split_mono_left_inverse m).
  Let r_back : Param42a.Rel S N := SplitSurj.toParam (split_epi_right_inverse e).
  Example split_surj_map_computes (s : S) : map r_back s = g s := refl _.
  Example split_surj_comap_computes (n : N) : comap r_back n = f n := refl _.
  Context (X : Type).
  Local Definition transfer_codomain (h : X → N) : X → S.
  Proof. trocq_relation r in h as moved. exact moved. Defined.
  Local Definition transfer_domain (h : N → X) : S → X.
  Proof. trocq_relation r in h as moved. exact moved. Defined.

  Example transfer_codomain_computes (h : X → N) : transfer_codomain h = f ∘ h := refl _.
  Example transfer_domain_computes (h : N → X) : transfer_domain h = h ∘ g := refl _.
  Example transfer_codomain_retracts (h : X → N) : (g ∘ transfer_codomain h) ∼ h :=
    λ x ↦ sepi_counit e (h x).
  Example transfer_domain_retracts (h : N → X) : (transfer_domain h ∘ f) ∼ h :=
    λ n ↦ ap h (sepi_counit e n).
End DeMorganRetraction.

Example deMorgan_empty_no_equiv :
  ¬ ((¬ (0 × 0) : Type) ≃ ((¬ 0) + (¬ 0))).
Proof.
  intro e.
  pose (l := (Sum.inl (initial_to 0) : (¬ 0) + (¬ 0))).
  pose (r := (Sum.inr (initial_to 0) : (¬ 0) + (¬ 0))).
  pose (p := ((eqvCounit e l)⁻¹ · ap (eqv e) (isprop (¬ (0 × 0)) (eqvInv e l) (eqvInv e r))
             · eqvCounit e r)%_eq).
  exact (transport (λ s ↦ match s with Sum.inl _ => 1 | Sum.inr _ => 0 end) p One.pt).
Defined.

Section NegatedProduct.
  Context (lem : LEM) (A : hProp) (B : A → hProp).
  Example sigma_is_prop_path_computes (u v : ∑ x : A, B x) :
    isprop (sigma_is_prop A B) u v =
    eqvInv (equiv_sig_eq u v) (isprop A u.1 v.1, isprop (B v.1) _ v.2) := refl _.

  Let N : Type := ¬ (∏ x : A, B x).
  Let S := ∑ x : A, ¬ (B x).
  Let m := negPi_sigmaNeg_split_mono lem A B.
  Let P := sigma_is_prop A (λ x ↦ ¬ (B x)).
  Let q := @split_mono_to_qinvmap N P m.

  Example negPi_decision_computes (n : N) :
    smono_map m n =
      match lem A return S with
      | Sum.inl a => (a, λ b ↦ n (λ x ↦ transport (λ y ↦ B y) (isprop A a x) b))
      | Sum.inr na => initial_to S (n (λ x ↦ initial_to (B x) (na x)))
      end := refl _.
  Example negPi_inverse_computes : smono_inv m = SigmaNeg_to_NegPi A (λ x ↦ B x) := refl _.
  Example negPi_unit_computes : qim_unit q = smono_unit m := refl _.
  Example negPi_counit_computes (s : S) :
    qim_counit q s = isprop P (qim_map q (qim_inv q s)) s := refl _.
  Example negPi_companion_computes : prop_NegPi_eq_SigmaNeg_equiv lem A B = qinvmap_to_equiv q := refl _.
  Example negPi_forward_computes (n : N) : eqv (prop_NegPi_eq_SigmaNeg_equiv lem A B) n = smono_map m n := refl _.
  Example negPi_backward_computes (s : S) : eqvInv (prop_NegPi_eq_SigmaNeg_equiv lem A B) s = smono_inv m s := refl _.
  Example negPi_path_computes : prop_NegPi_eq_SigmaNeg lem A B = ua (prop_NegPi_eq_SigmaNeg_equiv lem A B) := refl _.
End NegatedProduct.

Definition reflexivity_at_levels@{i j |} (A : Type@{i}) (R : A → A → Type@{j})
    (h : ∏ x : A, R x x) : Reflexive_Relation.pred@{i j} A R := h.

Example equality_on_a_universe@{u v | u < v} : Reflexive_Relation@{v v} :=
  Relation.Eq@{v} Type@{u}.

Section RelationWitnesses.
  Universe i j.
  Context {A : Type@{i}} (R : A → A → Type@{j}).

  Example equality_carrier : Reflexive_Relation.type (Relation.Eq A) = A := refl _.
  Example equality_relation (x y : A) :
    Reflexive_Relation.relation (Relation.Eq A) x y = (x = y) := refl _.
  Example equality_witness (x : A) : Reflexive_Relation.witness (Relation.Eq A) x = refl x := refl _.
  Example equality_relation_predicate :
    Reflexive_Relation.relation_pred A (@eq A) = Reflexive_Relation.pred A (@eq A) := refl _.

  Example bundled_reflexivity : Reflexive_Relation.pred A R = (∏ x : A, R x x) := refl _.
  Example bundled_witness (h : ∏ x : A, R x x) (x : A) :
    Reflexive_Relation.witness (Reflexive_Relation.Build_Reflexive_Relation A R h) x = h x := refl _.
  Example bundled_irreflexivity : Irreflexive_Relation.pred A R = (¬ (∑ x : A, R x x)) := refl _.

  Example bundled_symmetry : Symmetric_Relation.pred A R = (∏ x y : A, R x y → R y x) := refl _.
  Example bundled_transitivity :
    Transitive_Relation.pred A R = (∏ x y z : A, R x y → R y z → R x z) := refl _.

  Example quasi_reflexivity_condition :
    Quasi_Reflexive_Relation.pred A R = (∏ x y, R x y → (R x x) × (R y y)) := refl _.
  Example coreflexivity_condition :
    CoReflexive_Relation.pred A R = (∏ x y, R x y → x = y) := refl _.
  Example bireflexivity_condition :
    BiReflexive_Relation.pred A R = (∏ x y, (x = y) ↔ (R x y)) := refl _.
  Example asymmetry_condition :
    Asymmetric_Relation.pred A R = (∏ x y, R x y → ¬ (R y x)) := refl _.
  Example asymmetry_witness (h : asymmetric R) :
    Asymmetric_Relation.asymmetricity (Asymmetric_Relation.Build_Asymmetric_Relation A R h) = h := refl _.
  Example antisymmetry_condition :
    Antisymmetric_Relation.pred A R = (∏ x y, (R x y) × (R y x) → x = y) := refl _.
  Example antitransitivity_condition :
    AntiTransitive_Relation.pred A R = (∏ x z, (∑ y, (R x y) × (R y z)) → ¬ (R x z)) := refl _.
  Example density_condition :
    Dense_Relation.pred A R = (∏ x z, R x z → ∑ y, (R x y) × (R y z)) := refl _.

  Example symmetry_witness (h : symmetric R) :
    Symmetric_Relation.symmetricity (Symmetric_Relation.Build_Symmetric_Relation A R h) = h := refl _.
  Example density_witness (h : Dense_Relation.pred A R) :
    Dense_Relation.density (Dense_Relation.Build_Dense_Relation A R h) = h := refl _.

  Example reflexivity_computes (f : Reflexive_Relation.pred A R) : reflexivity (Build_Reflexive R f) = f := refl _.

  Example irreflexivity_computes (f : ∏ x, ¬ (R x x)) :
    irreflexivity (Build_Irreflexive R f) = f := refl _.

  Example left_quasi_reflexivity_computes (f : ∏ x, (∑ y, R x y) → R x x) :
    left_quasi_reflexivity (Build_LeftQuasiReflexive R f) = f := refl _.

  Example right_quasi_reflexivity_computes (f : ∏ y, (∑ x, R x y) → R y y) :
    right_quasi_reflexivity (Build_RightQuasiReflexive R f) = f := refl _.

  Example quasi_reflexivity_computes (f : ∏ x y, R x y → (R x x) × (R y y)) :
    quasi_reflexivity (Build_QuasiReflexive R f) = f := refl _.

  Example coreflexivity_computes (f : ∏ x y, R x y → x = y) :
    coreflexivity (Build_CoReflexive R f) = f := refl _.

  Example bireflexivity_computes (f : ∏ x y, (x = y) ↔ (R x y)) :
    bireflexivity (Build_BiReflexive R f) = f := refl _.

  Example symmetricity_computes (f : ∏ x y, R x y → R y x) :
    symmetricity (Build_Symmetric R f) = f := refl _.

  Example transitivity_computes (f : ∏ x y z, R x y → R y z → R x z) :
    transitivity (Build_Transitive R f) = f := refl _.

  Example equivalence_fields_computes (r : Reflexive R) (s : Symmetric R) (t : Transitive R) :
    let e := Build_Equivalence R r s t in
    (eqv_refl e, (eqv_sym e, eqv_trans e)) = (r, (s, t)) := refl _.

  Example reflexive_coercion_computes (r : Reflexive R) (x y : A) (p : R x y) :
    quasi_reflexivity (r : QuasiReflexive R) x y p = (reflexivity r x, reflexivity r y) := refl _.

  Example combine_quasi_computes (l : LeftQuasiReflexive R) (r : RightQuasiReflexive R)
      (x y : A) (p : R x y) :
    quasi_reflexivity (LQRefl_and_RQRfl_is_QRefl R (l, r)) x y p =
      (left_quasi_reflexivity l x (y, p), right_quasi_reflexivity r y (x, p)) := refl _.

  Example split_quasi_computes (q : QuasiReflexive R) (x y : A) (p : R x y) :
    let sides := QRefl_is_LQRefl_and_RQRfl R q in
    (left_quasi_reflexivity sides.1 x (y, p), right_quasi_reflexivity sides.2 y (x, p)) =
      ((quasi_reflexivity q x y p).1, (quasi_reflexivity q x y p).2) := refl _.
End RelationWitnesses.

(* The empty relation on the unit type separates coreflexivity from bireflexivity. *)
Example empty_relation_coreflexive : CoReflexive_Relation.pred One (λ _ _ ↦ Zero) :=
  λ x y w ↦ Zero_rect (λ _ ↦ x = y) w.
Example empty_relation_not_bireflexive (h : BiReflexive_Relation.pred One (λ _ _ ↦ Zero)) : Zero :=
  (h One.pt One.pt).1 (refl One.pt).
