From HoTTM.Foundation Require Import Relation.

Section RelatedEndpoints.
  Context {A B : Type} (R : Relation A B) (x : A) (y : B) (w : R x y).
  Let pair := RelatedPair.make R x y w.
  Example domain_computes : RelatedPair.dom pair = x := refl _.
  Example codomain_computes : RelatedPair.cod pair = y := refl _.
  Example witness_computes : RelatedPair.witness pair = w := refl _.
  Example pair_condition : RelatedPair.pred R x y = R x y := refl _.
End RelatedEndpoints.

Section EndorelationArrows.
  Context (A : Type) (R : EndoRelation A) (x y : A) (w : R x y).
  Let edge := EndoRelatedPair.make R x y w.
  Example endpoints_compute : (EndoRelatedPair.dom edge, EndoRelatedPair.cod edge) = (x,y) := refl _.
  Example endo_pair_condition : EndoRelatedPair.pred R x y = R x y := refl _.
  Example endo_witness_computes : EndoRelatedPair.witness edge = w := refl _.
End EndorelationArrows.

Fail Print Instances HProp.
Fail Print Instances ReflexiveRelation.
Fail Print Instances EquivalenceRelation.

Example contr_cumulative@{u v | u < v} (C : ContractibleType@{u}) : ContractibleType@{v} := C.

Section Contractibility.
  Context (A : Type) (a : A) (h : ∏ x : A, a = x).

  Example contr_pred_computes : is_contractible A = (∑ c : A, ∏ x : A, c = x) := refl _.
  Example contr_base_pred_computes : ContractibleType.center_pred A a = (∏ x : A, a = x) := refl _.
  Example contraction_final_condition : ContractibleType.pred A a = (∏ x : A, a = x) := refl _.

  Let C := Build_ContractibleType A a h.
  Example contr_carrier_computes : (C : Type) = A := refl _.
  Example contr_center_computes : ContractibleType.center C = a := refl _.
  Example contr_witness_computes : ContractibleType.contraction C = h := refl _.
  Example contr_is_hprop_computes (x y : A) :
    HProp.witness (contractible_type_prop C) x y = ((h x)⁻¹ · h y)%_eq := refl _.
End Contractibility.

Section CanonicalMaps.
  Context (A : Type).
  Example initial_space_computes : (maps_from_empty_contractible A : Type) = (0 → A) := refl _.
  Example terminal_space_computes : (maps_to_unit_contractible A : Type) = (A → 1) := refl _.
  Example initial_to_computes (z : 0) :
    initial_to A z = Zero_rect (λ _ ↦ A) z := refl _.
  Example terminal_to_computes (a : A) : terminal_to A a = One.pt := refl _.
  Example initial_unique (f : 0 → A) : initial_to A = f := ContractibleType.contraction (maps_from_empty_contractible A) f.
  Example terminal_unique (f : A → 1) : terminal_to A = f := ContractibleType.contraction (maps_to_unit_contractible A) f.

  Local Definition contradiction_goal (z : 0) : A.
  Proof. contradiction. exact z. Defined.
  Local Definition contradiction_witness (z : 0) : A.
  Proof. contradiction z. Defined.
  Example contradiction_goal_computes (z : 0) : contradiction_goal z = initial_to A z := refl _.
  Example contradiction_witness_computes (z : 0) : contradiction_witness z = initial_to A z := refl _.
End CanonicalMaps.

Example hprop_carrier_computes@{u v | u < v} (A : Type@{u}) (p : is_prop A) :
  @Equality.eq@{v} Type@{u} (HProp.carrier@{u} (HProp.literal {| carrier := A; witness := p |} : HProp@{u})) A := refl _.

Example hprop_cumulative@{u v | u < v} (P : HProp@{u}) : HProp@{v} := P.

Module NamedProposition.
  Import HProp.
  Definition proposition (A : Type) (p : is_prop A) : HProp.
  Proof. refine '{| carrier := A; witness := _ |}. exact p. Defined.
  Example stored (A : Type) (p : is_prop A) : witness (proposition A p) = p := refl _.
End NamedProposition.

Fail Check isprop.
Fail Check HProp.isprop.
Fail Check HProp.witness_pred.

Example hprop_pred_computes@{u v | u < v} (A : Type@{u}) :
  @Equality.eq@{v} Type@{u} (HProp.carrier_pred@{u} A) (∏ (x y : A), x = y) := refl _.

Example hprop_final_condition@{u v | u < v} (A : Type@{u}) :
  @Equality.eq@{v} Type@{u} (is_prop@{u} A) (∏ (x y : A), x = y) := refl _.

Example hprop_witness_computes (A : Type) (p : is_prop A) :
  HProp.witness HProp.literal {| carrier := A; witness := p |} = p := refl _.

Example hprop_rebuild (P : HProp) : HProp.literal {| carrier := HProp.carrier P; witness := HProp.witness P |} = P.
Proof. elim P using HProp_rect. intros X h. exact (refl _). Defined.

Example hprop_eliminator_computes (F : HProp → Type)
    (k : ∏ (A : Type) (p : is_prop A), F HProp.literal {| carrier := A; witness := p |}) (A : Type) (p : is_prop A) :
  HProp_rect F k HProp.literal {| carrier := A; witness := p |} = k A p := refl _.

Example neg_zero_carrier_computes : ((¬ 0) : Type) = (0 → 0) := refl _.
Example zero_carrier_computes : (empty_prop : Type) = 0 := refl _.
Example one_carrier_computes : (unit_prop : Type) = 1 := refl _.
Example and_carrier_computes (P Q : HProp) : (and P Q : Type) = (P × Q) := refl _.
Example decision_carrier_computes (P : HProp) : (decidability_prop P : Type) = (P + (¬ P)) := refl _.

(* Every instance of the specifications is available, including independent
   levels for the two negations. These contexts are closed. *)
Definition lem_at_spec_levels@{p d s z hd n hn hz |
  d < hd, z < hz, n < hn, p <= n, z <= n, n <= s, s <= d} :
  LEM@{p d s z hd n hn hz} := lem.
Definition dne_at_spec_levels@{p nn zn hnn hzn n z hn hz |
  nn < hnn, zn < hzn, n < hn, z < hz, p <= n, zn <= nn, n <= nn, z <= n} :
  DNE@{p nn zn hnn hzn n z hn hz} := dne.

Section LogicalScope.
  Context (A : Type).
  Fail Check (lem A).
  Fail Check (dne A).
End LogicalScope.

Example dne_uses_decision (P : HProp) :
  dne P = match lem P return (¬ ¬ P) → P with
          | Sum.inl p => fun _ => p
          | Sum.inr np => fun nnp => Zero_rect (λ _ ↦ HProp.carrier P) (nnp np)
          end := refl _.

Example lem_dne_path_computes : lem_eq_dne = ua lem_eq_dne_equiv := refl _.

Example lem_dne_forward_computes (l : LEM) (P : HProp) :
  Equiv.map lem_eq_dne_equiv l P =
    match l P return (¬ ¬ P) → P with
    | Sum.inl p => fun _ => p
    | Sum.inr np => fun nnp => initial_to P (nnp np)
    end := refl _.

Example lem_dne_inverse_computes (d : DNE) (P : HProp) :
  Equiv.inverse lem_eq_dne_equiv d P =
    d (decidability_prop P) (fun denied => denied (Sum.inr (fun p => denied (Sum.inl p)))) := refl _.

(* Use the companion registered by the production proof on both endpoints. *)
Definition zero_to_not_one (z : 0) : ¬ 1.
Proof. trocq_path negated_unit_eq_empty in z as f. exact f. Defined.

Definition not_one_to_zero (f : ¬ 1) : 0.
Proof. trocq_path negated_unit_eq_empty in f as z. exact z. Defined.

Example zero_to_not_one_computes (z : 0) :
  zero_to_not_one z = Zero_rect (λ _ ↦ ((¬ 1) : Type)) z := refl _.

Example not_one_to_zero_computes (f : ¬ 1) : not_one_to_zero f = f One.pt := refl _.

Example zero_not_one_path_computes : negated_unit_eq_empty = ua negated_unit_eq_empty_equiv := refl _.

Section DeMorganRetraction.
  Context (A : HProp) (B : Type).
  Let N : Type := ¬ (A × B).
  Let S : Type := (¬ A) + (¬ B).
  Let e := negated_product_split_epi A B.
  Let m := split_epi_to_mono e.
  Let f := SplitEpi.inverse e.
  Let g := sum_of_negations_to_negated_product A B.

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
      {| LeftInverse.inverse := g; LeftInverse.unit := λ n ↦ (SplitEpi.counit e n)⁻¹%_eq |} := refl _.
  Example deMorgan_dual_computes :
    m = SplitMono.literal {| map := f; inverse := g; unit := λ n ↦ (SplitEpi.counit e n)⁻¹%_eq |} := refl _.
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
    λ x ↦ SplitEpi.counit e (h x).
  Example transfer_domain_retracts (h : N → X) : (transfer_domain h ∘ f) ∼ h :=
    λ n ↦ ap h (SplitEpi.counit e n).
End DeMorganRetraction.

Example deMorgan_empty_no_equiv :
  ¬ ((¬ (0 × 0) : Type) ≃ ((¬ 0) + (¬ 0))).
Proof.
  intro e.
  pose (l := (Sum.inl (initial_to 0) : (¬ 0) + (¬ 0))).
  pose (r := (Sum.inr (initial_to 0) : (¬ 0) + (¬ 0))).
  pose (p := ((Equiv.counit e l)⁻¹ · ap (Equiv.map e) (HProp.witness (¬ (0 × 0)) (Equiv.inverse e l) (Equiv.inverse e r))
             · Equiv.counit e r)%_eq).
  exact (transport (λ s ↦ match s with Sum.inl _ => 1 | Sum.inr _ => 0 end) p One.pt).
Defined.

Section NegatedProduct.
  Context (A : HProp) (B : A → HProp).
  Example sigma_is_prop_path_computes (u v : ∑ x : A, B x) :
    HProp.witness (sigma_prop A B) u v =
    Equiv.inverse (sigma_eq_equiv u v) (HProp.witness A u.1 v.1, HProp.witness (B v.1) _ v.2) := refl _.

  Let N : Type := ¬ (∏ x : A, B x).
  Let S := ∑ x : A, ¬ (B x).
  Let m := negated_pi_split_mono A B.
  Let P := sigma_prop A (λ x ↦ ¬ (B x)).
  Let q := @split_mono_to_qinvmap N P m.

  Example negPi_decision_computes (n : N) :
    SplitMono.map m n =
      match lem A return S with
      | Sum.inl a => (a, λ b ↦ n (λ x ↦ transport (λ y ↦ B y) (HProp.witness A a x) b))
      | Sum.inr na => initial_to S (n (λ x ↦ initial_to (B x) (na x)))
      end := refl _.
  Example negPi_inverse_computes : SplitMono.inverse m = sigma_of_negations_to_negated_pi A (λ x ↦ B x) := refl _.
  Example negPi_unit_computes : QuasiInvertibleMap.unit q = SplitMono.unit m := refl _.
  Example negPi_counit_computes (s : S) :
    QuasiInvertibleMap.counit q s = HProp.witness P (QuasiInvertibleMap.map q (QuasiInvertibleMap.inverse q s)) s := refl _.
  Example negPi_companion_computes : negated_pi_eq_sigma_of_negations_equiv A B = quasi_invertible_map_to_equiv q := refl _.
  Example negPi_forward_computes (n : N) : Equiv.map (negated_pi_eq_sigma_of_negations_equiv A B) n = SplitMono.map m n := refl _.
  Example negPi_backward_computes (s : S) : Equiv.inverse (negated_pi_eq_sigma_of_negations_equiv A B) s = SplitMono.inverse m s := refl _.
  Example negPi_path_computes : negated_pi_eq_sigma_of_negations A B = ua (negated_pi_eq_sigma_of_negations_equiv A B) := refl _.
End NegatedProduct.

Definition reflexivity_at_levels@{i j |} (A : Type@{i}) (R : EndoRelation@{i j} A)
    (h : ∏ x : A, R x x) : ReflexiveRelation.pred R := h.

Example equality_on_a_universe@{u v | u < v} :
  @EquivalenceRelation@{v v} Type@{u} := equality_equivalence_relation@{v} Type@{u}.

Section RelationWitnesses.
  Context {A : Type} (R : EndoRelation A).
  Let e := equality_equivalence_relation A.
  Example equality_relation (x y : A) : EquivalenceRelation.relation e x y = (x = y) := refl _.
  Example equality_witness (x : A) : EquivalenceRelation.reflexivity e x = refl x := refl _.
  Example equality_symmetry (x y : A) (p : x = y) :
    EquivalenceRelation.symmetry e x y p = p⁻¹%_eq := refl _.
  Example equality_transitivity (x y z : A) (p : x = y) (q : y = z) :
    EquivalenceRelation.transitivity e x y z p q = (p · q)%_eq := refl _.

  Example bundled_reflexivity : ReflexiveRelation.pred R = (∏ x : A, R x x) := refl _.
  Example bundled_witness (h : ∏ x : A, R x x) (x : A) :
    ReflexiveRelation.witness (ReflexiveRelation.Build_ReflexiveRelation R h) x = h x := refl _.
  Example bundled_irreflexivity : IrreflexiveRelation.pred R = (¬ (∑ x : A, R x x)) := refl _.

  Example bundled_symmetry : SymmetricRelation.pred R = (∏ x y : A, R x y → R y x) := refl _.
  Example bundled_transitivity :
    TransitiveRelation.pred R = (∏ x y z : A, R x y → R y z → R x z) := refl _.

  Example quasi_reflexivity_condition :
    QuasiReflexiveRelation.pred R = (∏ x y, R x y → (R x x) × (R y y)) := refl _.
  Example coreflexivity_condition :
    CoreflexiveRelation.pred R = (∏ x y, R x y → x = y) := refl _.
  Example bireflexivity_condition :
    BireflexiveRelation.pred R = (∏ x y, (x = y) ↔ (R x y)) := refl _.
  Example asymmetry_condition :
    AsymmetricRelation.pred R = (∏ x y, R x y → ¬ (R y x)) := refl _.
  Example asymmetry_witness (h : AsymmetricRelation.pred R) :
    AsymmetricRelation.witness (AsymmetricRelation.Build_AsymmetricRelation R h) = h := refl _.
  Example antisymmetry_condition :
    AntisymmetricRelation.pred R = (∏ x y, (R x y) × (R y x) → x = y) := refl _.
  Example antitransitivity_condition :
    AntitransitiveRelation.pred R = (∏ x z, (∑ y, (R x y) × (R y z)) → ¬ (R x z)) := refl _.
  Example density_condition :
    DenseRelation.pred R = (∏ x z, R x z → ∑ y, (R x y) × (R y z)) := refl _.

  Example symmetry_witness (h : SymmetricRelation.pred R) :
    SymmetricRelation.witness (SymmetricRelation.Build_SymmetricRelation R h) = h := refl _.
  Example density_witness (h : DenseRelation.pred R) :
    DenseRelation.witness (DenseRelation.Build_DenseRelation R h) = h := refl _.

  Example left_quasi_condition :
    LeftQuasiReflexiveRelation.pred R = (∏ x, (∑ y, R x y) → R x x) := refl _.
  Example right_quasi_condition :
    RightQuasiReflexiveRelation.pred R = (∏ y, (∑ x, R x y) → R y y) := refl _.
  Example reflexive_to_quasi (h : ReflexiveRelation.pred R) x y (p : R x y) :
    QuasiReflexiveRelation.witness
      (reflexive_relation_to_quasi_reflexive_relation (ReflexiveRelation.Build_ReflexiveRelation R h)) x y p
    = (h x, h y) := refl _.
  Let q := left_and_right_quasi_reflexivity_eq_quasi_reflexivity_equiv R.
  Example combine_quasi_computes (l : LeftQuasiReflexiveRelation.pred R)
    (r : RightQuasiReflexiveRelation.pred R) x y (p : R x y) :
    Equiv.map q (l,r) x y p = (l x (y,p), r y (x,p)) := refl _.
  Example split_quasi_computes (w : QuasiReflexiveRelation.pred R) x y (p : R x y) :
    let sides := Equiv.inverse q w in
    (sides.1 x (y,p), sides.2 y (x,p)) = ((w x y p).1, (w x y p).2) := refl _.
  Context (a : AsymmetricRelation.pred R) (t : TransitiveRelation.pred R).
  Example diagonal_computes x (p : R x x) :
    asymmetry_implies_irreflexivity R a (x,p) = a x x p p := refl _.
  Let trans_equiv := transitive_asymmetry_eq_irreflexivity_equiv R t.
  Example forward_computes : Equiv.map trans_equiv a = asymmetry_implies_irreflexivity R a := refl _.
  Example inverse_computes (i : IrreflexiveRelation.pred R) x y (r : R x y) (s : R y x) :
    Equiv.inverse trans_equiv i x y r s = i (x,t x y x r s) := refl _.
  Example diagonal_fiber_is_prop (i : IrreflexiveRelation.pred R) :
    is_prop (Fiber.Fiber (asymmetry_implies_irreflexivity R) i) :=
    asymmetry_to_irreflexivity_embedding R i.
End RelationWitnesses.

Local Definition two_cycle (x y : Two) : Type :=
  match x, y with
  | Two.zero, Two.one | Two.one, Two.zero => One
  | _, _ => Zero
  end.
Example no_split_epi_for_two_cycle :
  ¬ (SplitEpi (AsymmetricRelation.pred two_cycle) (IrreflexiveRelation.pred two_cycle)).
Proof.
  intro e. assert (i : IrreflexiveRelation.pred two_cycle).
  { intros [x loop]. destruct x; exact loop. }
  exact (SplitEpi.inverse e i Two.zero Two.one One.pt One.pt).
Defined.

(* The empty relation on the unit type separates coreflexivity from bireflexivity. *)
Example empty_relation_coreflexive : CoreflexiveRelation.pred (λ _ _ : One ↦ Zero) :=
  λ x y w ↦ Zero_rect (λ _ ↦ x = y) w.
Example empty_relation_not_bireflexive (h : BireflexiveRelation.pred (λ _ _ : One ↦ Zero)) : Zero :=
  (h One.pt One.pt).1 (refl One.pt).

Example bireflexivity_at_levels@{i j k w | i <= k, j <= k, k < w}
  {A : Type@{i}} (R : A → A → HProp@{j}) :
  is_prop (BireflexiveRelation.pred@{i j k} R) := @bireflexivity_is_prop@{i k w w j k} A R.

(* Density for the total relation on Two remembers the chosen midpoint. *)
Example density_total_two_not_prop :
  ¬ is_prop (DenseRelation.pred (λ _ _ : Two ↦ HProp.carrier unit_prop)).
Proof.
  intro unique.
  pose (choose := λ (mid : Two) (x z : Two) (r : One) ↦
    @Sig.pair Two (λ _ ↦ One × One) mid (One.pt, One.pt)).
  pose (p := unique (choose Two.zero) (choose Two.one)).
  pose (midpoint := λ d : DenseRelation.pred (λ _ _ : Two ↦ One) ↦
    (d Two.zero Two.one One.pt).1).
  exact (transport (Two.Two_rect (λ _ ↦ Type) One Zero) (ap midpoint p) One.pt).
Defined.

Section Incomparability.
  Context {A : Type} (R : EndoRelation A).

  Example incomparable_is_negated_comparison (x y : A) :
    HProp.carrier (¬ (R x y + R y x)) = incomparable R x y := negated_coproduct_eq_product_of_negations (R x y) (R y x).

  Example incomparable_swap (x y : A) (h : incomparable R x y) :
    incomparability_is_symmetric R x y h = (h.2, h.1) := refl _.

  Example transitive_incomparability_condition :
    TransitiveIncomparabilityRelation.pred R =
      (∏ x y z : A, incomparable R x y → incomparable R y z → incomparable R x z) := refl _.

  Example incomparability_laws_forward (laws : EquivalenceRelation.relation_pred (incomparable R)) :
    (incomparability_equivalence_laws_eq_irreflexivity_and_transitive_incomparability_equiv R laws).2 = laws.2.2 := refl _.

  Example incomparability_laws_inverse (laws : IrreflexiveRelation.pred R × TransitiveIncomparabilityRelation.pred R) :
    (Equiv.inverse (incomparability_equivalence_laws_eq_irreflexivity_and_transitive_incomparability_equiv R) laws).2.2 = laws.2 := refl _.

  Context (i : IrreflexiveRelation.pred R) (t : TransitiveIncomparabilityRelation.pred R).
  Let b := TransitiveIncomparabilityRelation.Build_TransitiveIncomparabilityRelation R t.
  Let e := incomparability_equivalence_relation R i t.

  Example transitive_incomparability_witness : TransitiveIncomparabilityRelation.witness b = t := refl _.
  Example incomparable_equivalence_transitivity : EquivalenceRelation.transitivity e = t := refl _.
  Example incomparable_equivalence_diagonal (x : A) (r : R x x) :
    (EquivalenceRelation.reflexivity e x).1 r = i (x,r) := refl _.

  Example negative_transitivity_from_incomparability (compose : TransitiveRelation.pred R) :
    TransitiveRelation.pred (λ x y ↦ ¬ (R x y)).
  Proof.
    trocq_path (transitive_incomparability_eq_negative_transitivity R compose) in t as n.
    exact n.
  Defined.
End Incomparability.

(* Compare the generated law with every universe instance of the original relation. *)
Example transitive_incomparability_at_levels@{a r p l n h b m q s t out top |
    r <= l, n <= l, l < h, n < b, r <= m, q <= m, m < s, q < t,
    l <= p, m <= p, a <= out, p <= out, out < top}
    {A : Type@{a}} (R : EndoRelation@{a r} A) :
    @eq@{top} Type@{out} (TransitiveIncomparabilityRelation.pred@{a r p l n h b m q s t} R)
      (TransitiveRelation.pred@{a p} (incomparable@{a r p l n h b m q s t} R)) :=
    @refl@{top} Type@{out} _.

Module IncomparabilityExamples.
  Inductive point : Type := | first : point | middle : point | last : point.

  (* A single arrow beside an isolated point is a strict partial order. *)
  Local Definition single_arrow (x y : point) : Type :=
    match x, y with first, last => One | _, _ => Zero end.

  Example single_arrow_irreflexive : IrreflexiveRelation.pred single_arrow.
  Proof. intros [x loop]. destruct x; exact loop. Defined.

  Example single_arrow_transitive : TransitiveRelation.pred single_arrow.
  Proof.
    intros x y z xy yz. destruct y.
    - destruct x; elim xy.
    - destruct x; elim xy.
    - elim yz.
  Defined.

  Example single_arrow_incomparability_fails : ¬ (TransitiveIncomparabilityRelation.pred single_arrow).
  Proof.
    intro t. exact ((t first middle last (id Zero, id Zero) (id Zero, id Zero)).1 One.pt).
  Defined.

  (* On the directed three-cycle incomparability holds precisely on the diagonal. *)
  Local Definition cycle (x y : point) : Type :=
    match x, y with first, middle | middle, last | last, first => One | _, _ => Zero end.

  Example cycle_transitive_incomparability : TransitiveIncomparabilityRelation.pred cycle.
  Proof.
    apply (coreflexivity_implies_transitivity (incomparable cycle)).
    intros x y h. destruct x; destruct y.
    - exact (refl first).
    - contradiction (h.1 One.pt).
    - contradiction (h.2 One.pt).
    - contradiction (h.2 One.pt).
    - exact (refl middle).
    - contradiction (h.1 One.pt).
    - contradiction (h.1 One.pt).
    - contradiction (h.2 One.pt).
    - exact (refl last).
  Defined.

  Example cycle_not_transitive : ¬ (TransitiveRelation.pred cycle) :=
    λ t ↦ t first middle last One.pt One.pt.

  Example cycle_not_negatively_transitive : ¬ (TransitiveRelation.pred (λ x y ↦ ¬ (cycle x y))) :=
    λ n ↦ n first last middle (id Zero) (id Zero) One.pt.
End IncomparabilityExamples.

From HoTTM Require Import Foundation.

Module RelationComparisons.
  Example semiconnexity_at_levels@{a r s | a <= s, r <= s}
    {A : Type@{a}} (R : EndoRelation@{a r} A)
    (h : ∏ x y : A, PropTrunc@{s s s s s s} (Sum@{s} (Sum@{r} (R x y) (R y x)) (eq@{a} x y))) :
    SemiconnexRelation.pred@{a r s s s s s} R := h.

  Example connexity_at_levels@{a r |} {A : Type@{a}} (R : EndoRelation@{a r} A)
    (h : ∏ x y : A, PropTrunc@{r r r r r r} (Sum@{r} (R x y) (R y x))) :
    ConnexRelation.pred@{a r r r r r} R := h.

  Example cotransitivity_at_levels@{a r |} {A : Type@{a}} (R : EndoRelation@{a r} A)
    (h : ∏ x y z : A, R x z → PropTrunc@{r r r r r r} (Sum@{r} (R x y) (R y z))) :
    CotransitiveRelation.pred@{a r r r r r} R := h.

  Section Computations.
    Context {A : Type} (R : PropRelation A A).
    Example connex_to_semiconnex_on_an_edge (e : ∏ x y, R x y) (x y : A) :
      connexity_implies_semiconnexity R (λ a b ↦ ptr (Sum.inl (e a b))) x y =
        ptr (Sum.inl (Sum.inl (e x y))) := refl _.

    Example connex_diagonal_computes (e : ∏ x y, R x y) (x : A) :
      connexity_implies_reflexivity R (λ a b ↦ ptr (Sum.inr (e b a))) x = e x x := refl _.

    Example semiconnex_equality_branch (p : ∏ x y : A, x = y) (d : ReflexiveRelation.pred R) (x y : A) :
      semiconnexity_and_reflexivity_imply_connexity R (λ a b ↦ ptr (Sum.inr (p a b))) d x y =
        ptr (Sum.inl (transport (R x) (p x y) (d x))) := refl _.

    Example comparison_on_decided_equality (s : is_set A) (p : ∏ x y : A, x = y)
      (c : ∏ x y : A, (¬ (x = y)) → PropTrunc (R x y + R y x)) (x y : A) :
      semiconnexity_of_comparison_at_distinct_points s (λ a b ↦ Sum.inl (p a b)) R c x y =
        ptr (Sum.inr (p x y)) := refl _.

    Example connexity_transfer (c : ConnexRelation.pred R) :
      SemiconnexRelation.pred R × ReflexiveRelation.pred R.
    Proof. trocq_path (connexity_eq_semiconnexity_and_reflexivity R) in c as laws. exact laws. Defined.

    Example connexity_companion_inverse (c : SemiconnexRelation.pred R) (d : ReflexiveRelation.pred R) :
      Equiv.inverse (connexity_eq_semiconnexity_and_reflexivity_equiv R) (c,d) =
        semiconnexity_and_reflexivity_imply_connexity R c d := refl _.

    Example incomparable_points_coincide (s : is_set A) (i : IrreflexiveRelation.pred R)
      (c : SemiconnexRelation.pred R) (x y : A) (n : incomparable R x y) : x = y.
    Proof. trocq_path (incomparability_eq_equality s R i c x y) in n as p. exact p. Defined.
  End Computations.

  Local Definition strict (x y : Two) : HProp :=
    match x, y with Two.zero, Two.one => unit_prop | _, _ => empty_prop end.

  Example strict_semiconnex : SemiconnexRelation.pred strict.
  Proof.
    intros x y. apply ptr. destruct x; destruct y.
    - exact (Sum.inr (refl Two.zero)).
    - exact (Sum.inl (Sum.inl One.pt)).
    - exact (Sum.inl (Sum.inr One.pt)).
    - exact (Sum.inr (refl Two.one)).
  Defined.

  Example strict_fails_connexity : ¬ (ConnexRelation.pred strict) :=
    λ c ↦ connexity_implies_reflexivity strict c Two.zero.

  Example strict_cotransitive : CotransitiveRelation.pred strict.
  Proof.
    intros x y z xz. destruct x; destruct z.
    - elim xz.
    - destruct y.
      + exact (ptr (Sum.inr xz)).
      + exact (ptr (Sum.inl xz)).
    - elim xz.
    - elim xz.
  Defined.

  Example strict_negatively_transitive : TransitiveRelation.pred (λ x y ↦ ¬ (strict x y)) :=
    cotransitivity_implies_negative_transitivity strict strict_cotransitive.

  Example equality_on_two_is_dense : DenseRelation.pred (@eq Two) :=
    reflexivity_implies_density (@eq Two) (@refl Two).

  Example equality_on_two_fails_transitive_incomparability :
    ¬ (TransitiveIncomparabilityRelation.pred (@eq Two)).
  Proof.
    intro t. assert (n : ¬ (Two.zero = Two.one)).
    { intro p. exact (transport (Two.Two_rect (λ _ ↦ Type) One Zero) p One.pt). }
    pose (h := (n, λ p : Two.one = Two.zero ↦ n p⁻¹%_eq) : incomparable (@eq Two) Two.zero Two.one).
    exact ((t Two.zero Two.one Two.zero h (incomparability_is_symmetric (@eq Two) _ _ h)).1 (refl Two.zero)).
  Defined.
End RelationComparisons.

Section FunctionGraphs.
  Universes i j k. Constraint 0 < i, 0 < j, i <= k, j <= k.
  Context {A : Type@{i}} {B : Type@{j}} (f : A → B) (x : A) (y : B) (h : f x = y).
  Example function_relation_computes :
    function_relation f = (λ (a : A) (b : B) ↦ f a = b) := refl _.
  Definition graph_witness_type : Type@{j} := function_relation f x y.
  Definition graph_total_type : Type@{k} := FunctionGraph f.
  Let pair : FunctionGraph f := RelatedPair.literal {| dom := x; cod := y; witness := h |}.
  Example graph_as_related_pair : FunctionGraph f = @RelatedPair A B (λ a b ↦ f a = b) := refl _.
  Example graph_fixed_endpoint : RelatedPair.pred (function_relation f) x y = (f x = y) := refl _.
  Example graph_first : RelatedPair.dom pair = x := refl _.
  Example graph_second : RelatedPair.cod pair = y := refl _.
  Example graph_proof : RelatedPair.witness pair = h := refl _.
End FunctionGraphs.
