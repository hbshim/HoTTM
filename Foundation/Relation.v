From HoTTM.Foundation Require Export NaturalNumber.

Import Sig.

Prod Inductive ReflexiveRelation {A:Type} :=
  { relation: EndoRelation A;
    witness: (∏ (x:A), relation x x);
  }.
Arguments ReflexiveRelation.Build_ReflexiveRelation {A} _ _.
Arguments ReflexiveRelation.relation_pred {A} _.
Arguments ReflexiveRelation.pred {A} _.

Lemma reflexivity_is_prop {A:Type} (R: A → A → HProp):
  is_prop (ReflexiveRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop. intro x. exact (HProp.witness (R x x)).
Defined.

Prod Inductive IrreflexiveRelation {A:Type} :=
  { relation: EndoRelation A;
    witness: (¬ (∑ (x:A), relation x x));
  }.
Arguments IrreflexiveRelation.Build_IrreflexiveRelation {A} _ _.
Arguments IrreflexiveRelation.relation_pred {A} _.
Arguments IrreflexiveRelation.pred {A} _.

Lemma irreflexivity_is_prop {A:Type} (R: EndoRelation A):
  is_prop (IrreflexiveRelation.pred R).
Proof. exact (HProp.witness (¬ (∑ x:A, R x x))). Defined.

Prod Inductive LeftQuasiReflexiveRelation {A:Type} :=
  { relation: EndoRelation A;
    witness: (∏ (x:A), (∑ (y:A), relation x y) → relation x x);
  }.
Arguments LeftQuasiReflexiveRelation.Build_LeftQuasiReflexiveRelation {A} _ _.
Arguments LeftQuasiReflexiveRelation.relation_pred {A} _.
Arguments LeftQuasiReflexiveRelation.pred {A} _.

Lemma left_quasi_reflexivity_is_prop {A:Type} (R: A → A → HProp):
  is_prop (LeftQuasiReflexiveRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop.
  intro x. apply prop_valued_pi_is_prop.
  intro edge.
  exact (HProp.witness (R x x)).
Defined.

Prod Inductive RightQuasiReflexiveRelation {A:Type} :=
  { relation: EndoRelation A;
    witness: (∏ (y:A), (∑ (x:A), relation x y) → relation y y);
  }.
Arguments RightQuasiReflexiveRelation.Build_RightQuasiReflexiveRelation {A} _ _.
Arguments RightQuasiReflexiveRelation.relation_pred {A} _.
Arguments RightQuasiReflexiveRelation.pred {A} _.

Lemma right_quasi_reflexivity_is_prop {A:Type} (R: A → A → HProp):
  is_prop (RightQuasiReflexiveRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop.
  intro y.
  apply prop_valued_pi_is_prop.
  intro edge.
  exact (HProp.witness (R y y)).
Defined.

Prod Inductive QuasiReflexiveRelation {A:Type} :=
  { relation: EndoRelation A;
    witness: (∏ (x y:A), (relation x y) → (relation x x) × (relation y y));
  }.
Arguments QuasiReflexiveRelation.Build_QuasiReflexiveRelation {A} _ _.
Arguments QuasiReflexiveRelation.relation_pred {A} _.
Arguments QuasiReflexiveRelation.pred {A} _.

Lemma quasi_reflexivity_is_prop {A:Type} (R: A → A → HProp):
  is_prop (QuasiReflexiveRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop.
  intro x.
  apply prop_valued_pi_is_prop.
  intro y.
  apply prop_valued_pi_is_prop.
  intro edge.
  exact (HProp.witness (sigma_prop (R x x) (λ _ ↦ R y y))).
Defined.

Prod Inductive CoreflexiveRelation {A:Type} :=
  { relation: EndoRelation A;
    witness: (∏ (x y:A), (relation x y) → (x = y));
  }.
Arguments CoreflexiveRelation.Build_CoreflexiveRelation {A} _ _.
Arguments CoreflexiveRelation.relation_pred {A} _.
Arguments CoreflexiveRelation.pred {A} _.

(* Normalize the coreflexivity witness at x. Equality elimination then
   recovers each equality from x to a related element y. *)
Local Lemma coreflexive_eq_is_prop {A:Type} (R: A → A → HProp)
  (c : CoreflexiveRelation.pred R) (x y : A) (r : R x y) : is_prop (x = y).
Proof.
  pose (P := λ z ↦ HProp.carrier (R x z)).
  pose (base := transport P (c x y r)⁻¹%_eq r).
  pose (decode := λ (z : A) (w : P z) ↦ ((c x x base)⁻¹ · c x z w)%_eq).
  assert (roundtrip : ∏ z (p : x = z), decode z (transport P p base) = p).
  { apply (eq_dom_rect x). exact (Eq.linv (c x x base)). }
  intros p q.
  exact ((roundtrip y p)⁻¹ · ap (decode y) (HProp.witness (R x y) _ _) · roundtrip y q)%_eq.
Defined.

Lemma coreflexivity_is_prop {A:Type} (R: A → A → HProp):
  is_prop (CoreflexiveRelation.pred R).
Proof.
  intros c d.
  (* The witness c makes x = y a proposition at every edge from x to y. *)
  exact (prop_valued_pi_is_prop (λ x ↦ prop_valued_pi_is_prop
    (λ y ↦ prop_valued_pi_is_prop (coreflexive_eq_is_prop R c x y))) c d).
Defined.

Prod Inductive BireflexiveRelation {A:Type} :=
  { relation: EndoRelation A;
    witness: (∏ (x y:A), (x = y) ↔ (relation x y));
  }.
Arguments BireflexiveRelation.Build_BireflexiveRelation {A} _ _.
Arguments BireflexiveRelation.relation_pred {A} _.
Arguments BireflexiveRelation.pred {A} _.

Lemma bireflexivity_is_prop@{i w j k | i <= k, j <= k, k < w}
  {A:Type@{i}} (R: A → A → HProp@{j}):
  is_prop (BireflexiveRelation.pred@{i j k} R).
Proof.
  intros f g.
  pose (back := coreflexivity_is_prop R (λ x y ↦ (f x y).2) (λ x y ↦ (g x y).2)).
  rewrite <- (funext f g). intro x. rewrite <- (funext (f x) (g x)). intro y.
  pose (forward := prop_valued_pi_is_prop@{i j k w}
    (λ _ ↦ HProp.witness (R x y)) (f x y).1 (g x y).1).
  assert (components : ∑ p : (f x y).1 = (g x y).1,
    Sig.lift (λ _ ↦ R x y → x = y) p (f x y).2 (g x y).2).
  { exact (forward, Sig.lift_const (p:=forward) (happly (happly back x) y)). }
  (* On two pairs of implications their equality computes to Sig.eq_of_lift. *)
  revert components. elim (f x y) using Sig.Sig_rect. intros a b.
  elim (g x y) using Sig.Sig_rect. intros a' b' [p q]. exact (Sig.eq_of_lift p q).
Defined.

Prod Inductive SymmetricRelation {A:Type} :=
  { relation: EndoRelation A;
    witness: (∏ (x y:A),
               (relation x y) → (relation y x));
  }.
Arguments SymmetricRelation.Build_SymmetricRelation {A} _ _.
Arguments SymmetricRelation.relation_pred {A} _.
Arguments SymmetricRelation.pred {A} _.

Lemma symmetry_is_prop {A:Type} (R: A → A → HProp):
  is_prop (SymmetricRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop. intro x. apply prop_valued_pi_is_prop. intro y.
  apply prop_valued_pi_is_prop. intro r. exact (HProp.witness (R y x)).
Defined.

Prod Inductive AsymmetricRelation {A:Type} :=
  { relation: EndoRelation A;
    witness: (∏ (x y:A),
               (relation x y) → ¬ (relation y x));
  }.
Arguments AsymmetricRelation.Build_AsymmetricRelation {A} _ _.
Arguments AsymmetricRelation.relation_pred {A} _.
Arguments AsymmetricRelation.pred {A} _.

Lemma asymmetry_is_prop {A:Type} (R: EndoRelation A):
  is_prop (AsymmetricRelation.pred R).
Proof.
  (* For every forward edge, refutations of the reverse edge form a proposition. *)
  apply prop_valued_pi_is_prop. intro x.
  apply prop_valued_pi_is_prop. intro y.
  apply prop_valued_pi_is_prop. intro r.
  exact (HProp.witness (¬ (R y x))).
Defined.

Prod Inductive AntisymmetricRelation {A:Type} :=
  { relation: EndoRelation A;
    witness: (∏ (x y:A),
               (relation x y) × (relation y x) → (x = y));
  }.
Arguments AntisymmetricRelation.Build_AntisymmetricRelation {A} _ _.
Arguments AntisymmetricRelation.relation_pred {A} _.
Arguments AntisymmetricRelation.pred {A} _.

Lemma antisymmetry_is_prop {A:Type} (R: A → A → HProp):
  is_prop (AntisymmetricRelation.pred R).
Proof.
  exact (coreflexivity_is_prop (λ x y ↦ sigma_prop (R x y) (λ _ ↦ R y x))).
Defined.

Prod Inductive TransitiveRelation {A:Type} :=
  { relation: EndoRelation A;
    witness: (∏ (x y z:A),
               (relation x y) → (relation y z) → (relation x z));
  }.
Arguments TransitiveRelation.Build_TransitiveRelation {A} _ _.
Arguments TransitiveRelation.relation_pred {A} _.
Arguments TransitiveRelation.pred {A} _.

Lemma transitivity_is_prop {A:Type} (R: A → A → HProp):
  is_prop (TransitiveRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop. intro x. apply prop_valued_pi_is_prop. intro y.
  apply prop_valued_pi_is_prop. intro z. apply prop_valued_pi_is_prop. intro r.
  apply prop_valued_pi_is_prop. intro s. exact (HProp.witness (R x z)).
Defined.

Prod Inductive AntitransitiveRelation {A:Type} :=
  { relation: EndoRelation A;
    witness: (∏ (x z:A),
               (∑ (y:A), (relation x y) × (relation y z)) →
               ¬(relation x z));
  }.
Arguments AntitransitiveRelation.Build_AntitransitiveRelation {A} _ _.
Arguments AntitransitiveRelation.relation_pred {A} _.
Arguments AntitransitiveRelation.pred {A} _.

Lemma antitransitivity_is_prop {A:Type} (R: EndoRelation A):
  is_prop (AntitransitiveRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop. intro x.
  apply prop_valued_pi_is_prop. intro z.
  apply prop_valued_pi_is_prop. intro edges.
  exact (HProp.witness (¬ (R x z))).
Defined.

Prod Inductive DenseRelation {A:Type} :=
  { relation: EndoRelation A;
    witness: ((∏ (x z:A), (relation x z) →
                             ∑ (y:A), (relation x y) × (relation y z)));
  }.
Arguments DenseRelation.Build_DenseRelation {A} _ _.
Arguments DenseRelation.relation_pred {A} _.
Arguments DenseRelation.pred {A} _.

(* PropTrunc is built from sequential colimits of free equality groupoids,
   which already use Relation. Here the direct proof needs only that each
   truncated midpoint type is a proposition. PropositionalTruncation.v
   specializes this formula in MerelyDenseRelation.pred and mere_density_is_prop. *)
Definition density_with_midpoint_operator {A : Type} (T : Type → Type) (R : EndoRelation A) :=
  ∏ (x z : A), R x z → T (∑ y : A, R x y × R y z).

Lemma density_with_midpoint_operator_is_prop {A : Type} (T : Type → Type)
  (truncated_is_prop : ∏ X, is_prop (T X)) (R : EndoRelation A) :
  is_prop (density_with_midpoint_operator T R).
Proof.
  apply prop_valued_pi_is_prop. intro x. apply prop_valued_pi_is_prop. intro z.
  apply prop_valued_pi_is_prop. intro r. apply truncated_is_prop.
Defined.

Prod Inductive EquivalenceRelation {A:Type} :=
  { relation: EndoRelation A;
    reflexivity: (ReflexiveRelation.pred relation);
    symmetry: (SymmetricRelation.pred relation);
    transitivity: (TransitiveRelation.pred relation)
  }.
Arguments EquivalenceRelation.Build_EquivalenceRelation {A} _ _ _ _.
Arguments EquivalenceRelation.relation_pred {A} _.
Arguments EquivalenceRelation.reflexivity_pred {A} _ _.
Arguments EquivalenceRelation.symmetry_pred {A} _ _.
Arguments EquivalenceRelation.pred {A} _ _.

Lemma equivalence_relation_laws_are_prop {A:Type} (R: A → A → HProp):
  is_prop (EquivalenceRelation.relation_pred R).
Proof.
  pose (reflexive := {| HProp.carrier := _; HProp.witness := reflexivity_is_prop R |}).
  pose (symmetric := {| HProp.carrier := _; HProp.witness := symmetry_is_prop R |}).
  pose (transitive := {| HProp.carrier := _; HProp.witness := transitivity_is_prop R |}).
  exact (HProp.witness (sigma_prop reflexive (λ _ ↦ sigma_prop symmetric (λ _ ↦ transitive)))).
Defined.

Theorem reflexive_relation_to_quasi_reflexive_relation {A:Type}:
  @ReflexiveRelation A → @QuasiReflexiveRelation A.
Proof.
  intros [R reflexivity].
  refine '{| QuasiReflexiveRelation.relation := R;
            QuasiReflexiveRelation.witness := _ |}.
  intros x y r.
  exact (@Sig.pair (R x x) (λ _ ↦ (R y y)) (reflexivity x) (reflexivity y)).
Defined.

Univalence Theorem left_and_right_quasi_reflexivity_eq_quasi_reflexivity
  {A:Type} (R: EndoRelation A):
    ((LeftQuasiReflexiveRelation.pred R)
       × (RightQuasiReflexiveRelation.pred R)
     = (QuasiReflexiveRelation.pred R)).
Proof.
  ua. equiv_from_qinv.
  unfold LeftQuasiReflexiveRelation.pred.
  unfold RightQuasiReflexiveRelation.pred.
  unfold QuasiReflexiveRelation.pred.
  refine '{| QuasiInvertibleMap.map := _;
             QuasiInvertibleMap.inverse := _;
             QuasiInvertibleMap.unit := _;
            QuasiInvertibleMap.counit := _ |}.
  - (* QuasiInvertibleMap.map *)
    intros [lqrefl rqrefl].
    intros x y r.
    exact (@Sig.pair (R x x) (λ _ ↦ (R y y))
             (lqrefl x (Sig.pair y r)) (rqrefl y (Sig.pair x r))).
  - (* QuasiInvertibleMap.inverse *)
    intros r.
    refine '(Sig.pair _ _).
    + (* (∏ x : A, (∑ y : A, R x y) → R x x) *)
      intros x [y r0]. exact (Sig.pr1 (r x y r0)).
    + (* (∏ y : A, (∑ x : A, R x y) → R y y) *)
      simpl. intros y [x r0]. exact (Sig.pr2 (r x y r0)).
  - (* QuasiInvertibleMap.unit *)
    intros [lqrefl rqrefl].
    refine '(Sig.eq_of_lift _ (Sig.lift_const _)).
    + rewrite <- (funext _ _). intro x.
      rewrite <- (funext _ _). intros [y r].
      exact (refl (lqrefl x (y,r))).
    + rewrite <- (funext _ _). intro y.
      rewrite <- (funext _ _). intros [x r].
      exact (refl (rqrefl y (x,r))).
  - (* QuasiInvertibleMap.counit *)
    intro q.
    rewrite <- (funext _ _). intro x.
    rewrite <- (funext _ _). intro y.
    rewrite <- (funext _ _). intro r.
    exact ((sigma_eta (q x y r))⁻¹%_eq).
Defined.

Univalence Theorem reflexivity_and_coreflexivity_eq_bireflexivity
  {A:Type} (R: EndoRelation A):
  (ReflexiveRelation.pred R) × (CoreflexiveRelation.pred R)
  = (BireflexiveRelation.pred R).
Proof.
  ua. equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := _;
             QuasiInvertibleMap.inverse := _;
             QuasiInvertibleMap.unit := _;
             QuasiInvertibleMap.counit := _ |}.
  - intros [d c] x y.
    exact ((λ p : x = y ↦ transport (R x) p (d x)), c x y).
  - intro b.
    exact ((λ x ↦ (b x x).1 (refl x)), (λ x y ↦ (b x y).2)).
  - intros [d c]. exact (refl (d,c)).
  - intro b.
    refine '(funext_equiv _ _ _). intro x.
    refine '(funext_equiv _ _ _). intro y.
    refine '((_ · (sigma_eta (b x y))⁻¹)%_eq).
    refine '(Sig.eq_of_lift _ (Sig.lift_const (refl (b x y).2))).
    refine '(funext_equiv _ _ _). intro p.
    revert y p. apply (eq_dom_rect x). exact (refl _).
Defined.

Definition equality_equivalence_relation (A:Type) : @EquivalenceRelation A :=
  {| EquivalenceRelation.relation := (@eq A);
     EquivalenceRelation.reflexivity := (@refl A);
     EquivalenceRelation.symmetry := (@Eq.inv A);
     EquivalenceRelation.transitivity := (@Eq.concat A) |}.

Theorem asymmetry_implies_irreflexivity {A:Type} (R: EndoRelation A):
  AsymmetricRelation.pred R → IrreflexiveRelation.pred R.
Proof.
  intros asym [x loop]. exact (asym x x loop loop).
Defined.

(* Both laws are propositions, so every fiber of the diagonal map is a proposition. *)
Theorem asymmetry_to_irreflexivity_embedding {A:Type} (R: EndoRelation A)
  (i : IrreflexiveRelation.pred R):
  is_prop (Fiber.Fiber (asymmetry_implies_irreflexivity R) i).
Proof.
  intros u v. apply (Equiv.inverse (Fiber.eq_equiv u v)).
  refine '(@Sig.pair _ _ (asymmetry_is_prop R (Fiber.point u) (Fiber.point v)) _).
  exact (HProp.witness (contractible_type_prop (@equality_in_contractible_type
    (Build_ContractibleType (IrreflexiveRelation.pred R) i (irreflexivity_is_prop R i)) _ _)) _ _).
Defined.

(* Distinct points can be related in both directions without a loop.
   Transitivity turns such a pair of arrows into a loop at x. *)
Univalence Theorem transitive_asymmetry_eq_irreflexivity {A:Type} (R: EndoRelation A)
  (t : TransitiveRelation.pred R):
  AsymmetricRelation.pred R = IrreflexiveRelation.pred R.
Proof.
  ua. equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := asymmetry_implies_irreflexivity R;
             QuasiInvertibleMap.inverse := λ i x y r s ↦ i (x, t x y x r s);
             QuasiInvertibleMap.unit := λ a ↦ asymmetry_is_prop R a _;
             QuasiInvertibleMap.counit := λ i ↦ irreflexivity_is_prop R _ i |}.
Defined.

(* Either endpoint can serve as a midpoint when it carries a loop. *)
Theorem left_quasi_reflexivity_implies_density {A : Type} (R : EndoRelation A) :
  LeftQuasiReflexiveRelation.pred R → DenseRelation.pred R.
Proof.
  intros l x z r. exact (x, (l x (z,r), r)).
Defined.

Theorem right_quasi_reflexivity_implies_density {A : Type} (R : EndoRelation A) :
  RightQuasiReflexiveRelation.pred R → DenseRelation.pred R.
Proof.
  intros h x z r. exact (z, (r, h z (x,r))).
Defined.

Theorem reflexivity_implies_density {A : Type} (R : EndoRelation A) :
  ReflexiveRelation.pred R → DenseRelation.pred R.
Proof. intro h. exact (left_quasi_reflexivity_implies_density R (λ x _ ↦ h x)). Defined.

Theorem symmetry_and_transitivity_imply_quasi_reflexivity {A : Type} (R : EndoRelation A) :
  SymmetricRelation.pred R → TransitiveRelation.pred R → QuasiReflexiveRelation.pred R.
Proof.
  intros s t x y r. pose (back := s x y r).
  exact (t x y x r back, t y x y back r).
Defined.

Theorem coreflexivity_iff_symmetry_and_antisymmetry {A : Type} (R : EndoRelation A) :
  CoreflexiveRelation.pred R ↔ (SymmetricRelation.pred R × AntisymmetricRelation.pred R).
Proof.
  refine '(_, _).
  - intro c.
    assert (reverse : ∏ x y : A, x = y → R x y → R y x).
    { intros x y p. elim p. intro z. exact (id (R z z)). }
    exact ((λ x y r ↦ reverse x y (c x y r) r), (λ x y rs ↦ c x y rs.1)).
  - intros [s a] x y r. exact (a x y (r, s x y r)).
Defined.

Theorem coreflexivity_implies_transitivity {A : Type} (R : EndoRelation A) :
  CoreflexiveRelation.pred R → TransitiveRelation.pred R.
Proof. intros c x y z r s. exact (transport (λ w ↦ R w z) (c x y r)⁻¹%_eq s). Defined.

Theorem asymmetry_iff_irreflexivity_and_antisymmetry {A : Type} (R : EndoRelation A) :
  AsymmetricRelation.pred R ↔ (IrreflexiveRelation.pred R × AntisymmetricRelation.pred R).
Proof.
  refine '(_, _).
  - intro a. refine '(asymmetry_implies_irreflexivity R a, _).
    intros x y [r s]. exact (Zero_rect (λ _ ↦ x = y) (a x y r s)).
  - intros [i a] x y r s.
    exact (i (x, transport (R x) (a x y (r,s))⁻¹%_eq r)).
Defined.

Theorem antitransitivity_implies_irreflexivity {A : Type} (R : EndoRelation A) :
  AntitransitiveRelation.pred R → IrreflexiveRelation.pred R.
Proof. intros a [x r]. exact (a x x (x,(r,r)) r). Defined.

(**********************************)
(* Transitivity of incomparability *)
(**********************************)

Definition incomparable {A:Type} (R: EndoRelation A) (x y:A) :=
  (¬ (R x y)) × (¬ (R y x)).

Section IncomparablePairs.
  Universes a r w.
  Constraint r < w.
  Context {A : Type@{a}} (R : EndoRelation@{a r} A).
  (* The two negations use the edge universe r and share the upper level w. *)
  Local Notation incomparability := (incomparable@{a r r r r w w r r w w} R).

  Lemma incomparability_is_prop (x y : A) : is_prop (incomparability x y).
  Proof.
    exact (HProp.witness (sigma_prop (¬ (R x y)) (λ _ ↦ ¬ (R y x)))).
  Defined.

  Theorem incomparability_is_symmetric : SymmetricRelation.pred incomparability.
  Proof. intros x y h. exact (h.2, h.1). Defined.

  Univalence Theorem reflexivity_of_incomparability_eq_irreflexivity :
    ReflexiveRelation.pred incomparability = IrreflexiveRelation.pred R.
  Proof.
    apply (iff_hprop_eq
      {| HProp.carrier := _; HProp.witness := prop_valued_pi_is_prop (λ x ↦ incomparability_is_prop x x) |}
      {| HProp.carrier := _; HProp.witness := irreflexivity_is_prop R |}).
    refine '(_, _).
    - intros d [x rxx]. exact ((d x).1 rxx).
    - intros i x. exact ((λ rxx ↦ i (x,rxx)), (λ rxx ↦ i (x,rxx))).
  Defined.
End IncomparablePairs.

Prod Inductive TransitiveIncomparabilityRelation@{a r w | r < w}
  {A : Type@{a}} := {
  relation : EndoRelation@{a r} A;
  witness : TransitiveRelation.pred@{a r} (incomparable@{a r r r r w w r r w w} relation)
}.
Arguments TransitiveIncomparabilityRelation.Build_TransitiveIncomparabilityRelation {A} _ _.
Arguments TransitiveIncomparabilityRelation.relation_pred {A} _.
Arguments TransitiveIncomparabilityRelation.pred {A} _.

Lemma transitive_incomparability_is_prop {A : Type} (R : EndoRelation A) :
  is_prop (TransitiveIncomparabilityRelation.pred R).
Proof.
  exact (transitivity_is_prop (λ x y ↦ {| HProp.carrier := _; HProp.witness := incomparability_is_prop R x y |})).
Defined.

Definition incomparability_equivalence_relation {A : Type} (R : EndoRelation A)
  (i : IrreflexiveRelation.pred R) (t : TransitiveIncomparabilityRelation.pred R) :
  @EquivalenceRelation A.
Proof.
  refine '{| EquivalenceRelation.relation := incomparable R;
             EquivalenceRelation.reflexivity := _;
             EquivalenceRelation.symmetry := incomparability_is_symmetric R;
             EquivalenceRelation.transitivity := t |}.
  rewrite (reflexivity_of_incomparability_eq_irreflexivity R). exact i.
Defined.

Univalence Theorem incomparability_equivalence_laws_eq_irreflexivity_and_transitive_incomparability {A : Type} (R : EndoRelation A) :
  EquivalenceRelation.relation_pred (incomparable R) =
    (IrreflexiveRelation.pred R × TransitiveIncomparabilityRelation.pred R).
Proof.
  apply (iff_hprop_eq
    {| HProp.carrier := _; HProp.witness := equivalence_relation_laws_are_prop
      (λ x y ↦ {| HProp.carrier := _; HProp.witness := incomparability_is_prop R x y |}) |}
    (sigma_prop {| HProp.carrier := _; HProp.witness := irreflexivity_is_prop R |}
      (λ _ ↦ {| HProp.carrier := _; HProp.witness := transitive_incomparability_is_prop R |}))).
  refine '(_, _).
  - intro laws. assert (i : IrreflexiveRelation.pred R).
    { rewrite <- (reflexivity_of_incomparability_eq_irreflexivity R). exact laws.1. }
    exact (i, laws.2.2).
  - intro laws. pose (e := incomparability_equivalence_relation R laws.1 laws.2).
    exact (EquivalenceRelation.reflexivity e,
      (EquivalenceRelation.symmetry e, EquivalenceRelation.transitivity e)).
Defined.

(* Negative transitivity is transitivity of the pointwise negation of R. *)
Theorem negative_transitivity_implies_transitive_incomparability {A : Type} (R : EndoRelation A) :
  TransitiveRelation.pred (λ x y ↦ ¬ (R x y)) → TransitiveIncomparabilityRelation.pred R.
Proof.
  intros n x y z xy yz. exact (n x y z xy.1 yz.1, n z y x yz.2 xy.2).
Defined.

Univalence Theorem transitive_incomparability_eq_negative_transitivity
  {A : Type} (R : EndoRelation A) (t : TransitiveRelation.pred R) :
  TransitiveIncomparabilityRelation.pred R = TransitiveRelation.pred (λ x y ↦ ¬ (R x y)).
Proof.
  apply (iff_hprop_eq {| HProp.carrier := _; HProp.witness := transitive_incomparability_is_prop R |}
    {| HProp.carrier := _; HProp.witness := transitivity_is_prop (λ x y ↦ ¬ (R x y)) |}).
  refine '(_, negative_transitivity_implies_transitive_incomparability R).
  intros h x y z nxy nyz rxz.
  pose (xy := (nxy, λ ryx ↦ nyz (t y x z ryx rxz)) : incomparable R x y).
  pose (yz := (nyz, λ rzy ↦ nxy (t x z y rxz rzy)) : incomparable R y z).
  exact ((h x y z xy yz).1 rxz).
Defined.
