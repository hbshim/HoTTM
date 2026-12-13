From HoTTM.Foundation Require Export NaturalNumber.

Import Sig.

Definition Relation@{u u0} (A:Type@{u}) (B:Type@{u}) :=
  A → B → Type@{u0}.

Prod Inductive rel_pair@{u u0 | u <= u0}
  {A B:Type@{u}} (R: Relation@{u u} A B): Type@{u0} :=
  make { dom: A;
         cod: B;
         witness: (R dom cod) }.

Arguments rel_pair.dom {_ _ _} _.
Arguments rel_pair.cod {_ _ _} _.
Arguments rel_pair.witness {_ _ _} _.

Definition rel_hom@{u u0 | u <= u0}
  {A:Type@{u}} (R: Relation@{u u} A A): Type@{u0} :=
  @rel_pair@{u u0} A A R.

Prod Inductive ReflexiveRelation {A:Type} :=
  { relation: Relation A A;
    witness: (∏ (x:A), relation x x);
  }.
Arguments ReflexiveRelation.Build_ReflexiveRelation {A} _ _.
Arguments ReflexiveRelation.relation_pred {A} _.
Arguments ReflexiveRelation.pred {A} _.

Lemma reflexivity_is_prop {A:Type} (R: A → A → hProp):
  isProp (ReflexiveRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop. intro x. exact (hProp.witness (R x x)).
Defined.

Prod Inductive IrReflexiveRelation {A:Type} :=
  { relation: Relation A A;
    witness: (¬ (∑ (x:A), relation x x));
  }.
Arguments IrReflexiveRelation.Build_IrReflexiveRelation {A} _ _.
Arguments IrReflexiveRelation.relation_pred {A} _.
Arguments IrReflexiveRelation.pred {A} _.

Lemma irreflexivity_is_prop {A:Type} (R: Relation A A):
  isProp (IrReflexiveRelation.pred R).
Proof. exact (hProp.witness (¬ (∑ x:A, R x x))). Defined.

Prod Inductive LeftQuasiReflexiveRelation {A:Type} :=
  { relation: Relation A A;
    witness: (∏ (x:A), (∑ (y:A), relation x y) → relation x x);
  }.
Arguments LeftQuasiReflexiveRelation.Build_LeftQuasiReflexiveRelation {A} _ _.
Arguments LeftQuasiReflexiveRelation.relation_pred {A} _.
Arguments LeftQuasiReflexiveRelation.pred {A} _.

Lemma left_quasi_reflexivity_is_prop {A:Type} (R: A → A → hProp):
  isProp (LeftQuasiReflexiveRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop.
  intro x. apply prop_valued_pi_is_prop.
  intro edge.
  exact (hProp.witness (R x x)).
Defined.

Prod Inductive RightQuasiReflexiveRelation {A:Type} :=
  { relation: Relation A A;
    witness: (∏ (y:A), (∑ (x:A), relation x y) → relation y y);
  }.
Arguments RightQuasiReflexiveRelation.Build_RightQuasiReflexiveRelation {A} _ _.
Arguments RightQuasiReflexiveRelation.relation_pred {A} _.
Arguments RightQuasiReflexiveRelation.pred {A} _.

Lemma right_quasi_reflexivity_is_prop {A:Type} (R: A → A → hProp):
  isProp (RightQuasiReflexiveRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop.
  intro y.
  apply prop_valued_pi_is_prop.
  intro edge.
  exact (hProp.witness (R y y)).
Defined.

Prod Inductive QuasiReflexiveRelation {A:Type} :=
  { relation: Relation A A;
    witness: (∏ (x y:A), (relation x y) → (relation x x) × (relation y y));
  }.
Arguments QuasiReflexiveRelation.Build_QuasiReflexiveRelation {A} _ _.
Arguments QuasiReflexiveRelation.relation_pred {A} _.
Arguments QuasiReflexiveRelation.pred {A} _.

Lemma quasi_reflexivity_is_prop {A:Type} (R: A → A → hProp):
  isProp (QuasiReflexiveRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop.
  intro x.
  apply prop_valued_pi_is_prop.
  intro y.
  apply prop_valued_pi_is_prop.
  intro edge.
  exact (hProp.witness (sigma_is_prop (R x x) (λ _ ↦ R y y))).
Defined.

Prod Inductive CoReflexiveRelation {A:Type} :=
  { relation: Relation A A;
    witness: (∏ (x y:A), (relation x y) → (x = y));
  }.
Arguments CoReflexiveRelation.Build_CoReflexiveRelation {A} _ _.
Arguments CoReflexiveRelation.relation_pred {A} _.
Arguments CoReflexiveRelation.pred {A} _.

(* Normalize the coreflexivity witness at x. Equality elimination then
   recovers each equality from x to a related element y. *)
Local Lemma coreflexive_eq_is_prop {A:Type} (R: A → A → hProp)
  (c : CoReflexiveRelation.pred R) (x y : A) (r : R x y) : isProp (x = y).
Proof.
  pose (P := λ z ↦ hProp.type (R x z)).
  pose (base := transport P (c x y r)⁻¹%_eq r).
  pose (decode := λ (z : A) (w : P z) ↦ ((c x x base)⁻¹ · c x z w)%_eq).
  assert (roundtrip : ∏ z (p : x = z), decode z (transport P p base) = p).
  { apply (eq_dom_rect x). exact (Eq.linv (c x x base)). }
  intros p q.
  exact ((roundtrip y p)⁻¹ · ap (decode y) (hProp.witness (R x y) _ _) · roundtrip y q)%_eq.
Defined.

Lemma coreflexivity_is_prop {A:Type} (R: A → A → hProp):
  isProp (CoReflexiveRelation.pred R).
Proof.
  intros c d.
  (* The witness c makes x = y a proposition at every edge from x to y. *)
  exact (prop_valued_pi_is_prop (λ x ↦ prop_valued_pi_is_prop
    (λ y ↦ prop_valued_pi_is_prop (coreflexive_eq_is_prop R c x y))) c d).
Defined.

Prod Inductive BiReflexiveRelation {A:Type} :=
  { relation: Relation A A;
    witness: (∏ (x y:A), (x = y) ↔ (relation x y));
  }.
Arguments BiReflexiveRelation.Build_BiReflexiveRelation {A} _ _.
Arguments BiReflexiveRelation.relation_pred {A} _.
Arguments BiReflexiveRelation.pred {A} _.

Lemma bireflexivity_is_prop@{i w j k | i <= k, j <= k, k < w}
  {A:Type@{i}} (R: A → A → hProp@{j}):
  isProp (BiReflexiveRelation.pred@{i j k} R).
Proof.
  intros f g.
  pose (back := coreflexivity_is_prop R (λ x y ↦ (f x y).2) (λ x y ↦ (g x y).2)).
  trocq_path (funext f g). intro x. trocq_path (funext (f x) (g x)). intro y.
  pose (forward := prop_valued_pi_is_prop@{i j k w}
    (λ _ ↦ hProp.witness (R x y)) (f x y).1 (g x y).1).
  assert (components : ∑ p : (f x y).1 = (g x y).1,
    Sig.lift (λ _ ↦ R x y → x = y) p (f x y).2 (g x y).2).
  { exact (forward, Sig.lift_const (p:=forward) (happly (happly back x) y)). }
  (* On two pairs of implications their equality computes to Sig.path. *)
  revert components. elim (f x y) using Sig.Sig_rect. intros a b.
  elim (g x y) using Sig.Sig_rect. intros a' b' [p q]. exact (Sig.path p q).
Defined.

Prod Inductive SymmetricRelation {A:Type} :=
  { relation: Relation A A;
    witness: (∏ (x y:A),
               (relation x y) → (relation y x));
  }.
Arguments SymmetricRelation.Build_SymmetricRelation {A} _ _.
Arguments SymmetricRelation.relation_pred {A} _.
Arguments SymmetricRelation.pred {A} _.

Lemma symmetry_is_prop {A:Type} (R: A → A → hProp):
  isProp (SymmetricRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop. intro x. apply prop_valued_pi_is_prop. intro y.
  apply prop_valued_pi_is_prop. intro r. exact (hProp.witness (R y x)).
Defined.

Prod Inductive AsymmetricRelation {A:Type} :=
  { relation: Relation A A;
    witness: (∏ (x y:A),
               (relation x y) → ¬ (relation y x));
  }.
Arguments AsymmetricRelation.Build_AsymmetricRelation {A} _ _.
Arguments AsymmetricRelation.relation_pred {A} _.
Arguments AsymmetricRelation.pred {A} _.

Lemma asymmetry_is_prop {A:Type} (R: Relation A A):
  isProp (AsymmetricRelation.pred R).
Proof.
  (* For every forward edge, refutations of the reverse edge form a proposition. *)
  apply prop_valued_pi_is_prop. intro x.
  apply prop_valued_pi_is_prop. intro y.
  apply prop_valued_pi_is_prop. intro r.
  exact (hProp.witness (¬ (R y x))).
Defined.

Prod Inductive AntiSymmetricRelation {A:Type} :=
  { relation: Relation A A;
    witness: (∏ (x y:A),
               (relation x y) × (relation y x) → (x = y));
  }.
Arguments AntiSymmetricRelation.Build_AntiSymmetricRelation {A} _ _.
Arguments AntiSymmetricRelation.relation_pred {A} _.
Arguments AntiSymmetricRelation.pred {A} _.

Lemma antisymmetry_is_prop {A:Type} (R: A → A → hProp):
  isProp (AntiSymmetricRelation.pred R).
Proof.
  exact (coreflexivity_is_prop (λ x y ↦ sigma_is_prop (R x y) (λ _ ↦ R y x))).
Defined.

Prod Inductive TransitiveRelation {A:Type} :=
  { relation: Relation A A;
    witness: (∏ (x y z:A),
               (relation x y) → (relation y z) → (relation x z));
  }.
Arguments TransitiveRelation.Build_TransitiveRelation {A} _ _.
Arguments TransitiveRelation.relation_pred {A} _.
Arguments TransitiveRelation.pred {A} _.

Lemma transitivity_is_prop {A:Type} (R: A → A → hProp):
  isProp (TransitiveRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop. intro x. apply prop_valued_pi_is_prop. intro y.
  apply prop_valued_pi_is_prop. intro z. apply prop_valued_pi_is_prop. intro r.
  apply prop_valued_pi_is_prop. intro s. exact (hProp.witness (R x z)).
Defined.

Prod Inductive AntiTransitiveRelation {A:Type} :=
  { relation: Relation A A;
    witness: (∏ (x z:A),
               (∑ (y:A), (relation x y) × (relation y z)) →
               ¬(relation x z));
  }.
Arguments AntiTransitiveRelation.Build_AntiTransitiveRelation {A} _ _.
Arguments AntiTransitiveRelation.relation_pred {A} _.
Arguments AntiTransitiveRelation.pred {A} _.

Lemma antitransitivity_is_prop {A:Type} (R: Relation A A):
  isProp (AntiTransitiveRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop. intro x.
  apply prop_valued_pi_is_prop. intro z.
  apply prop_valued_pi_is_prop. intro edges.
  exact (hProp.witness (¬ (R x z))).
Defined.

Prod Inductive DenseRelation {A:Type} :=
  { relation: Relation A A;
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
Definition density_with_truncated_midpoints {A : Type} (T : Type → Type) (R : Relation A A) :=
  ∏ (x z : A), R x z → T (∑ y : A, R x y × R y z).

Lemma density_with_truncated_midpoints_is_prop {A : Type} (T : Type → Type)
  (truncated_is_prop : ∏ X, isProp (T X)) (R : Relation A A) :
  isProp (density_with_truncated_midpoints T R).
Proof.
  apply prop_valued_pi_is_prop. intro x. apply prop_valued_pi_is_prop. intro z.
  apply prop_valued_pi_is_prop. intro r. apply truncated_is_prop.
Defined.

Prod Inductive EquivalenceRelation {A:Type} :=
  { relation: Relation A A;
    reflexivity: (ReflexiveRelation.pred relation);
    symmetricity: (SymmetricRelation.pred relation);
    transitivity: (TransitiveRelation.pred relation)
  }.
Arguments EquivalenceRelation.Build_EquivalenceRelation {A} _ _ _ _.
Arguments EquivalenceRelation.relation_pred {A} _.
Arguments EquivalenceRelation.reflexivity_pred {A} _ _.
Arguments EquivalenceRelation.symmetricity_pred {A} _ _.
Arguments EquivalenceRelation.pred {A} _ _.

Lemma equivalence_relation_laws_are_prop {A:Type} (R: A → A → hProp):
  isProp (EquivalenceRelation.relation_pred R).
Proof.
  pose (reflexive := {| hProp.type := _; hProp.witness := reflexivity_is_prop R |}).
  pose (symmetric := {| hProp.type := _; hProp.witness := symmetry_is_prop R |}).
  pose (transitive := {| hProp.type := _; hProp.witness := transitivity_is_prop R |}).
  exact (hProp.witness (sigma_is_prop reflexive (λ _ ↦ sigma_is_prop symmetric (λ _ ↦ transitive)))).
Defined.

Theorem reflexive_is_quasi_reflexive {A:Type}:
  @ReflexiveRelation A → @QuasiReflexiveRelation A.
Proof.
  intros [R reflexivity].
  refine '{| QuasiReflexiveRelation.relation := R;
            QuasiReflexiveRelation.witness := _ |}.
  intros x y r.
  exact (@Sig.pair (R x x) (λ _ ↦ (R y y)) (reflexivity x) (reflexivity y)).
Defined.

Univalence Theorem left_and_right_quasi_reflexive_eq_quasi_reflexive
  {A:Type} (R: Relation A A):
    ((LeftQuasiReflexiveRelation.pred R)
       × (RightQuasiReflexiveRelation.pred R)
     = (QuasiReflexiveRelation.pred R)).
Proof.
  ua. equiv_from_qinv.
  unfold LeftQuasiReflexiveRelation.pred.
  unfold RightQuasiReflexiveRelation.pred.
  unfold QuasiReflexiveRelation.pred.
  refine '{| QuasiInvertibleMap.map := _;
             QuasiInvertibleMap.inv := _;
             QuasiInvertibleMap.unit := _;
            QuasiInvertibleMap.counit := _ |}.
  - (* QuasiInvertibleMap.map *)
    intros [lqrefl rqrefl].
    intros x y r.
    exact (@Sig.pair (R x x) (λ _ ↦ (R y y))
             (lqrefl x (Sig.pair y r)) (rqrefl y (Sig.pair x r))).
  - (* QuasiInvertibleMap.inv *)
    intros r.
    refine '(Sig.pair _ _).
    + (* (∏ x : A, (∑ y : A, R x y) → R x x) *)
      intros x [y r0]. exact (Sig.pr1 (r x y r0)).
    + (* (∏ y : A, (∑ x : A, R x y) → R y y) *)
      simpl. intros y [x r0]. exact (Sig.pr2 (r x y r0)).
  - (* QuasiInvertibleMap.unit *)
    intros [lqrefl rqrefl].
    refine '(Sig.path _ (Sig.lift_const _)).
    + trocq_path (funext _ _). intro x.
      trocq_path (funext _ _). intros [y r].
      exact (refl (lqrefl x (y,r))).
    + trocq_path (funext _ _). intro y.
      trocq_path (funext _ _). intros [x r].
      exact (refl (rqrefl y (x,r))).
  - (* QuasiInvertibleMap.counit *)
    intro q.
    trocq_path (funext _ _). intro x.
    trocq_path (funext _ _). intro y.
    trocq_path (funext _ _). intro r.
    exact ((sigma_eta (q x y r))⁻¹%_eq).
Defined.

Univalence Theorem reflexive_and_coreflexive_eq_bireflexive
  {A:Type} (R: Relation A A):
  (ReflexiveRelation.pred R) × (CoReflexiveRelation.pred R)
  = (BiReflexiveRelation.pred R).
Proof.
  ua. equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := _;
             QuasiInvertibleMap.inv := _;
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
    refine '(Sig.path _ (Sig.lift_const (refl (b x y).2))).
    refine '(funext_equiv _ _ _). intro p.
    revert y p. apply (eq_dom_rect x). exact (refl _).
Defined.

Definition equality_is_equivalence_relation (A:Type) : @EquivalenceRelation A :=
  {| EquivalenceRelation.relation := (@eq A);
     EquivalenceRelation.reflexivity := (@refl A);
     EquivalenceRelation.symmetricity := (@Eq.inv A);
     EquivalenceRelation.transitivity := (@Eq.concat A) |}.

Theorem asymmetry_implies_irreflexivity {A:Type} (R: Relation A A):
  AsymmetricRelation.pred R → IrReflexiveRelation.pred R.
Proof.
  intros asym [x loop]. exact (asym x x loop loop).
Defined.

(* Both laws are propositions, so every fiber of the diagonal map is a proposition. *)
Theorem asymmetry_to_irreflexivity_embedding {A:Type} (R: Relation A A)
  (i : IrReflexiveRelation.pred R):
  isProp (Fiber.Fiber (asymmetry_implies_irreflexivity R) i).
Proof.
  intros u v. apply (eqvInv (Fiber.equiv_path u v)).
  refine '(@Sig.pair _ _ (asymmetry_is_prop R (Fiber.pt u) (Fiber.pt v)) _).
  exact (hProp.witness (contr_is_hprop (@eq_in_contr
    (Build_Contr (IrReflexiveRelation.pred R) i (irreflexivity_is_prop R i)) _ _)) _ _).
Defined.

(* Distinct points can be related in both directions without a loop.
   Transitivity turns such a pair of arrows into a loop at x. *)
Univalence Theorem transitive_asymmetry_eq_irreflexivity {A:Type} (R: Relation A A)
  (t : TransitiveRelation.pred R):
  AsymmetricRelation.pred R = IrReflexiveRelation.pred R.
Proof.
  ua. equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := asymmetry_implies_irreflexivity R;
             QuasiInvertibleMap.inv := λ i x y r s ↦ i (x, t x y x r s);
             QuasiInvertibleMap.unit := λ a ↦ asymmetry_is_prop R a _;
             QuasiInvertibleMap.counit := λ i ↦ irreflexivity_is_prop R _ i |}.
Defined.

(* Either endpoint can serve as a midpoint when it carries a loop. *)
Theorem left_quasi_reflexivity_implies_denseness {A : Type} (R : Relation A A) :
  LeftQuasiReflexiveRelation.pred R → DenseRelation.pred R.
Proof.
  intros l x z r. exact (x, (l x (z,r), r)).
Defined.

Theorem right_quasi_reflexivity_implies_denseness {A : Type} (R : Relation A A) :
  RightQuasiReflexiveRelation.pred R → DenseRelation.pred R.
Proof.
  intros h x z r. exact (z, (r, h z (x,r))).
Defined.

Theorem reflexivity_implies_denseness {A : Type} (R : Relation A A) :
  ReflexiveRelation.pred R → DenseRelation.pred R.
Proof. intro h. exact (left_quasi_reflexivity_implies_denseness R (λ x _ ↦ h x)). Defined.

Theorem symmetry_and_transitivity_imply_quasi_reflexivity {A : Type} (R : Relation A A) :
  SymmetricRelation.pred R → TransitiveRelation.pred R → QuasiReflexiveRelation.pred R.
Proof.
  intros s t x y r. pose (back := s x y r).
  exact (t x y x r back, t y x y back r).
Defined.

Theorem coreflexive_iff_symmetric_and_antisymmetric {A : Type} (R : Relation A A) :
  CoReflexiveRelation.pred R ↔ (SymmetricRelation.pred R × AntiSymmetricRelation.pred R).
Proof.
  refine '(_, _).
  - intro c.
    assert (reverse : ∏ x y : A, x = y → R x y → R y x).
    { intros x y p. elim p. intro z. exact (id (R z z)). }
    exact ((λ x y r ↦ reverse x y (c x y r) r), (λ x y rs ↦ c x y rs.1)).
  - intros [s a] x y r. exact (a x y (r, s x y r)).
Defined.

Theorem coreflexivity_implies_transitivity {A : Type} (R : Relation A A) :
  CoReflexiveRelation.pred R → TransitiveRelation.pred R.
Proof. intros c x y z r s. exact (transport (λ w ↦ R w z) (c x y r)⁻¹%_eq s). Defined.

Theorem asymmetric_iff_irreflexive_and_antisymmetric {A : Type} (R : Relation A A) :
  AsymmetricRelation.pred R ↔ (IrReflexiveRelation.pred R × AntiSymmetricRelation.pred R).
Proof.
  refine '(_, _).
  - intro a. refine '(asymmetry_implies_irreflexivity R a, _).
    intros x y [r s]. exact (Zero_rect (λ _ ↦ x = y) (a x y r s)).
  - intros [i a] x y r s.
    exact (i (x, transport (R x) (a x y (r,s))⁻¹%_eq r)).
Defined.

Theorem antitransitivity_implies_irreflexivity {A : Type} (R : Relation A A) :
  AntiTransitiveRelation.pred R → IrReflexiveRelation.pred R.
Proof. intros a [x r]. exact (a x x (x,(r,r)) r). Defined.

(**********************************)
(* Transitivity of incomparability *)
(**********************************)

Definition incomparable {A:Type} (R: Relation A A) (x y:A) :=
  (¬ (R x y)) × (¬ (R y x)).

Section IncomparablePairs.
  Universes a r w.
  Constraint r < w.
  Context {A : Type@{a}} (R : Relation@{a r} A A).
  (* The two negations use the edge universe r and share the upper level w. *)
  Local Notation incomparability := (incomparable@{a r r r r w w r r w w} R).

  Lemma incomparable_is_prop (x y : A) : isProp (incomparability x y).
  Proof.
    exact (hProp.witness (sigma_is_prop (¬ (R x y)) (λ _ ↦ ¬ (R y x)))).
  Defined.

  Theorem incomparable_symmetric : SymmetricRelation.pred incomparability.
  Proof. intros x y h. exact (h.2, h.1). Defined.

  Univalence Theorem incomparable_reflexivity_eq_irreflexivity :
    ReflexiveRelation.pred incomparability = IrReflexiveRelation.pred R.
  Proof.
    apply (iff_hprop_eq
      {| hProp.type := _; hProp.witness := prop_valued_pi_is_prop (λ x ↦ incomparable_is_prop x x) |}
      {| hProp.type := _; hProp.witness := irreflexivity_is_prop R |}).
    refine '(_, _).
    - intros d [x rxx]. exact ((d x).1 rxx).
    - intros i x. exact ((λ rxx ↦ i (x,rxx)), (λ rxx ↦ i (x,rxx))).
  Defined.
End IncomparablePairs.

Prod Inductive TransitiveIncomparabilityRelation@{a r w | r < w}
  {A : Type@{a}} := {
  relation : Relation@{a r} A A;
  witness : TransitiveRelation.pred@{a r} (incomparable@{a r r r r w w r r w w} relation)
}.
Arguments TransitiveIncomparabilityRelation.Build_TransitiveIncomparabilityRelation {A} _ _.
Arguments TransitiveIncomparabilityRelation.relation_pred {A} _.
Arguments TransitiveIncomparabilityRelation.pred {A} _.

Lemma transitive_incomparability_is_prop {A : Type} (R : Relation A A) :
  isProp (TransitiveIncomparabilityRelation.pred R).
Proof.
  exact (transitivity_is_prop (λ x y ↦ {| hProp.type := _; hProp.witness := incomparable_is_prop R x y |})).
Defined.

Definition incomparability_equivalence_relation {A : Type} (R : Relation A A)
  (i : IrReflexiveRelation.pred R) (t : TransitiveIncomparabilityRelation.pred R) :
  @EquivalenceRelation A.
Proof.
  refine '{| EquivalenceRelation.relation := incomparable R;
             EquivalenceRelation.reflexivity := _;
             EquivalenceRelation.symmetricity := incomparable_symmetric R;
             EquivalenceRelation.transitivity := t |}.
  trocq_path (incomparable_reflexivity_eq_irreflexivity R). exact i.
Defined.

Univalence Theorem incomparability_equivalence_laws {A : Type} (R : Relation A A) :
  EquivalenceRelation.relation_pred (incomparable R) =
    (IrReflexiveRelation.pred R × TransitiveIncomparabilityRelation.pred R).
Proof.
  apply (iff_hprop_eq
    {| hProp.type := _; hProp.witness := equivalence_relation_laws_are_prop
      (λ x y ↦ {| hProp.type := _; hProp.witness := incomparable_is_prop R x y |}) |}
    (sigma_is_prop {| hProp.type := _; hProp.witness := irreflexivity_is_prop R |}
      (λ _ ↦ {| hProp.type := _; hProp.witness := transitive_incomparability_is_prop R |}))).
  refine '(_, _).
  - intro laws. assert (i : IrReflexiveRelation.pred R).
    { trocq_path ((incomparable_reflexivity_eq_irreflexivity R)⁻¹%_eq). exact laws.1. }
    exact (i, laws.2.2).
  - intro laws. pose (e := incomparability_equivalence_relation R laws.1 laws.2).
    exact (EquivalenceRelation.reflexivity e,
      (EquivalenceRelation.symmetricity e, EquivalenceRelation.transitivity e)).
Defined.

(* Negative transitivity is transitivity of the pointwise negation of R. *)
Theorem negative_transitivity_implies_transitive_incomparability {A : Type} (R : Relation A A) :
  TransitiveRelation.pred (λ x y ↦ ¬ (R x y)) → TransitiveIncomparabilityRelation.pred R.
Proof.
  intros n x y z xy yz. exact (n x y z xy.1 yz.1, n z y x yz.2 xy.2).
Defined.

Univalence Theorem transitive_incomparability_eq_negative_transitivity
  {A : Type} (R : Relation A A) (t : TransitiveRelation.pred R) :
  TransitiveIncomparabilityRelation.pred R = TransitiveRelation.pred (λ x y ↦ ¬ (R x y)).
Proof.
  apply (iff_hprop_eq {| hProp.type := _; hProp.witness := transitive_incomparability_is_prop R |}
    {| hProp.type := _; hProp.witness := transitivity_is_prop (λ x y ↦ ¬ (R x y)) |}).
  refine '(_, negative_transitivity_implies_transitive_incomparability R).
  intros h x y z nxy nyz rxz.
  pose (xy := (nxy, λ ryx ↦ nyz (t y x z ryx rxz)) : incomparable R x y).
  pose (yz := (nyz, λ rzy ↦ nxy (t x z y rxz rzy)) : incomparable R y z).
  exact ((h x y z xy yz).1 rxz).
Defined.
