From HoTTM.Foundation Require Export Quotient.

Definition PropRelation (A B : Type) := A → B → HProp.
Definition exists_merely {A : Type} (P : A → Type) : HProp := merely (∑ a, P a).
Definition rel_comp {A B C : Type} (R : PropRelation A B) (S : PropRelation B C) : PropRelation A C :=
  λ a c ↦ merely (relation_composite (λ x y ↦ HProp.carrier (R x y)) (λ y z ↦ HProp.carrier (S y z)) a c).
Definition rel_comp_intro {A B C : Type} {R : PropRelation A B} {S : PropRelation B C}
  {a b c} (r : R a b) (s : S b c) : rel_comp R S a c :=
  ptr (@Sig.pair _ (λ b ↦ R a b × S b c) b (r,s)).
Definition rel_comp_rec {A B C : Type} {R : PropRelation A B} {S : PropRelation B C} {a c}
  (P : HProp) (f : ∏ b, R a b → S b c → P) : rel_comp R S a c → P :=
  PropTrunc_rec (HProp.witness P) (λ x ↦ f x.1 x.2.1 x.2.2).
(* Mere density gives the inclusion from R into its composite. Transitivity
   gives the reverse inclusion because R is proposition-valued. *)
Theorem transitive_merely_dense_iff_idempotent {A : Type} (R : PropRelation A A) :
  (TransitiveRelation.pred R × MerelyDenseRelation.pred R) ↔ (rel_comp R R = R).
Proof.
  refine '(_, _).
  - intros [t d]. refine '(funext_equiv _ _ _). intro x.
    refine '(funext_equiv _ _ _). intro z. apply hprop_ext.
    refine '(_, d x z). apply rel_comp_rec. intros y r s. exact (t x y z r s).
  - intro p. refine '(_, _).
    + intros x y z r s.
      exact (transport (λ S : PropRelation A A ↦ HProp.carrier (S x z)) p
        (@rel_comp_intro A A A R R x y z r s)).
    + intros x z r.
      exact (transport (λ S : PropRelation A A ↦ HProp.carrier (S x z)) p⁻¹%_eq r).
Defined.

Definition rel_comp_assoc {A B C D} (R : PropRelation A B) (S : PropRelation B C)
  (T : PropRelation C D) a d : rel_comp (rel_comp R S) T a d ↔ rel_comp R (rel_comp S T) a d.
Proof.
  refine '(_, _).
  - apply rel_comp_rec. intros c rs t.
    refine '(rel_comp_rec _ _ rs).
    intros b r s. exact (rel_comp_intro r (rel_comp_intro s t)).
  - change (rel_comp R (rel_comp S T) a d → rel_comp (rel_comp R S) T a d).
    apply rel_comp_rec. intros b r st.
    refine '(rel_comp_rec _ _ st).
    intros c s t. exact (rel_comp_intro (rel_comp_intro r s) t).
Defined.

Definition image_pred {A B : Type} (f : A → B) (b : B) : HProp := merely (Fiber.Fiber f b).
Definition image {A B : Type} (f : A → B) := ∑ b : B, image_pred f b.
Definition corestrict_image {A B : Type} (f : A → B) (a : A) : image f :=
  (f a,ptr {| Fiber.point := a; Fiber.eq := refl _ |}).
Definition surjective {A B : Type} (f : A → B) := ∏ b, image_pred f b.
Definition image_factor {A B : Type} (f : A → B) (a : A) : (corestrict_image f a).1 = f a := refl _.
Definition corestrict_surjective {A B : Type} (f : A → B) : surjective (corestrict_image f).
Proof.
  intros [b e]. refine '(PropTrunc_rec prop_trunc_is_prop _ e).
  intro witness. elim witness. intros a p.
  apply ptr. refine '{| Fiber.point := a; Fiber.eq := _ |}.
  apply (Equiv.inverse (sigma_eq_equiv _ _)).
  exact (@Sig.pair _ _ p (prop_trunc_is_prop _ _)).
Defined.

Definition quotient_surjective {A} (R : EndoRelation A) : surjective (@quot A R) :=
  quotient_ind_prop (image_pred (@quot A R))
    (λ a ↦ ptr {| Fiber.point := a; Fiber.eq := refl _ |}).

Definition quotient_effective {A : Type} (R : PropRelation A A)
  (e : EquivalenceRelation.relation_pred (λ x y ↦ HProp.carrier (R x y))) (a b : A) :
  (@quot A (λ x y ↦ HProp.carrier (R x y)) a = quot b) ↔ R a b.
Proof.
  pose (r := e.1).
  pose (s := e.2.1).
  pose (t := e.2.2).
  pose (lift := @FreeEqGrpdRel_rec A (λ x y ↦ HProp.carrier (R x y)) HProp (R a)
    (λ w ↦ let x := EndoRelatedPair.dom w in let y := EndoRelatedPair.cod w in let l := EndoRelatedPair.witness w in
      hprop_ext (R a x) (R a y) (λ m ↦ t a x y m l, λ m ↦ t a y x m (s x y l)))).
  refine '(_, λ l ↦ Quotient.cocone l).
  intro p. refine '(PropTrunc_rec (HProp.witness (R a b)) _ (mere_eq_of_set_trunc_eq _ _ _ p)).
  intro q. exact (transport (λ z ↦ HProp.carrier (lift z)) q (r a)).
Defined.

Definition quotient_binary_operation {A : Type} {R : EndoRelation A} (f : A → A → A)
  (l : ∏ a a', R a a' → ∏ b, R (f a b) (f a' b))
  (r : ∏ a b b', R b b' → R (f a b) (f a b')) : SetQuotient R → SetQuotient R → SetQuotient R :=
  quotient_descend2 (quotient_is_set R) (λ a b ↦ quot (f a b))
    (λ a a' p b ↦ Quotient.cocone (l a a' p b)) (λ a b b' p ↦ Quotient.cocone (r a b b' p)).

Definition quotient_eq_equiv {A : Type} (R : PropRelation A A)
  (e : EquivalenceRelation.relation_pred (λ x y ↦ HProp.carrier (R x y))) (a b : A) :
  HProp.carrier (R a b) ≃ (@quot A (λ x y ↦ HProp.carrier (R x y)) a = quot b) :=
  equiv_inverse (iff_hprop_eq_equiv {| HProp.carrier := _; HProp.witness := quotient_is_set _ _ _ |} (R a b) (quotient_effective R e a b)).

Section QuotientKernel.
  Context {A B : Type} (hB : is_set B) (f : A → B) (R : EndoRelation A)
    (sound : ∏ a b, R a b → f a = f b)
    (complete : ∏ a b, f a = f b → R a b).

  Definition quotient_factor_map : SetQuotient R → B := Quotient.rec R B hB f sound.
  Definition quotient_factor_point (a : A) : quotient_factor_map (quot a) = f a := refl _.

  Definition quotient_factor_injective : ∏ x y, quotient_factor_map x = quotient_factor_map y → x = y.
  Proof.
    refine '(quotient_ind_prop2 (λ x y ↦ {| HProp.carrier := quotient_factor_map x = quotient_factor_map y → x=y;
      HProp.witness := λ k l ↦ funext_equiv _ _ (λ p ↦ quotient_is_set R x y (k p) (l p)) |}) _).
    exact (λ a b p ↦ Quotient.cocone (complete a b p)).
  Defined.

  Definition quotient_factor_embedding (b : B) (s t : Fiber.Fiber quotient_factor_map b) : s=t.
  Proof.
    apply (Equiv.inverse (Fiber.eq_equiv s t)).
    refine '(@Sig.pair _ _ (quotient_factor_injective (Fiber.point s) (Fiber.point t) (Fiber.eq s · (Fiber.eq t)⁻¹)%_eq) _).
    apply hB.
  Defined.
End QuotientKernel.

(** Comparability of a binary relation. Each disjunction asserts mere
    existence of an alternative. Semiconnexity also admits equality. *)
Prod Inductive SemiconnexRelation@{a r s | a <= s, r <= s} {A : Type@{a}} := {
  relation : EndoRelation@{a r} A;
  witness : ∏ x y : A, PropTrunc@{s} (Sum@{s} (Sum@{r} (relation x y) (relation y x)) (eq@{a} x y))
}.
Arguments SemiconnexRelation.Build_SemiconnexRelation {A} _ _.
Arguments SemiconnexRelation.relation_pred {A} _.
Arguments SemiconnexRelation.pred {A} _.

Prod Inductive ConnexRelation@{a r |} {A : Type@{a}} := {
  relation : EndoRelation@{a r} A;
  witness : ∏ x y : A, PropTrunc@{r} (Sum@{r} (relation x y) (relation y x))
}.
Arguments ConnexRelation.Build_ConnexRelation {A} _ _.
Arguments ConnexRelation.relation_pred {A} _.
Arguments ConnexRelation.pred {A} _.

Lemma semiconnexity_is_prop {A : Type} (R : EndoRelation A) : is_prop (SemiconnexRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop. intro x. apply prop_valued_pi_is_prop. intro y.
  exact prop_trunc_is_prop.
Defined.

Lemma connexity_is_prop {A : Type} (R : EndoRelation A) : is_prop (ConnexRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop. intro x. apply prop_valued_pi_is_prop. intro y.
  exact prop_trunc_is_prop.
Defined.

Theorem connexity_implies_semiconnexity {A : Type} (R : EndoRelation A) :
  ConnexRelation.pred R → SemiconnexRelation.pred R.
Proof.
  intros c x y. exact (PropTrunc_rec prop_trunc_is_prop (λ d ↦ ptr (Sum.inl d)) (c x y)).
Defined.

Theorem connexity_implies_reflexivity {A : Type} (R : PropRelation A A) :
  ConnexRelation.pred R → ReflexiveRelation.pred R.
Proof.
  intros c x. refine '(PropTrunc_rec (HProp.witness (R x x)) _ (c x x)).
  intros [r|r]; exact r.
Defined.

Theorem semiconnexity_and_reflexivity_imply_connexity {A : Type} (R : EndoRelation A) :
  SemiconnexRelation.pred R → ReflexiveRelation.pred R → ConnexRelation.pred R.
Proof.
  intros c d x y. refine '(PropTrunc_rec prop_trunc_is_prop _ (c x y)).
  intros [direction|p].
  - exact (ptr direction).
  - exact (ptr (Sum.inl (transport (R x) p (d x)))).
Defined.

Univalence Theorem connexity_eq_semiconnexity_and_reflexivity {A : Type} (R : PropRelation A A) :
  ConnexRelation.pred R = (SemiconnexRelation.pred R × ReflexiveRelation.pred R).
Proof.
  apply (iff_hprop_eq {| HProp.carrier := _; HProp.witness := connexity_is_prop R |}
    (and {| HProp.carrier := _; HProp.witness := semiconnexity_is_prop R |}
         {| HProp.carrier := _; HProp.witness := reflexivity_is_prop R |})).
  exact ((λ c ↦ (connexity_implies_semiconnexity R c, connexity_implies_reflexivity R c)),
    (λ p ↦ semiconnexity_and_reflexivity_imply_connexity R p.1 p.2)).
Defined.

Theorem semiconnexity_implies_coreflexivity_of_incomparability {A : Type} (s : is_set A)
  (R : EndoRelation A) : SemiconnexRelation.pred R → CoreflexiveRelation.pred (incomparable R).
Proof.
  intros c x y n. refine '(PropTrunc_rec (s x y) _ (c x y)).
  intros [[r|r]|p].
  - exact (initial_to _ (n.1 r)).
  - exact (initial_to _ (n.2 r)).
  - exact p.
Defined.

Theorem semiconnexity_of_coreflexive_incomparability {A : Type} (R : EndoRelation A)
  (h : CoreflexiveRelation.pred (incomparable R)) : SemiconnexRelation.pred R.
Proof.
  intros x y. apply (dne (merely ((R x y + R y x) + (x = y)))). intro none.
  refine '(none (ptr (Sum.inr (h x y _)))).
  exact ((λ xy ↦ none (ptr (Sum.inl (Sum.inl xy)))), (λ yx ↦ none (ptr (Sum.inl (Sum.inr yx))))).
Defined.

Theorem reverse_of_unrelated_connex_pair {A : Type} (R : PropRelation A A)
  (c : ConnexRelation.pred R) (x y : A) (n : ¬ (R x y)) : R y x.
Proof.
  refine '(PropTrunc_rec (HProp.witness (R y x)) _ (c x y)).
  intros [xy|yx]. exact (initial_to _ (n xy)). exact yx.
Defined.

Theorem connexity_of_reverse_on_unrelated_pairs {A : Type} (R : EndoRelation A)
  (h : ∏ x y, (¬ (R x y)) → R y x) : ConnexRelation.pred R.
Proof.
  intros x y. apply (dne (merely (R x y + R y x))). intro neither.
  exact (neither (ptr (Sum.inr (h x y (λ xy ↦ neither (ptr (Sum.inl xy))))))).
Defined.

Theorem comparison_at_distinct_points {A : Type} (R : EndoRelation A)
  (c : SemiconnexRelation.pred R) (x y : A) (n : ¬ (x = y)) : PropTrunc (R x y + R y x).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (c x y)).
  intros [edge|p]. exact (ptr edge). exact (initial_to _ (n p)).
Defined.

Theorem semiconnexity_of_comparison_at_distinct_points {A : Type} (s : is_set A)
  (d : has_decidable_equality A s) (R : EndoRelation A)
  (c : ∏ x y : A, (¬ (x = y)) → PropTrunc (R x y + R y x)) : SemiconnexRelation.pred R.
Proof.
  intros x y. destruct (d x y) as [p|n].
  - exact (ptr (Sum.inr p)).
  - exact (PropTrunc_rec prop_trunc_is_prop (λ edge ↦ ptr (Sum.inl edge)) (c x y n)).
Defined.

Univalence Theorem incomparability_eq_equality {A : Type} (s : is_set A) (R : EndoRelation A)
  (i : IrreflexiveRelation.pred R) (c : SemiconnexRelation.pred R) (x y : A) :
  incomparable R x y = (x = y).
Proof.
  apply (iff_hprop_eq {| HProp.carrier := _; HProp.witness := incomparability_is_prop R x y |}
    {| HProp.carrier := x = y; HProp.witness := s x y |}).
  refine '(_, _).
  - exact (semiconnexity_implies_coreflexivity_of_incomparability s R c x y).
  - intro p. exact (transport (incomparable R x) p ((λ r ↦ i (x,r)), (λ r ↦ i (x,r)))).
Defined.

(** Positive cotransitivity tests every intermediate point. Negative
    transitivity is the existing transitivity predicate on the complement. *)
Prod Inductive CotransitiveRelation@{a r |} {A : Type@{a}} := {
  relation : EndoRelation@{a r} A;
  witness : ∏ x y z : A, relation x z → PropTrunc@{r} (Sum@{r} (relation x y) (relation y z))
}.
Arguments CotransitiveRelation.Build_CotransitiveRelation {A} _ _.
Arguments CotransitiveRelation.relation_pred {A} _.
Arguments CotransitiveRelation.pred {A} _.

Lemma cotransitivity_is_prop {A : Type} (R : EndoRelation A) : is_prop (CotransitiveRelation.pred R).
Proof.
  apply prop_valued_pi_is_prop. intro x. apply prop_valued_pi_is_prop. intro y.
  apply prop_valued_pi_is_prop. intro z. apply prop_valued_pi_is_prop. intro r.
  exact prop_trunc_is_prop.
Defined.

Theorem cotransitivity_implies_negative_transitivity {A : Type} (R : EndoRelation A) :
  CotransitiveRelation.pred R → TransitiveRelation.pred (λ x y ↦ ¬ (R x y)).
Proof.
  intros c x y z nxy nyz xz. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (c x y z xz)).
  intros [xy|yz]. exact (nxy xy). exact (nyz yz).
Defined.

Theorem negative_transitivity_implies_cotransitivity {A : Type} (R : EndoRelation A) :
  TransitiveRelation.pred (λ x y ↦ ¬ (R x y)) → CotransitiveRelation.pred R.
Proof.
  intros n x y z xz. apply (dne (merely (R x y + R y z))). intro neither.
  exact (n x y z (λ xy ↦ neither (ptr (Sum.inl xy))) (λ yz ↦ neither (ptr (Sum.inr yz))) xz).
Defined.
