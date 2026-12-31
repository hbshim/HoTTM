From HoTTM Require Import Foundation.
From HoTTM.Mathematics Require Import UnivalentFamilies.
Local Open Scope eq_scope.

Module CategoricalExamples.
  (* Automorphisms of a two-element set, presented by their parity. *)
  Definition add (g f : Two) := match g with Two.zero => f | Two.one =>
    match f with Two.zero => Two.one | Two.one => Two.zero end end.

  Definition arrows : QuiverH :=
    QuiverH.literal {| Obj := One; Hom := λ _ _ ↦ Two |}.
  Definition category : Category.
  Proof.
    refine '(Category.literal
      {| Obj := (QuiverH.Obj arrows);
         Hom := (QuiverH.Hom arrows);
         identity := (λ _ ↦ Two.zero);
         compose := (λ _ _ _ ↦ add);
         left_unit := _;
         right_unit := _;
         assoc := _ |}).
    - intros x y f. exact (refl f).
    - intros x y f. destruct f; exact (refl _).
    - intros a b c d h g f. destruct h; destruct g; destruct f; exact (refl _).
  Defined.
  Definition groupoid : Groupoid.
  Proof.
    refine '(Groupoid.literal
      {| Obj := (Category.Obj category);
         Hom := (Category.Hom category);
         identity := (Category.identity category);
         compose := (@Category.compose category);
         left_unit := (@Category.left_unit category);
         right_unit := (@Category.right_unit category);
         assoc := (@Category.assoc category);
         inverse := (λ _ _ f ↦ f);
         left_inverse := _;
         right_inverse := _ |}).
    - intros x y f. destruct f; exact (refl _).
    - intros x y f. destruct f; exact (refl _).
  Defined.
  Local Notation o := One.pt.
  Local Notation z := Two.zero.
  Local Notation s := Two.one.

  Example flip_square : @Cell.square category o o o o s z z s := refl s.
  Example paste_two_flips : @Cell.square category o o o o z z z z :=
    @Cell.horizontal category o o o o o o s z z s s z s flip_square flip_square.
  Example parity_cube : @Cell.cube category o o o o o o o o s s s s z z z z z z z z
    flip_square flip_square flip_square flip_square (refl z) (refl z) := refl _.
  Example paste_parity_cubes :=
    @CubeBoundary.paste_k groupoid o o o o o o o o o o o o
      s s s s s s z z z z z z z z z z z z z z
      flip_square flip_square (refl z) (refl z) flip_square flip_square (refl z) (refl z)
      flip_square flip_square flip_square (refl _) parity_cube parity_cube.
  Example pair_to_sigma {A : Type} (R : EndoRelation A) (p : EndoRelatedPair R) :
    QuasiInvertibleMap.map (endo_related_pair_sigma_equiv R) p =
      (EndoRelatedPair.dom p, (EndoRelatedPair.cod p, EndoRelatedPair.witness p)) := refl _.
  Example sigma_to_pair {A : Type} (R : EndoRelation A) (x y : A) (r : R x y) :
    QuasiInvertibleMap.inverse (endo_related_pair_sigma_equiv R) (x, (y, r)) =
      @EndoRelatedPair.make A R x y r := refl _.

  Example index_after_unindex (G : QuiverH) (a b : G) := index_unindex_hom G a b.
  Example unindex_after_index (D : QuiverM) := unindex_index_arrow D.
  Example pullback_fibre {X Y Z : Type} (f : X → Z) (u : Y → Z) (y : Y) := Pullback.fiber f u y.
  Example lift_decomposition (A : Type) (G : QuiverH) (F : QuiverMorphism (EqualityQuiver A) G) (x y : A) :=
    Lift.decomposition F x y.
  Example arbitrary_fibres {E A : Type} (f : E → A) {a b : A} (p : a = b)
    (u : Fiber.Fiber f a) (v : Fiber.Fiber f b) := FiberSquare.over f p u v.
  Example projection_fibre {A : Type} (P : A → Type) (x y : ∑ a, P a) (p : x.1 = y.1) :=
    ProjectionLift.compare P x y p.
  Example coordinate_type_refl {A : Type} (P : A → Type) (a : A) (u v : P a) :
    ProjectionLift.coordinate_type P (refl a) u v = (u = v) := refl _.
  Example projection_refl {A : Type} (P : A → Type) (a : A) (u : P a) :
    Fiber.point (@ProjectionLift.realize A P (a,u) (a,u) (refl a) (refl u)) = refl (a,u) := refl _.

  Definition identity_functor := Functoriality.identity category.
  Definition identity_coherence := identity_functor_coherence category.

  Definition comma_object (t : Two) : @IsoComma.object groupoid groupoid groupoid identity_functor identity_functor :=
    (o,(o,t)).
  Example distinct_comparisons (e : comma_object z = comma_object s) : Zero :=
    transport (λ x : @IsoComma.object groupoid groupoid groupoid identity_functor identity_functor ↦
      match x.2.2 with Two.zero => One | Two.one => Zero end) e One.pt.
  Example comma_arrow : @IsoComma.hom groupoid groupoid groupoid identity_functor identity_functor
    (comma_object z) (comma_object s) := (z,(s,refl _)).

  Example mapped_parity_cube := CubeImage.map identity_functor identity_coherence parity_cube.
  Example mapped_refl {A B : Type} (f : A → B) (x : A) :
    EqualityCube.map f (refl_cube x) = refl_cube (f x) := refl _.

  Example flip_lift : @Lift.arrow arrows arrows identity_functor o o s :=
    @canonical_lift arrows arrows identity_functor o o s.
  Example flip_squared : Fiber.point (Lift.compose identity_functor flip_lift flip_lift) = z := refl _.
  Example relative_unit := @LiftLaw.left_unit category category identity_functor identity_coherence o o s flip_lift.
  Example lifted_flip_square : @DiagramLift.square category category identity_functor o o o o s z z s flip_square
    flip_lift (canonical_lift identity_functor z) (canonical_lift identity_functor z) flip_lift :=
    {| Fiber.point := flip_square; Fiber.eq := refl _ |}.
  Definition zero_lift := @canonical_lift arrows arrows identity_functor o o z.
  Definition zero_square : @DiagramLift.square category category identity_functor o o o o z z z z (refl z)
    zero_lift zero_lift zero_lift zero_lift := {| Fiber.point := refl z; Fiber.eq := refl _ |}.
  Example lift_parity_cube : @DiagramLift.cube category category identity_functor identity_coherence
    o o o o o o o o s s s s z z z z z z z z
    flip_square flip_square flip_square flip_square (refl z) (refl z)
    flip_lift flip_lift flip_lift flip_lift zero_lift zero_lift zero_lift zero_lift zero_lift zero_lift zero_lift zero_lift
    lifted_flip_square lifted_flip_square lifted_flip_square lifted_flip_square zero_square zero_square parity_cube.
  Proof. exact {| Fiber.point := refl _; Fiber.eq := refl _ |}. Defined.

  Example fill_parity_face := @GroupoidHorn.fill groupoid o o o o o o o o s s s s z z z z z z z z
    flip_square flip_square flip_square (refl z) (refl z).

  Example equality_coherence_all_types (A : Type) := equality_coherence A.
  Example induced_hom {B : Type} (G : QuiverH) (u : B → G) (x y : B) :
    QuiverH.Hom (induce_quiver G u) x y = QuiverH.Hom G (u x) (u y) := refl _.
  Example induced_object {B : Type} (G : QuiverH) (u : B → G) (x : B) :
    QuiverMorphism.map0 (induce_quiver_morphism G u) x = u x := refl _.
  Example induced_arrow {B : Type} (G : QuiverH) (u : B → G) (x y : B)
    (f : QuiverH.Hom G (u x) (u y)) :
    @QuiverMorphism.map1 _ _ (induce_quiver_morphism G u) x y f = f := refl _.
  Example composite_arrow (E G H : QuiverH) (g : QuiverMorphism G H) (f : QuiverMorphism E G)
    (x y : E) (k : QuiverH.Hom E x y) :
    QuiverMorphism.map1 (QuiverMorphism.compose g f) k = QuiverMorphism.map1 g (QuiverMorphism.map1 f k) := refl _.
  Example morphism_completion (G H : QuiverH) (u : G → H) :
    QuiverMorphism.map0_pred G H u = QuiverMorphism.pred G H u := refl _.
  Example morphism_predicate (G H : QuiverH) (u : G → H) :
    QuiverMorphism.pred G H u =
      (∏ x y : G, QuiverH.Hom G x y → QuiverH.Hom H (u x) (u y)) := refl _.
  Example equivalence_of_quiver_presentations := QuiverPresentation.equivalence.
  Example dependent_cube_as_fibre := @DisplayedCell.cube_coordinate.
  Example coherent_iso_comma := @IsoCommaFunctor.universal.

  Section ConeComputations.
    Context {E H G : Groupoid} (F : Functor E G) (U : Functor H G) (K : QuiverH).
    Local Notation classify := (IsoCommaCone.universal F U K).

    Example evaluate_computes (m : QuiverMorphism K (IsoComma.quiver F U)) :
      classify m = IsoCommaCone.evaluate F U K m := refl _.
    Example assemble_computes (c : IsoCommaCone.cone F U K) :
      Equiv.inverse classify c = IsoCommaCone.assemble F U K c := refl _.
    Example assemble_object (c : IsoCommaCone.cone F U K) (x : K) :
      QuiverMorphism.map0 (Equiv.inverse classify c) x =
        (QuiverMorphism.map0 c.1 x, (QuiverMorphism.map0 c.2.1 x, c.2.2.1 x)) := refl _.
    Example assemble_arrow (c : IsoCommaCone.cone F U K) (x y : K) (f : QuiverH.Hom K x y) :
      QuiverMorphism.map1 (Equiv.inverse classify c) f =
        (QuiverMorphism.map1 c.1 f, (QuiverMorphism.map1 c.2.1 f, c.2.2.2 x y f)) := refl _.
  End ConeComputations.
  Example dependent_square_as_fibre := @DependentEqualitySquare.projection_lifts.

  Section Universes.
    Universes o h i v k. Constraint h <= k. Constraint v <= k.
    Definition display_levels := @DisplayedComposition@{o h i v k}.
  End Universes.
  Section HigherObjects.
    Universes i j. Constraint i < j.
    Example nonset_objects :
      (∏ (A B : EqualityGroupoid@{j} Type@{i}) (p q : QuiverH.Hom (EqGrpd@{j} Type@{i}) A B), p = q) → Zero@{0} :=
      universe_not_set.
    Example distinct_quiver_levels : QuiverH@{i j} ≃ QuiverM@{i j} := QuiverPresentation.equivalence.
    Example projection_square_hom := @equality_pullback_hom.
  End HigherObjects.

  Section EqualityViews.
    Universes i j. Constraint i <= j.
    Context (A : Type@{i}) (B : Type@{j}) (f : A → B) (x y : A) (p : x = y).

    Example underlying_category :
      Groupoid.category (EqualityGroupoid@{i} A) = EqualityCategory@{i} A := refl _.
    Example underlying_quiver :
      Category.quiver (EqualityGroupoid@{i} A) = EqualityQuiver@{i} A := refl _.
    Example equality_hom :
      QuiverH.Hom (EqualityGroupoid@{i} A) x y = (x = y) := refl _.
    Example functor_on_objects :
      @Functor.map0 (EqGrpd@{i} A) (EqGrpd@{j} B) (equality_functor@{i j} f) x = f x := refl _.
    Example functor_on_arrows :
      @Functor.map1 (EqCat@{i} A) (EqCat@{j} B) (equality_functor@{i j} f) x y p = ap f p := refl _.
    Example morphism_on_arrows :
      @QuiverMorphism.map1 (EqQvr@{i} A) (EqQvr@{j} B) (equality_functor@{i j} f) x y p = ap f p := refl _.
  End EqualityViews.

  Definition square_into_strict_propositions@{i |} := @EqualitySquare_sind@{i}.
  Definition cube_into_strict_propositions@{i |} := @EqualityCube_sind@{i}.
  Definition square_into_sets@{i m |} := @EqualitySquare_rec@{i m}.
  Definition cube_into_sets@{i m |} := @EqualityCube_rec@{i m}.
End CategoricalExamples.
