From HoTTM.Foundation Require Export Logic.

Definition is_set (A:Type)
  := ∏ (x y: A) (p q: x = y), (p = q).

(** * Categories with hom-sets *)

Definition has_hom_sets (C : Category) := ∏ x y : C, is_set (QuiverH.Hom C x y).

Section Isomorphisms.
  Context {C : Category}.
  Theorem isomorphism_ext (sets : has_hom_sets C) {x y}
    (i j : Isomorphism C x y) (p : Isomorphism.map i = Isomorphism.map j) : i = j.
  Proof.
    revert p. destruct i as [f l s t]. destruct j as [g r u v]. intro p. cbn in p.
    destruct p. destruct (inverses_agree _ l r s v).
    destruct (sets _ _ _ _ s u). destruct (sets _ _ _ _ t v). refl.
  Defined.
End Isomorphisms.

Section FunctorCategory.
  Context (C D : Category) (sets : has_hom_sets D).

  (** Naturality is a family of propositions when the target has hom-sets. *)
  Theorem transformation_ext {F G : Functor C D} (a b : NaturalTransformation F G)
    (components : ∏ x, NaturalTransformation.component a x = NaturalTransformation.component b x) : a = b.
  Proof.
    revert components. destruct a as [a n]. destruct b as [b m]. intro components.
    destruct (funext_equiv a b components).
    apply (ap (λ n ↦ @NaturalTransformation.literal C D F G
      {| component := _; naturality := n |})).
    exact (prop_valued_pi_is_prop (λ x ↦ prop_valued_pi_is_prop (λ y ↦
      prop_valued_pi_is_prop (λ f ↦ sets _ _ _ _))) n m).
  Defined.

  Definition functor_category : Category.
  Proof.
    refine '(Category.literal
      {| Obj := (Functor C D);
         Hom := NaturalTransformation;
         identity := (λ F ↦ Transformation.identity F);
         compose := (λ F G K b a ↦ Transformation.compose b a);
         left_unit := _;
         right_unit := _;
         assoc := _ |}).
    - intros F G a. apply transformation_ext. intro x. apply Category.left_unit.
    - intros F G a. apply transformation_ext. intro x. apply Category.right_unit.
    - intros E F G K c b a. apply transformation_ext. intro x. apply Category.assoc.
  Defined.
End FunctorCategory.
Arguments transformation_ext {C D} sets {F G} a b _.

Definition NaturalIsomorphism {C D : Category} (sets : has_hom_sets D) (F G : Functor C D) :=
  Isomorphism (functor_category C D sets) F G.

Definition component_isomorphism {C D : Category} {sets : has_hom_sets D} {F G : Functor C D}
  (i : NaturalIsomorphism sets F G) (x : C) : Isomorphism D (QuiverMorphism.map0 F x) (QuiverMorphism.map0 G x) :=
  Isomorphism.literal {| map := NaturalTransformation.component (Isomorphism.map i) x;
     inverse := NaturalTransformation.component (Isomorphism.inverse i) x;
     left_inverse := ap (λ a ↦ NaturalTransformation.component a x) (Isomorphism.left_inverse i);
     right_inverse := ap (λ a ↦ NaturalTransformation.component a x) (Isomorphism.right_inverse i) |}.

(** The inverse squares follow by multiplying a naturality square by the
    two component inverses. This also constructs the natural inverse. *)
Definition natural_iso_from_components {C D : Category} (sets : has_hom_sets D) {F G : Functor C D}
  (i : ∏ x : C, Isomorphism D (QuiverMorphism.map0 F x) (QuiverMorphism.map0 G x))
  (n : ∏ x y (f : QuiverH.Hom C x y),
    Category.compose D (QuiverMorphism.map1 G f) (Isomorphism.map (i x)) =
    Category.compose D (Isomorphism.map (i y)) (QuiverMorphism.map1 F f)) : NaturalIsomorphism sets F G.
Proof.
  refine '(@Isomorphism.literal (functor_category C D sets) F G
    {| map := @NaturalTransformation.literal C D F G
         {| component := λ x ↦ Isomorphism.map (i x); naturality := n |};
       inverse := @NaturalTransformation.literal C D G F
         {| component := λ x ↦ Isomorphism.inverse (i x); naturality := _ |};
       left_inverse := _;
       right_inverse := _ |}).
  - intros x y f. unfold Cell.square.
    rewrite <- (Category.left_unit D (QuiverMorphism.map1 F f)). rewrite <- (Isomorphism.left_inverse (i y)).
    rewrite (Category.assoc D (Isomorphism.inverse (i y))).
    rewrite (Category.assoc D (Isomorphism.inverse (i y))). rewrite <- (n x y f).
    rewrite (Category.assoc D (QuiverMorphism.map1 G f)). rewrite (Isomorphism.right_inverse (i x)).
    apply (ap (Category.compose D (Isomorphism.inverse (i y)))). apply Category.right_unit.
  - apply (@transformation_ext C D sets F F). intro x. exact (Isomorphism.left_inverse (i x)).
  - apply (@transformation_ext C D sets G G). intro x. exact (Isomorphism.right_inverse (i x)).
Defined.
