(** * Isomorphisms, univalence and universal objects
    Mac Lane I.1, I.4, II.4 and III.1. HoTT Book §§9.1–9.2.
    The earlier category and diagram algebra also applies to higher hom-types.
    The hom-set hypothesis below singles out ordinary category theory. *)
From HoTTM.Foundation Require Export RelationalComposition.

Definition has_hom_sets (C : Category) := ∏ x y : C, is_set (IndexedQuiver.hom C x y).

Prod Inductive Isomorphism (C : Category) (x y : C) := {
  map : IndexedQuiver.hom C x y;
  inverse : IndexedQuiver.hom C y x;
  left_inverse : Category.compose C inverse map = Category.identity C x;
  right_inverse : Category.compose C map inverse = Category.identity C y
}.
Arguments Isomorphism.map {C x y} _.
Arguments Isomorphism.inverse {C x y} _.
Arguments Isomorphism.left_inverse {C x y} _.
Arguments Isomorphism.right_inverse {C x y} _.

Section Isomorphisms.
  Context {C : Category}.
  Local Notation Hom := (IndexedQuiver.hom C).
  Local Infix "∘" := (Category.compose C) : category_scope.
  Local Open Scope category_scope.

  Definition identity_isomorphism (x : C) : Isomorphism C x x :=
    {| Isomorphism.map := Category.identity C x; Isomorphism.inverse := Category.identity C x;
       Isomorphism.left_inverse := Category.left_unit C _; Isomorphism.right_inverse := Category.left_unit C _ |}.

  Definition inverse_isomorphism {x y} (i : Isomorphism C x y) : Isomorphism C y x :=
    {| Isomorphism.map := Isomorphism.inverse i; Isomorphism.inverse := Isomorphism.map i;
       Isomorphism.left_inverse := Isomorphism.right_inverse i; Isomorphism.right_inverse := Isomorphism.left_inverse i |}.

  (** A left inverse and a right inverse of the same arrow agree. *)
  Theorem inverses_agree {x y : C} (f : Hom x y) (l r : Hom y x)
    (left : l ∘ f = Category.identity C x) (right : f ∘ r = Category.identity C y) : l = r.
  Proof.
    exact ((Category.right_unit C l)⁻¹ · ap (Category.compose C l) right⁻¹ ·
      (Category.assoc C l f r)⁻¹ · ap (λ k ↦ k ∘ r) left · Category.left_unit C r)%_eq.
  Defined.

  Theorem cancel_isomorphism_left {x y z : C} (i : Isomorphism C y z) {f g : Hom x y}
    (p : Isomorphism.map i ∘ f = Isomorphism.map i ∘ g) : f = g.
  Proof.
    pose (reduce := λ k : Hom x y ↦ ((Category.assoc C (Isomorphism.inverse i) (Isomorphism.map i) k)⁻¹ ·
      ap (λ u ↦ u ∘ k) (Isomorphism.left_inverse i) · Category.left_unit C k)%_eq).
    exact ((reduce f)⁻¹ · ap (Category.compose C (Isomorphism.inverse i)) p · reduce g)%_eq.
  Defined.

  Theorem isomorphism_ext (sets : has_hom_sets C) {x y}
    (i j : Isomorphism C x y) (p : Isomorphism.map i = Isomorphism.map j) : i = j.
  Proof.
    revert p. destruct i as [f l s t]. destruct j as [g r u v]. intro p. cbn in p.
    destruct p. destruct (inverses_agree _ l r s v).
    destruct (sets _ _ _ _ s u). destruct (sets _ _ _ _ t v). refl.
  Defined.

  Definition compose_isomorphism {x y z} (j : Isomorphism C y z) (i : Isomorphism C x y) :
    Isomorphism C x z.
  Proof.
    refine '{| Isomorphism.map := Isomorphism.map j ∘ Isomorphism.map i;
      Isomorphism.inverse := Isomorphism.inverse i ∘ Isomorphism.inverse j |}.
    - rewrite (Category.assoc C). rewrite <- (Category.assoc C (Isomorphism.inverse j)).
      rewrite (Isomorphism.left_inverse j). rewrite (Category.left_unit C).
      exact (Isomorphism.left_inverse i).
    - rewrite (Category.assoc C). rewrite <- (Category.assoc C (Isomorphism.map i)).
      rewrite (Isomorphism.right_inverse i). rewrite (Category.left_unit C).
      exact (Isomorphism.right_inverse j).
  Defined.

  Definition eq_to_iso {x y : C} (p : x = y) : Isomorphism C x y :=
    eq_dom_rect x (λ y _ ↦ Isomorphism C x y) (identity_isomorphism x) y p.
End Isomorphisms.

Definition functor_isomorphism {C D : Category} (F : Functor C D) {x y} (i : Isomorphism C x y) :
  Isomorphism D (QuiverMorphism.obj F x) (QuiverMorphism.obj F y) :=
  {| Isomorphism.map := QuiverMorphism.hom F (Isomorphism.map i);
     Isomorphism.inverse := QuiverMorphism.hom F (Isomorphism.inverse i);
     Isomorphism.left_inverse := ((Functor.compose F _ _)⁻¹ · ap (QuiverMorphism.hom F) (Isomorphism.left_inverse i) · Functor.identity F x)%_eq;
     Isomorphism.right_inverse := ((Functor.compose F _ _)⁻¹ · ap (QuiverMorphism.hom F) (Isomorphism.right_inverse i) · Functor.identity F y)%_eq |}.

(** The comparison must be the canonical one. Object sethood is a separate condition. *)
Definition categorically_univalent (C : Category) := ∏ x y : C, is_equiv (@eq_to_iso C x y).

Definition object_eq_equiv_iso {C : Category} (u : categorically_univalent C) (x y : C) :
  (x = y) ≃ Isomorphism C x y := equiv_sigma_isequiv _ _ (@eq_to_iso C x y, u x y).

(** Lifting each isomorphism to an equality, with its prescribed image,
    suffices. Normalizing a lift at the identity gives a left inverse by
    equality induction. The given lifts already supply a right inverse. *)
Theorem univalence_from_iso_lifts {C : Category}
  (lift : ∏ (x y : C) (i : Isomorphism C x y), ∑ p : x = y, eq_to_iso p = i) :
  categorically_univalent C.
Proof.
  intros x y. apply (quasi_inverse_to_half_adjoint _). apply (quasi_inverse_iff_bi_inverse _).2.
  refine '{| BiInverse.left := {| LeftInverse.inverse := λ i : Isomorphism C x y ↦
    ((lift x x (identity_isomorphism x)).1⁻¹ · (lift x y i).1)%_eq |};
    BiInverse.right := {| RightInverse.inverse := λ i : Isomorphism C x y ↦ (lift x y i).1;
                          RightInverse.counit := λ i ↦ (lift x y i).2 |} |}.
  intro p. elim p using eq_rect. intro z. exact (Eq.linv _)⁻¹%_eq.
Defined.

Section FunctorCategory.
  Context (C D : Category) (sets : has_hom_sets D).

  (** Naturality is a family of propositions when the target has hom-sets. *)
  Theorem transformation_ext {F G : Functor C D} (a b : NaturalTransformation F G)
    (components : ∏ x, NaturalTransformation.component a x = NaturalTransformation.component b x) : a = b.
  Proof.
    revert components. destruct a as [a n]. destruct b as [b m]. intro components.
    destruct (funext_equiv a b components).
    apply (ap (@NaturalTransformation.Build_NaturalTransformation C D F G _)).
    exact (prop_valued_pi_is_prop (λ x ↦ prop_valued_pi_is_prop (λ y ↦
      prop_valued_pi_is_prop (λ f ↦ sets _ _ _ _))) n m).
  Defined.

  Definition functor_category : Category.
  Proof.
    refine '(@Category.Build_Category
      {| IndexedQuiver.obj := Functor C D; IndexedQuiver.hom := NaturalTransformation |}
      (λ F ↦ Transformation.identity F) (λ F G K b a ↦ Transformation.compose b a) _ _ _).
    - intros F G a. apply transformation_ext. intro x. apply Category.left_unit.
    - intros F G a. apply transformation_ext. intro x. apply Category.right_unit.
    - intros E F G K c b a. apply transformation_ext. intro x. apply Category.assoc.
  Defined.
End FunctorCategory.
Arguments transformation_ext {C D} sets {F G} a b _.

Definition NaturalIsomorphism {C D : Category} (sets : has_hom_sets D) (F G : Functor C D) :=
  Isomorphism (functor_category C D sets) F G.

Definition component_isomorphism {C D : Category} {sets : has_hom_sets D} {F G : Functor C D}
  (i : NaturalIsomorphism sets F G) (x : C) : Isomorphism D (QuiverMorphism.obj F x) (QuiverMorphism.obj G x) :=
  {| Isomorphism.map := NaturalTransformation.component (Isomorphism.map i) x;
     Isomorphism.inverse := NaturalTransformation.component (Isomorphism.inverse i) x;
     Isomorphism.left_inverse := ap (λ a ↦ NaturalTransformation.component a x) (Isomorphism.left_inverse i);
     Isomorphism.right_inverse := ap (λ a ↦ NaturalTransformation.component a x) (Isomorphism.right_inverse i) |}.

(** The inverse squares follow by multiplying a naturality square by the
    two component inverses. This also constructs the natural inverse. *)
Definition natural_iso_from_components {C D : Category} (sets : has_hom_sets D) {F G : Functor C D}
  (i : ∏ x : C, Isomorphism D (QuiverMorphism.obj F x) (QuiverMorphism.obj G x))
  (n : ∏ x y (f : IndexedQuiver.hom C x y),
    Category.compose D (QuiverMorphism.hom G f) (Isomorphism.map (i x)) =
    Category.compose D (Isomorphism.map (i y)) (QuiverMorphism.hom F f)) : NaturalIsomorphism sets F G.
Proof.
  refine '(@Isomorphism.Build_Isomorphism (functor_category C D sets) F G
    (@NaturalTransformation.Build_NaturalTransformation _ _ F G (λ x ↦ Isomorphism.map (i x)) n)
    (@NaturalTransformation.Build_NaturalTransformation _ _ G F (λ x ↦ Isomorphism.inverse (i x)) _) _ _).
  - intros x y f. unfold Cell.square.
    rewrite <- (Category.left_unit D (QuiverMorphism.hom F f)). rewrite <- (Isomorphism.left_inverse (i y)).
    rewrite (Category.assoc D (Isomorphism.inverse (i y))).
    rewrite (Category.assoc D (Isomorphism.inverse (i y))). rewrite <- (n x y f).
    rewrite (Category.assoc D (QuiverMorphism.hom G f)). rewrite (Isomorphism.right_inverse (i x)).
    apply (ap (Category.compose D (Isomorphism.inverse (i y)))). apply Category.right_unit.
  - apply (transformation_ext sets). intro x. exact (Isomorphism.left_inverse (i x)).
  - apply (transformation_ext sets). intro x. exact (Isomorphism.right_inverse (i x)).
Defined.

Definition product_category (C D : Category) : Category.
Proof.
  refine '(@Category.Build_Category
    {| IndexedQuiver.obj := C × D;
       IndexedQuiver.hom := λ x y : C × D ↦ IndexedQuiver.hom C x.1 y.1 × IndexedQuiver.hom D x.2 y.2 |}
    (λ x ↦ (Category.identity C x.1, Category.identity D x.2))
    (λ x y z g f ↦ (Category.compose C g.1 f.1, Category.compose D g.2 f.2)) _ _ _).
  - intros x y [f g]. cbn. rewrite (Category.left_unit C f). rewrite (Category.left_unit D g). exact (refl _).
  - intros x y [f g]. cbn. rewrite (Category.right_unit C f). rewrite (Category.right_unit D g). exact (refl _).
  - intros a b c d h g f. cbn. rewrite (Category.assoc C h.1 g.1 f.1).
    rewrite (Category.assoc D h.2 g.2 f.2). exact (refl _).
Defined.

Definition fully_faithful {C D : Category} (F : Functor C D) :=
  ∏ x y : C, is_equiv (@QuiverMorphism.hom C D F x y).

Definition essentially_surjective {C D : Category} (F : Functor C D) :=
  ∏ y : D, PropTrunc (∑ x : C, Isomorphism D (QuiverMorphism.obj F x) y).

(** A fully faithful functor with specified representatives determines a
    quasi-inverse by conjugating arrows by their comparison isomorphisms.
    The truncated essential-surjectivity statement alone supplies no choices. *)
Prod Inductive CategoryEquivalence (C D : Category) := {
  functor : Functor C D;
  hom_equivalence : fully_faithful functor;
  representative : ∏ y : D, ∑ x : C, Isomorphism D (QuiverMorphism.obj functor x) y
}.
Arguments CategoryEquivalence.functor {C D} _.
Arguments CategoryEquivalence.hom_equivalence {C D} _ _ _.
Arguments CategoryEquivalence.representative {C D} _ _.

Definition equivalence_essentially_surjective {C D : Category} (e : CategoryEquivalence C D) :
  essentially_surjective (CategoryEquivalence.functor e) := λ y ↦ ptr (CategoryEquivalence.representative e y).

(** A terminal object represents the constant singleton functor on the opposite category. *)
Definition is_terminal (C : Category) (t : C) := ∏ x : C, is_contractible (IndexedQuiver.hom C x t).
Definition is_initial (C : Category) (i : C) := is_terminal (opposite_category C) i.

Prod Inductive TerminalObject (C : Category) := {
  obj : C;
  witness : is_terminal C obj
}.
Arguments TerminalObject.obj {C} _.
Arguments TerminalObject.witness {C} _ _.

Definition terminal_isomorphism {C : Category} {s t : C} (hs : is_terminal C s) (ht : is_terminal C t) :
  Isomorphism C s t :=
  {| Isomorphism.map := (ht s).1; Isomorphism.inverse := (hs t).1;
     Isomorphism.left_inverse := (((hs s).2 _)⁻¹ · (hs s).2 (Category.identity C s))%_eq;
     Isomorphism.right_inverse := (((ht t).2 _)⁻¹ · (ht t).2 (Category.identity C t))%_eq |}.

Theorem terminal_objects_form_prop {C : Category} (u : categorically_univalent C) : is_prop (TerminalObject C).
Proof.
  intros [s hs] [t ht].
  pose (p := Equiv.inverse (object_eq_equiv_iso u s t) (terminal_isomorphism hs ht)).
  destruct p. apply (ap (TerminalObject.Build_TerminalObject C _)).
  exact (prop_valued_pi_is_prop (λ x ↦ HProp.witness (contractibility_prop _)) hs ht).
Defined.
