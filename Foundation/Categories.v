From HoTTM.Foundation Require Export Quiver.
Local Open Scope eq_scope.

Local Notation hom := QuiverH.Hom.
Declare Scope category_scope.
Delimit Scope category_scope with cat.

(** Objects live in o and hom-types in h. The unit and associativity laws
    are specified equalities. Sethood of hom-types and further coherence
    can be required separately when a construction uses them. *)
Prod Inductive Category := {
  quiver :> Quiver;
  identity : ∏ (x:Obj), (Hom x x);
  compose : ∏ {x y z:Obj}, Hom y z → Hom x y → Hom x z;
  left_unit : ∏ {x y} (f : Hom x y), compose (identity y) f = f;
  right_unit : ∏ {x y} (f : Hom x y), compose f (identity x) = f;
  assoc : ∏ {a b c d} (h : Hom c d) (g : Hom b c)
            (f : Hom a b), compose (compose h g) f = compose h (compose g f)
}.
Import Category (Obj, Hom).

Notation "'1'" := (Category.identity _) : category_scope.
Notation "g ∘ f" := (Category.compose _ g f) : category_scope.

Definition category_is_quiver : Category → QuiverH := Category.quiver.

Prod Inductive Groupoid := {
  category:> Category;
  inverse: ∏ {a b: Obj}, (Hom a b) → (Hom b a);
  left_inverse: ∏ {a b: Obj} (f: Hom a b),
    (compose (inverse f) f) = (identity a);
  right_inverse: ∏ {a b: Obj} (f: Hom a b),
    (compose f (inverse f)) = (identity b)
}.

Prod Inductive Functor (C D : Category) := {
  quiver_morphism :> QuiverMorphism C D;
  identity : ∏ x : C, QuiverMorphism.map1 quiver_morphism (Category.identity C x) =
                         Category.identity D (QuiverMorphism.map0 quiver_morphism x);
  compose : ∏ {x y z : C} (g : Hom C y z) (f : Hom C x y),
    QuiverMorphism.map1 quiver_morphism (Category.compose C g f) =
    Category.compose D (QuiverMorphism.map1 quiver_morphism g) (QuiverMorphism.map1 quiver_morphism f)
}.

Definition left_inverse_unique (G : Groupoid) {x y : G}
  (f : Hom G x y) (g : Hom G y x)
  (l : Category.compose G g f = Category.identity G x) : g = Groupoid.inverse G f :=
  (Category.right_unit G g)⁻¹ ·
  ap (Category.compose G g) (Groupoid.right_inverse G f)⁻¹ ·
  (Category.assoc G g f (Groupoid.inverse G f))⁻¹ ·
  ap (λ k ↦ Category.compose G k (Groupoid.inverse G f)) l · Category.left_unit G _.

Definition functor_inverse {E G : Groupoid} (F : Functor E G) {x y : E}
  (f : Hom E x y) :
  QuiverMorphism.map1 F (Groupoid.inverse E f) = Groupoid.inverse G (QuiverMorphism.map1 F f) :=
  left_inverse_unique G _ _ ((Functor.compose F (Groupoid.inverse E f) f)⁻¹ ·
    ap (QuiverMorphism.map1 F) (Groupoid.left_inverse E f) · Functor.identity F x).

Definition cancel_postcompose (G : Groupoid) {x y z : G} (h : Hom G y z)
  {f g : Hom G x y} (p : Category.compose G h f = Category.compose G h g) : f = g.
Proof.
  pose (reduce := λ k : Hom G x y ↦
    (Category.assoc G (Groupoid.inverse G h) h k)⁻¹ ·
    ap (λ t ↦ Category.compose G t k) (Groupoid.left_inverse G h) · Category.left_unit G k).
  exact ((reduce f)⁻¹ · ap (Category.compose G (Groupoid.inverse G h)) p · reduce g).
Defined.

(** The triangle and pentagon are additional data. Their targets compare
    equality witnesses, so the ordinary category laws do not provide them. *)
Prod Inductive CategoryCoherence (C : Category) := {
  triangle : ∏ {x y z : C} (g : Hom C y z) (f : Hom C x y),
    Category.assoc C g (Category.identity C y) f · ap (Category.compose C g) (Category.left_unit C f)
      = ap (λ k ↦ Category.compose C k f) (Category.right_unit C g);
  pentagon : ∏ {a b c d e : C} (k : Hom C d e) (h : Hom C c d)
    (g : Hom C b c) (f : Hom C a b),
    Category.assoc C (Category.compose C k h) g f · Category.assoc C k h (Category.compose C g f)
      = ap (λ t ↦ Category.compose C t f) (Category.assoc C k h g) ·
          Category.assoc C k (Category.compose C h g) f · ap (Category.compose C k) (Category.assoc C h g f)
}.

Module Functoriality.
  Definition identity (C : Category) : Functor C C :=
    @Functor.Build_Functor C C (id C) (λ _ _ f ↦ f) (λ _ ↦ refl _) (λ _ _ _ _ _ ↦ refl _).

  Definition compose {E G H : Category} (K : Functor G H) (F : Functor E G) : Functor E H :=
    @Functor.Build_Functor E H (QuiverMorphism.map0 K ∘ QuiverMorphism.map0 F)
      (λ _ _ f ↦ QuiverMorphism.map1 K (QuiverMorphism.map1 F f))
      (λ a ↦ ap (QuiverMorphism.map1 K) (Functor.identity F a) · Functor.identity K _)
      (λ a b c g f ↦ ap (QuiverMorphism.map1 K) (Functor.compose F g f) · Functor.compose K _ _).
End Functoriality.

Definition opposite_category (C : Category) : Category :=
  @Category.Build_Category (Category.Obj C) (relation_converse (Hom C)) (Category.identity C)
    (λ a b c g f ↦ Category.compose C f g)
    (λ _ _ f ↦ Category.right_unit C f) (λ _ _ f ↦ Category.left_unit C f)
    (λ _ _ _ _ h g f ↦ (Category.assoc C f g h)⁻¹).

Definition opposite_groupoid (G : Groupoid) : Groupoid :=
  @Groupoid.Build_Groupoid
    (Category.Obj (opposite_category G))
    (Category.Hom (opposite_category G))
    (Category.identity (opposite_category G))
    (@Category.compose (opposite_category G))
    (@Category.left_unit (opposite_category G))
    (@Category.right_unit (opposite_category G))
    (@Category.assoc (opposite_category G)) (λ _ _ f ↦ Groupoid.inverse G f)
    (λ _ _ f ↦ Groupoid.right_inverse G f) (λ _ _ f ↦ Groupoid.left_inverse G f).

Definition opposite_functor {C D : Category} (F : Functor C D) : Functor (opposite_category C) (opposite_category D) :=
  @Functor.Build_Functor (opposite_category C) (opposite_category D) (QuiverMorphism.map0 F)
    (λ _ _ f ↦ QuiverMorphism.map1 F f)
    (Functor.identity F) (λ _ _ _ g f ↦ Functor.compose F f g).

Definition induce_category {B : Type} (C : Category) (u : B → C) : Category :=
  @Category.Build_Category B (λ x y ↦ Hom C (u x) (u y)) (λ b ↦ Category.identity C (u b))
    (λ _ _ _ g f ↦ Category.compose C g f) (λ _ _ f ↦ Category.left_unit C f)
    (λ _ _ f ↦ Category.right_unit C f) (λ _ _ _ _ h g f ↦ Category.assoc C h g f).

Definition induce_groupoid {B : Type} (G : Groupoid) (u : B → G) : Groupoid :=
  @Groupoid.Build_Groupoid
    (Category.Obj (induce_category G u))
    (Category.Hom (induce_category G u))
    (Category.identity (induce_category G u))
    (@Category.compose (induce_category G u))
    (@Category.left_unit (induce_category G u))
    (@Category.right_unit (induce_category G u))
    (@Category.assoc (induce_category G u)) (λ _ _ f ↦ Groupoid.inverse G f)
    (λ _ _ f ↦ Groupoid.left_inverse G f) (λ _ _ f ↦ Groupoid.right_inverse G f).

Definition induce_functor {B : Type} (C : Category) (u : B → C) : Functor (induce_category C u) C :=
  @Functor.Build_Functor (induce_category C u) C u (λ _ _ f ↦ f) (λ _ ↦ refl _) (λ _ _ _ _ _ ↦ refl _).

(** These three comparisons express how the identity and composition
    witnesses of a functor respect the two unitors and the associator. *)
Prod Inductive FunctorCoherence {C D : Category} (F : Functor C D) := {
  left_unit : ∏ {a b : C} (f : Hom C a b),
    ap (QuiverMorphism.map1 F) (Category.left_unit C f) =
    Functor.compose F (Category.identity C b) f ·
    ap (λ t ↦ Category.compose D t (QuiverMorphism.map1 F f)) (Functor.identity F b) · Category.left_unit D _;
  right_unit : ∏ {a b : C} (f : Hom C a b),
    ap (QuiverMorphism.map1 F) (Category.right_unit C f) =
    Functor.compose F f (Category.identity C a) ·
    ap (Category.compose D (QuiverMorphism.map1 F f)) (Functor.identity F a) · Category.right_unit D _;
  assoc : ∏ {a b c d : C} (h : Hom C c d) (g : Hom C b c) (f : Hom C a b),
    Functor.compose F (Category.compose C h g) f ·
    ap (λ t ↦ Category.compose D t (QuiverMorphism.map1 F f)) (Functor.compose F h g) · Category.assoc D _ _ _
    = ap (QuiverMorphism.map1 F) (Category.assoc C h g f) · Functor.compose F h (Category.compose C g f) ·
      ap (Category.compose D (QuiverMorphism.map1 F h)) (Functor.compose F g f)
}.

Definition precomposition (G : Groupoid) {x y z : G} (f : Hom G x y) :
  QuasiInvertibleMap (Hom G y z) (Hom G x z).
Proof.
  refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
    (λ g ↦ Category.compose G g f) (λ k ↦ Category.compose G k (Groupoid.inverse G f)) _ _).
  - intro g. exact ((Category.assoc G g f (Groupoid.inverse G f) ·
      ap (Category.compose G g) (Groupoid.right_inverse G f) · Category.right_unit G g)⁻¹).
  - intro k. exact (Category.assoc G k (Groupoid.inverse G f) f ·
      ap (Category.compose G k) (Groupoid.left_inverse G f) · Category.right_unit G k).
Defined.

Definition postcomposition (G : Groupoid) {x y z : G} (g : Hom G y z) :
  QuasiInvertibleMap (Hom G x y) (Hom G x z) :=
  @precomposition (opposite_groupoid G) z y x g.

Definition double_inverse (G : Groupoid) {x y : G} (f : Hom G x y) :
  Groupoid.inverse G (Groupoid.inverse G f) = f :=
  (left_inverse_unique G (Groupoid.inverse G f) f (Groupoid.right_inverse G f))⁻¹.

Definition identity_functor_coherence (C : Category) : FunctorCoherence (Functoriality.identity C).
Proof.
  refine '(@FunctorCoherence.Build_FunctorCoherence C C (Functoriality.identity C) _ _ _).
  - intros a b f. exact (ap_id (Category.left_unit C f) · (Eq.unit _)⁻¹).
  - intros a b f. exact (ap_id (Category.right_unit C f) · (Eq.unit _)⁻¹).
  - intros a b c d h g f. pose (p := Category.assoc C h g f).
    exact (Eq.unit p · (ap_id p)⁻¹ · Eq.counit _ · Eq.counit _).
Defined.

Definition induce_category_coherence {B : Type} (C : Category) (coh : CategoryCoherence C) (u : B → C) :
  CategoryCoherence (induce_category C u) :=
  @CategoryCoherence.Build_CategoryCoherence (induce_category C u)
    (λ a b c g f ↦ @CategoryCoherence.triangle C coh (u a) (u b) (u c) g f)
    (λ a b c d e k h g f ↦ @CategoryCoherence.pentagon C coh (u a) (u b) (u c) (u d) (u e) k h g f).

Definition cancel_precompose (G : Groupoid) {x y z : G} (h : Hom G x y)
  {f g : Hom G y z} (p : Category.compose G f h = Category.compose G g h) : f = g :=
  @cancel_postcompose (opposite_groupoid G) z y x h f g p.

Definition induce_opposite_category {B : Type} (C : Category) (u : B → C) :
  opposite_category (induce_category C u) = induce_category (opposite_category C) u := refl _.
