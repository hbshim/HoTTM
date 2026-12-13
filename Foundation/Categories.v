From HoTTM.Foundation Require Export Graphs.
Local Open Scope eq_scope.

(** Objects live in o and hom-types in h. The unit and associativity laws
    are specified equalities. Sethood of hom-types and further coherence
    can be required separately when a construction uses them. *)
Prod Inductive Category@{o h |} := {
  graph :> IndexedGraph@{o h};
  identity : ∏ x : graph, IndexedGraph.hom graph x x;
  compose : ∏ {x y z : graph}, IndexedGraph.hom graph y z → IndexedGraph.hom graph x y → IndexedGraph.hom graph x z;
  left_unit : ∏ {x y} (f : IndexedGraph.hom graph x y), compose (identity y) f = f;
  right_unit : ∏ {x y} (f : IndexedGraph.hom graph x y), compose f (identity x) = f;
  assoc : ∏ {a b c d} (h : IndexedGraph.hom graph c d) (g : IndexedGraph.hom graph b c)
    (f : IndexedGraph.hom graph a b), compose (compose h g) f = compose h (compose g f)
}.
Arguments Category.compose _ {x y z} _ _.
Arguments Category.left_unit _ {x y} _.
Arguments Category.right_unit _ {x y} _.
Arguments Category.assoc _ {a b c d} _ _ _.

Prod Inductive Groupoid@{o h |} := {
  category :> Category@{o h};
  inverse : ∏ {a b : category}, IndexedGraph.hom category a b → IndexedGraph.hom category b a;
  left_inverse : ∏ {a b} (f : IndexedGraph.hom category a b),
    Category.compose category (inverse f) f = Category.identity category a;
  right_inverse : ∏ {a b} (f : IndexedGraph.hom category a b),
    Category.compose category f (inverse f) = Category.identity category b
}.
Arguments Groupoid.inverse _ {a b} _.
Arguments Groupoid.left_inverse _ {a b} _.
Arguments Groupoid.right_inverse _ {a b} _.

Prod Inductive Functor (C D : Category) := {
  graph_map :> GraphMap C D;
  identity : ∏ x : C, GraphMap.hom graph_map (Category.identity C x) =
                         Category.identity D (GraphMap.obj graph_map x);
  compose : ∏ {x y z : C} (g : IndexedGraph.hom C y z) (f : IndexedGraph.hom C x y),
    GraphMap.hom graph_map (Category.compose C g f) =
    Category.compose D (GraphMap.hom graph_map g) (GraphMap.hom graph_map f)
}.
Arguments Functor.identity {C D} _ _.
Arguments Functor.compose {C D} _ {x y z} _ _.

Definition left_inverse_unique (G : Groupoid) {x y : G}
  (f : IndexedGraph.hom G x y) (g : IndexedGraph.hom G y x)
  (l : Category.compose G g f = Category.identity G x) : g = Groupoid.inverse G f :=
  (Category.right_unit G g)⁻¹ ·
  ap (Category.compose G g) (Groupoid.right_inverse G f)⁻¹ ·
  (Category.assoc G g f (Groupoid.inverse G f))⁻¹ ·
  ap (λ k ↦ Category.compose G k (Groupoid.inverse G f)) l · Category.left_unit G _.

Definition functor_inverse {E G : Groupoid} (F : Functor E G) {x y : E}
  (f : IndexedGraph.hom E x y) :
  GraphMap.hom F (Groupoid.inverse E f) = Groupoid.inverse G (GraphMap.hom F f) :=
  left_inverse_unique G _ _ ((Functor.compose F (Groupoid.inverse E f) f)⁻¹ ·
    ap (GraphMap.hom F) (Groupoid.left_inverse E f) · Functor.identity F x).

Definition cancel_postcompose (G : Groupoid) {x y z : G} (h : IndexedGraph.hom G y z)
  {f g : IndexedGraph.hom G x y} (p : Category.compose G h f = Category.compose G h g) : f = g.
Proof.
  pose (reduce := λ k : IndexedGraph.hom G x y ↦
    (Category.assoc G (Groupoid.inverse G h) h k)⁻¹ ·
    ap (λ t ↦ Category.compose G t k) (Groupoid.left_inverse G h) · Category.left_unit G k).
  exact ((reduce f)⁻¹ · ap (Category.compose G (Groupoid.inverse G h)) p · reduce g).
Defined.

(** The triangle and pentagon are additional data. Their targets compare
    equality witnesses, so the ordinary category laws do not provide them. *)
Prod Inductive CategoryCoherence (C : Category) := {
  triangle : ∏ {x y z : C} (g : IndexedGraph.hom C y z) (f : IndexedGraph.hom C x y),
    Category.assoc C g (Category.identity C y) f · ap (Category.compose C g) (Category.left_unit C f)
      = ap (λ k ↦ Category.compose C k f) (Category.right_unit C g);
  pentagon : ∏ {a b c d e : C} (k : IndexedGraph.hom C d e) (h : IndexedGraph.hom C c d)
    (g : IndexedGraph.hom C b c) (f : IndexedGraph.hom C a b),
    Category.assoc C (Category.compose C k h) g f · Category.assoc C k h (Category.compose C g f)
      = ap (λ t ↦ Category.compose C t f) (Category.assoc C k h g) ·
          Category.assoc C k (Category.compose C h g) f · ap (Category.compose C k) (Category.assoc C h g f)
}.

Module Functoriality.
  Definition identity (C : Category) : Functor C C :=
    @Functor.Build_Functor C C (GraphMorphism.identity C) (λ _ ↦ refl _) (λ _ _ _ _ _ ↦ refl _).

  Definition compose {E G H : Category} (K : Functor G H) (F : Functor E G) : Functor E H :=
    @Functor.Build_Functor E H (GraphMorphism.compose K F)
      (λ a ↦ ap (GraphMap.hom K) (Functor.identity F a) · Functor.identity K _)
      (λ a b c g f ↦ ap (GraphMap.hom K) (Functor.compose F g f) · Functor.compose K _ _).
End Functoriality.

Definition opposite_category (C : Category) : Category :=
  @Category.Build_Category (opposite_graph C) (Category.identity C)
    (λ a b c g f ↦ Category.compose C f g)
    (λ _ _ f ↦ Category.right_unit C f) (λ _ _ f ↦ Category.left_unit C f)
    (λ _ _ _ _ h g f ↦ (Category.assoc C f g h)⁻¹).

Definition opposite_groupoid (G : Groupoid) : Groupoid :=
  @Groupoid.Build_Groupoid (opposite_category G) (λ _ _ f ↦ Groupoid.inverse G f)
    (λ _ _ f ↦ Groupoid.right_inverse G f) (λ _ _ f ↦ Groupoid.left_inverse G f).

Definition opposite_functor {C D : Category} (F : Functor C D) : Functor (opposite_category C) (opposite_category D) :=
  @Functor.Build_Functor (opposite_category C) (opposite_category D) (opposite_graph_map F)
    (Functor.identity F) (λ _ _ _ g f ↦ Functor.compose F f g).

Definition reindex_category {B : Type} (C : Category) (u : B → C) : Category :=
  @Category.Build_Category (graph_reindex C u) (λ b ↦ Category.identity C (u b))
    (λ _ _ _ g f ↦ Category.compose C g f) (λ _ _ f ↦ Category.left_unit C f)
    (λ _ _ f ↦ Category.right_unit C f) (λ _ _ _ _ h g f ↦ Category.assoc C h g f).

Definition reindex_groupoid {B : Type} (G : Groupoid) (u : B → G) : Groupoid :=
  @Groupoid.Build_Groupoid (reindex_category G u) (λ _ _ f ↦ Groupoid.inverse G f)
    (λ _ _ f ↦ Groupoid.left_inverse G f) (λ _ _ f ↦ Groupoid.right_inverse G f).

Definition reindex_functor {B : Type} (C : Category) (u : B → C) : Functor (reindex_category C u) C :=
  @Functor.Build_Functor (reindex_category C u) C (reindex_map C u) (λ _ ↦ refl _) (λ _ _ _ _ _ ↦ refl _).

(** These three comparisons express how the identity and composition
    witnesses of a functor respect the two unitors and the associator. *)
Prod Inductive FunctorCoherence {C D : Category} (F : Functor C D) := {
  left_unit : ∏ {a b : C} (f : IndexedGraph.hom C a b),
    ap (GraphMap.hom F) (Category.left_unit C f) =
    Functor.compose F (Category.identity C b) f ·
    ap (λ t ↦ Category.compose D t (GraphMap.hom F f)) (Functor.identity F b) · Category.left_unit D _;
  right_unit : ∏ {a b : C} (f : IndexedGraph.hom C a b),
    ap (GraphMap.hom F) (Category.right_unit C f) =
    Functor.compose F f (Category.identity C a) ·
    ap (Category.compose D (GraphMap.hom F f)) (Functor.identity F a) · Category.right_unit D _;
  assoc : ∏ {a b c d : C} (h : IndexedGraph.hom C c d) (g : IndexedGraph.hom C b c) (f : IndexedGraph.hom C a b),
    Functor.compose F (Category.compose C h g) f ·
    ap (λ t ↦ Category.compose D t (GraphMap.hom F f)) (Functor.compose F h g) · Category.assoc D _ _ _
    = ap (GraphMap.hom F) (Category.assoc C h g f) · Functor.compose F h (Category.compose C g f) ·
      ap (Category.compose D (GraphMap.hom F h)) (Functor.compose F g f)
}.

Definition precomposition (G : Groupoid) {x y z : G} (f : IndexedGraph.hom G x y) :
  QuasiInvertibleMap (IndexedGraph.hom G y z) (IndexedGraph.hom G x z).
Proof.
  refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
    (λ g ↦ Category.compose G g f) (λ k ↦ Category.compose G k (Groupoid.inverse G f)) _ _).
  - intro g. exact ((Category.assoc G g f (Groupoid.inverse G f) ·
      ap (Category.compose G g) (Groupoid.right_inverse G f) · Category.right_unit G g)⁻¹).
  - intro k. exact (Category.assoc G k (Groupoid.inverse G f) f ·
      ap (Category.compose G k) (Groupoid.left_inverse G f) · Category.right_unit G k).
Defined.

Definition postcomposition (G : Groupoid) {x y z : G} (g : IndexedGraph.hom G y z) :
  QuasiInvertibleMap (IndexedGraph.hom G x y) (IndexedGraph.hom G x z) :=
  @precomposition (opposite_groupoid G) z y x g.

Definition double_inverse (G : Groupoid) {x y : G} (f : IndexedGraph.hom G x y) :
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

Definition reindex_coherence {B : Type} (C : Category) (coh : CategoryCoherence C) (u : B → C) :
  CategoryCoherence (reindex_category C u) :=
  @CategoryCoherence.Build_CategoryCoherence (reindex_category C u)
    (λ a b c g f ↦ @CategoryCoherence.triangle C coh (u a) (u b) (u c) g f)
    (λ a b c d e k h g f ↦ @CategoryCoherence.pentagon C coh (u a) (u b) (u c) (u d) (u e) k h g f).

Definition cancel_precompose (G : Groupoid) {x y z : G} (h : IndexedGraph.hom G x y)
  {f g : IndexedGraph.hom G y z} (p : Category.compose G f h = Category.compose G g h) : f = g :=
  @cancel_postcompose (opposite_groupoid G) z y x h f g p.

Definition reindex_opposite {B : Type} (C : Category) (u : B → C) :
  opposite_category (reindex_category C u) = reindex_category (opposite_category C) u := refl _.
