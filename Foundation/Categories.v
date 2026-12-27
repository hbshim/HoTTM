From HoTTM.Foundation Require Export Quiver.
Local Open Scope eq_scope.

(** * Categories *)

Declare Scope category_scope.
Delimit Scope category_scope with cat.

(** Objects live in o and hom-types in h. The unit and associativity laws
    are specified equalities. Sethood of hom-types and further coherence
    can be required separately when a construction uses them. *)
Prod Inductive Category :=
      quiver ( Obj; Hom ) :> Quiver;
    identity : ∏ (x:Obj), (Hom x x);
     compose : ∏ {x y z:Obj},
                 Hom y z → Hom x y → Hom x z
               where "g '∘' f" := (compose g f): category_scope;
   left_unit : ∏ {x y:Obj} (f: Hom x y), ((identity y) ∘ f) = f;
  right_unit : ∏ {x y:Obj} (f: Hom x y), (f ∘ (identity x)) = f;
       assoc : ∏ {x y z w:Obj} (h: Hom z w) (g : Hom y z) (f : Hom x y),
                    ((h ∘ g) ∘ f) = (h ∘ (g ∘ f)).

Notation "g '∘' f" := (Category.compose _ g f): category_scope.

(* [id] is already a keyword. Syntactic abbreviations cannot take a scope.
   Match the existing "'id' C" grammar so %cat selects the categorical identity.*)
Local Notation "'id' C" := (Category.identity C) : category_scope.

Import Category.

(** The triangle and pentagon are additional data. Their targets compare
    equality witnesses, so the ordinary category laws do not provide them. *)
Prod Inductive CategoryCoherence (C : Category) :=
  triangle : ∏ {x y z : C} (g : Hom C y z) (f : Hom C x y),
    ((assoc C g (id C y) f)
       · (ap (λ t : Hom C x y ↦ g ∘ t) (left_unit C f))
     = (ap (λ t : Hom C y z ↦ t ∘ f) (right_unit C g)))%cat;
  pentagon : ∏ {a b c d e : C}
    (k : Hom C d e) (h : Hom C c d) (g : Hom C b c) (f : Hom C a b),
    ((assoc C (k∘h) g f) · (assoc C k h (g∘f))
     = (ap (λ t : Hom C b e ↦ t ∘ f) (assoc C k h g))
       · (assoc C k (h∘g) f)
       · (ap (λ t : Hom C a d ↦ k ∘ t) (assoc C h g f)))%cat.

(** ** Functors *)

Local Notation map0 := QuiverMorphism.map0.
Local Notation map1 := QuiverMorphism.map1.

Prod Inductive Functor (C D : Category) :=
  quiver_morphism ( map0; map1 ) :> QuiverMorphism C D;
  preserves_identity : ∏ (x : C),
    (map1 (id C x) = id D (map0 x))%cat;
  preserves_composition : ∏ {x y z : C} (g : Hom C y z) (f : Hom C x y),
    (map1 (g∘f) = (map1 g) ∘ (map1 f))%cat.

(* In a field body the lambda binds every argument. When applying a projection,
   the object indices declared in braces are implicit. For example,
   map1 F f infers x and y from f : Hom C x y. *)
Module Functoriality.
  Definition identity (C : Category) : Functor C C :=
    Functor.literal
      {| map0 := (id C);
         map1 := (λ (x y : C) (f : Hom C x y) ↦ f);
         preserves_identity := (λ x : C ↦ refl (id C x)%cat);
         preserves_composition :=
           (λ (x y z : C) (g : Hom C y z) (f : Hom C x y) ↦ refl (g∘f)%cat) |}.

  Definition compose {E G H : Category}
    (K : Functor G H) (F : Functor E G) : Functor E H :=
    Functor.literal
      {| map0 := (map0 K ∘ map0 F);
         map1 := (λ (x y : E) (f : Hom E x y) ↦ map1 K (map1 F f));
         preserves_identity :=
           (λ a : E ↦ (ap (map1 K) (Functor.preserves_identity F a))
                      · (Functor.preserves_identity K (map0 F a)));
         preserves_composition :=
           (λ (x y z : E) (g : Hom E y z) (f : Hom E x y) ↦
              (ap (map1 K) (Functor.preserves_composition F g f))
              · (Functor.preserves_composition K (map1 F g) (map1 F f))) |}.
End Functoriality.

(** ** Functor coherence *)

(** These three comparisons express how the identity and composition
    witnesses of a functor respect the two unitors and the associator. *)
Prod Inductive FunctorCoherence {C D : Category} (F : Functor C D) :=
  left_unit : ∏ {a b : C} (f : Hom C a b),
    (ap (map1 F) (left_unit C f)
      = (Functor.preserves_composition F (id C b) f)
        · (ap (λ t : Hom D (map0 F b) (map0 F b) ↦ t ∘ map1 F f)
              (Functor.preserves_identity F b))
        · (left_unit D (map1 F f)))%cat;
  right_unit : ∏ {a b : C} (f : Hom C a b),
    (ap (map1 F) (right_unit C f)
      = (Functor.preserves_composition F f (id C a))
        · (ap (λ t : Hom D (map0 F a) (map0 F a) ↦ map1 F f ∘ t)
              (Functor.preserves_identity F a))
        · (right_unit D (map1 F f)))%cat;
  assoc : ∏ {a b c d : C} (h : Hom C c d) (g : Hom C b c) (f : Hom C a b),
    ((Functor.preserves_composition F (h∘g) f)
       · (ap (λ t : Hom D (map0 F b) (map0 F d) ↦ t ∘ map1 F f)
             (Functor.preserves_composition F h g))
       · (assoc D (map1 F h) (map1 F g) (map1 F f))
     = (ap (map1 F) (assoc C h g f))
       · (Functor.preserves_composition F h (g∘f))
       · (ap (λ t : Hom D (map0 F a) (map0 F c) ↦ map1 F h ∘ t)
             (Functor.preserves_composition F g f)))%cat.

Definition identity_functor_coherence (C : Category) :
  FunctorCoherence (Functoriality.identity C).
Proof.
  exact (@FunctorCoherence.literal C C (Functoriality.identity C)
    {| left_unit :=
         (λ (a b : C) (f : Hom C a b) ↦
            let p := left_unit C f in
            (ap_id p) · (Eq.unit p)⁻¹);
       right_unit :=
         (λ (a b : C) (f : Hom C a b) ↦
            let p := right_unit C f in
            (ap_id p) · (Eq.unit p)⁻¹);
       assoc :=
         (λ (a b c d : C) (h : Hom C c d) (g : Hom C b c) (f : Hom C a b) ↦
            let p := assoc C h g f in
            let q := ap (id (Hom C a d)) p in
            (Eq.unit p) · (ap_id p)⁻¹
            · (Eq.counit q) · (Eq.counit (q · refl (h∘(g∘f))%cat))) |}).
Defined.

(** ** Opposite categories *)

(** Reversing composition exchanges the two unit laws and inverts the associator. *)
Definition opposite_category (C : Category) : Category :=
  Category.literal
    {| Obj := Obj C;
       Hom := relation_converse (Hom C);
       identity := (id C)%cat;
       compose := (λ (x y z : C) (g : Hom C z y) (f : Hom C y x) ↦ (f∘g)%cat);
       left_unit := (λ (x y : C) (f : Hom C y x) ↦ right_unit C f);
       right_unit := (λ (x y : C) (f : Hom C y x) ↦ left_unit C f);
       assoc :=
         (λ (x y z w : C) (h : Hom C w z) (g : Hom C z y) (f : Hom C y x) ↦
            (assoc C f g h)⁻¹) |}.

Definition opposite_functor {C D : Category} (F : Functor C D) :
  Functor (opposite_category C) (opposite_category D) :=
  @Functor.literal (opposite_category C) (opposite_category D)
    {| map0 := map0 F;
       map1 := (λ (x y : C) (f : Hom C y x) ↦ map1 F f);
       preserves_identity := Functor.preserves_identity F;
       preserves_composition :=
         (λ (x y z : C) (g : Hom C z y) (f : Hom C y x) ↦
            Functor.preserves_composition F f g) |}.

(** ** Induced categories *)

(** Pull the hom-types back along u, keeping composition and its laws in C. *)
Definition induce_category {B : Type} (C : Category) (u : B → C) : Category :=
  Category.literal
    {| Obj := B;
       Hom := (λ (x y : B) ↦ Hom C (u x) (u y));
       identity := (λ b : B ↦ (id C (u b))%cat);
       compose :=
         (λ (x y z : B) (g : Hom C (u y) (u z)) (f : Hom C (u x) (u y)) ↦
            (g∘f)%cat);
       left_unit := (λ (x y : B) (f : Hom C (u x) (u y)) ↦ left_unit C f);
       right_unit := (λ (x y : B) (f : Hom C (u x) (u y)) ↦ right_unit C f);
       assoc :=
         (λ (x y z w : B) (h : Hom C (u z) (u w)) (g : Hom C (u y) (u z))
            (f : Hom C (u x) (u y)) ↦ assoc C h g f) |}.

Definition induce_functor {B : Type} (C : Category) (u : B → C) :
  Functor (induce_category C u) C :=
  @Functor.literal (induce_category C u) C
    {| map0 := u;
       map1 := (λ (x y : B) (f : Hom C (u x) (u y)) ↦ f);
       preserves_identity := (λ x : B ↦ refl (id C (u x))%cat);
       preserves_composition :=
         (λ (x y z : B) (g : Hom C (u y) (u z)) (f : Hom C (u x) (u y)) ↦
            refl (g∘f)%cat) |}.

Definition induce_category_coherence {B : Type} (C : Category)
  (coh : CategoryCoherence C) (u : B → C) :
  CategoryCoherence (induce_category C u) :=
  @CategoryCoherence.literal (induce_category C u)
    {| triangle :=
         (λ (x y z : B) (g : Hom C (u y) (u z)) (f : Hom C (u x) (u y)) ↦
            @CategoryCoherence.triangle C coh (u x) (u y) (u z) g f);
       pentagon :=
         (λ (a b c d e : B) (k : Hom C (u d) (u e)) (h : Hom C (u c) (u d))
            (g : Hom C (u b) (u c)) (f : Hom C (u a) (u b)) ↦
            @CategoryCoherence.pentagon C coh (u a) (u b) (u c) (u d) (u e) k h g f) |}.

Theorem induce_opposite_category {B : Type} (C : Category) (u : B → C) :
  opposite_category (induce_category C u) = induce_category (opposite_category C) u.
Proof.
  exact (refl _).
Defined.

(** * Groupoids *)

Prod Inductive Groupoid :=
       category :> Category
         where "g '∘' f" := (compose g f) : category_scope;
        inverse : ∏ {x y: Obj}, (Hom x y) → (Hom y x)
                  where "f '⁻¹'" := (inverse f): category_scope;
   left_inverse : ∏ {x y: Obj} (f: Hom x y), (f⁻¹ ∘ f) = (identity x);
  right_inverse : ∏ {x y: Obj} (f: Hom x y), (f ∘ f⁻¹) = (identity y).

Declare Scope groupoid_scope.
Delimit Scope groupoid_scope with grpd.
Notation "f '⁻¹'" := (Groupoid.inverse _ f): groupoid_scope.

Import Groupoid (inverse, left_inverse, right_inverse).

(** ** Inverses and functors *)

Theorem left_inverse_eq_inverse (G : Groupoid) {x y : G}
  (f : Hom G x y) (g : Hom G y x) :
  ((g∘f) = id G x)%cat → (g = f⁻¹)%grpd.
Proof.
  intros p.
  exact ((right_unit G g)⁻¹
          · (ap (λ t : Hom G y y ↦ (g ∘ t)%cat) ((right_inverse G f)⁻¹))
          · (assoc G g f (f⁻¹)%grpd)⁻¹
          · (ap (λ t : Hom G x x ↦ (t ∘ (f⁻¹)%grpd)%cat) p)
          · (left_unit G _)).
Defined.

Theorem double_inverse (G : Groupoid) {x y : G} (f : Hom G x y) :
  ((f⁻¹)⁻¹ = f)%grpd.
Proof.
  exact (left_inverse_eq_inverse G (f⁻¹)%grpd f (right_inverse G f))⁻¹.
Defined.

Theorem functor_preserves_inverses {E G : Groupoid}
  (F : Functor E G) {x y : E} (f : Hom E x y) :
  (map1 F (f⁻¹) = (map1 F f)⁻¹)%grpd.
Proof.
  exact
    (left_inverse_eq_inverse G _ _
       ((Functor.preserves_composition F (f⁻¹%grpd) f)⁻¹%eq
          · (ap (map1 F) (left_inverse E f))
          · (Functor.preserves_identity F x))).
Defined.

(** ** Opposite groupoids *)

Definition opposite_groupoid (G : Groupoid) : Groupoid :=
  let C := opposite_category G in
  Groupoid.literal
    {| Obj := Obj C;
       Hom := Hom C;
       identity := (id C)%cat;
       compose := (λ (x y z : C) (g : Hom C y z) (f : Hom C x y) ↦ (g∘f)%cat);
       left_unit := @left_unit C;
       right_unit := @right_unit C;
       assoc := @assoc C;
       inverse := (λ (x y : G) (f : Hom G y x) ↦ (f⁻¹)%grpd);
       left_inverse := (λ (x y : G) (f : Hom G y x) ↦ right_inverse G f);
       right_inverse := (λ (x y : G) (f : Hom G y x) ↦ left_inverse G f) |}.

(** ** Induced groupoids *)

Definition induce_groupoid {B : Type} (G : Groupoid) (u : B → G) : Groupoid :=
  let C := induce_category G u in
  Groupoid.literal
    {| Obj := Obj C;
       Hom := Hom C;
       identity := (id C)%cat;
       compose := (λ (x y z : C) (g : Hom C y z) (f : Hom C x y) ↦ (g∘f)%cat);
       left_unit := @left_unit C;
       right_unit := @right_unit C;
       assoc := @assoc C;
       inverse := (λ (x y : B) (f : Hom G (u x) (u y)) ↦ (f⁻¹)%grpd);
       left_inverse := (λ (x y : B) (f : Hom G (u x) (u y)) ↦ left_inverse G f);
       right_inverse := (λ (x y : B) (f : Hom G (u x) (u y)) ↦ right_inverse G f) |}.

(** ** Cancellation and composition *)

(** A monic arrow cancels on the left and an epic arrow on the right.
    These cancellation laws require no sethood assumption on the hom-types. *)
Theorem groupoid_morphism_is_monic (G : Groupoid) {x y z : G} (h : Hom G y z)
  {f g : Hom G x y} : ((h∘f) = (h∘g))%cat → (f = g).
Proof.
  intros p.
  pose
    (reduce :=
       λ k : Hom G x y ↦
         (assoc G (h⁻¹)%grpd h k)⁻¹
         · (ap (λ t : Hom G y y ↦ (t ∘ k)%cat) (left_inverse G h))
         · (left_unit G k)).
  exact ((reduce f)⁻¹
         · (ap (λ t : Hom G x z ↦ ((h⁻¹ : Hom G z y)%grpd ∘ t)%cat) p)
         · (reduce g)).
Defined.

Theorem groupoid_morphism_is_epic (G : Groupoid) {x y z : G} (h : Hom G x y)
  {f g : Hom G y z} : ((f∘h) = (g∘h))%cat → (f = g).
Proof.
  intros p.
  pose
    (reduce :=
       λ k : Hom G y z ↦
         (assoc G k h (h⁻¹)%grpd)
         · (ap (λ t : Hom G y y ↦ (k ∘ t)%cat) (right_inverse G h))
         · (right_unit G k)).
  exact ((reduce f)⁻¹
         · (ap (λ t : Hom G x z ↦ (t ∘ (h⁻¹ : Hom G y x)%grpd)%cat) p)
         · (reduce g)).
Defined.

(** Precomposition by the inverse gives a quasi-inverse to precomposition by f. *)
Definition precomposition (G : Groupoid) {x y z : G} (f : Hom G x y) :
  QuasiInvertibleMap (Hom G y z) (Hom G x z).
Proof.
  exact (QuasiInvertibleMap.literal
    {| map := (λ g : Hom G y z ↦ (g∘f)%cat);
       inverse := (λ k : Hom G x z ↦ (k ∘ (f⁻¹)%grpd)%cat);
       unit :=
         (λ g : Hom G y z ↦
            (assoc G g f (f⁻¹)%grpd
             · (ap (λ t : Hom G y y ↦ (g ∘ t)%cat) (right_inverse G f))
             · (right_unit G g))⁻¹);
       counit :=
         (λ k : Hom G x z ↦
            (assoc G k (f⁻¹)%grpd f)
            · (ap (λ t : Hom G x x ↦ (k ∘ t)%cat) (left_inverse G f))
            · (right_unit G k)) |}).
Defined.

Definition postcomposition (G : Groupoid) {x y z : G} (g : Hom G y z) :
  QuasiInvertibleMap (Hom G x y) (Hom G x z) :=
  @precomposition (opposite_groupoid G) z y x g.
