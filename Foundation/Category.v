From HoTTM.Foundation Require Export Quiver.
Local Open Scope eq_scope.

(** * Categories *)

Declare Scope category_scope.
Delimit Scope category_scope with cat.

(** Objects live in o and hom-types in h. The unit and associativity laws
    are specified equalities. Sethood of hom-types and further coherence
    can be required separately when a construction uses them. *)
(** @math [2.1.10] Objects, arrows, identities and composition. *)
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
Notation "'id' C" := (Category.identity C) : category_scope.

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

(** @math [2.1.20] Object and arrow maps preserving the two operations. *)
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

(** * Isomorphisms and universal objects
    Mac Lane I.1, I.4, II.4 and III.1. HoTT Book §§9.1–9.2.
    Only the chosen arrow needs an inverse. *)

Prod Inductive Isomorphism (C : Category) (x y : C) :=
  map : QuiverH.Hom C x y;
  inverse : QuiverH.Hom C y x;
  left_inverse : Category.compose C inverse map = Category.identity C x;
  right_inverse : Category.compose C map inverse = Category.identity C y.

Section Isomorphisms.
  Context {C : Category}.
  Local Notation Hom := (QuiverH.Hom C).
  Local Open Scope category_scope.

  Definition identity_isomorphism (x : C) : Isomorphism C x x :=
    Isomorphism.literal {| map := Category.identity C x; inverse := Category.identity C x;
       left_inverse := Category.left_unit C _; right_inverse := Category.left_unit C _ |}.

  Definition inverse_isomorphism {x y} (i : Isomorphism C x y) : Isomorphism C y x :=
    Isomorphism.literal {| map := Isomorphism.inverse i; inverse := Isomorphism.map i;
       left_inverse := Isomorphism.right_inverse i; right_inverse := Isomorphism.left_inverse i |}.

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

  Definition compose_isomorphism {x y z} (j : Isomorphism C y z) (i : Isomorphism C x y) :
    Isomorphism C x z.
  Proof.
    refine 'Isomorphism.literal {| map := Isomorphism.map j ∘ Isomorphism.map i;
      inverse := Isomorphism.inverse i ∘ Isomorphism.inverse j |}.
    - rewrite (Category.assoc C). rewrite <- (Category.assoc C (Isomorphism.inverse j)).
      rewrite (Isomorphism.left_inverse j). rewrite (Category.left_unit C).
      exact (Isomorphism.left_inverse i).
    - rewrite (Category.assoc C). rewrite <- (Category.assoc C (Isomorphism.map i)).
      rewrite (Isomorphism.right_inverse i). rewrite (Category.left_unit C).
      exact (Isomorphism.right_inverse j).
  Defined.

  (** @math [2.1.40] Equality of objects gives an isomorphism. *)
  Definition eq_to_iso {x y : C} (p : x = y) : Isomorphism C x y :=
    eq_dom_rect x (λ y _ ↦ Isomorphism C x y) (identity_isomorphism x) y p.
End Isomorphisms.

Definition functor_isomorphism {C D : Category} (F : Functor C D) {x y} (i : Isomorphism C x y) :
  Isomorphism D (map0 F x) (map0 F y) :=
  Isomorphism.literal
    {| map := map1 F (Isomorphism.map i);
       inverse := map1 F (Isomorphism.inverse i);
       left_inverse :=
         ((Functor.preserves_composition F (Isomorphism.inverse i) (Isomorphism.map i))⁻¹
          · ap (map1 F) (Isomorphism.left_inverse i) · Functor.preserves_identity F x)%_eq;
       right_inverse :=
         ((Functor.preserves_composition F (Isomorphism.map i) (Isomorphism.inverse i))⁻¹
          · ap (map1 F) (Isomorphism.right_inverse i) · Functor.preserves_identity F y)%_eq |}.

Definition product_category (C D : Category) : Category.
Proof.
  refine '(Category.literal
    {| Obj := (C × D);
       Hom := (λ x y : C × D ↦ Category.Hom C x.1 y.1 × Category.Hom D x.2 y.2);
       identity := (λ x ↦ (Category.identity C x.1, Category.identity D x.2));
       compose := (λ x y z g f ↦ (Category.compose C g.1 f.1, Category.compose D g.2 f.2));
       left_unit := _;
       right_unit := _;
       assoc := _ |}).
  - intros x y [f g]. cbn. rewrite (Category.left_unit C f). rewrite (Category.left_unit D g). exact (refl _).
  - intros x y [f g]. cbn. rewrite (Category.right_unit C f). rewrite (Category.right_unit D g). exact (refl _).
  - intros a b c d h g f. cbn. rewrite (Category.assoc C h.1 g.1 f.1).
    rewrite (Category.assoc D h.2 g.2 f.2). exact (refl _).
Defined.

(** A terminal object represents the constant singleton functor on the opposite category. *)
Definition is_terminal (C : Category) (t : C) := ∏ x : C, is_contractible (QuiverH.Hom C x t).
Definition is_initial (C : Category) (i : C) := is_terminal (opposite_category C) i.

Prod Inductive TerminalObject (C : Category) :=
  obj : C;
  witness : is_terminal C obj.

(** @math [2.1.50] Two terminal objects are canonically isomorphic. *)
Definition terminal_isomorphism {C : Category} {s t : C} (hs : is_terminal C s) (ht : is_terminal C t) :
  Isomorphism C s t :=
  Isomorphism.literal {| map := (ht s).1; inverse := (hs t).1;
     left_inverse := (((hs s).2 _)⁻¹ · (hs s).2 (Category.identity C s))%_eq;
     right_inverse := (((ht t).2 _)⁻¹ · (ht t).2 (Category.identity C t))%_eq |}.

(** ** Categorical univalence and specified equivalences

    The half-adjoint equivalence predicate is already available on maps.
    Bundling the canonical map with its evidence comes later. *)

(** The comparison must be the canonical one. Object sethood is a separate condition. *)
(** @math [2.2.10] Recover equality from isomorphism via the inverse of `eq_to_iso`. *)
Definition categorically_univalent (C : Category) := ∏ x y : C, HalfAdjointEquivalence (@eq_to_iso C x y).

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

Definition fully_faithful {C D : Category} (F : Functor C D) :=
  ∏ x y : C, HalfAdjointEquivalence (@QuiverMorphism.map1 C D F x y).

(** A fully faithful functor with specified representatives determines a
    quasi-inverse by conjugating arrows by their comparison isomorphisms.
    The truncated essential-surjectivity statement alone supplies no choices. *)
Prod Inductive CategoryEquivalence (C D : Category) :=
  functor : Functor C D;
  hom_equivalence : fully_faithful functor;
  representative : ∏ y : D, ∑ x : C, Isomorphism D (QuiverMorphism.map0 functor x) y.

(** * Squares, pasting and cubes *)

Module Cell.
Section InCategory.
  Context (C : Category).
  Local Notation Hom := (QuiverH.Hom C).
  Local Open Scope category_scope.

  Definition square {a b c d : C} (f : Hom a b) (g : Hom a c) (h : Hom b d) (k : Hom c d) :=
    h ∘ f = k ∘ g.

  Definition horizontal {a b c d e i : C} {f : Hom a b} {g : Hom a c} {h : Hom b d}
    {k : Hom c d} {f' : Hom b e} {j : Hom e i} {k' : Hom d i}
    (s : square f g h k) (t : square f' h j k') : square (f' ∘ f) g j (k' ∘ k) :=
    (Category.assoc C j f' f)⁻¹ · ap (λ m ↦ m ∘ f) t · Category.assoc C k' h f ·
    ap (λ m ↦ k' ∘ m) s · (Category.assoc C k' k g)⁻¹.

  Definition vertical {a b c d e i : C} {f : Hom a b} {g : Hom a c} {h : Hom b d}
    {k : Hom c d} {g' : Hom c e} {h' : Hom d i} {k' : Hom e i}
    (s : square f g h k) (t : square k g' h' k') : square f (g' ∘ g) (h' ∘ h) k' :=
    Category.assoc C h' h f · ap (λ m ↦ h' ∘ m) s · (Category.assoc C h' k g)⁻¹ ·
    ap (λ m ↦ m ∘ g) t · Category.assoc C k' g' g.

  Definition transpose {a b c d : C} {f : Hom a b} {g : Hom a c} {h : Hom b d} {k : Hom c d}
    (s : square f g h k) : square g f k h := (s⁻¹)%eq.

  Definition horizontal_id {a b : C} (f : Hom a b) :
    square (Category.identity C a) f f (Category.identity C b) :=
    Category.right_unit C f · (Category.left_unit C f)⁻¹.

  Definition vertical_id {a b : C} (f : Hom a b) :
    square f (Category.identity C a) (Category.identity C b) f :=
    Category.left_unit C f · (Category.right_unit C f)⁻¹.

  Definition whisker_before {a b c d e : C} (u : Hom e a) {f : Hom a b} {g : Hom a c}
    {h : Hom b d} {k : Hom c d} (s : square f g h k) :
    h ∘ (f ∘ u) = k ∘ (g ∘ u) :=
    (Category.assoc C h f u)⁻¹ · ap (λ m ↦ m ∘ u) s · Category.assoc C k g u.

  Definition whisker_after {a b c d e : C} (v : Hom d e) {f : Hom a b} {g : Hom a c}
    {h : Hom b d} {k : Hom c d} (s : square f g h k) :
    v ∘ (h ∘ f) = v ∘ (k ∘ g) := ap (λ m ↦ v ∘ m) s.

  (** Coordinates increase in the order i,j,k. For example i10 changes i
      at j=1,k=0. Every route is bracketed last ∘ (middle ∘ first). *)
  Section Cube.
    Context {a b c d e f g h : C}
      {i00 : Hom a b} {i10 : Hom c d} {i01 : Hom e f} {i11 : Hom g h}
      {j00 : Hom a c} {j10 : Hom b d} {j01 : Hom e g} {j11 : Hom f h}
      {k00 : Hom a e} {k10 : Hom b f} {k01 : Hom c g} {k11 : Hom d h}
      (ij0 : square i00 j00 j10 i10) (ij1 : square i01 j01 j11 i11)
      (ik0 : square i00 k00 k10 i01) (ik1 : square i10 k01 k11 i11)
      (jk0 : square j00 k00 k01 j01) (jk1 : square j10 k10 k11 j11).

    Definition via_213 : k11 ∘ (j10 ∘ i00) = i11 ∘ (j01 ∘ k00) :=
      whisker_after k11 ij0 · whisker_before j00 ik1 · whisker_after i11 jk0.
    Definition via_132 : k11 ∘ (j10 ∘ i00) = i11 ∘ (j01 ∘ k00) :=
      whisker_before i00 jk1 · whisker_after j11 ik0 · whisker_before k00 ij1.
    Definition cube := via_213 = via_132.
  End Cube.
End InCategory.

  Definition map {C D : Category} (F : Functor C D) {a b c d : C}
    {f : QuiverH.Hom C a b} {g : QuiverH.Hom C a c}
    {h : QuiverH.Hom C b d} {k : QuiverH.Hom C c d} (s : square C f g h k) :
    square D (map1 F f) (map1 F g) (map1 F h) (map1 F k) :=
    (Functor.preserves_composition F h f)⁻¹ · ap (map1 F) s · Functor.preserves_composition F k g.
  (** Changing four boundary edges acts on the commutativity witness by
      substitution. This operation applies at any dimension of the hom-types. *)
  Definition reedge {C : Category} {a b c d : C}
    {f F : QuiverH.Hom C a b} {g G : QuiverH.Hom C a c}
    {h H : QuiverH.Hom C b d} {k K : QuiverH.Hom C c d}
    (u : f = F) (v : g = G) (w : h = H) (x : k = K) (s : square C f g h k) : square C F G H K.
  Proof. destruct u. destruct v. destruct w. destruct x. exact s. Defined.

  Local Definition reverse_five {A : Type} {a b c d e f : A}
    (l : b=a) (p : b=c) (m : c=d) (q : d=e) (r : f=e) :
    (l⁻¹ · p · m · q · r⁻¹)⁻¹ = r · q⁻¹ · m⁻¹ · p⁻¹ · l.
  Proof. destruct l. destruct p. destruct m. destruct q. destruct r. exact (refl _). Defined.

  Definition transpose_pasting {C : Category} {a b c d e i : C}
    {f : QuiverH.Hom C a b} {g : QuiverH.Hom C a c} {h : QuiverH.Hom C b d}
    {k : QuiverH.Hom C c d} {f' : QuiverH.Hom C b e} {j : QuiverH.Hom C e i} {k' : QuiverH.Hom C d i}
    (s : square C f g h k) (t : square C f' h j k') :
    transpose C (horizontal C s t) = vertical C (transpose C s) (transpose C t).
  Proof.
    pose (pre := λ m : QuiverH.Hom C b i ↦ Category.compose C m f). pose (post := Category.compose C k' (x:=a)).
    refine '(reverse_five _ _ _ _ _ · _).
    exact (ap (λ v ↦ v · Category.assoc C j f' f)
      (horizontal_eq_composition (ap (λ z ↦ z · (Category.assoc C k' h f)⁻¹)
        (ap (Eq.concat (Category.assoc C k' k g)) (ap_inv post s)⁻¹)) (ap_inv pre t)⁻¹)).
  Defined.

  Definition map_identity {C : Category} {a b c d : C}
    {f : QuiverH.Hom C a b} {g : QuiverH.Hom C a c} {h : QuiverH.Hom C b d}
    {k : QuiverH.Hom C c d} (s : square C f g h k) :
    map (Functoriality.identity C) s = s :=
    (Eq.counit _)⁻¹ · Eq.unit _ · ap_id s.

  Local Definition map_between_composites {X Y Z : Type} (f : X → Y) (g : Y → Z)
    {a b : X} (p : a=b) {c d : Y} (u : f a=c) (v : f b=d)
    {x y : Z} (r : g c=x) (s : g d=y) :
    (ap g u · r)⁻¹ · ap (g ∘ f)%_function p · (ap g v · s) =
    r⁻¹ · ap g (u⁻¹ · ap f p · v) · s.
  Proof.
    revert c d u v x y r s. destruct p as [a]. intros c d u v.
    elim u using eq_dom_rect. elim v using eq_dom_rect. intros x y r s.
    elim r using eq_dom_rect. elim s using eq_dom_rect. exact (refl _).
  Defined.
  Definition map_compose {C D E : Category} (K : Functor D E) (F : Functor C D) {a b c d : C}
    {f : QuiverH.Hom C a b} {g : QuiverH.Hom C a c} {h : QuiverH.Hom C b d}
    {k : QuiverH.Hom C c d} (s : square C f g h k) :
    map (Functoriality.compose K F) s = map K (map F s) :=
    map_between_composites (map1 F) (map1 K) s
      (Functor.preserves_composition F h f) (Functor.preserves_composition F k g)
      (Functor.preserves_composition K _ _) (Functor.preserves_composition K _ _).

End Cell.

(** A coherent functor transports the six routes by its comparisons on triple
    composites. Respect for the associator identifies the prewhiskered faces. *)
Module CubeImage.
  Local Definition image {X Y : Type} (m : X → Y) {x y : X} {a b : Y}
    (l : m x = a) (r : m y = b) (p : x = y) := ap_with_endpoints m l r p.

  Local Definition join {X Y : Type} (m : X → Y) {x y z : X} {a b c : Y}
    (l : m x = a) (k : m y = b) (r : m z = c) (p : x=y) (q : y=z) :
    image m l r (p · q) = image m l k p · image m k r q.
  Proof.
    revert a b c l k r. destruct p. destruct q. intros a b c l k r.
    elim l using eq_dom_rect. elim k using eq_dom_rect. elim r using eq_dom_rect. exact (refl _).
  Defined.

  Local Definition join_three {X Y : Type} (m : X → Y) {x y z w : X} {a b c d : Y}
    (i : m x = a) (j : m y = b) (k : m z = c) (l : m w = d) (p : x=y) (q : y=z) (r : z=w) :
    image m i l (p · q · r) = image m i j p · image m j k q · image m k l r :=
    join m i k l (p · q) r · ap (λ v ↦ v · image m k l r) (join m i j k p q).

  Local Definition translate {X Y X' Y' : Type} (m : X → Y) (n : X' → Y') (u : X → X') (v : Y → Y')
    (c : ∏ x, n (u x) = v (m x)) {x y : X} (p : x=y) {a b : Y}
    (l : m x = a) (r : m y = b) :
    image n (c x · ap v l) (c y · ap v r) (ap u p) = ap v (image m l r p).
  Proof.
    revert a b l r. destruct p as [x]. intros a b l r.
    elim l using eq_dom_rect. elim r using eq_dom_rect. cbn [ap].
    change (((c x · refl _)⁻¹ · refl _ · (c x · refl _)) = refl _).
    exact (ap (λ t ↦ t · (c x · refl _)) (Eq.counit _)⁻¹ · Eq.linv _).
  Defined.

  Local Definition reassociate {X Y : Type} (m : X → Y) {x y x' y' : X}
    (t : x=x') (u : y=y') (p : x=y) {a b a' b' : Y} (s : a=a') (r : b=b')
    (l : m x=a) (k : m y=b) (l' : m x'=a') (k' : m y'=b')
    (left : l · s = ap m t · l') (right : k · r = ap m u · k') :
    image m l' k' (t⁻¹ · p · u) = s⁻¹ · image m l k p · r.
  Proof.
    revert x' y' t u a b a' b' s r l k l' k' left right. destruct p as [x].
    intros x' y' t u. elim t using eq_dom_rect. elim u using eq_dom_rect.
    intros a b a' b' s r l k. revert a' b' s r.
    elim l using eq_dom_rect. elim k using eq_dom_rect.
    intros a' b' s r. elim s using eq_dom_rect. elim r using eq_dom_rect.
    intros l' k' left right.
    change (refl _ = refl _ · l') in left. change (refl _ = refl _ · k') in right.
    pose (l0 := left · Eq.unit l'). pose (k0 := right · Eq.unit k').
    exact (horizontal_eq_composition (ap (λ e ↦ e⁻¹ · refl _) l0⁻¹) k0⁻¹).
  Defined.
  Section Functor.
    Context {C D : Category} (F : Functor C D).
    Local Notation H := (QuiverH.Hom C).
    Local Notation M := (QuiverMorphism.map1 F).
    Local Notation src := (Category.compose C).
    Local Notation dst := (Category.compose D).
    Definition triple {a b c d : C} (h : H c d) (g : H b c) (f : H a b) :
      M (src h (src g f)) = dst (M h) (dst (M g) (M f)) :=
      Functor.preserves_composition F h (src g f) · ap (dst (M h)) (Functor.preserves_composition F g f).

    Definition whisker_after {a b c d e : C} (v : H d e) {f : H a b} {g : H a c}
      {h : H b d} {k : H c d} (s : Cell.square C f g h k) :
      image M (triple v h f) (triple v k g) (Cell.whisker_after C v s)
        = Cell.whisker_after D (M v) (Cell.map F s) :=
      translate M M (src v) (dst (M v)) (Functor.preserves_composition F v) s
        (Functor.preserves_composition F h f) (Functor.preserves_composition F k g).

    Context (coh : FunctorCoherence F).
    Local Definition triple_assoc {a b c d : C} (h : H c d) (g : H b c) (f : H a b) :
      (Functor.preserves_composition F (src h g) f · ap (λ m ↦ dst m (M f)) (Functor.preserves_composition F h g))
        · Category.assoc D (M h) (M g) (M f) =
      ap M (Category.assoc C h g f) · triple h g f :=
      @FunctorCoherence.assoc C D F coh a b c d h g f · (Eq.assoc _ _ _)⁻¹.

    Definition whisker_before {a b c d e : C} (u : H e a) {f : H a b} {g : H a c}
      {h : H b d} {k : H c d} (s : Cell.square C f g h k) :
      image M (triple h f u) (triple k g u) (Cell.whisker_before C u s)
        = Cell.whisker_before D (M u) (Cell.map F s).
    Proof.
      refine '(reassociate M (Category.assoc C h f u) (Category.assoc C k g u)
        (ap (λ t ↦ src t u) s) (Category.assoc D _ _ _) (Category.assoc D _ _ _)
        _ _ _ _ (triple_assoc h f u) (triple_assoc k g u) · _).
      exact (ap (λ t ↦ (Category.assoc D (M h) (M f) (M u))⁻¹ · t · Category.assoc D (M k) (M g) (M u))
        (translate M M (λ t ↦ src t u) (λ t ↦ dst t (M u)) (λ t ↦ Functor.preserves_composition F t u)
          s (Functor.preserves_composition F h f) (Functor.preserves_composition F k g))).
    Defined.
    Section Cube.
      Context {a b c d e f g h : C}
        {i00 : H a b} {i10 : H c d} {i01 : H e f} {i11 : H g h}
        {j00 : H a c} {j10 : H b d} {j01 : H e g} {j11 : H f h}
        {k00 : H a e} {k10 : H b f} {k01 : H c g} {k11 : H d h}
        {ij0 : Cell.square C i00 j00 j10 i10} {ij1 : Cell.square C i01 j01 j11 i11}
        {ik0 : Cell.square C i00 k00 k10 i01} {ik1 : Cell.square C i10 k01 k11 i11}
        {jk0 : Cell.square C j00 k00 k01 j01} {jk1 : Cell.square C j10 k10 k11 j11}.
      Local Notation act := (image M (triple k11 j10 i00) (triple i11 j01 k00)).
      Definition via_213 :
        act (Cell.via_213 C ij0 ik1 jk0) = Cell.via_213 D (Cell.map F ij0) (Cell.map F ik1) (Cell.map F jk0) :=
        join_three M _ (triple k11 i10 j00) (triple i11 k01 j00) _ _ _ _ ·
        horizontal_eq_composition (horizontal_eq_composition (whisker_after k11 ij0) (whisker_before j00 ik1)) (whisker_after i11 jk0).
      Definition via_132 :
        act (Cell.via_132 C ij1 ik0 jk1) = Cell.via_132 D (Cell.map F ij1) (Cell.map F ik0) (Cell.map F jk1) :=
        join_three M _ (triple j11 k10 i00) (triple j11 i01 k00) _ _ _ _ ·
        horizontal_eq_composition (horizontal_eq_composition (whisker_before i00 jk1) (whisker_after j11 ik0)) (whisker_before k00 ij1).
      Definition map (t : Cell.cube C ij0 ij1 ik0 ik1 jk0 jk1) :
        Cell.cube D (Cell.map F ij0) (Cell.map F ij1) (Cell.map F ik0) (Cell.map F ik1)
          (Cell.map F jk0) (Cell.map F jk1) :=
        via_213⁻¹ · ap act t · via_132.
    End Cube.
  End Functor.
End CubeImage.

(** * Natural transformations *)

(** @math [2.1.30] A component at each object. Every naturality square commutes. *)
Prod Inductive NaturalTransformation {C D : Category} (F G : Functor C D) :=
  component : ∏ x : C, QuiverH.Hom D (QuiverMorphism.map0 F x) (QuiverMorphism.map0 G x);
  naturality {x y : C} (f : QuiverH.Hom C x y) :
    Cell.square D (component x) (QuiverMorphism.map1 F f) (QuiverMorphism.map1 G f) (component y).
Module Transformation.
  Definition identity {C D : Category} (F : Functor C D) : NaturalTransformation F F :=
    NaturalTransformation.literal {| component := λ x ↦ Category.identity D (QuiverMorphism.map0 F x);
       naturality := λ _ _ f ↦ Cell.horizontal_id D (QuiverMorphism.map1 F f) |}.
  Definition compose {C D : Category} {F G K : Functor C D}
    (b : NaturalTransformation G K) (a : NaturalTransformation F G) : NaturalTransformation F K :=
    NaturalTransformation.literal {| component := λ x ↦ Category.compose D (NaturalTransformation.component b x)
                                                                (NaturalTransformation.component a x);
       naturality := λ _ _ f ↦ Cell.horizontal D (NaturalTransformation.naturality a f)
                                                               (NaturalTransformation.naturality b f) |}.
  Definition postcompose {C D E : Category} {F G : Functor C D} (K : Functor D E)
    (a : NaturalTransformation F G) : NaturalTransformation (Functoriality.compose K F) (Functoriality.compose K G) :=
    @NaturalTransformation.literal _ _ (Functoriality.compose K F) (Functoriality.compose K G)
      {| component := (λ x ↦ QuiverMorphism.map1 K (NaturalTransformation.component a x));
         naturality := (λ x y f ↦ Cell.map K (NaturalTransformation.naturality a f)) |}.
  Definition precompose {B C D : Category} {F G : Functor C D} (K : Functor B C)
    (a : NaturalTransformation F G) : NaturalTransformation (Functoriality.compose F K) (Functoriality.compose G K) :=
    @NaturalTransformation.literal _ _ (Functoriality.compose F K) (Functoriality.compose G K)
      {| component := (λ x ↦ NaturalTransformation.component a (QuiverMorphism.map0 K x));
         naturality := (λ x y f ↦ NaturalTransformation.naturality a (QuiverMorphism.map1 K f)) |}.
  Definition opposite {C D : Category} {F G : Functor C D} (a : NaturalTransformation F G) :
    NaturalTransformation (opposite_functor G) (opposite_functor F) :=
    @NaturalTransformation.literal _ _ (opposite_functor G) (opposite_functor F)
      {| component := (NaturalTransformation.component a);
         naturality := (λ x y f ↦ (NaturalTransformation.naturality a f)⁻¹) |}.
End Transformation.

(** * Identity and composition of lifts *)

Module Lift.
  Export Quiver.Lift.

  Definition identity {E G : Category} (F : Functor E G) (x : E) :
    @arrow E G F x x (Category.identity G (QuiverMorphism.map0 F x)) :=
    {| Fiber.point := Category.identity E x; Fiber.eq := Functor.preserves_identity F x |}.

  Definition compose {E G : Category} (F : Functor E G) {x y z : E}
    {p : QuiverH.Hom G (QuiverMorphism.map0 F x) (QuiverMorphism.map0 F y)}
    {r : QuiverH.Hom G (QuiverMorphism.map0 F y) (QuiverMorphism.map0 F z)}
    (b : @arrow E G F y z r) (a : @arrow E G F x y p) : @arrow E G F x z (Category.compose G r p) :=
    {| Fiber.point := Category.compose E (Fiber.point b) (Fiber.point a);
       Fiber.eq := Functor.preserves_composition F _ _ · ap (λ t ↦ Category.compose G t _) (Fiber.eq b) ·
                      ap (Category.compose G r) (Fiber.eq a) |}.
End Lift.
