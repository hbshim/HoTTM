From HoTTM.Foundation Require Export Category.
Import Category.
Local Notation map1 := QuiverMorphism.map1.

(** * Groupoids *)

Declare Scope groupoid_scope.
Delimit Scope groupoid_scope with grpd.

Structure Groupoid :=
       category :> Category
         where "g '∘' f" := (compose g f) : groupoid_scope;
        inverse : ∏ {x y: Obj}, (Hom x y) → (Hom y x)
                  where "f '⁻¹'" := (inverse f): groupoid_scope;
   left_inverse : ∏ {x y: Obj} (f: Hom x y), (f⁻¹ ∘ f) = (identity x);
  right_inverse : ∏ {x y: Obj} (f: Hom x y), (f ∘ f⁻¹) = (identity y).

Notation "g '∘' f" := (Groupoid.compose _ g f) : groupoid_scope.
Notation "'id' G" := (Groupoid.identity G) : groupoid_scope.
Notation "f '⁻¹'" := (Groupoid.inverse _ f) : groupoid_scope.

Local Open Scope groupoid_scope.
Local Open Scope eq_scope.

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

(** * Reflection of squares *)

Module Cell.
  Export HoTTM.Foundation.Category.Cell.

  Definition reflect_vertical {C : Groupoid} {a b c d : C}
    {f : QuiverH.Hom C a b} {g : QuiverH.Hom C a c}
    {h : QuiverH.Hom C b d} {k : QuiverH.Hom C c d} (s : square C f g h k) :
    square C k (Groupoid.inverse C g) (Groupoid.inverse C h) f.
  Proof.
    apply (groupoid_morphism_is_epic C g).
    pose (left := Category.assoc C (Groupoid.inverse C h) k g ·
      ap (Category.compose C (Groupoid.inverse C h)) s⁻¹ ·
      (Category.assoc C (Groupoid.inverse C h) h f)⁻¹ ·
      ap (λ m ↦ Category.compose C m f) (Groupoid.left_inverse C h) · Category.left_unit C f).
    pose (right := Category.assoc C f (Groupoid.inverse C g) g ·
      ap (Category.compose C f) (Groupoid.left_inverse C g) · Category.right_unit C f).
    exact (left · right⁻¹).
  Defined.

  Definition reflect_horizontal {C : Groupoid} {a b c d : C}
    {f : QuiverH.Hom C a b} {g : QuiverH.Hom C a c}
    {h : QuiverH.Hom C b d} {k : QuiverH.Hom C c d} (s : square C f g h k) :
    square C (Groupoid.inverse C f) h g (Groupoid.inverse C k) :=
    transpose C (reflect_vertical (transpose C s)).
End Cell.

(** * Inversion of lifts *)

Module Lift.
  Export HoTTM.Foundation.Category.Lift.

  Definition inverse {E G : Groupoid} (F : Functor E G) {x y : E}
    {p : QuiverH.Hom G (QuiverMorphism.map0 F x) (QuiverMorphism.map0 F y)}
    (a : @arrow E G F x y p) : @arrow E G F y x (Groupoid.inverse G p) :=
    {| Fiber.point := Groupoid.inverse E (Fiber.point a);
       Fiber.eq := functor_preserves_inverses F _ · ap (Groupoid.inverse G) (Fiber.eq a) |}.
End Lift.

Structure InverseCoherence {E G : Groupoid} (F : Functor E G) :=
  left : ∏ (a b : E) (q : QuiverH.Hom E a b),
    ap (QuiverMorphism.map1 F) (Groupoid.left_inverse E q) · Functor.preserves_identity F a =
    Fiber.eq (Lift.compose F (@Lift.inverse E G F a b _ (canonical_lift F q)) (canonical_lift F q)) ·
      Groupoid.left_inverse G (QuiverMorphism.map1 F q);
  right : ∏ (a b : E) (q : QuiverH.Hom E a b),
    ap (QuiverMorphism.map1 F) (Groupoid.right_inverse E q) · Functor.preserves_identity F b =
    Fiber.eq (Lift.compose F (canonical_lift F q) (@Lift.inverse E G F a b _ (canonical_lift F q))) ·
      Groupoid.right_inverse G (QuiverMorphism.map1 F q).

(** * Iso-comma groupoids

    An object stores a comparison arrow in G. Its invertibility comes
    from G. The category laws compare square witnesses independently
    of the additional comparisons for inversion in E and H. *)

Module IsoComma.
Section Diagram.
  Context {E H G : Groupoid} (F : Functor E G) (U : Functor H G).
  Local Notation V := QuiverMorphism.map0.
  Local Notation M := QuiverMorphism.map1.
  Local Notation Hom := QuiverH.Hom.

  Definition object := ∑ h : H, ∑ e : E, Hom G (V U h) (V F e).
  Definition hom (x y : object) :=
    ∑ v : Hom H x.1 y.1, ∑ q : Hom E x.2.1 y.2.1,
      Cell.square G x.2.2 (M U v) (M F q) y.2.2.
  Definition quiver : QuiverH := QuiverH.literal {| Obj := object; Hom := hom |}.

  Definition identity (x : object) : hom x x :=
    (Category.identity H x.1,(Category.identity E x.2.1,
       Cell.reedge (refl _) (Functor.preserves_identity U _)⁻¹ (Functor.preserves_identity F _)⁻¹ (refl _)
         (Cell.vertical_id G x.2.2))).

  Definition compose {x y z : object} (b : hom y z) (a : hom x y) : hom x z :=
    (Category.compose H b.1 a.1,(Category.compose E b.2.1 a.2.1,
       Cell.reedge (refl _) (Functor.preserves_composition U b.1 a.1)⁻¹
         (Functor.preserves_composition F b.2.1 a.2.1)⁻¹ (refl _) (Cell.vertical G a.2.2 b.2.2))).

  Definition inverse {x y : object} (a : hom x y) : hom y x :=
    (Groupoid.inverse H a.1,(Groupoid.inverse E a.2.1,
       Cell.reedge (refl _) (functor_preserves_inverses U _)⁻¹ (functor_preserves_inverses F _)⁻¹ (refl _)
         (Cell.reflect_vertical a.2.2))).

  Definition to_left : QuiverMorphism quiver H :=
    @QuiverMorphism.literal quiver H {| map0 := (λ x ↦ x.1); map1 := (λ _ _ a ↦ a.1) |}.
  Definition to_right : QuiverMorphism quiver E :=
    @QuiverMorphism.literal quiver E {| map0 := (λ x ↦ x.2.1); map1 := (λ _ _ a ↦ a.2.1) |}.

  (** A comparison of arrows consists of equalities of their two components
      and a comparison of the two square witnesses over these equalities. *)
  Definition hom_eq {x y : object} (m n : hom x y) (v : m.1 = n.1) (q : m.2.1 = n.2.1)
    (c : Cell.reedge (refl _) (ap (M U) v) (ap (M F) q) (refl _) m.2.2 = n.2.2) : m = n.
  Proof.
    destruct m as [a [b s]]. destruct n as [a' [b' t]]. cbn in v,q,c.
    destruct v. destruct q. cbn in c. destruct c. exact (refl _).
  Defined.

  Definition compatible {x y : object} (m n : hom x y) (v : m.1 = n.1) (q : m.2.1 = n.2.1) :=
    Cell.reedge (refl _) (ap (M U) v) (ap (M F) q) (refl _) m.2.2 = n.2.2.

End Diagram.

  (** These are precisely the higher comparisons left after the component
      unitors, associators and inverses have been fixed in H and E. *)
  Structure UnitAndAssociativityLaws {E H G : Groupoid} (F : Functor E G) (U : Functor H G) :=
    left_unit : ∏ (x y : object F U) (f : hom F U x y),
      compatible F U (compose F U (identity F U y) f) f (Category.left_unit H f.1) (Category.left_unit E f.2.1);
    right_unit : ∏ (x y : object F U) (f : hom F U x y),
      compatible F U (compose F U f (identity F U x)) f (Category.right_unit H f.1) (Category.right_unit E f.2.1);
    assoc : ∏ (a b c d : object F U) (h : hom F U c d) (g : hom F U b c) (f : hom F U a b),
      compatible F U (compose F U (compose F U h g) f) (compose F U h (compose F U g f)) (Category.assoc H h.1 g.1 f.1) (Category.assoc E h.2.1 g.2.1 f.2.1).

  Structure InverseLaws {E H G : Groupoid} (F : Functor E G) (U : Functor H G) :=
    left_inverse : ∏ (x y : object F U) (f : hom F U x y),
      compatible F U (compose F U (inverse F U f) f) (identity F U x) (Groupoid.left_inverse H f.1) (Groupoid.left_inverse E f.2.1);
    right_inverse : ∏ (x y : object F U) (f : hom F U x y),
      compatible F U (compose F U f (inverse F U f)) (identity F U y) (Groupoid.right_inverse H f.1) (Groupoid.right_inverse E f.2.1).

Section Laws.
  Context {E H G : Groupoid} (F : Functor E G) (U : Functor H G).
  Definition category_from_cells (laws : UnitAndAssociativityLaws F U) : Category :=
    Category.literal
      {| Obj := (object F U);
         Hom := (hom F U);
         identity := (identity F U);
         compose := (@compose E H G F U);
         left_unit := (λ x y f ↦ hom_eq F U _ _ _ _ (UnitAndAssociativityLaws.left_unit laws x y f));
         right_unit := (λ x y f ↦ hom_eq F U _ _ _ _ (UnitAndAssociativityLaws.right_unit laws x y f));
         assoc := (λ a b c d h g f ↦ hom_eq F U _ _ _ _ (UnitAndAssociativityLaws.assoc laws a b c d h g f)) |}.

  Definition groupoid_from_cells (laws : UnitAndAssociativityLaws F U) (inv : InverseLaws F U) : Groupoid :=
    Groupoid.literal
      {| Obj := (Category.Obj (category_from_cells laws));
         Hom := (Category.Hom (category_from_cells laws));
         identity := (Category.identity (category_from_cells laws));
         compose := (@Category.compose (category_from_cells laws));
         left_unit := (@Category.left_unit (category_from_cells laws));
         right_unit := (@Category.right_unit (category_from_cells laws));
         assoc := (@Category.assoc (category_from_cells laws));
         inverse := (@inverse E H G F U);
         left_inverse := (λ x y f ↦ hom_eq F U _ _ _ _ (InverseLaws.left_inverse inv x y f));
         right_inverse := (λ x y f ↦ hom_eq F U _ _ _ _ (InverseLaws.right_inverse inv x y f)) |}.

  (** Set-valued target homs supply every comparison. *)
  Section OrdinaryTarget.
    Context (locally_set : ∏ (a b : G) (f g : QuiverH.Hom G a b) (p q : f = g), p = q).
    (* Keep the square comparison abstract while constructing the five
       methods. Only its two endpoint paths need to be compared. *)
    Local Definition compare_squares {x y : object F U} {m n : hom F U x y}
      {v : m.1 = n.1} {q : m.2.1 = n.2.1} : compatible F U m n v q :=
      locally_set _ _ _ _ _ _.
    Definition ordinary_cells : UnitAndAssociativityLaws F U :=
      UnitAndAssociativityLaws.literal {| left_unit := λ _ _ _ ↦ compare_squares;
         right_unit := λ _ _ _ ↦ compare_squares;
         assoc := λ _ _ _ _ _ _ _ ↦ compare_squares |}.
    Definition category : Category := category_from_cells ordinary_cells.
    Definition groupoid : Groupoid := groupoid_from_cells ordinary_cells
      InverseLaws.literal {| left_inverse := λ _ _ _ ↦ compare_squares;
         right_inverse := λ _ _ _ ↦ compare_squares |}.
  End OrdinaryTarget.
End Laws.
End IsoComma.

Module IsoCommaCone.
  Section Cones.
    Context {E H G : Groupoid} (F : Functor E G) (U : Functor H G) (K : QuiverH).
    Local Notation obj := QuiverMorphism.map0.
    Local Notation mor := QuiverMorphism.map1.

    Definition cone := ∑ h : QuiverMorphism K H, ∑ e : QuiverMorphism K E,
      ∑ θ : ∏ a : K, QuiverH.Hom G (obj U (obj h a)) (obj F (obj e a)),
        ∏ (a b : K) (k : QuiverH.Hom K a b),
          Cell.square G (θ a) (mor U (mor h k)) (mor F (mor e k)) (θ b).

    Definition assemble (c : cone) : QuiverMorphism K (IsoComma.quiver F U) :=
      @QuiverMorphism.Build_QuiverMorphism K (IsoComma.quiver F U)
        (λ x ↦ (obj c.1 x,(obj c.2.1 x,c.2.2.1 x)))
        (λ a b k ↦ (mor c.1 k,(mor c.2.1 k,c.2.2.2 a b k))).

    Definition evaluate (m : QuiverMorphism K (IsoComma.quiver F U)) : cone :=
      (QuiverMorphism.compose (IsoComma.to_left F U) m,
       (QuiverMorphism.compose (IsoComma.to_right F U) m,(λ a ↦ (obj m a).2.2,λ a b k ↦ (mor m k).2.2))).
  End Cones.
End IsoCommaCone.

Module IsoCommaFunctor.
  Section Cones.
    Context {E H G : Groupoid} (F : Functor E G) (U : Functor H G) (laws : IsoComma.UnitAndAssociativityLaws.UnitAndAssociativityLaws F U).
    Local Notation L := (@IsoComma.category_from_cells E H G F U laws).
    Definition left : Functor L H :=
      @Functor.literal L H
        {| map0 := (QuiverMorphism.map0 (IsoComma.to_left F U));
           map1 := (λ _ _ f ↦ QuiverMorphism.map1 (IsoComma.to_left F U) f);
           preserves_identity := (λ _ ↦ refl _);
           preserves_composition := (λ _ _ _ _ _ ↦ refl _) |}.
    Definition right : Functor L E :=
      @Functor.literal L E
        {| map0 := (QuiverMorphism.map0 (IsoComma.to_right F U));
           map1 := (λ _ _ f ↦ QuiverMorphism.map1 (IsoComma.to_right F U) f);
           preserves_identity := (λ _ ↦ refl _);
           preserves_composition := (λ _ _ _ _ _ ↦ refl _) |}.
    Definition comparison : NaturalTransformation (Functoriality.compose U left) (Functoriality.compose F right) :=
      @NaturalTransformation.literal _ _ (Functoriality.compose U left) (Functoriality.compose F right)
        {| component := (λ x ↦ x.2.2);
           naturality := (λ x y m ↦ m.2.2) |}.
  End Cones.
End IsoCommaFunctor.
