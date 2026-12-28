From HoTTM.Foundation Require Export Groupoid.
Local Open Scope eq_scope.

Definition EqualityQuiver (A : Type) : QuiverH :=
  QuiverH.literal {| Obj := A; Hom := @eq A |}.

Definition EqualityCategory (A : Type) : Category :=
  Category.literal {| Obj := A; Hom := @eq A; identity := @refl A;
     compose := λ _ _ _ g f ↦ f · g;
     left_unit := λ _ _ f ↦ (Eq.counit f)⁻¹;
     right_unit := λ _ _ f ↦ Eq.unit f;
     assoc := λ _ _ _ _ h g f ↦ Eq.assoc f g h |}.

Definition EqualityGroupoid (A : Type) : Groupoid :=
  Groupoid.literal {| Obj := A; Hom := @eq A; identity := @refl A;
     compose := λ _ _ _ g f ↦ f · g;
     left_unit := λ _ _ f ↦ (Eq.counit f)⁻¹;
     right_unit := λ _ _ f ↦ Eq.unit f;
     assoc := λ _ _ _ _ h g f ↦ Eq.assoc f g h;
     inverse := λ _ _ f ↦ f⁻¹;
     left_inverse := λ _ _ f ↦ Eq.rinv f;
     right_inverse := λ _ _ f ↦ Eq.linv f |}.

Notation EqQvr := EqualityQuiver (only parsing).
Notation EqCat := EqualityCategory (only parsing).
Notation EqGrpd := EqualityGroupoid (only parsing).

Definition equality_functor {A : Type} {B : Type} (f : A → B) :
  Functor (EqualityCategory A) (EqualityCategory B).
Proof.
  refine '(@Functor.literal (EqualityCategory A) (EqualityCategory B)
    {| map0 := f;
       map1 := (λ _ _ p ↦ ap f p);
       preserves_identity := _;
       preserves_composition := _ |}).
  - intro x. exact (refl _).
  - intros x y z g h. exact (ap_concat f h g).
Defined.

Definition equality_coherence (A : Type) : CategoryCoherence (EqualityCategory A).
Proof.
  refine '(@CategoryCoherence.literal (EqualityCategory A) {| triangle := _; pentagon := _ |}).
  - intros x y z g f. change (x = y) in f. change (y = z) in g.
    destruct f. destruct g. exact (refl _).
  - intros a b c d e k h g f. change (a = b) in f. change (b = c) in g.
    change (c = d) in h. change (d = e) in k.
    destruct f. destruct g. destruct h. destruct k. exact (refl _).
Defined.

Definition lifted_equality {E A : Type} (f : E → A) {x y : E} (p : f x = f y) :=
  @Lift.arrow (EqualityQuiver E) (EqualityQuiver A) (equality_functor f) x y p.

(** Equality in an ordinary fibre with fixed base. Both maps are obtained
    by elementary equality elimination; the second coordinate is retained. *)
Module FiberSquare.
  Definition fixed {E A : Type} (f : E → A) (a : A) (u v : Fiber.Fiber f a) :
    QuasiInvertibleMap (u = v) (∑ q : Fiber.point u = Fiber.point v, ap f q · Fiber.eq v = Fiber.eq u).
  Proof.
    refine '(@QuasiInvertibleMap.literal _ _ {| map := _; inverse := _; unit := _; counit := _ |}).
    - intro e. destruct e as [w]. exact (refl (Fiber.point w), Eq.unit (Fiber.eq w)).
    - destruct u as [x α]. destruct v as [y β]. intros [q c]. cbn in q,c.
      revert α β c. destruct q as [x]. intros α β c.
      exact (ap (λ e ↦ @Fiber.literal E A f a {| point := x; eq := e |}) ((Eq.unit β)⁻¹ · c)⁻¹).
    - intro e. destruct e as [w]. destruct w as [x α]. cbn.
      elim α using eq_dom_rect. exact (refl _).
    - destruct u as [x α]. destruct v as [y β]. intros [q c]. cbn in q,c.
      revert α β c. destruct q as [x]. intros α β c.
      elim c using eq_dom_rect. elim β using eq_dom_rect. exact (refl _).
  Defined.

  Definition condition {E A : Type} (f : E → A) {a b : A} (p : a = b)
    (u : Fiber.Fiber f a) (v : Fiber.Fiber f b) :=
    ∑ q : Fiber.point u = Fiber.point v,
      Cell.square (EqualityCategory A) (ap f q) (Fiber.eq u) (Fiber.eq v) p.

  Definition over {E A : Type} (f : E → A) {a b : A} (p : a = b)
    (u : Fiber.Fiber f a) (v : Fiber.Fiber f b) :
    QuasiInvertibleMap (transport (Fiber.Fiber f) p u = v) (condition f p u v).
  Proof.
    revert u v. destruct p as [a]. intros u v.
    pose (e := fixed f a u v).
    pose (change := Eq.counit (Fiber.eq u)).
    refine '(@QuasiInvertibleMap.literal _ _
      {| map := (λ t ↦ let s := QuasiInvertibleMap.map e t in (s.1,s.2 · change));
         inverse := (λ s ↦ QuasiInvertibleMap.inverse e (s.1,s.2 · change⁻¹));
         unit := _;
         counit := _ |}).
    - intro t. refine '(QuasiInvertibleMap.unit e t · ap (QuasiInvertibleMap.inverse e) _).
      generalize (QuasiInvertibleMap.map e t). intros [q c].
      exact (ap (λ k ↦ (q,k)) ((Eq.counit c) · ap (Eq.concat c) (Eq.rinv change)⁻¹ · Eq.assoc c change change⁻¹)).
    - intros [q c].
      refine '(ap (λ s ↦ (s.1,s.2 · change)) (QuasiInvertibleMap.counit e (q,c · change⁻¹)) · _).
      exact (ap (λ k ↦ (q,k)) ((Eq.assoc c change⁻¹ change)⁻¹ · ap (Eq.concat c) (Eq.linv change) · (Eq.counit c)⁻¹)).
  Defined.
End FiberSquare.

(** Projection lifts are fibres of ap pr₁. Transport equality is the small,
    reflexivity-computing coordinate used to write their elements. *)
Module ProjectionLift.
  Definition coordinate_type {A : Type} (P : A → Type) {a b : A}
    (p : a = b) (s : P a) (t : P b) : Type := @eq (P b) (transport P p s) t.

  (** The hom-types and the types above them can live in independent
      universes. Base composition uses the universe of the base equality. *)
  Definition concat {A : Type} {P : A → Type}
    {a b c : A} {p : a = b} {r : b = c} {x : P a} {y : P b} {z : P c}
    (u : ProjectionLift.coordinate_type P p x y)
    (v : ProjectionLift.coordinate_type P r y z) :
    ProjectionLift.coordinate_type P (Eq.concat p r) x z.
  Proof. revert c r x y z u v. destruct p as [a]. intros c r. destruct r as [a].
    intros x y z u v. exact (Category.compose (EqualityCategory (P a)) v u). Defined.

  Definition inverse {A : Type} {P : A → Type}
    {a b : A} {p : a = b} {x : P a} {y : P b} (u : ProjectionLift.coordinate_type P p x y) :
    ProjectionLift.coordinate_type P (Eq.inv p) y x.
  Proof. revert x y u. destruct p as [a]. intros x y u. exact (Groupoid.inverse (EqualityGroupoid (P a)) u). Defined.

  Definition action@{i j k +} {A B : Type@{i}}
    {P : A → Type@{j}} {Q : B → Type@{j}} (f : A → B)
    (d : ∏ a, P a → Q (f a)) {a b : A} (p : a = b) {x : P a} {y : P b}
    (t : ProjectionLift.coordinate_type@{i j k j} P p x y) :
    ProjectionLift.coordinate_type@{i j k j} Q (ap@{i} f p) (d a x) (d b y).
  Proof. revert x y t. destruct p as [a]. intros x y t. exact (ap (d a) t). Defined.

  Definition coordinate {A : Type} (P : A → Type) {s t : ∑ a, P a} (q : s = t) :
    transport P (ap (@Sig.pr1 A P) q) s.2 = t.2.
  Proof. destruct q as [s]. exact (refl s.2). Defined.

  Definition pair_equality {A : Type} (P : A → Type) {a b : A}
    (p : a = b) {s : P a} {t : P b} (d : transport P p s = t) :
    @Sig.pair A P a s = (b,t).
  Proof. revert s t d. destruct p as [a]. intros s t d. exact (ap (Sig.pair a) d). Defined.

  Definition projection_rule {A : Type} (P : A → Type) {a b : A}
    (p : a = b) {s : P a} {t : P b} (d : transport P p s = t) :
    ap (@Sig.pr1 A P) (pair_equality P p d) = p.
  Proof. revert s t d. destruct p as [a]. intros s t d. change (s = t) in d. destruct d. exact (refl _). Defined.
  Definition realize {A : Type} (P : A → Type) {s t : ∑ a, P a} (p : s.1 = t.1) :
    (transport P p s.2 = t.2) → lifted_equality (@Sig.pr1 A P) p (x:=s) (y:=t).
  Proof.
    destruct s as [a u]. destruct t as [b v]. intro d.
    exact (@Fiber.literal _ _ (ap (@Sig.pr1 A P)) p
      {| point := pair_equality P p d; eq := projection_rule P p d |}).
  Defined.

  Definition compare {A : Type} (P : A → Type) (s t : ∑ a, P a) (p : s.1 = t.1) :
    QuasiInvertibleMap (@lifted_equality _ _ (@Sig.pr1 A P) s t p) (transport P p s.2 = t.2).
  Proof.
    refine '(@QuasiInvertibleMap.literal _ _
      {| map := _;
         inverse := (realize P p);
         unit := _;
         counit := _ |}).
    - intros [q e]. elim e using eq_dom_rect. exact (coordinate P q).
    - intros [q e]. elim e using eq_dom_rect. destruct q as [s]. destruct s as [a u]. exact (refl _).
    - destruct s as [a u]. destruct t as [b v]. cbn in p. revert u v.
      destruct p as [a]. intros u v h. change (u = v) in h. destruct h. exact (refl _).
  Defined.
End ProjectionLift.

Definition equality_functor_coherence {A B : Type} (f : A → B) : FunctorCoherence (equality_functor f).
Proof.
  refine '(@FunctorCoherence.literal _ _ (equality_functor f)
    {| left_unit := _;
       right_unit := _;
       assoc := _ |}).
  - intros x y p. change (x = y) in p. destruct p. exact (refl _).
  - intros x y p. change (x = y) in p. destruct p. exact (refl _).
  - intros a b c d h g p. change (a = b) in p. change (b = c) in g. change (c = d) in h.
    destruct p. destruct g. destruct h. exact (refl _).
Defined.

(** * Inverse laws over a base arrow

    The relative laws use the square description of transport in a fibre. *)

Definition relative_left_inverse {E G : Groupoid} (F : Functor E G) (coh : InverseCoherence F) {a b : E}
  {p : QuiverH.Hom G (QuiverMorphism.map0 F a) (QuiverMorphism.map0 F b)} (u : @Lift.arrow E G F a b p) :
  transport (@Lift.arrow E G F a a) (Groupoid.left_inverse G p) (Lift.compose F (@Lift.inverse E G F a b p u) u)
    = Lift.identity F a.
Proof.
  destruct u as [q e]. elim e using eq_dom_rect.
  apply (QuasiInvertibleMap.inverse (FiberSquare.over (@QuiverMorphism.map1 E G F a a) _ _ _)).
  exact (Groupoid.left_inverse E q, InverseCoherence.left coh a b q).
Defined.
Definition relative_right_inverse {E G : Groupoid} (F : Functor E G) (coh : InverseCoherence F) {a b : E}
  {p : QuiverH.Hom G (QuiverMorphism.map0 F a) (QuiverMorphism.map0 F b)} (u : @Lift.arrow E G F a b p) :
  transport (@Lift.arrow E G F b b) (Groupoid.right_inverse G p) (Lift.compose F u (@Lift.inverse E G F a b p u))
    = Lift.identity F b.
Proof.
  destruct u as [q e]. elim e using eq_dom_rect.
  apply (QuasiInvertibleMap.inverse (FiberSquare.over (@QuiverMorphism.map1 E G F b b) _ _ _)).
  exact (Groupoid.right_inverse E q, InverseCoherence.right coh a b q).
Defined.
Definition equality_inverse_coherence {X Y : Type} (f : X → Y) :
  @InverseCoherence (EqualityGroupoid X) (EqualityGroupoid Y) (equality_functor f).
Proof.
  refine '(@InverseCoherence.literal (EqualityGroupoid X) (EqualityGroupoid Y) (equality_functor f)
    {| left := _;
       right := _ |}).
  - intros a b p. change (a=b) in p. destruct p. exact (refl _).
  - intros a b p. change (a=b) in p. destruct p. exact (refl _).
Defined.

(** * Displayed composition and its cells *)

(** A composition over a category assigns a type above each arrow between the
    chosen vertices. Its associator lies over the specified base associator. *)
Prod Inductive DisplayedComposition
  (C : Category) {I : Type} (V : I → C) :=
  hom {a b : I} (f : QuiverH.Hom C (V a) (V b)) : Type;
  compose : ∏ {a b c : I} {g : QuiverH.Hom C (V b) (V c)} {f : QuiverH.Hom C (V a) (V b)},
    @hom b c g → @hom a b f → @hom a c (Category.compose C g f);
  assoc : ∏ {a b c d : I} {h : QuiverH.Hom C (V c) (V d)}
    {g : QuiverH.Hom C (V b) (V c)} {f : QuiverH.Hom C (V a) (V b)}
    (w : @hom c d h) (v : @hom b c g) (u : @hom a b f),
    ProjectionLift.coordinate_type (@hom a d) (Category.assoc C h g f)
      (compose (compose w v) u) (compose w (compose v u)).

Module DisplayedCell.
  Section Cells.
    Context {C : Category} {I : Type} {V : I → C} (D : DisplayedComposition C V).
    Local Notation Hom := (QuiverH.Hom C).
    Local Notation comp := (Category.compose C).
    Local Notation over := (DisplayedComposition.hom D).
    Local Notation mult := (DisplayedComposition.compose D).
    Definition square {a b c d : I} {f : Hom (V a) (V b)} {g : Hom (V a) (V c)}
      {h : Hom (V b) (V d)} {k : Hom (V c) (V d)} (s : Cell.square C f g h k)
      (F : @DisplayedComposition.hom _ _ _ D a b f) (G : @DisplayedComposition.hom _ _ _ D a c g)
      (H : @DisplayedComposition.hom _ _ _ D b d h) (K : @DisplayedComposition.hom _ _ _ D c d k) :=
      ProjectionLift.coordinate_type (@DisplayedComposition.hom _ _ _ D a d) s (mult H F) (mult K G).

    Definition before {a b c d e : I} {u : Hom (V e) (V a)} {f : Hom (V a) (V b)} {g : Hom (V a) (V c)}
      {h : Hom (V b) (V d)} {k : Hom (V c) (V d)} {s : Cell.square C f g h k}
      (U : @DisplayedComposition.hom _ _ _ D e a u)
      {F : @DisplayedComposition.hom _ _ _ D a b f} {G : @DisplayedComposition.hom _ _ _ D a c g}
      {H : @DisplayedComposition.hom _ _ _ D b d h} {K : @DisplayedComposition.hom _ _ _ D c d k}
      (S : square s F G H K) :
      ProjectionLift.coordinate_type (@DisplayedComposition.hom _ _ _ D e d) (Cell.whisker_before C u s)
        (mult H (mult F U)) (mult K (mult G U)) :=
      ProjectionLift.concat (ProjectionLift.concat (ProjectionLift.inverse (DisplayedComposition.assoc D H F U))
        (ProjectionLift.action (λ m ↦ comp m u) (λ m t ↦ mult t U) s S)) (DisplayedComposition.assoc D K G U).

    Definition after {a b c d e : I} {v : Hom (V d) (V e)} {f : Hom (V a) (V b)} {g : Hom (V a) (V c)}
      {h : Hom (V b) (V d)} {k : Hom (V c) (V d)} {s : Cell.square C f g h k}
      (W : @DisplayedComposition.hom _ _ _ D d e v)
      {F : @DisplayedComposition.hom _ _ _ D a b f} {G : @DisplayedComposition.hom _ _ _ D a c g}
      {H : @DisplayedComposition.hom _ _ _ D b d h} {K : @DisplayedComposition.hom _ _ _ D c d k}
      (S : square s F G H K) :
      ProjectionLift.coordinate_type (@DisplayedComposition.hom _ _ _ D a e) (Cell.whisker_after C v s)
        (mult W (mult H F)) (mult W (mult K G)) :=
      ProjectionLift.action (comp v) (λ m t ↦ mult W t) s S.

    Section Cube.
      Context {a b c d e f g h : I}
        {i00 : Hom (V a) (V b)} {i10 : Hom (V c) (V d)} {i01 : Hom (V e) (V f)} {i11 : Hom (V g) (V h)}
        {j00 : Hom (V a) (V c)} {j10 : Hom (V b) (V d)} {j01 : Hom (V e) (V g)} {j11 : Hom (V f) (V h)}
        {k00 : Hom (V a) (V e)} {k10 : Hom (V b) (V f)} {k01 : Hom (V c) (V g)} {k11 : Hom (V d) (V h)}
        {ij0 : Cell.square C i00 j00 j10 i10} {ij1 : Cell.square C i01 j01 j11 i11}
        {ik0 : Cell.square C i00 k00 k10 i01} {ik1 : Cell.square C i10 k01 k11 i11}
        {jk0 : Cell.square C j00 k00 k01 j01} {jk1 : Cell.square C j10 k10 k11 j11}
        {I00 : @DisplayedComposition.hom _ _ _ D a b i00} {I10 : @DisplayedComposition.hom _ _ _ D c d i10}
        {I01 : @DisplayedComposition.hom _ _ _ D e f i01} {I11 : @DisplayedComposition.hom _ _ _ D g h i11}
        {J00 : @DisplayedComposition.hom _ _ _ D a c j00} {J10 : @DisplayedComposition.hom _ _ _ D b d j10}
        {J01 : @DisplayedComposition.hom _ _ _ D e g j01} {J11 : @DisplayedComposition.hom _ _ _ D f h j11}
        {K00 : @DisplayedComposition.hom _ _ _ D a e k00} {K10 : @DisplayedComposition.hom _ _ _ D b f k10}
        {K01 : @DisplayedComposition.hom _ _ _ D c g k01} {K11 : @DisplayedComposition.hom _ _ _ D d h k11}
        (IJ0 : square ij0 I00 J00 J10 I10) (IJ1 : square ij1 I01 J01 J11 I11)
        (IK0 : square ik0 I00 K00 K10 I01) (IK1 : square ik1 I10 K01 K11 I11)
        (JK0 : square jk0 J00 K00 K01 J01) (JK1 : square jk1 J10 K10 K11 J11).

      Definition via_213 := ProjectionLift.concat (ProjectionLift.concat (after K11 IJ0) (before J00 IK1)) (after I11 JK0).
      Definition via_132 := ProjectionLift.concat (ProjectionLift.concat (before I00 JK1) (after J11 IK0)) (before K00 IJ1).
      Local Definition comparison (t : comp k11 (comp j10 i00) = comp i11 (comp j01 k00)) :=
        ProjectionLift.coordinate_type (@DisplayedComposition.hom _ _ _ D a h) t
          (mult K11 (mult J10 I00)) (mult I11 (mult J01 K00)).

      Definition cube (base : Cell.cube C ij0 ij1 ik0 ik1 jk0 jk1) :=
        ProjectionLift.coordinate_type comparison base via_213 via_132.

      (** A lift of a three-cell is a fibre with the two specified routes
          as endpoints. Each route already contains its three lifted faces. *)
      Definition cube_fiber (base : Cell.cube C ij0 ij1 ik0 ik1 jk0 jk1) :=
        @lifted_equality (∑ t, comparison t) _ (@Sig.pr1 _ comparison)
          (Cell.via_213 C ij0 ik1 jk0,via_213) (Cell.via_132 C ij1 ik0 jk1,via_132) base.
    End Cube.
  End Cells.
End DisplayedCell.
