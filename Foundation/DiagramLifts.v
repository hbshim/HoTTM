From HoTTM.Foundation Require Export IsoComma.
Local Open Scope eq_scope.

(** A composition over a category assigns a type above each arrow between the
    chosen vertices. Its associator lies over the specified base associator. *)
Prod Inductive DisplayedComposition@{o h i v k | h <= k, v <= k}
  (C : Category@{o h}) {I : Type@{i}} (V : I → C) := {
  hom : ∏ a b : I, IndexedQuiver.hom C (V a) (V b) → Type@{v};
  compose : ∏ {a b c : I} {g : IndexedQuiver.hom C (V b) (V c)} {f : IndexedQuiver.hom C (V a) (V b)},
    hom b c g → hom a b f → hom a c (Category.compose C g f);
  assoc : ∏ {a b c d : I} {h : IndexedQuiver.hom C (V c) (V d)}
    {g : IndexedQuiver.hom C (V b) (V c)} {f : IndexedQuiver.hom C (V a) (V b)}
    (w : hom c d h) (v : hom b c g) (u : hom a b f),
    ProjectionLift.coordinate_type@{h v k} (hom a d) (Category.assoc C h g f)
      (compose (compose w v) u) (compose w (compose v u))
}.
Arguments DisplayedComposition.hom {C I V} _ {a b} _.
Arguments DisplayedComposition.compose {C I V} _ {a b c g f} _ _.
Arguments DisplayedComposition.assoc {C I V} _ {a b c d h g f} _ _ _.

Module DisplayedCell.
  Section Cells.
    Context {C : Category} {I : Type} {V : I → C} (D : DisplayedComposition C V).
    Local Notation Hom := (IndexedQuiver.hom C).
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

      Definition cube_coordinate (base : Cell.cube C ij0 ij1 ik0 ik1 jk0 jk1) :
        cube_fiber base ≃ cube base :=
        quasi_invertible_map_to_equiv (ProjectionLift.compare comparison
          (Cell.via_213 C ij0 ik1 jk0,via_213) (Cell.via_132 C ij1 ik0 jk1,via_132) base).
    End Cube.
  End Cells.
End DisplayedCell.

Definition projection_composition@{i j k | i <= k, j <= k} {A : Type@{i}} (B : A → Type@{j}) :
  @DisplayedComposition@{i i k j k} (equality_category A) (Sig.Sig@{k} A B) (@Sig.pr1 A B).
Proof.
  refine '(@DisplayedComposition.Build_DisplayedComposition@{i i k j k} (equality_category@{i} A) (Sig.Sig@{k} A B) (@Sig.pr1 A B)
    (λ a b p ↦ ProjectionLift.coordinate_type@{i j k} B p a.2 b.2)
    (λ a b c g f v u ↦ Sig.lift_concat@{k} u v) _).
  intros [a x] [b y] [c z] [d t] h g f. cbn in f,g,h.
  revert x y z t g h. destruct f as [a]. intros x y z t g. revert x y z t.
  destruct g as [a]. intros x y z t h. revert x y z t. destruct h as [a].
  intros x y z t w v u. exact (Eq.assoc@{k} u v w).
Defined.

Module LiftLaw.
Section Functor.
  Context {C D : Category} (F : Functor C D) (coh : FunctorCoherence F).
  Local Notation M := (QuiverMorphism.hom F).
  Local Notation V := (QuiverMorphism.obj F).
  Local Notation K := (IndexedQuiver.hom D).
  Definition left_unit {a b : C} {f : K (V a) (V b)} (u : @Lift.arrow C D F a b f) :
    Sig.lift (@Lift.arrow C D F a b) (Category.left_unit D f) (Lift.compose F (Lift.identity F b) u) u.
  Proof.
    destruct u as [q p]. elim p using eq_dom_rect.
    apply (QuasiInvertibleMap.inverse (FiberSquare.over (@QuiverMorphism.hom C D F a b) _ _ _)).
    refine '(Sig.pair (Category.left_unit C q) _).
    cbn [Fiber.eq Fiber.point Lift.identity Lift.compose].
    exact ((Eq.counit _)⁻¹ · @FunctorCoherence.left_unit C D F coh a b q ·
      ap (λ t ↦ t · Category.left_unit D (M q)) (Eq.counit _)).
  Defined.
  Definition right_unit {a b : C} {f : K (V a) (V b)} (u : @Lift.arrow C D F a b f) :
    Sig.lift (@Lift.arrow C D F a b) (Category.right_unit D f) (Lift.compose F u (Lift.identity F a)) u.
  Proof.
    destruct u as [q p]. elim p using eq_dom_rect.
    apply (QuasiInvertibleMap.inverse (FiberSquare.over (@QuiverMorphism.hom C D F a b) _ _ _)).
    refine '(Sig.pair (Category.right_unit C q) _).
    cbn [Fiber.eq Fiber.point Lift.identity Lift.compose].
    exact ((Eq.counit _)⁻¹ · @FunctorCoherence.right_unit C D F coh a b q ·
      ap (λ t ↦ t · Category.right_unit D (M q))
        (ap (λ t ↦ t · ap (Category.compose D (M q)) (Functor.identity F a)) (Eq.counit _))).
  Defined.
  Local Definition units {T : Type} {x y : T} (p : x = y) :
    p · refl y · refl y = p := (Eq.counit _)⁻¹ · (Eq.counit p)⁻¹.

  Definition assoc {a b c d : C} {f : K (V a) (V b)} {g : K (V b) (V c)} {h : K (V c) (V d)}
    (w : @Lift.arrow C D F c d h) (v : @Lift.arrow C D F b c g) (u : @Lift.arrow C D F a b f) :
    Sig.lift (@Lift.arrow C D F a d) (Category.assoc D h g f)
      (Lift.compose F (Lift.compose F w v) u) (Lift.compose F w (Lift.compose F v u)).
  Proof.
    destruct u as [f' p]. destruct v as [g' q]. destruct w as [h' r].
    elim p using eq_dom_rect. elim q using eq_dom_rect. elim r using eq_dom_rect.
    apply (QuasiInvertibleMap.inverse (FiberSquare.over (@QuiverMorphism.hom C D F a d) _ _ _)).
    refine '(Sig.pair (Category.assoc C h' g' f') _).
    cbn [Fiber.eq Fiber.point Lift.compose].
    pose (rcomp := Functor.compose F h' (Category.compose C g' f')).
    pose (l := Functor.compose F (Category.compose C h' g') f').
    pose (pre := λ m : K (V b) (V d) ↦ Category.compose D m (M f')).
    pose (post := Category.compose D (M h') (x:=V a)).
    pose (α := ap (@QuiverMorphism.hom C D F a d) (Category.assoc C h' g' f')).
    pose (β := Category.assoc D (M h') (M g') (M f')).
    refine '(ap (Eq.concat α) (horizontal_eq_composition (Eq.counit rcomp)⁻¹
      (ap (ap post) (units (Functor.compose F g' f')))) · Eq.assoc α rcomp _ ·
      (@FunctorCoherence.assoc C D F coh a b c d h' g' f')⁻¹ · _).
    exact (ap (λ t ↦ t · β)
      (ap (Eq.concat l) (ap (ap pre) (units (Functor.compose F h' g'))⁻¹) · Eq.counit _)).
  Defined.
End Functor.
End LiftLaw.

Definition canonical_lift {E G : IndexedQuiver} (F : QuiverMorphism E G) {a b : E} (q : IndexedQuiver.hom E a b) :
  @Lift.arrow E G F a b (QuiverMorphism.hom F q) :=
  {| Fiber.point := q; Fiber.eq := refl (QuiverMorphism.hom F q) |}.

Prod Inductive InverseCoherence {E G : Groupoid} (F : Functor E G) := {
  left : ∏ (a b : E) (q : IndexedQuiver.hom E a b),
    ap (QuiverMorphism.hom F) (Groupoid.left_inverse E q) · Functor.identity F a =
    Fiber.eq (Lift.compose F (@Lift.inverse E G F a b _ (canonical_lift F q)) (canonical_lift F q)) ·
      Groupoid.left_inverse G (QuiverMorphism.hom F q);
  right : ∏ (a b : E) (q : IndexedQuiver.hom E a b),
    ap (QuiverMorphism.hom F) (Groupoid.right_inverse E q) · Functor.identity F b =
    Fiber.eq (Lift.compose F (canonical_lift F q) (@Lift.inverse E G F a b _ (canonical_lift F q))) ·
      Groupoid.right_inverse G (QuiverMorphism.hom F q)
}.

Definition relative_left_inverse {E G : Groupoid} (F : Functor E G) (coh : InverseCoherence F) {a b : E}
  {p : IndexedQuiver.hom G (QuiverMorphism.obj F a) (QuiverMorphism.obj F b)} (u : @Lift.arrow E G F a b p) :
  transport (@Lift.arrow E G F a a) (Groupoid.left_inverse G p) (Lift.compose F (@Lift.inverse E G F a b p u) u)
    = Lift.identity F a.
Proof.
  destruct u as [q e]. elim e using eq_dom_rect.
  apply (QuasiInvertibleMap.inverse (FiberSquare.over (@QuiverMorphism.hom E G F a a) _ _ _)).
  exact (Groupoid.left_inverse E q, InverseCoherence.left coh a b q).
Defined.
Definition relative_right_inverse {E G : Groupoid} (F : Functor E G) (coh : InverseCoherence F) {a b : E}
  {p : IndexedQuiver.hom G (QuiverMorphism.obj F a) (QuiverMorphism.obj F b)} (u : @Lift.arrow E G F a b p) :
  transport (@Lift.arrow E G F b b) (Groupoid.right_inverse G p) (Lift.compose F u (@Lift.inverse E G F a b p u))
    = Lift.identity F b.
Proof.
  destruct u as [q e]. elim e using eq_dom_rect.
  apply (QuasiInvertibleMap.inverse (FiberSquare.over (@QuiverMorphism.hom E G F b b) _ _ _)).
  exact (Groupoid.right_inverse E q, InverseCoherence.right coh a b q).
Defined.
Definition equality_inverse_coherence {X Y : Type} (f : X → Y) :
  @InverseCoherence (EqGrpd X) (EqGrpd Y) (equality_functor f).
Proof.
  refine '(@InverseCoherence.Build_InverseCoherence (EqGrpd X) (EqGrpd Y) (equality_functor f) _ _).
  - intros a b p. change (a=b) in p. destruct p. exact (refl _).
  - intros a b p. change (a=b) in p. destruct p. exact (refl _).
Defined.

Definition lift_composition {E G : Category} (F : Functor E G) (coh : FunctorCoherence F) :
  @DisplayedComposition G E (QuiverMorphism.obj F).
Proof.
  refine '(@DisplayedComposition.Build_DisplayedComposition G E (QuiverMorphism.obj F)
    (λ a b p ↦ @Lift.arrow E G F a b p) (λ a b c g f v u ↦ Lift.compose F v u) _).
  intros a b c d h g f w v u. exact (LiftLaw.assoc F coh w v u).
Defined.

Module DiagramLift.
  Definition boundary {X Y : Type} (f : X → Y) {x y : X} {a b : Y}
    (u : f x = a) (v : f y = b) (e : x = y) : a = b := eq_translation_equiv u v (ap f e).

  Definition action_fiber {X Y : Type} (f : X → Y) {x y : X} {a b : Y}
    (u : f x = a) (v : f y = b) (p : a = b) :
    Sig.lift (Fiber.Fiber f) p (@Fiber.Build_Fiber _ _ f a x u) (@Fiber.Build_Fiber _ _ f b y v)
    ≃ Fiber.Fiber (boundary f u v) p.
  Proof.
    revert b v p. elim u using eq_dom_rect. intros b v. elim v using eq_dom_rect. intro p.
    refine '(equiv_compose (quasi_invertible_map_to_equiv (FiberSquare.over f p _ _)) _).
    refine '(equiv_compose (sigma_fiber_equiv (λ q : x=y ↦ eq_translation_equiv
      (Eq.counit (ap f q))⁻¹ (Eq.unit p))) _).
    equiv_from_qinv. refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
      (λ s ↦ @Fiber.Build_Fiber _ _ (boundary f (refl _) (refl _)) p s.1 s.2)
      (λ s ↦ (Fiber.point s,Fiber.eq s)) _ _).
    - intros [q e]. exact (refl _).
    - intros [q e]. exact (refl _).
  Defined.

  Definition square {E G : Category} (F : Functor E G) {a b c d : E}
    {p : IndexedQuiver.hom G (QuiverMorphism.obj F a) (QuiverMorphism.obj F b)}
    {r : IndexedQuiver.hom G (QuiverMorphism.obj F a) (QuiverMorphism.obj F c)}
    {s : IndexedQuiver.hom G (QuiverMorphism.obj F b) (QuiverMorphism.obj F d)}
    {t : IndexedQuiver.hom G (QuiverMorphism.obj F c) (QuiverMorphism.obj F d)}
    (base : Cell.square G p r s t)
    (P : @Lift.arrow E G F a b p) (R : @Lift.arrow E G F a c r)
    (S : @Lift.arrow E G F b d s) (T : @Lift.arrow E G F c d t) :=
    Fiber.Fiber (boundary (@QuiverMorphism.hom E G F a d) (Fiber.eq (Lift.compose F S P))
      (Fiber.eq (Lift.compose F T R))) base.

  Definition square_coordinate {E G : Category} (F : Functor E G) {a b c d : E}
    {p : IndexedQuiver.hom G (QuiverMorphism.obj F a) (QuiverMorphism.obj F b)}
    {r : IndexedQuiver.hom G (QuiverMorphism.obj F a) (QuiverMorphism.obj F c)}
    {s : IndexedQuiver.hom G (QuiverMorphism.obj F b) (QuiverMorphism.obj F d)}
    {t : IndexedQuiver.hom G (QuiverMorphism.obj F c) (QuiverMorphism.obj F d)}
    (base : Cell.square G p r s t)
    (P : @Lift.arrow E G F a b p) (R : @Lift.arrow E G F a c r)
    (S : @Lift.arrow E G F b d s) (T : @Lift.arrow E G F c d t) :
    Sig.lift (@Lift.arrow E G F a d) base (Lift.compose F S P) (Lift.compose F T R)
      ≃ square F base P R S T :=
    action_fiber (@QuiverMorphism.hom E G F a d) (Fiber.eq (Lift.compose F S P))
      (Fiber.eq (Lift.compose F T R)) base.

  (** Compare the routes of the six specified square lifts in their transport coordinates. *)
  Section Cube.
    Context {E G : Category} (F : Functor E G) (coh : FunctorCoherence F).
    Local Notation V := (QuiverMorphism.obj F).
    Local Notation Hom := (IndexedQuiver.hom G).
    Context {a b c d e f g h : E}
        {i00 : Hom (V a) (V b)} {i10 : Hom (V c) (V d)} {i01 : Hom (V e) (V f)} {i11 : Hom (V g) (V h)}
        {j00 : Hom (V a) (V c)} {j10 : Hom (V b) (V d)} {j01 : Hom (V e) (V g)} {j11 : Hom (V f) (V h)}
        {k00 : Hom (V a) (V e)} {k10 : Hom (V b) (V f)} {k01 : Hom (V c) (V g)} {k11 : Hom (V d) (V h)}
        {ij0 : Cell.square G i00 j00 j10 i10} {ij1 : Cell.square G i01 j01 j11 i11}
        {ik0 : Cell.square G i00 k00 k10 i01} {ik1 : Cell.square G i10 k01 k11 i11}
        {jk0 : Cell.square G j00 k00 k01 j01} {jk1 : Cell.square G j10 k10 k11 j11}
        {I00 : @Lift.arrow E G F a b i00} {I10 : @Lift.arrow E G F c d i10}
        {I01 : @Lift.arrow E G F e f i01} {I11 : @Lift.arrow E G F g h i11}
        {J00 : @Lift.arrow E G F a c j00} {J10 : @Lift.arrow E G F b d j10}
        {J01 : @Lift.arrow E G F e g j01} {J11 : @Lift.arrow E G F f h j11}
        {K00 : @Lift.arrow E G F a e k00} {K10 : @Lift.arrow E G F b f k10}
        {K01 : @Lift.arrow E G F c g k01} {K11 : @Lift.arrow E G F d h k11}
        (IJ0 : square F ij0 I00 J00 J10 I10) (IJ1 : square F ij1 I01 J01 J11 I11)
        (IK0 : square F ik0 I00 K00 K10 I01) (IK1 : square F ik1 I10 K01 K11 I11)
        (JK0 : square F jk0 J00 K00 K01 J01) (JK1 : square F jk1 J10 K10 K11 J11).

    Definition cube (base : Cell.cube G ij0 ij1 ik0 ik1 jk0 jk1) :=
      DisplayedCell.cube_fiber (lift_composition F coh)
        (Equiv.inverse (square_coordinate F ij0 I00 J00 J10 I10) IJ0)
        (Equiv.inverse (square_coordinate F ij1 I01 J01 J11 I11) IJ1)
        (Equiv.inverse (square_coordinate F ik0 I00 K00 K10 I01) IK0)
        (Equiv.inverse (square_coordinate F ik1 I10 K01 K11 I11) IK1)
        (Equiv.inverse (square_coordinate F jk0 J00 K00 K01 J01) JK0)
        (Equiv.inverse (square_coordinate F jk1 J10 K10 K11 J11) JK1) base.
  End Cube.
End DiagramLift.

Definition coordinate_equiv {A : Type} {P Q : A → Type} (e : ∏ a, P a ≃ Q a)
  {a b : A} (p : a=b) (x : P a) (y : P b) :
  Sig.lift P p x y ≃ Sig.lift Q p (e a x) (e b y).
Proof. revert x y. destruct p as [a]. intros x y. exact (equiv_ap_equiv (e a) x y). Defined.
