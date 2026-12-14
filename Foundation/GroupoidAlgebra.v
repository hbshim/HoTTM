From HoTTM.Foundation Require Export Categories.
Local Open Scope eq_scope.
Declare Scope category_scope.
Delimit Scope category_scope with cat.

Module Cell.
Section InCategory.
  Context (C : Category).
  Local Notation Hom := (IndexedQuiver.hom C).
  Local Infix "∘" := (Category.compose C) : category_scope.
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
    (s : square f g h k) : square g f k h := s⁻¹.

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
  {f : IndexedQuiver.hom C a b} {g : IndexedQuiver.hom C a c}
  {h : IndexedQuiver.hom C b d} {k : IndexedQuiver.hom C c d} (s : square C f g h k) :
  square D (QuiverMorphism.hom F f) (QuiverMorphism.hom F g) (QuiverMorphism.hom F h) (QuiverMorphism.hom F k) :=
  (Functor.compose F h f)⁻¹ · ap (QuiverMorphism.hom F) s · Functor.compose F k g.
(** Changing four boundary edges acts on the commutativity witness by
    substitution. This operation applies at any dimension of the hom-types. *)
Definition reedge {C : Category} {a b c d : C}
  {f F : IndexedQuiver.hom C a b} {g G : IndexedQuiver.hom C a c}
  {h H : IndexedQuiver.hom C b d} {k K : IndexedQuiver.hom C c d}
  (u : f = F) (v : g = G) (w : h = H) (x : k = K) (s : square C f g h k) : square C F G H K.
Proof. destruct u. destruct v. destruct w. destruct x. exact s. Defined.

Definition reflect_vertical {C : Groupoid} {a b c d : C}
  {f : IndexedQuiver.hom C a b} {g : IndexedQuiver.hom C a c}
  {h : IndexedQuiver.hom C b d} {k : IndexedQuiver.hom C c d} (s : square C f g h k) :
  square C k (Groupoid.inverse C g) (Groupoid.inverse C h) f.
Proof.
  apply (cancel_precompose C g).
  pose (left := Category.assoc C (Groupoid.inverse C h) k g ·
    ap (Category.compose C (Groupoid.inverse C h)) s⁻¹ ·
    (Category.assoc C (Groupoid.inverse C h) h f)⁻¹ ·
    ap (λ m ↦ Category.compose C m f) (Groupoid.left_inverse C h) · Category.left_unit C f).
  pose (right := Category.assoc C f (Groupoid.inverse C g) g ·
    ap (Category.compose C f) (Groupoid.left_inverse C g) · Category.right_unit C f).
  exact (left · right⁻¹).
Defined.

Definition reflect_horizontal {C : Groupoid} {a b c d : C}
  {f : IndexedQuiver.hom C a b} {g : IndexedQuiver.hom C a c}
  {h : IndexedQuiver.hom C b d} {k : IndexedQuiver.hom C c d} (s : square C f g h k) :
  square C (Groupoid.inverse C f) h g (Groupoid.inverse C k) :=
  transpose C (reflect_vertical (transpose C s)).

  Local Definition reverse_five {A : Type} {a b c d e f : A}
    (l : b=a) (p : b=c) (m : c=d) (q : d=e) (r : f=e) :
    (l⁻¹ · p · m · q · r⁻¹)⁻¹ = r · q⁻¹ · m⁻¹ · p⁻¹ · l.
  Proof. destruct l. destruct p. destruct m. destruct q. destruct r. exact (refl _). Defined.

  Definition transpose_pasting {C : Category} {a b c d e i : C}
    {f : IndexedQuiver.hom C a b} {g : IndexedQuiver.hom C a c} {h : IndexedQuiver.hom C b d}
    {k : IndexedQuiver.hom C c d} {f' : IndexedQuiver.hom C b e} {j : IndexedQuiver.hom C e i} {k' : IndexedQuiver.hom C d i}
    (s : square C f g h k) (t : square C f' h j k') :
    transpose C (horizontal C s t) = vertical C (transpose C s) (transpose C t).
  Proof.
    pose (pre := λ m : IndexedQuiver.hom C b i ↦ Category.compose C m f). pose (post := Category.compose C k' (x:=a)).
    refine '(reverse_five _ _ _ _ _ · _).
    exact (ap (λ v ↦ v · Category.assoc C j f' f)
      (horizontal_eq_composition (ap (λ z ↦ z · (Category.assoc C k' h f)⁻¹)
        (ap (Eq.concat (Category.assoc C k' k g)) (ap_inv post s)⁻¹)) (ap_inv pre t)⁻¹)).
  Defined.

  Definition map_identity {C : Category} {a b c d : C}
    {f : IndexedQuiver.hom C a b} {g : IndexedQuiver.hom C a c} {h : IndexedQuiver.hom C b d}
    {k : IndexedQuiver.hom C c d} (s : square C f g h k) :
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
    {f : IndexedQuiver.hom C a b} {g : IndexedQuiver.hom C a c} {h : IndexedQuiver.hom C b d}
    {k : IndexedQuiver.hom C c d} (s : square C f g h k) :
    map (Functoriality.compose K F) s = map K (map F s) :=
    map_between_composites (QuiverMorphism.hom F) (QuiverMorphism.hom K) s (Functor.compose F h f)
      (Functor.compose F k g) (Functor.compose K _ _) (Functor.compose K _ _).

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
    Local Notation H := (IndexedQuiver.hom C).
    Local Notation M := (QuiverMorphism.hom F).
    Local Notation src := (Category.compose C).
    Local Notation dst := (Category.compose D).
    Definition triple {a b c d : C} (h : H c d) (g : H b c) (f : H a b) :
      M (src h (src g f)) = dst (M h) (dst (M g) (M f)) :=
      Functor.compose F h (src g f) · ap (dst (M h)) (Functor.compose F g f).

    Definition whisker_after {a b c d e : C} (v : H d e) {f : H a b} {g : H a c}
      {h : H b d} {k : H c d} (s : Cell.square C f g h k) :
      image M (triple v h f) (triple v k g) (Cell.whisker_after C v s)
        = Cell.whisker_after D (M v) (Cell.map F s) :=
      translate M M (src v) (dst (M v)) (Functor.compose F v) s (Functor.compose F h f) (Functor.compose F k g).

    Context (coh : FunctorCoherence F).
    Local Definition triple_assoc {a b c d : C} (h : H c d) (g : H b c) (f : H a b) :
      (Functor.compose F (src h g) f · ap (λ m ↦ dst m (M f)) (Functor.compose F h g))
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
        (translate M M (λ t ↦ src t u) (λ t ↦ dst t (M u)) (λ t ↦ Functor.compose F t u)
          s (Functor.compose F h f) (Functor.compose F k g))).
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

Prod Inductive NaturalTransformation {C D : Category} (F G : Functor C D) := {
  component : ∏ x : C, IndexedQuiver.hom D (QuiverMorphism.obj F x) (QuiverMorphism.obj G x);
  naturality : ∏ (x y : C) (f : IndexedQuiver.hom C x y),
    Cell.square D (component x) (QuiverMorphism.hom F f) (QuiverMorphism.hom G f) (component y)
}.
Arguments NaturalTransformation.component {C D F G} _ _.
Arguments NaturalTransformation.naturality {C D F G} _ {x y} _.
Module Transformation.
  Definition identity {C D : Category} (F : Functor C D) : NaturalTransformation F F :=
    {| NaturalTransformation.component := λ x ↦ Category.identity D (QuiverMorphism.obj F x);
       NaturalTransformation.naturality := λ _ _ f ↦ Cell.horizontal_id D (QuiverMorphism.hom F f) |}.
  Definition compose {C D : Category} {F G K : Functor C D}
    (b : NaturalTransformation G K) (a : NaturalTransformation F G) : NaturalTransformation F K :=
    {| NaturalTransformation.component := λ x ↦ Category.compose D (NaturalTransformation.component b x)
                                                                (NaturalTransformation.component a x);
       NaturalTransformation.naturality := λ _ _ f ↦ Cell.horizontal D (NaturalTransformation.naturality a f)
                                                               (NaturalTransformation.naturality b f) |}.
  Definition postcompose {C D E : Category} {F G : Functor C D} (K : Functor D E)
    (a : NaturalTransformation F G) : NaturalTransformation (Functoriality.compose K F) (Functoriality.compose K G) :=
    @NaturalTransformation.Build_NaturalTransformation _ _ (Functoriality.compose K F) (Functoriality.compose K G)
      (λ x ↦ QuiverMorphism.hom K (NaturalTransformation.component a x)) (λ x y f ↦ Cell.map K (NaturalTransformation.naturality a f)).
  Definition precompose {B C D : Category} {F G : Functor C D} (K : Functor B C)
    (a : NaturalTransformation F G) : NaturalTransformation (Functoriality.compose F K) (Functoriality.compose G K) :=
    @NaturalTransformation.Build_NaturalTransformation _ _ (Functoriality.compose F K) (Functoriality.compose G K)
      (λ x ↦ NaturalTransformation.component a (QuiverMorphism.obj K x))
      (λ x y f ↦ NaturalTransformation.naturality a (QuiverMorphism.hom K f)).
  Definition opposite {C D : Category} {F G : Functor C D} (a : NaturalTransformation F G) :
    NaturalTransformation (opposite_functor G) (opposite_functor F) :=
    @NaturalTransformation.Build_NaturalTransformation _ _ (opposite_functor G) (opposite_functor F)
      (NaturalTransformation.component a) (λ x y f ↦ (NaturalTransformation.naturality a f)⁻¹).
End Transformation.
