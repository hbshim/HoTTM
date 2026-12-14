From HoTTM.Foundation Require Export BaseChange.
Local Open Scope eq_scope.

Definition equality_quiver@{u |} (A : Type@{u}) : IndexedQuiver@{u u} :=
  {| IndexedQuiver.obj := A; IndexedQuiver.hom := @eq@{u} A |}.

Definition equality_category@{u |} (A : Type@{u}) : Category@{u u} :=
  {| Category.quiver := equality_quiver A; Category.identity := @refl A;
     Category.compose := λ _ _ _ g f ↦ f · g;
     Category.left_unit := λ _ _ f ↦ (Eq.counit f)⁻¹;
     Category.right_unit := λ _ _ f ↦ Eq.unit f;
     Category.assoc := λ _ _ _ _ h g f ↦ Eq.assoc f g h |}.

Definition EqGrpd@{u |} (A : Type@{u}) : Groupoid@{u u} :=
  {| Groupoid.category := equality_category A;
     Groupoid.inverse := λ _ _ f ↦ f⁻¹;
     Groupoid.left_inverse := λ _ _ f ↦ Eq.rinv f;
     Groupoid.right_inverse := λ _ _ f ↦ Eq.linv f |}.

Definition equality_functor@{i j k | i <= k, j <= k} {A : Type@{i}} {B : Type@{j}} (f : A → B) :
  Functor (equality_category A) (equality_category B).
Proof.
  refine '(@Functor.Build_Functor (equality_category A) (equality_category B)
    (@QuiverMorphism.Build_QuiverMorphism (equality_quiver A) (equality_quiver B) f (λ _ _ p ↦ ap@{k} f p)) _ _).
  - intro x. exact (refl _).
  - intros x y z g h. exact (ap_concat@{k} f h g).
Defined.

Definition equality_coherence (A : Type) : CategoryCoherence (equality_category A).
Proof.
  refine '(@CategoryCoherence.Build_CategoryCoherence (equality_category A) _ _).
  - intros x y z g f. change (x = y) in f. change (y = z) in g.
    destruct f. destruct g. exact (refl _).
  - intros a b c d e k h g f. change (a = b) in f. change (b = c) in g.
    change (c = d) in h. change (d = e) in k.
    destruct f. destruct g. destruct h. destruct k. exact (refl _).
Defined.

Definition lifted_equality {E A : Type} (f : E → A) {x y : E} (p : f x = f y) :=
  @Lift.arrow (equality_quiver E) (equality_quiver A) (equality_functor f) x y p.

(** Equality in an ordinary fibre with fixed base. Both maps are obtained
    by elementary equality elimination; the second coordinate is retained. *)
Module FiberSquare.
  Definition fixed {E A : Type} (f : E → A) (a : A) (u v : Fiber.Fiber f a) :
    QuasiInvertibleMap (u = v) (∑ q : Fiber.point u = Fiber.point v, ap f q · Fiber.eq v = Fiber.eq u).
  Proof.
    refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _ _ _ _ _).
    - intro e. destruct e as [w]. exact (refl (Fiber.point w), Eq.unit (Fiber.eq w)).
    - destruct u as [x α]. destruct v as [y β]. intros [q c]. cbn in q,c.
      revert α β c. destruct q as [x]. intros α β c.
      exact (ap (λ e ↦ @Fiber.Build_Fiber E A f a x e) ((Eq.unit β)⁻¹ · c)⁻¹).
    - intro e. destruct e as [w]. destruct w as [x α]. cbn.
      elim α using eq_dom_rect. exact (refl _).
    - destruct u as [x α]. destruct v as [y β]. intros [q c]. cbn in q,c.
      revert α β c. destruct q as [x]. intros α β c.
      elim c using eq_dom_rect. elim β using eq_dom_rect. exact (refl _).
  Defined.

  Definition condition {E A : Type} (f : E → A) {a b : A} (p : a = b)
    (u : Fiber.Fiber f a) (v : Fiber.Fiber f b) :=
    ∑ q : Fiber.point u = Fiber.point v,
      Cell.square (equality_category A) (ap f q) (Fiber.eq u) (Fiber.eq v) p.

  Definition over {E A : Type} (f : E → A) {a b : A} (p : a = b)
    (u : Fiber.Fiber f a) (v : Fiber.Fiber f b) :
    QuasiInvertibleMap (transport (Fiber.Fiber f) p u = v) (condition f p u v).
  Proof.
    revert u v. destruct p as [a]. intros u v.
    pose (e := fixed f a u v).
    pose (change := Eq.counit (Fiber.eq u)).
    refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
      (λ t ↦ let s := QuasiInvertibleMap.map e t in (s.1,s.2 · change))
      (λ s ↦ QuasiInvertibleMap.inverse e (s.1,s.2 · change⁻¹)) _ _).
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
  Definition coordinate_type@{i j k | i <= k, j <= k} {A : Type@{i}} (P : A → Type@{j}) {a b : A}
    (p : a = b) (s : P a) (t : P b) : Type@{j} := @eq@{j} (P b) (transport@{k} P p s) t.

  (** The hom-types and the types above them can live in independent
      universes. Base composition uses the universe of the base equality. *)
  Definition concat@{i j k | i <= k, j <= k} {A : Type@{i}} {P : A → Type@{j}}
    {a b c : A} {p : a = b} {r : b = c} {x : P a} {y : P b} {z : P c}
    (u : ProjectionLift.coordinate_type@{i j k} P p x y)
    (v : ProjectionLift.coordinate_type@{i j k} P r y z) :
    ProjectionLift.coordinate_type@{i j k} P (Eq.concat@{i} p r) x z.
  Proof. revert c r x y z u v. destruct p as [a]. intros c r. destruct r as [a].
    intros x y z u v. exact (Category.compose (equality_category@{j} (P a)) v u). Defined.

  Definition inverse@{i j k | i <= k, j <= k} {A : Type@{i}} {P : A → Type@{j}}
    {a b : A} {p : a = b} {x : P a} {y : P b} (u : ProjectionLift.coordinate_type@{i j k} P p x y) :
    ProjectionLift.coordinate_type@{i j k} P (Eq.inv@{i} p) y x.
  Proof. revert x y u. destruct p as [a]. intros x y u. exact (Groupoid.inverse (EqGrpd@{j} (P a)) u). Defined.

  Definition action@{i j k | i <= k, j <= k} {A B : Type@{i}}
    {P : A → Type@{j}} {Q : B → Type@{j}} (f : A → B)
    (d : ∏ a, P a → Q (f a)) {a b : A} (p : a = b) {x : P a} {y : P b}
    (t : ProjectionLift.coordinate_type@{i j k} P p x y) :
    ProjectionLift.coordinate_type@{i j k} Q (ap@{i} f p) (d a x) (d b y).
  Proof. revert x y t. destruct p as [a]. intros x y t. exact (ap@{j} (d a) t). Defined.

  Definition coordinate {A : Type} (P : A → Type) {s t : ∑ a, P a} (q : s = t) :
    transport P (ap (@Sig.pr1 A P) q) s.2 = t.2.
  Proof. destruct q as [s]. exact (refl s.2). Defined.

  Definition pair_equality@{u |} {A : Type@{u}} (P : A → Type@{u}) {a b : A}
    (p : a = b) {s : P a} {t : P b} (d : transport P p s = t) :
    @Sig.pair A P a s = (b,t).
  Proof. revert s t d. destruct p as [a]. intros s t d. exact (ap (Sig.pair a) d). Defined.

  Definition projection_rule@{u |} {A : Type@{u}} (P : A → Type@{u}) {a b : A}
    (p : a = b) {s : P a} {t : P b} (d : transport P p s = t) :
    ap (@Sig.pr1 A P) (pair_equality P p d) = p.
  Proof. revert s t d. destruct p as [a]. intros s t d. change (s = t) in d. destruct d. exact (refl _). Defined.
  Definition realize {A : Type} (P : A → Type) {s t : ∑ a, P a} (p : s.1 = t.1) :
    (transport P p s.2 = t.2) → lifted_equality (@Sig.pr1 A P) p (x:=s) (y:=t).
  Proof.
    destruct s as [a u]. destruct t as [b v]. intro d.
    exact (@Fiber.Build_Fiber _ _ (ap (@Sig.pr1 A P)) p (pair_equality P p d) (projection_rule P p d)).
  Defined.

  Definition compare {A : Type} (P : A → Type) (s t : ∑ a, P a) (p : s.1 = t.1) :
    QuasiInvertibleMap (@lifted_equality _ _ (@Sig.pr1 A P) s t p) (transport P p s.2 = t.2).
  Proof.
    refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _ _ (realize P p) _ _).
    - intros [q e]. elim e using eq_dom_rect. exact (coordinate P q).
    - intros [q e]. elim e using eq_dom_rect. destruct q as [s]. destruct s as [a u]. exact (refl _).
    - destruct s as [a u]. destruct t as [b v]. cbn in p. revert u v.
      destruct p as [a]. intros u v h. change (u = v) in h. destruct h. exact (refl _).
  Defined.
End ProjectionLift.

Definition equality_functor_coherence {A B : Type} (f : A → B) : FunctorCoherence (equality_functor f).
Proof.
  refine '(@FunctorCoherence.Build_FunctorCoherence _ _ (equality_functor f) _ _ _).
  - intros x y p. change (x = y) in p. destruct p. exact (refl _).
  - intros x y p. change (x = y) in p. destruct p. exact (refl _).
  - intros a b c d h g p. change (a = b) in p. change (b = c) in g. change (c = d) in h.
    destruct p. destruct g. destruct h. exact (refl _).
Defined.
