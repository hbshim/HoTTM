From HoTTM.Foundation Require Export EqualityAlgebra.
Local Open Scope eq_scope.

Module Sig.
  Export BasicTypes.Sig.

  (* Generalized Sigma uniqueness (HoTT Book, Lemma 2.3.2).
     At reflexivity it reconstructs w from its projections. Path induction
     extends this eta rule to any base equality starting at w.1. *)
  Definition base_change {A:Type} {B: A → Type}
    (w : Sig A B) {b : A} (p : eq (Sig.pr1 w) b):
    eq w (pair b (transport B p (Sig.pr2 w))).
  Proof.
    revert b p.
    elim w using Sig_rect; intros a b; clear w; simpl.
    intros a0 pa0.
    revert b. elim pa0 using eq_rect; clear a a0 pa0; intros a; simpl.
    intros b. exact (refl (Sig.pair a b)).
  Defined.

  Theorem ap_pr1_base_change {A:Type} {B: A → Type}
    (w : Sig A B) {a0 : A} (p : eq (Sig.pr1 w) a0):
    (eq (ap (@pr1 A B) (base_change w p)) p).
  Proof.
    revert a0 p. elim w using Sig_rect; intros a b a0 p.
    simpl in p. revert b.
    elim p using eq_rect; clear a a0 p; intros a; simpl.
    intros b. exact (refl (refl a)).
  Defined.

  Section Lift.

    (* Lifts of a specified base equality with prescribed fiber endpoints. *)
    Definition lift {A : Type} (B : A → Type)
      {a0 a1 : A} (base_eq : eq a0 a1) (b0: B a0) (b1: B a1): Type.
    Proof. exact (ProjectionLift.coordinate_type B base_eq b0 b1). Defined.

    Arguments lift _ / _ _ _ : simpl nomatch.

    Definition lift_rect (A : Type) (B : A → Type)
      (C : ∏ (a0 a1:A) (p: eq a0 a1) (b0:B a0) (b1: B a1),
          (lift B p b0 b1) → Type)
      (ind_base_unbased: ∏ (a:A) (b:B a), C a a (refl a) b b (refl b)) :
      ∏ (a0 a1:A) (pa: eq a0 a1) (b0: B a0) (b1: B a1)
        (pb : lift B pa b0 b1), C a0 a1 pa b0 b1 pb.
    (* ind rule for B:((transport B pa b0) = b1) → Type  *)
    Proof.
      intros a0 a1 pa.
      elim pa using eq_rect. clear a0 a1 pa; intros a0; simpl.
      intros b0 b1 pb.
      elim pb using eq_rect. clear b0 b1 pb; intros b0; simpl.
      exact (ind_base_unbased a0 b0).
    Defined.

    Definition lift_concat {A:Type} {B : A → Type}
      {a a0 a1:A} {base_eq: eq a a0} {base_eq0: eq a0 a1}
      {b: B a} {b0: B a0} {b1: B a1} :
      (lift B base_eq b b0)
        → (lift B base_eq0 b0 b1)
          → (lift B (Eq.concat base_eq base_eq0) b b1).
    (* lift for (pb0 ↦ pb1 ↦ pb0·pb1): (b0=b1) → (b1=b2) → (b0=b2) *)
    Proof. exact (ProjectionLift.concat (p:=base_eq) (r:=base_eq0)). Defined.

    Definition lift_concat_left {A:Type} {B : A → Type} {a a0:A}
      {p: eq a a0} {b b': B a} {b0: B a0}:
      (eq b b') → (lift B p b' b0) → (lift B p b b0).
    Proof.
      revert b b' b0.
      elim p using eq_rect. clear a a0 p; intros a b b' b0; simpl.
      intros p q. exact (Eq.concat p q).
    Defined.

    Definition lift_inv {A:Type} {B: A → Type}
      {a a0:A} {p: eq a a0} {b: B a} {b0 : B a0} :
      (lift B p b b0) → (lift B (Eq.inv p) b0 b).
    Proof. exact (ProjectionLift.inverse (p:=p)). Defined.

    (** Realization sends the small coordinates of composition and inversion
        to the corresponding operations in the fibre of the projection. *)
    Definition realize_concat {A : Type} (B : A → Type) {a b c : A}
      {p : a = b} {r : b = c} {x : B a} {y : B b} {z : B c}
      (d : lift B p x y) (e : lift B r y z) :
      @ProjectionLift.realize A B (a,x) (c,z) (p · r) (lift_concat d e) =
      Lift.compose (equality_functor (@pr1 A B))
        (@ProjectionLift.realize A B (b,y) (c,z) r e)
        (@ProjectionLift.realize A B (a,x) (b,y) p d).
    Proof.
      revert c r x y z d e. destruct p as [a]. intros c r. destruct r as [a].
      intros x y z d e. change (x = y) in d. change (y = z) in e.
      destruct d. destruct e. exact (refl _).
    Defined.

    Definition realize_inv {A : Type} (B : A → Type) {a b : A}
      {p : a = b} {x : B a} {y : B b} (d : lift B p x y) :
      @ProjectionLift.realize A B (b,y) (a,x) p⁻¹ (lift_inv d) =
      @Lift.inverse (EqualityGroupoid (Sig A B)) (EqualityGroupoid A) (equality_functor (@pr1 A B))
        (a,x) (b,y) p (@ProjectionLift.realize A B (a,x) (b,y) p d).
    Proof.
      revert x y d. destruct p as [a]. intros x y d. change (x = y) in d.
      destruct d. exact (refl _).
    Defined.

    Definition lift_const {A B :Type}
      {a a0: A} {p: eq a a0} {b b0: B} :
      (eq b b0) → (lift (fun _ => B) p b b0).
    Proof.
      revert b b0; elim p using eq_rect; clear a a0 p; intros a b b0; simpl.
      exact (id (eq b b0)).
    Defined.

    Definition lift_const_inv {A B: Type}
      {a a0: A} {p: eq a a0} {b b0: B}:
      (lift (fun _ => B) p b b0) → (eq b b0).
    Proof.
      revert b b0; elim p using eq_rect; clear a a0 p; intros a b b0; simpl.
      exact (id (eq b b0)).
    Defined.

    (* Lifting into a constant family preserves concatenation. *)
    Definition lift_const_preserves_concat {A B: Type}
      {a a0 a1: A} {p: eq a a0} {p0: eq a0 a1}
      {b b0 b1: B} (q: eq b b0) (q0: eq b0 b1):
      (eq
         (lift_concat (lift_const (p:=p) q) (lift_const (p:=p0) q0))
         (lift_const (p:=(Eq.concat p p0)) (Eq.concat q q0))).
    Proof.
      revert a1 p0; elim p using eq_rect; clear a a0 p; intros a a1 p0.
      elim p0 using eq_rect; clear a a1 p0; intros a; simpl.
      exact (refl (Eq.concat q q0)).
    Defined.

    Definition lift_const_preserves_inv {A B: Type}
      {a a0: A} {p: eq a a0} {b b0: B} (q: eq b b0) :
      (eq
         (lift_const (Eq.inv q))
         (lift_inv (lift_const (p:=p) q))).
    Proof.
      elim p using eq_rect; clear a a0 p; intros a; simpl.
      exact (refl (Eq.inv q)).
    Defined.

    Definition lift_concat2 {A:Type} {B: A → Type}
      {a a0 a1: A}
        {p: eq a a0} {p0: eq a0 a1}
      {b: B a} {b0: B a0} {b1: B a1}
        {q q': lift B p b b0} {q0 q0': lift B p0 b0 b1}
          (α: eq q q') (α0: eq q0 q0'):
      (eq (lift_concat q q0) (lift_concat q' q0')).
    Proof.
      elim α using eq_rect; clear q q' α; intros q; simpl.
      elim α0 using eq_rect; clear q0 q0' α0; intros q0; simpl.
      exact (refl (lift_concat q q0)).
    Defined.

  End Lift.

  (* Both base paths and both fiber paths are inspected by the proof. *)
  Arguments lift_concat {A B a a0 a1 !base_eq !base_eq0 b b0 b1} !_ !_.

  Section LiftGroupoid.
    Context {A:Type} {B: A → Type}.
    Context {a a0: A} {p: eq a a0}.
    Context {b: B a} {b0: B a0} {q: lift B p b b0}.

    Definition lift_right_unit:
      lift (λ t ↦ lift B t b b0) (Eq.inv (Eq.counit p))
        (lift_concat (base_eq0:=refl a0) q (refl b0)) q.
    Proof.
      revert b b0 q. elim p using eq_rect. intros x b b0 q.
      exact (Eq.inv (Eq.counit q)).
    Defined.

    Definition lift_left_unit:
      lift (λ t ↦ lift B t b b0) (Eq.unit p) (lift_concat (base_eq:=refl a) (refl b) q) q.
    Proof.
      revert b b0 q. elim p using eq_rect. intros x b b0 q.
      exact (Eq.unit q).
    Defined.

    Definition lift_linv:
      lift (λ t ↦ lift B t b0 b0) (Eq.linv p) (lift_concat (lift_inv q) q) (refl b0).
    Proof.
      revert b b0 q. elim p using eq_rect. intros x b b0 q.
      exact (Eq.linv q).
    Defined.

    Definition lift_rinv:
      lift (λ t ↦ lift B t b b) (Eq.rinv p) (lift_concat q (lift_inv q)) (refl b).
    Proof.
      revert b b0 q. elim p using eq_rect. intros x b b0 q.
      exact (Eq.rinv q).
    Defined.

    Context {a1 a2:A} {p0: eq a0 a1} {p1: eq a1 a2}.
    Context {b1: B a1} {b2: B a2}
            (q0: lift B p0 b0 b1) (q1: lift B p1 b1 b2).

    Definition lift_assoc:
      lift (λ s ↦ lift B s b b2) (Eq.assoc p p0 p1)
        (lift_concat q (lift_concat q0 q1)) (lift_concat (lift_concat q q0) q1).
    Proof.
      revert b b0 q a1 a2 p0 p1 b1 b2 q0 q1.
      elim p using eq_rect. clear a a0 p. intros a b b0 q a1 a2 p0.
      revert b b0 q. elim p0 using eq_rect. clear a a1 p0. intros a b b0 q p1.
      revert b b0 q. elim p1 using eq_rect. clear a2 a p1. intros a b b0 q b1 b2 q0 q1.
      simpl.
      exact (Eq.assoc q q0 q1).
    Defined.

    Definition lift_assoc_inv:
      lift (λ s ↦ lift B s b b2) (Eq.inv (Eq.assoc p p0 p1))
        (lift_concat (lift_concat q q0) q1) (lift_concat q (lift_concat q0 q1)).
    Proof.
      revert b b0 q a1 a2 p0 p1 b1 b2 q0 q1. elim p using eq_rect. clear a a0 p.
      intros a b b0 q a1 a2 p0.
      revert b b0 q a2. elim p0 using eq_rect. clear a a1 p0.
      intros a b b0 q a2 p1.
      revert b b0 q. elim p1 using eq_rect. clear a a2 p1.
      intros a b b0 q b1 b2 q0 q1.
      simpl.
      exact (Eq.inv (Eq.assoc q q0 q1)).
    Defined.

  End LiftGroupoid.

  (* The inverse direction of sigma_eq_equiv on two pairs. *)
  Definition eq_of_lift {A: Type} {P: A → Type}
    {a b: A} {u: P a} {v: P b}
    (p: eq a b) (d: lift P p u v):
    (eq (pair a u) (pair b v)).
  Proof.
    exact (ProjectionLift.pair_equality P p d).
  Defined.

  Definition ap_pr1_eq_of_lift {A: Type} {P: A → Type}
    {a b:A} {u: P a} {v: P b} (p: eq a b) (d: lift P p u v):
    (eq (ap pr1 (eq_of_lift p d)) p).
  Proof.
    exact (ProjectionLift.projection_rule P p d).
  Defined.
End Sig.

(****************)
(* Dependent ap *)
(****************)

Definition apd {A: Type} {B: A → Type} (f: ∏ (x:A), B x)
  {x y: A} (p: eq x y): (Sig.lift B p (f x) (f y)).
  Proof.
    elim p using eq_rect; clear x y p; intros x; cbv.
    exact (refl (f x)).
Defined.

(* HoTT Book, Lemma 2.3.8. *)
  Definition lower_beta@{u |} {A B: Type@{u}} (f: A → B)
    {x y: A} (p: eq x y) :
  (eq (apd@{u u u} (B:=(fun _ => B)) f p) (Eq.concat (transportconst p (f x)) (ap f p))).
  Proof.
    elim p using eq_rect; clear x y p; intros x; simpl.
    exact (refl (refl (f x))).
  Defined.

Definition apd_concat {A: Type} {P: A → Type} (f: ∏ a, P a)
  {a b c: A} (p: a = b) (q: b = c) :
  apd f (p · q)%_eq = Sig.lift_concat (apd f p) (apd f q).
Proof.
  revert c q. elim p using eq_rect. clear a b p; intros a.
  intros c q. elim q using eq_rect. clear a c q; intros a.
  simpl. refl (refl (f a)).
Defined.

Definition apd_inv {A: Type} {P: A → Type} (f: ∏ a, P a) {a b: A} (p: a = b) :
  apd f p⁻¹%_eq = Sig.lift_inv (apd f p).
Proof. elim p using eq_rect. intro x. simpl. refl (refl (f x)). Defined.

Definition apd_const {A B: Type} (f: A → B) {a b: A} (p: a = b) :
  apd f p = Sig.lift_const (ap f p).
Proof. elim p using eq_rect. intro x. simpl. refl (refl (f x)). Defined.

Definition apd_const_inv {A B: Type} {f: A → B} {a b: A} {p: a = b} :
  Sig.lift_const_inv (apd f p) = ap f p.
Proof. elim p using eq_rect. intro x. simpl. refl (refl (f x)). Defined.

(** * Composition over equality and over a coherent functor *)

Definition projection_composition@{i j k | i <= k, j <= k} {A : Type@{i}} (B : A → Type@{j}) :
  @DisplayedComposition@{k k k j k} (EqualityCategory A) (Sig@{k} A B) (@Sig.pr1 A B).
Proof.
  refine '(@DisplayedComposition.literal@{k k k j k} (EqualityCategory A) (Sig@{k} A B) (@Sig.pr1 A B)
    {| hom := λ a b p ↦ ProjectionLift.coordinate_type@{i j k j} B p a.2 b.2;
       compose := λ a b c g f v u ↦ Sig.lift_concat@{k k} u v;
       assoc := _ |}).
  intros [a x] [b y] [c z] [d t] h g f. cbn in f,g,h.
  revert x y z t g h. destruct f as [a]. intros x y z t g. revert x y z t.
  destruct g as [a]. intros x y z t h. revert x y z t. destruct h as [a].
  intros x y z t w v u. exact (Eq.assoc u v w).
Defined.

Module LiftLaw.
Section Functor.
  Context {C D : Category} (F : Functor C D) (coh : FunctorCoherence F).
  Local Notation M := (QuiverMorphism.map1 F).
  Local Notation V := (QuiverMorphism.map0 F).
  Local Notation K := (QuiverH.Hom D).
  Definition left_unit {a b : C} {f : K (V a) (V b)} (u : @Lift.arrow C D F a b f) :
    Sig.lift (@Lift.arrow C D F a b) (Category.left_unit D f) (Lift.compose F (Lift.identity F b) u) u.
  Proof.
    destruct u as [q p]. elim p using eq_dom_rect.
    apply (QuasiInvertibleMap.inverse (FiberSquare.over (@QuiverMorphism.map1 C D F a b) _ _ _)).
    refine '(Sig.pair (Category.left_unit C q) _).
    cbn [Fiber.eq Fiber.point Lift.identity Lift.compose].
    exact ((Eq.counit _)⁻¹ · @FunctorCoherence.left_unit C D F coh a b q ·
      ap (λ t ↦ t · Category.left_unit D (M q)) (Eq.counit _)).
  Defined.
  Definition right_unit {a b : C} {f : K (V a) (V b)} (u : @Lift.arrow C D F a b f) :
    Sig.lift (@Lift.arrow C D F a b) (Category.right_unit D f) (Lift.compose F u (Lift.identity F a)) u.
  Proof.
    destruct u as [q p]. elim p using eq_dom_rect.
    apply (QuasiInvertibleMap.inverse (FiberSquare.over (@QuiverMorphism.map1 C D F a b) _ _ _)).
    refine '(Sig.pair (Category.right_unit C q) _).
    cbn [Fiber.eq Fiber.point Lift.identity Lift.compose].
    exact ((Eq.counit _)⁻¹ · @FunctorCoherence.right_unit C D F coh a b q ·
      ap (λ t ↦ t · Category.right_unit D (M q))
        (ap (λ t ↦ t · ap (Category.compose D (M q)) (Functor.preserves_identity F a)) (Eq.counit _))).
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
    apply (QuasiInvertibleMap.inverse (FiberSquare.over (@QuiverMorphism.map1 C D F a d) _ _ _)).
    refine '(Sig.pair (Category.assoc C h' g' f') _).
    cbn [Fiber.eq Fiber.point Lift.compose].
    pose (rcomp := Functor.preserves_composition F h' (Category.compose C g' f')).
    pose (l := Functor.preserves_composition F (Category.compose C h' g') f').
    pose (pre := λ m : K (V b) (V d) ↦ Category.compose D m (M f')).
    pose (post := Category.compose D (M h') (x:=V a)).
    pose (α := ap (@QuiverMorphism.map1 C D F a d) (Category.assoc C h' g' f')).
    pose (β := Category.assoc D (M h') (M g') (M f')).
    refine '(ap (Eq.concat α) (horizontal_eq_composition (Eq.counit rcomp)⁻¹
      (ap (ap post) (units (Functor.preserves_composition F g' f')))) · Eq.assoc α rcomp _ ·
      (@FunctorCoherence.assoc C D F coh a b c d h' g' f')⁻¹ · _).
    exact (ap (λ t ↦ t · β)
      (ap (Eq.concat l) (ap (ap pre) (units (Functor.preserves_composition F h' g'))⁻¹) · Eq.counit _)).
  Defined.
End Functor.
End LiftLaw.

Definition lift_composition {E G : Category} (F : Functor E G) (coh : FunctorCoherence F) :
  @DisplayedComposition G E (QuiverMorphism.map0 F).
Proof.
  refine '(@DisplayedComposition.literal G E (QuiverMorphism.map0 F)
    {| hom := (λ a b p ↦ @Lift.arrow E G F a b p);
       compose := (λ a b c g f v u ↦ Lift.compose F v u);
       assoc := _ |}).
  intros a b c d h g f w v u. exact (LiftLaw.assoc F coh w v u).
Defined.
