(** * Ordinary equality squares *)
(* Adapted from Coq-HoTT, theories/Cubical/PathSquare.v (Copyright (c) 2012, the HoTT development team, BSD-2-Clause). *)
From HoTTM.Foundation Require Export CubePasting.
Local Open Scope equiv_scope.
Local Open Scope eq_scope.
Declare Scope square_scope.
Delimit Scope square_scope with square.

Definition EqualitySquare {A : Type} {a b c d : A}
  (f : a = b) (g : a = c) (h : b = d) (k : c = d) : Type :=
  Cell.square (EqualityCategory A) f g h k.

Definition refl_sq {A : Type} {x : A} :
  EqualitySquare (refl x) (refl x) (refl x) (refl x) := refl (refl x).
Bind Scope square_scope with EqualitySquare.

Local Definition eliminate_square@{s ; u m |} (A : Type@{u})
    (P : ∏ (a a0 a1 a2 : A) (p : a = a0) (p' : a = a1)
       (p0 : a0 = a2) (p1 : a1 = a2), EqualitySquare p p' p0 p1 → Type@{s ; m})
    (d : ∏ a, P a a a a (refl a) (refl a) (refl a) (refl a) (refl (refl a))) :
    ∏ a a0 a1 a2 p p' p0 p1 α, P a a0 a1 a2 p p' p0 p1 α.
  Proof.
    intros a a0 a1 a2 p p' p0 p1. revert p p1.
    destruct p' as [a3].
    destruct p0 as [a4]. intros p p1.
    refine '(equiv_eliminate@{s ; u u u m} (eq_translation_equiv@{u} (Eq.counit p) (Eq.unit p1)⁻¹%_eq) _ _).
    intro α. destruct α as [r].
    destruct r as [a5]. exact (d a5).
  Defined.

(* Retain each elimination sort and the exported universe instances. *)
Definition EqualitySquare_rect@{u m |} := @eliminate_square@{Type ; u m}.
Definition EqualitySquare_rec@{u m |} := @eliminate_square@{Type ; u Set}.
Definition EqualitySquare_ind@{u |} := @eliminate_square@{Prop ; u Set}.
Definition EqualitySquare_sind@{u |} := @eliminate_square@{SProp ; u Set}.


Module EqualitySquare.
  Definition boundary {A : Type} {a b c d : A}
    {f : a = b} {g : a = c} {h : b = d} {k : c = d} (s : EqualitySquare f g h k) :
    (f · h)%_eq = (g · k)%_eq := s.
  Definition boundary_rect {A : Type} := EqualitySquare_rect A.

  Definition of_boundary {A : Type} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2} :
    ((p · p0)%_eq = (p' · p1)%_eq) ≃ EqualitySquare p p' p0 p1.
  Proof. exact (id_equiv _). Defined.

  Definition transpose {A : Type} {a b c d : A}
    {f : a = b} {g : a = c} {h : b = d} {k : c = d} :
    EqualitySquare f g h k ≃ EqualitySquare g f k h := eq_inversion_equiv _ _.

  Definition boundary_transpose {A} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    (s : EqualitySquare p p' p0 p1) : boundary (transpose s) = (boundary s)⁻¹%_eq.
  Proof.
    elim s using (@EqualitySquare_rect A). intro a3. exact (refl (refl (refl a3))).
  Defined.

  Definition horizontal_eq {A : Type} {a a0 : A} {p p' : a = a0} :
    (p = p') ≃ EqualitySquare p (refl a) (refl a0) p' :=
    (of_boundary ∘ eq_translation_equiv (Eq.counit p) (Eq.unit p')⁻¹%_eq)%_equiv.

  Definition vertical_eq {A : Type} {a a0 : A} {p p' : a = a0} :
    (p = p') ≃ EqualitySquare (refl a) p p' (refl a0) :=
    (transpose ∘ horizontal_eq)%_equiv.

  Definition horizontal_id {A} {a a0 : A} (p : a = a0) :
    EqualitySquare (refl a) p p (refl a0) := vertical_eq (refl p).

  Definition vertical_id {A} {a a0 : A} (p : a = a0) :
    EqualitySquare p (refl a) (refl a0) p := horizontal_eq (refl p).

  Definition reflect_horizontal {A} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2} :
    EqualitySquare p p' p0 p1 ≃ EqualitySquare p⁻¹%_eq p0 p' p1⁻¹%_eq.
  Proof.
    revert p' p0. elim p using eq_rect. intro a3.
    elim p1 using eq_rect. intros a4 p' p0.
    exact (vertical_eq ∘ eq_inversion_equiv p' p0 ∘ vertical_eq⁻¹)%_equiv.
  Defined.

  Definition reflect_vertical {A} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2} :
    EqualitySquare p p' p0 p1 ≃ EqualitySquare p1 p'⁻¹%_eq p0⁻¹%_eq p :=
    (transpose ∘ reflect_horizontal ∘ transpose)%_equiv.

  Definition change_edges {A} {a a0 a1 a2 : A}
    {p r : a = a0} {p' r' : a = a1} {p0 r0 : a0 = a2} {p1 r1 : a1 = a2}
    (α : p = r) (β : p' = r') (γ : p0 = r0) (δ : p1 = r1) :
    EqualitySquare p p' p0 p1 ≃ EqualitySquare r r' r0 r1.
  Proof.
    elim α using eq_rect. intro p2. elim β using eq_rect. intro p2'.
    elim γ using eq_rect. intro p3. elim δ using eq_rect. intro p4.
    exact (id_equiv (EqualitySquare p2 p2' p3 p4)).
  Defined.

  Definition paste_horizontal {A} {a a0 a1 a2 a3 a4 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    {p0' : a0 = a3} {p2 : a2 = a4} {p3 : a3 = a4}
    (s : EqualitySquare p p' p0 p1) (t : EqualitySquare p0' p0 p3 p2) :
    EqualitySquare (p · p0')%_eq p' p3 (p1 · p2)%_eq.
  Proof.
    revert p p1 s. elim t using (@EqualitySquare_rect A). intros a5 p p1 s.
    exact (change_edges (Eq.counit p) (refl p') (refl (refl a5)) (Eq.counit p1) s).
  Defined.

  Definition paste_vertical {A} {a a0 a1 a2 a3 a4 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    {p1' : a1 = a3} {p2 : a2 = a4} {p3 : a3 = a4}
    (s : EqualitySquare p p' p0 p1) (t : EqualitySquare p1 p1' p2 p3) :
    EqualitySquare p (p' · p1')%_eq (p0 · p2)%_eq p3.
  Proof.
    revert p' p0 s. elim t using (@EqualitySquare_rect A). intros a5 p' p0 s.
    exact (change_edges (refl p) (Eq.counit p') (Eq.counit p0) (refl (refl a5)) s).
  Defined.

  (* The public operations compute on an open left face and a reflexive
     right face. These comparisons identify that realization with categorical
     pasting, including when all edges and face witnesses are variables. *)
  Local Definition horizontal_unit {A} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2} (s : EqualitySquare p p' p0 p1) :
    Cell.horizontal (EqualityCategory A) s (horizontal_id p0) =
      change_edges (Eq.counit p) (refl p') (refl p0) (Eq.counit p1) s.
  Proof. elim s using (@EqualitySquare_rect A). intro x. exact (refl _). Defined.

  Definition horizontal_comparison {A} {a a0 a1 a2 a3 a4 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    {p0' : a0 = a3} {p2 : a2 = a4} {p3 : a3 = a4}
    (s : EqualitySquare p p' p0 p1) (t : EqualitySquare p0' p0 p3 p2) :
    paste_horizontal s t = Cell.horizontal (EqualityCategory A) s t.
  Proof.
    revert p p1 s. elim t using (@EqualitySquare_rect A). intros x p p1 s.
    exact (horizontal_unit s)⁻¹%_eq.
  Defined.

  Local Definition vertical_unit {A} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2} (s : EqualitySquare p p' p0 p1) :
    Cell.vertical (EqualityCategory A) s (vertical_id p1) =
      change_edges (refl p) (Eq.counit p') (Eq.counit p0) (refl p1) s.
  Proof. elim s using (@EqualitySquare_rect A). intro x. exact (refl _). Defined.

  Definition vertical_comparison {A} {a a0 a1 a2 a3 a4 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    {p1' : a1 = a3} {p2 : a2 = a4} {p3 : a3 = a4}
    (s : EqualitySquare p p' p0 p1) (t : EqualitySquare p1 p1' p2 p3) :
    paste_vertical s t = Cell.vertical (EqualityCategory A) s t.
  Proof.
    revert p' p0 s. elim t using (@EqualitySquare_rect A). intros x p' p0 s.
    exact (vertical_unit s)⁻¹%_eq.
  Defined.

  Section HorizontalUnits.
    Context {A} {a a0 a1 a2 : A}
      {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
      (s : EqualitySquare p p' p0 p1).

    Definition paste_horizontal_right_id : paste_horizontal s (horizontal_id p0) =
      change_edges (Eq.counit p) (refl p') (refl p0) (Eq.counit p1) s.
    Proof.
      elim s using (@EqualitySquare_rect A). intro a3. exact (refl (refl_sq (x:=a3))).
    Defined.

    Definition paste_horizontal_left_id : paste_horizontal (horizontal_id p') s =
      change_edges (Eq.unit p)⁻¹%_eq (refl p') (refl p0) (Eq.unit p1)⁻¹%_eq s.
    Proof.
      elim s using (@EqualitySquare_rect A). intro a3. exact (refl (refl_sq (x:=a3))).
    Defined.
    Definition paste_vertical_bottom_id : paste_vertical s (vertical_id p1) =
      change_edges (refl p) (Eq.counit p') (Eq.counit p0) (refl p1) s.
    Proof. elim s using (@EqualitySquare_rect A). intro x. exact (refl _). Defined.
  End HorizontalUnits.

  Definition paste_horizontal_assoc {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    {p0' : a0 = a3} {p2 : a2 = a4} {p3 : a3 = a4}
    {p3' : a3 = a5} {p4 : a4 = a6} {p5 : a5 = a6}
    (s : EqualitySquare p p' p0 p1) (t : EqualitySquare p0' p0 p3 p2) (v : EqualitySquare p3' p3 p5 p4) :
    paste_horizontal (paste_horizontal s t) v =
    change_edges (Eq.assoc p p0' p3') (refl p') (refl p5) (Eq.assoc p1 p2 p4)
      (paste_horizontal s (paste_horizontal t v)).
  Proof.
    revert p0' p2 t. elim s using (@EqualitySquare_rect A). intro a7.
    elim v using (@EqualitySquare_rect A). intros a8 p0' p2 t.
    revert t. refine '(equiv_rect horizontal_eq _ _). intro α.
    elim α using eq_rect. intro r. elim r using eq_rect. intro a9.
    exact (refl (refl_sq (x:=a9))).
  Defined.

  (* The missing edge and the witnessing square form a contractible type. *)
  Definition fill_left {A} {a a0 a1 a2 : A}
    (p : a = a0) (p0 : a0 = a2) (p1 : a1 = a2) :
    is_contractible (∑ p' : a = a1, EqualitySquare p p' p0 p1).
  Proof. exact (SquareFiller.left (EqualityGroupoid A) p p0 p1). Defined.

  Definition fill_right {A} {a a0 a1 a2 : A}
    (p : a = a0) (p' : a = a1) (p1 : a1 = a2) :
    is_contractible (∑ p0 : a0 = a2, EqualitySquare p p' p0 p1).
  Proof. exact (SquareFiller.right (EqualityGroupoid A) p p' p1). Defined.

  Definition fill_top {A} {a a0 a1 a2 : A}
    (p' : a = a1) (p0 : a0 = a2) (p1 : a1 = a2) :
    is_contractible (∑ p : a = a0, EqualitySquare p p' p0 p1).
  Proof. exact (SquareFiller.top (EqualityGroupoid A) p' p0 p1). Defined.

  Definition fill_bottom {A} {a a0 a1 a2 : A}
    (p : a = a0) (p' : a = a1) (p0 : a0 = a2) :
    is_contractible (∑ p1 : a1 = a2, EqualitySquare p p' p0 p1).
  Proof. exact (SquareFiller.bottom (EqualityGroupoid A) p p' p0). Defined.

  Definition map {A : Type} {B : Type} (f : A → B)
    {a a0 a1 a2 : A} {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    (s : EqualitySquare p p' p0 p1) : EqualitySquare (ap f p) (ap f p') (ap f p0) (ap f p1).
  Proof. exact (Cell.map (equality_functor f) s). Defined.

  Definition map_horizontal_id {A B} (f : A → B) {a a0 : A} (p : a = a0) :
    map f (horizontal_id p) = horizontal_id (ap f p).
  Proof.
    elim p using eq_rect. intro a1. exact (refl (refl_sq (x:=f a1))).
  Defined.

  Definition map_vertical_id {A B} (f : A → B) {a a0 : A} (p : a = a0) :
    map f (vertical_id p) = vertical_id (ap f p).
  Proof.
    elim p using eq_rect. intro a1. exact (refl (refl_sq (x:=f a1))).
  Defined.

  Definition of_lift {A B} {f g : A → B} {a a0 : A} {p : a = a0}
    {q : f a = g a} {q0 : f a0 = g a0} :
    Sig.lift (λ a ↦ f a = g a) p q q0 ≃ EqualitySquare (ap f p) q q0 (ap g p).
  Proof.
    revert q q0. elim p using eq_rect. intros a1 q q0. exact vertical_eq.
  Defined.

  Definition naturality {A B} {f g : A → B} (h : f ∼ g) {a a0 : A} (p : a = a0) :
    EqualitySquare (h a) (ap f p) (ap g p) (h a0).
  Proof.
    elim p using eq_rect. intro a1. exact (vertical_id (h a1)).
  Defined.

  Definition map_binary {A B C} (f : A → B → C) {a a0 : A} (p : a = a0)
    {b b0 : B} (q : b = b0) :
    EqualitySquare (ap (f a) q) (ap (λ a ↦ f a b) p) (ap (λ a ↦ f a b0) p) (ap (f a0) q) :=
    of_lift (apd (λ b ↦ ap (λ a ↦ f a b) p) q).

  Definition of_product_lift {A} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2} :
    Sig.lift (λ z : A × A ↦ z.1 = z.2)
      (Sig.eq_of_lift (P:=λ _ : A ↦ A) p (Sig.lift_const (p:=p) p1)) p' p0 ≃ EqualitySquare p p' p0 p1.
  Proof.
    revert p' p0. elim p using eq_rect. intro a3.
    elim p1 using eq_rect. intros a4 p' p0. exact vertical_eq.
  Defined.

  (* Pairing two equalities gives an equality of pairs. The same equivalence
     at the next dimension identifies equalities between the paired edges. *)
  Local Definition pair_equalities {A B : Type}
    (a a0 : A) (b b0 : B) : ((a = a0) × (b = b0)) ≃ ((a,b) = (a0,b0)) :=
    ((sigma_eq_equiv (a,b) (a0,b0))⁻¹ ∘
      sigma_fiber_equiv (λ p : a = a0 ↦ @lift_const_equiv A B a a0 p b b0))%_equiv.

  Local Definition pair_equivalences
    {A A' : Type} {B B' : Type} (e : Equiv A A') (d : Equiv B B') :
    Equiv (Sig A (λ _ ↦ B)) (Sig A' (λ _ ↦ B')).
  Proof.
    equiv_from_qinv.
    refine 'QuasiInvertibleMap.literal {| map := λ v ↦ (e v.1, d v.2); inverse := λ v ↦ (Equiv.inverse e v.1, Equiv.inverse d v.2);
               unit := _; counit := _ |}.
    - intro v. elim v using Sig.Sig_rect. intros a b.
      exact (pair_equalities a _ b _ (Equiv.unit e a, Equiv.unit d b)).
    - intro v. elim v using Sig.Sig_rect. intros a b.
      exact (pair_equalities _ a _ b (Equiv.counit e a, Equiv.counit d b)).
  Defined.

  Definition product {A : Type} {B : Type}
    {a a0 a1 a2 : A} {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    {b b0 b1 b2 : B} {q : b = b0} {q' : b = b1} {q0 : b0 = b2} {q1 : b1 = b2} :
    Equiv (Sig (EqualitySquare p p' p0 p1) (λ _ ↦ EqualitySquare q q' q0 q1))
      (EqualitySquare (Sig.eq_of_lift (P:=λ _ : A ↦ B) p (Sig.lift_const (p:=p) q))
                (Sig.eq_of_lift (P:=λ _ : A ↦ B) p' (Sig.lift_const (p:=p') q'))
                (Sig.eq_of_lift (P:=λ _ : A ↦ B) p0 (Sig.lift_const (p:=p0) q0))
                (Sig.eq_of_lift (P:=λ _ : A ↦ B) p1 (Sig.lift_const (p:=p1) q1))).
  Proof.
    revert p' p0. elim p using eq_rect. intro a3. elim p1 using eq_rect. intros a4 p' p0.
    revert q' q0. elim q using eq_rect. intro b3. elim q1 using eq_rect. intros b4 q' q0.
    exact (vertical_eq ∘ equiv_ap_equiv (pair_equalities a3 a4 b3 b4) (p',q') (p0,q0)
      ∘ pair_equalities p' p0 q' q0
      ∘ pair_equivalences vertical_eq⁻¹%_equiv vertical_eq⁻¹%_equiv)%_equiv.
  Defined.

End EqualitySquare.

(** * Dependent equality squares *)
(* Adapted from Coq-HoTT, theories/Cubical/DPathSquare.v (Copyright (c) 2012, the HoTT development team, BSD-2-Clause). *)

(** Equality over the specified base square between the two composite lifts.
    The endpoints lie in one small fibre even when the indexing type is large. *)
Definition DependentEqualitySquare@{i j k +}
  {A : Type@{i}} (B : A → Type@{j}) {a a0 a1 a2 : A}
  {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
  (s : EqualitySquare@{i i} p p' p0 p1) {b : B a} {b0 : B a0} {b1 : B a1} {b2 : B a2}
  (q : Sig.lift@{k k k k} B p b b0) (q' : Sig.lift@{k k k k} B p' b b1)
  (q0 : Sig.lift@{k k k k} B p0 b0 b2) (q1 : Sig.lift@{k k k k} B p1 b1 b2) : Type@{j} :=
  ProjectionLift.coordinate_type
    (λ r ↦ ProjectionLift.coordinate_type B r b b2) s
    (Sig.lift_concat q q0) (Sig.lift_concat q' q1).

Module DependentEqualitySquare.

  Definition projection_lifts {A : Type} (B : A → Type) {a b c d : A}
    {p : a=b} {r : a=c} {s : b=d} {t : c=d} (base : EqualitySquare p r s t)
    {x : B a} {y : B b} {z : B c} {w : B d}
    (P : Sig.lift B p x y) (R : Sig.lift B r x z) (S : Sig.lift B s y w) (T : Sig.lift B t z w) :
    DependentEqualitySquare B base P R S T ≃
    @DiagramLift.square (EqualityCategory (Sig A B)) (EqualityCategory A)
      (equality_functor (@Sig.pr1 A B)) (a,x) (b,y) (c,z) (d,w) p r s t base
      (@ProjectionLift.realize A B (a,x) (b,y) p P) (@ProjectionLift.realize A B (a,x) (c,z) r R)
      (@ProjectionLift.realize A B (b,y) (d,w) s S) (@ProjectionLift.realize A B (c,z) (d,w) t T).
  Proof.
    pose (F := equality_functor (@Sig.pr1 A B)).
    pose (e := λ n : a=d ↦ equiv_inverse (quasi_invertible_map_to_equiv (ProjectionLift.compare B (a,x) (d,w) n))).
    refine '(equiv_compose (coordinate_equiv e base (Sig.lift_concat P S) (Sig.lift_concat R T)) _).
    refine '(equiv_compose (eq_translation_equiv (ap (transport (@Lift.arrow _ _ F (a,x) (d,w)) base)
      (Sig.realize_concat B P S)) (Sig.realize_concat B R T)) _).
    exact (@DiagramLift.square_coordinate (EqualityCategory (Sig A B)) (EqualityCategory A)
      F (a,x) (b,y) (c,z) (d,w) p r s t base _ _ _ _).
  Defined.


  Definition horizontal_id {A} {B : A → Type} {a a0 : A} {p : a = a0}
    {b : B a} {b0 : B a0} (q : Sig.lift B p b b0) :
    DependentEqualitySquare B (EqualitySquare.horizontal_id p) (refl b) q q (refl b0).
  Proof.
    revert b b0 q. elim p using eq_rect. intro a1. exact (@EqualitySquare.horizontal_id (B a1)).
  Defined.

  Definition vertical_id {A} {B : A → Type} {a a0 : A} {p : a = a0}
    {b : B a} {b0 : B a0} (q : Sig.lift B p b b0) :
    DependentEqualitySquare B (EqualitySquare.vertical_id p) q (refl b) (refl b0) q.
  Proof.
    revert b b0 q. elim p using eq_rect. intro a1. exact (@EqualitySquare.vertical_id (B a1)).
  Defined.

  Definition of_boundary {A} (B : A → Type) {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    (α : (p · p0)%_eq = (p' · p1)%_eq) {b : B a} {b0 : B a0} {b1 : B a1} {b2 : B a2}
    {q : Sig.lift B p b b0} {q' : Sig.lift B p' b b1}
    {q0 : Sig.lift B p0 b0 b2} {q1 : Sig.lift B p1 b1 b2} :
    Sig.lift (λ r ↦ Sig.lift B r b b2) α (Sig.lift_concat q q0) (Sig.lift_concat q' q1)
      ≃ DependentEqualitySquare B (EqualitySquare.of_boundary α) q q' q0 q1.
  Proof. exact (id_equiv _). Defined.

  Definition map {A} {B : A → Type} (f : ∏ a, B a) {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2} (s : EqualitySquare p p' p0 p1) :
    DependentEqualitySquare B s (apd f p) (apd f p') (apd f p0) (apd f p1).
  Proof.
    elim s using (@EqualitySquare_rect A). intro a3. exact (refl_sq (x:=f a3)).
  Defined.

  Section ConstantFamily.
    Context {A B : Type} {a a0 a1 a2 : A}
      {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
      {s : EqualitySquare p p' p0 p1} {b b0 b1 b2 : B}.

    Definition constant {q : b = b0} {q' : b = b1} {q0 : b0 = b2} {q1 : b1 = b2} :
      EqualitySquare q q' q0 q1 ≃ DependentEqualitySquare (λ _ ↦ B) s (Sig.lift_const q) (Sig.lift_const q')
        (Sig.lift_const q0) (Sig.lift_const q1).
    Proof.
      elim s using (@EqualitySquare_rect A). intro a3. exact (id_equiv (EqualitySquare q q' q0 q1)).
    Defined.

    Definition constant_lifts {q : Sig.lift (λ _ ↦ B) p b b0} {q' : Sig.lift (λ _ ↦ B) p' b b1}
      {q0 : Sig.lift (λ _ ↦ B) p0 b0 b2} {q1 : Sig.lift (λ _ ↦ B) p1 b1 b2} :
      EqualitySquare (Sig.lift_const_inv q) (Sig.lift_const_inv q') (Sig.lift_const_inv q0) (Sig.lift_const_inv q1)
        ≃ DependentEqualitySquare (λ _ ↦ B) s q q' q0 q1.
    Proof.
      revert q q' q0 q1. elim s using (@EqualitySquare_rect A). intros a3 q q' q0 q1.
      exact (id_equiv (EqualitySquare q q' q0 q1)).
    Defined.
  End ConstantFamily.

  Definition of_vertical_eq {A} (B : A → Type) {a a0 : A} {p p' : a = a0} (α : p = p')
    {b : B a} {b0 : B a0} (q : Sig.lift B p b b0) (q' : Sig.lift B p' b b0) :
    Sig.lift (λ r ↦ Sig.lift B r b b0) α q q'
      ≃ DependentEqualitySquare B (EqualitySquare.vertical_eq α) (refl b) q q' (refl b0).
  Proof.
    revert q q'. elim α using eq_rect. intro r.
    revert b b0. elim r using eq_rect. intros a1 b b0 q q'. exact EqualitySquare.vertical_eq.
  Defined.

  Definition of_lift {A} {B : A → Type} (f g : ∏ a, B a) {a a0 : A}
    (p : a = a0) (q : f a = g a) (q0 : f a0 = g a0) :
    Sig.lift (λ a ↦ f a = g a) p q q0 ≃
      DependentEqualitySquare B (EqualitySquare.horizontal_id p) q (apd f p) (apd g p) q0.
  Proof.
    revert q q0. elim p using eq_rect. intros a1 q q0. exact EqualitySquare.horizontal_eq.
  Defined.

  Definition naturality {A} {B : A → Type} {f g : ∏ a, B a} (h : f ∼ g) {a a0 : A} (p : a = a0) :
    DependentEqualitySquare B (EqualitySquare.horizontal_id p) (h a) (apd f p) (apd g p) (h a0) :=
    of_lift f g p (h a) (h a0) (apd h p).

  Definition transport_edges {A} {B : A → Type} {a a0 : A} {p : a = a0}
    {b b' : B a} {b0 b0' : B a0} (q : b = b') (q' : Sig.lift B p b b0)
    (q0 : Sig.lift B p b' b0') (q1 : b0 = b0') :
    DependentEqualitySquare B (EqualitySquare.horizontal_id p) q q' q0 q1 ≃
      (transport (λ b ↦ Sig.lift B p b b0') q
        (transport (λ b0 ↦ Sig.lift B p b b0) q1 q') = q0).
  Proof.
    revert b b' b0 b0' q q' q0 q1. elim p using eq_rect. intros a1 b b' b0 b0' q q' q0 q1.
    revert q' q0. elim q using eq_rect. intro b1. elim q1 using eq_rect. intros b2 q' q0.
    exact EqualitySquare.vertical_eq⁻¹%_equiv.
  Defined.

  Section Fillers.
    Context {A} {B : A → Type} {a a0 a1 a2 : A}
      {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
      (s : EqualitySquare p p' p0 p1) {b : B a} {b0 : B a0} {b1 : B a1} {b2 : B a2}.

    Definition fill_left (q : Sig.lift B p b b0) (q0 : Sig.lift B p0 b0 b2) (q1 : Sig.lift B p1 b1 b2) :
      is_contractible (∑ q' : Sig.lift B p' b b1, DependentEqualitySquare B s q q' q0 q1).
    Proof.
      revert b b0 b1 b2 q q0 q1. elim s using (@EqualitySquare_rect A).
      intro a3. exact (@EqualitySquare.fill_left (B a3)).
    Defined.

    Definition fill_right (q : Sig.lift B p b b0) (q' : Sig.lift B p' b b1) (q1 : Sig.lift B p1 b1 b2) :
      is_contractible (∑ q0 : Sig.lift B p0 b0 b2, DependentEqualitySquare B s q q' q0 q1).
    Proof.
      revert b b0 b1 b2 q q' q1. elim s using (@EqualitySquare_rect A).
      intro a3. exact (@EqualitySquare.fill_right (B a3)).
    Defined.

    Definition fill_top (q' : Sig.lift B p' b b1) (q0 : Sig.lift B p0 b0 b2) (q1 : Sig.lift B p1 b1 b2) :
      is_contractible (∑ q : Sig.lift B p b b0, DependentEqualitySquare B s q q' q0 q1).
    Proof.
      revert b b0 b1 b2 q' q0 q1. elim s using (@EqualitySquare_rect A).
      intro a3. exact (@EqualitySquare.fill_top (B a3)).
    Defined.

    Definition fill_bottom (q : Sig.lift B p b b0) (q' : Sig.lift B p' b b1) (q0 : Sig.lift B p0 b0 b2) :
      is_contractible (∑ q1 : Sig.lift B p1 b1 b2, DependentEqualitySquare B s q q' q0 q1).
    Proof.
      revert b b0 b1 b2 q q' q0. elim s using (@EqualitySquare_rect A).
      intro a3. exact (@EqualitySquare.fill_bottom (B a3)).
    Defined.

    Definition translate_vertical (q : Sig.lift B p b b0) (q1 : Sig.lift B p1 b1 b2) :
      Sig.lift B p' b b1 ≃ Sig.lift B p0 b0 b2.
    Proof.
      revert b b0 b1 b2 q q1. elim s using (@EqualitySquare_rect A).
      intros a3 b b0 b1 b2 q q1. exact (eq_translation_equiv q q1).
    Defined.
  End Fillers.

End DependentEqualitySquare.

(** Short names for the namespaces, types and ordinary elimination rules. *)
Module EqSq := EqualitySquare.
Module EqSqD := DependentEqualitySquare.
Notation EqSq := EqualitySquare (only parsing).
Notation EqSqD := DependentEqualitySquare (only parsing).
Notation EqSq_rect := EqualitySquare_rect (only parsing).
Notation EqSq_rec := EqualitySquare_rec (only parsing).
Notation EqSq_ind := EqualitySquare_ind (only parsing).
Notation EqSq_sind := EqualitySquare_sind (only parsing).
