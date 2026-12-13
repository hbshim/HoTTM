(** * Ordinary equality cubes *)
(* Adapted from Coq-HoTT, theories/Cubical/PathCube.v (Copyright (c) 2012, the HoTT development team, BSD-2-Clause). *)
From HoTTM.Foundation Require Export EqSquare.
Local Open Scope equiv_scope.
Local Open Scope eq_scope.

Definition EqCube@{u |} {A : Type@{u}} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
  (s_left : EqSq p p' p0' p1) (s_right : EqSq p3 p3' p4' p5)
  (s_top : EqSq p'' p' p3' p1'') (s_bottom : EqSq p0'' p0' p4' p2'')
  (s_front : EqSq p'' p p3 p0'') (s_back : EqSq p1'' p1 p5 p2'') : Type@{u} :=
  Cell.cube (equality_category A) s_front s_back s_top s_bottom s_left s_right.

Definition refl_cube@{u |} {A : Type@{u}} (x : A) :
  @EqCube A x x x x x x x x (refl x) (refl x) (refl x) (refl x)
    (refl x) (refl x) (refl x) (refl x) (refl x) (refl x) (refl x) (refl x)
    refl_sq refl_sq refl_sq refl_sq refl_sq refl_sq := refl _.

Local Definition vary_right {A} {x y : A} (p : x=y)
  (P : ∏ q : x=y, EqSq (refl x) p q (refl y) → Type)
  (d : P p (@EqSq.vertical_eq A x y p p (refl p))) : ∏ q s, P q s :=
  equiv_based_rect p (λ q ↦ @EqSq.vertical_eq A x y p q) P d.

Local Definition vary_left {A} {x y : A} (p : x=y)
  (P : ∏ q : x=y, EqSq (refl x) q p (refl y) → Type)
  (d : P p (@EqSq.vertical_eq A x y p p (refl p))) : ∏ q s, P q s.
Proof.
  intro q. apply (equiv_rect (@EqSq.vertical_eq A x y q p) (P q)).
  intro e. elim e using eq_cod_based_rect. exact d.
Defined.

Local Definition vary_bottom {A} {x y : A} (p : x=y)
  (P : ∏ q : x=y, EqSq p (refl x) (refl y) q → Type)
  (d : P p (@EqSq.horizontal_eq A x y p p (refl p))) : ∏ q s, P q s :=
  equiv_based_rect p (λ q ↦ @EqSq.horizontal_eq A x y p q) P d.

(* With five trivial faces, the second route is whiskering the remaining
   face by an identity, with explicit unitors. Its normalization is pointed. *)
Local Definition last_face {A : Type} (x : A)
  (s : EqSq (refl x) (refl x) (refl x) (refl x)) :
  Cell.via_132 (equality_category A) s (refl_sq (x:=x)) (refl_sq (x:=x)) = s.
Proof.
  pose (k := ap (λ p : x=x ↦ refl x · p) s).
  refine '(Eq.unit _ · (Eq.counit _)⁻¹ · Eq.unit k · _).
  exact (Eq.counit k · naturality (λ p : x=x ↦ Eq.unit p) s · Eq.unit _ · ap_id s).
Defined.

(* A cube whose initial vertex is fixed has contractible total diagram
   data. Transport from its centre gives elimination into an independent
   motive universe, even above or below the universe of the vertices. *)
Local Definition based_diagrams@{u |} {A : Type@{u}} (a : A) : Type@{u} :=
  ∑ a0 a1 a2 a3 a4 a5 a6 : A,
  ∑ p : a = a0,   ∑ p' : a = a1,
  ∑ p0' : a0 = a2,   ∑ p1 : a1 = a2,
  ∑ p3 : a3 = a4,   ∑ p3' : a3 = a5,
  ∑ p4' : a4 = a6,   ∑ p5 : a5 = a6,
  ∑ p'' : a = a3,   ∑ p0'' : a0 = a4,
  ∑ p1'' : a1 = a5,   ∑ p2'' : a2 = a6,
  ∑ s_left : EqSq p p' p0' p1,
  ∑ s_right : EqSq p3 p3' p4' p5,
  ∑ s_top : EqSq p'' p' p3' p1'',
  ∑ s_bottom : EqSq p0'' p0' p4' p2'',
  ∑ s_front : EqSq p'' p p3 p0'',
  ∑ s_back : EqSq p1'' p1 p5 p2'',
    EqCube s_left s_right s_top s_bottom s_front s_back.

Local Definition pack_diagram@{u |} {A : Type@{u}} (a a0 a1 a2 a3 a4 a5 a6 : A)
  (p : a = a0) (p' : a = a1) (p0' : a0 = a2) (p1 : a1 = a2)
  (p3 : a3 = a4) (p3' : a3 = a5) (p4' : a4 = a6) (p5 : a5 = a6)
  (p'' : a = a3) (p0'' : a0 = a4) (p1'' : a1 = a5) (p2'' : a2 = a6)
  (s_left : EqSq p p' p0' p1) (s_right : EqSq p3 p3' p4' p5)
  (s_top : EqSq p'' p' p3' p1'') (s_bottom : EqSq p0'' p0' p4' p2'')
  (s_front : EqSq p'' p p3 p0'') (s_back : EqSq p1'' p1 p5 p2'') (c : EqCube s_left s_right s_top s_bottom s_front s_back) : based_diagrams a := (a0, (a1, (a2, (a3, (a4, (a5, (a6,
      (p, (p', (p0', (p1, (p3, (p3',
      (p4', (p5, (p'', (p0'', (p1'', (p2'',
      (s_left, (s_right, (s_top, (s_bottom, (s_front, (s_back, c))))))))))))))))))))))))).

Local Definition diagram_centre@{u |} {A : Type@{u}} (a : A) := pack_diagram a a a a a a a a
    (refl a) (refl a) (refl a) (refl a) (refl a) (refl a)
    (refl a) (refl a) (refl a) (refl a) (refl a) (refl a)
    refl_sq refl_sq refl_sq refl_sq refl_sq refl_sq (refl_cube a).

Local Definition diagram_contraction@{u +} (A : Type@{u}) (a a0 a1 a2 a3 a4 a5 a6 : A)
  (p : a = a0) (p' : a = a1) (p0' : a0 = a2) (p1 : a1 = a2)
  (p3 : a3 = a4) (p3' : a3 = a5) (p4' : a4 = a6) (p5 : a5 = a6)
  (p'' : a = a3) (p0'' : a0 = a4) (p1'' : a1 = a5) (p2'' : a2 = a6)
  (s_left : EqSq p p' p0' p1) (s_right : EqSq p3 p3' p4' p5)
  (s_top : EqSq p'' p' p3' p1'') (s_bottom : EqSq p0'' p0' p4' p2'')
  (s_front : EqSq p'' p p3 p0'') (s_back : EqSq p1'' p1 p5 p2'') (c : EqCube s_left s_right s_top s_bottom s_front s_back) :
  diagram_centre a = pack_diagram a a0 a1 a2 a3 a4 a5 a6 p p' p0' p1 p3 p3' p4' p5 p'' p0'' p1'' p2'' s_left s_right s_top s_bottom s_front s_back c.
Proof.
  revert s_back c.
  revert p p1 p3 p5 s_left s_right s_front.
  elim s_top using (@EqSq_rect A). intro x.
  elim s_bottom using (@EqSq_rect A). intros y p p1 p3 p5 s_left s_right s_front.
  revert p1 s_left p3 s_front p5 s_right.
  refine '(vary_bottom p _ _). refine '(vary_right p _ _). refine '(vary_bottom p _ _).
  elim p using eq_rect. clear p x. intro x.
  refine '(equiv_based_rect (refl_sq (x:=x))
    (λ s ↦ eq_translation_equiv (refl (refl_sq (x:=x))) (last_face x s)⁻¹) _ _).
  exact (refl _).
Defined.

Local Definition eliminate_cube@{s ; u m |} (A : Type@{u})
  (P : ∏ (a a0 a1 a2 a3 a4 a5 a6 : A)
  (p : a = a0) (p' : a = a1) (p0' : a0 = a2) (p1 : a1 = a2)
  (p3 : a3 = a4) (p3' : a3 = a5) (p4' : a4 = a6) (p5 : a5 = a6)
  (p'' : a = a3) (p0'' : a0 = a4) (p1'' : a1 = a5) (p2'' : a2 = a6)
  (s_left : EqSq p p' p0' p1) (s_right : EqSq p3 p3' p4' p5)
  (s_top : EqSq p'' p' p3' p1'') (s_bottom : EqSq p0'' p0' p4' p2'')
  (s_front : EqSq p'' p p3 p0'') (s_back : EqSq p1'' p1 p5 p2''), EqCube s_left s_right s_top s_bottom s_front s_back → Type@{s ; m})
  (d : ∏ x : A, P x x x x x x x x
    (refl x) (refl x) (refl x) (refl x) (refl x) (refl x)
    (refl x) (refl x) (refl x) (refl x) (refl x) (refl x)
    refl_sq refl_sq refl_sq refl_sq refl_sq refl_sq (refl_cube x)) :
  ∏ a a0 a1 a2 a3 a4 a5 a6 p p' p0' p1 p3 p3' p4' p5 p'' p0'' p1'' p2'' s_left s_right s_top s_bottom s_front s_back c,
    P a a0 a1 a2 a3 a4 a5 a6 p p' p0' p1 p3 p3' p4' p5 p'' p0'' p1'' p2'' s_left s_right s_top s_bottom s_front s_back c.
Proof.
  intros a a0 a1 a2 a3 a4 a5 a6 p p' p0' p1 p3 p3' p4' p5 p'' p0'' p1'' p2''
    s_left s_right s_top s_bottom s_front s_back c.
  pose (family := λ t : based_diagrams a ↦ match t with
    | (a0, (a1, (a2, (a3, (a4, (a5, (a6,
      (p, (p', (p0', (p1, (p3, (p3',
      (p4', (p5, (p'', (p0'', (p1'', (p2'',
      (s_left, (s_right, (s_top, (s_bottom, (s_front, (s_back, c))))))))))))))))))))))))) => P a a0 a1 a2 a3 a4 a5 a6 p p' p0' p1 p3 p3' p4' p5 p'' p0'' p1'' p2'' s_left s_right s_top s_bottom s_front s_back c
    end).
  pose (h := diagram_contraction A a a0 a1 a2 a3 a4 a5 a6 p p' p0' p1 p3 p3' p4' p5
    p'' p0'' p1'' p2'' s_left s_right s_top s_bottom s_front s_back c).
  exact (match h in eq x y return family x → family y with refl x => λ v ↦ v end (d a)).
Defined.

(* Retain each elimination sort and the exported universe instances. *)
Definition EqCube_rect@{u m |} := @eliminate_cube@{Type ; u m}.
Definition EqCube_rec@{u m |} := @eliminate_cube@{Type ; u Set}.
Definition EqCube_ind@{u |} := @eliminate_cube@{Prop ; u Set}.
Definition EqCube_sind@{u |} := @eliminate_cube@{SProp ; u Set}.


(** The action of a composite lateral frame on an equality square agrees
    with successive transport. Equality elimination supplies this coherence
    for every type, including types with nontrivial higher equalities. *)
Definition equality_subdivision_k {A : Type} {a b c d : A}
  {i0 : a=b} {i1 : c=d} {j0 : a=c} {j1 : b=d} (bottom : EqSq i0 j0 j1 i1) :
  ∏ {e f g h : A} (k0 : a=e) (k1 : b=f) (k2 : c=g) (k3 : d=h)
    {i2 : e=f} (p : EqSq i0 k0 k1 i2) {i3 : g=h} (q : EqSq i1 k2 k3 i3)
    {j2 : e=g} (r : EqSq j0 k0 k2 j2) {j3 : f=h} (s : EqSq j1 k1 k3 j3)
    {w x y z : A} (l0 : e=w) (l1 : f=x) (l2 : g=y) (l3 : h=z)
    {i4 : w=x} (p' : EqSq i2 l0 l1 i4) {i5 : y=z} (q' : EqSq i3 l2 l3 i5)
    {j4 : w=y} (r' : EqSq j2 l0 l2 j4) {j5 : x=z} (s' : EqSq j3 l1 l3 j5),
    CubeBoundary.subdivision_k (EqGrpd A) p q r s p' q' r' s' bottom.
Proof.
  elim bottom using (@EqSq_rect A). intro o.
  intros e f g h k0 k1 k2 k3. elim k0 using eq_dom_rect. elim k1 using eq_dom_rect.
  elim k2 using eq_dom_rect. elim k3 using eq_dom_rect.
  refine '(vary_bottom (refl o) _ _). refine '(vary_bottom (refl o) _ _).
  refine '(vary_bottom (refl o) _ _). refine '(vary_bottom (refl o) _ _).
  intros w x y z l0 l1 l2 l3. elim l0 using eq_dom_rect. elim l1 using eq_dom_rect.
  elim l2 using eq_dom_rect. elim l3 using eq_dom_rect.
  refine '(vary_bottom (refl o) _ _). refine '(vary_bottom (refl o) _ _).
  refine '(vary_bottom (refl o) _ _). refine '(vary_bottom (refl o) _ _).
  exact (refl _).
Defined.

Definition equality_subdivision_i {A : Type} {a b c d : A}
  {u0 : a=b} {u1 : c=d} {v0 : a=c} {v1 : b=d} (bottom : EqSq u0 v0 v1 u1) :
  ∏ {e f g h : A} (m0 : a=e) (m1 : b=f) (m2 : c=g) (m3 : d=h)
    {u2 : e=f} (p : EqSq m0 u0 u2 m1)
    {u3 : g=h} (q : EqSq m2 u1 u3 m3)
    {v2 : e=g} (r : EqSq m0 v0 v2 m2)
    {v3 : f=h} (s : EqSq m1 v1 v3 m3)
    {w x y z : A} (n0 : e=w) (n1 : f=x) (n2 : g=y) (n3 : h=z)
    {u4 : w=x} (p' : EqSq n0 u2 u4 n1)
    {u5 : y=z} (q' : EqSq n2 u3 u5 n3)
    {v4 : w=y} (r' : EqSq n0 v2 v4 n2)
    {v5 : x=z} (s' : EqSq n1 v3 v5 n3),
    CubeBoundary.subdivision_i (EqGrpd A) p q r s p' q' r' s' bottom.
Proof.
  elim bottom using (@EqSq_rect A). intro o.
  intros e f g h m0 m1 m2 m3. elim m0 using eq_dom_rect. elim m1 using eq_dom_rect.
  elim m2 using eq_dom_rect. elim m3 using eq_dom_rect.
  refine '(vary_right (refl o) _ _). refine '(vary_right (refl o) _ _).
  refine '(vary_right (refl o) _ _). refine '(vary_right (refl o) _ _).
  intros w x y z n0 n1 n2 n3. elim n0 using eq_dom_rect. elim n1 using eq_dom_rect.
  elim n2 using eq_dom_rect. elim n3 using eq_dom_rect.
  refine '(vary_right (refl o) _ _). refine '(vary_right (refl o) _ _).
  refine '(vary_right (refl o) _ _). refine '(vary_right (refl o) _ _).
  exact (refl _).
Defined.

Definition equality_subdivision_j {A : Type} {a b c d : A}
  {u0 : a=b} {u1 : c=d} {v0 : a=c} {v1 : b=d} (bottom : EqSq u0 v0 v1 u1) :
  ∏ {e f g h : A} (m0 : a=e) (m1 : b=f) (m2 : c=g) (m3 : d=h)
    {u2 : e=f} (p : EqSq u0 m0 m1 u2)
    {u3 : g=h} (q : EqSq u1 m2 m3 u3)
    {v2 : e=g} (r : EqSq m0 v0 v2 m2)
    {v3 : f=h} (s : EqSq m1 v1 v3 m3)
    {w x y z : A} (n0 : e=w) (n1 : f=x) (n2 : g=y) (n3 : h=z)
    {u4 : w=x} (p' : EqSq u2 n0 n1 u4)
    {u5 : y=z} (q' : EqSq u3 n2 n3 u5)
    {v4 : w=y} (r' : EqSq n0 v2 v4 n2)
    {v5 : x=z} (s' : EqSq n1 v3 v5 n3),
    CubeBoundary.subdivision_j (EqGrpd A) p q r s p' q' r' s' bottom.
Proof.
  elim bottom using (@EqSq_rect A). intro o.
  intros e f g h m0 m1 m2 m3. elim m0 using eq_dom_rect. elim m1 using eq_dom_rect.
  elim m2 using eq_dom_rect. elim m3 using eq_dom_rect.
  refine '(vary_bottom (refl o) _ _). refine '(vary_bottom (refl o) _ _).
  refine '(vary_right (refl o) _ _). refine '(vary_right (refl o) _ _).
  intros w x y z n0 n1 n2 n3. elim n0 using eq_dom_rect. elim n1 using eq_dom_rect.
  elim n2 using eq_dom_rect. elim n3 using eq_dom_rect.
  refine '(vary_bottom (refl o) _ _). refine '(vary_bottom (refl o) _ _).
  refine '(vary_right (refl o) _ _). refine '(vary_right (refl o) _ _).
  exact (refl _).
Defined.


Module EqCube.

(* The opposite faces of a degenerate cube are joined by identity squares. *)
Local Notation hr := (EqSq.horizontal_id _).
Local Notation vr := (EqSq.vertical_id _).

Definition fill_left {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
 
  (s_right : EqSq p3 p3' p4' p5)
  (s_top : EqSq p'' p' p3' p1'')
  (s_bottom : EqSq p0'' p0' p4' p2'')
  (s_front : EqSq p'' p p3 p0'')
  (s_back : EqSq p1'' p1 p5 p2'')
  : ∑ s_left : EqSq p p' p0' p1, EqCube s_left s_right s_top s_bottom s_front s_back.
Proof. exact (CubeBoundary.fill_near (CubeBoundary.along_i (EqGrpd A) s_front s_back s_top s_bottom) (CubeBoundary.cube_i (EqGrpd A) s_front s_back s_top s_bottom) s_right). Defined.

Definition left_coordinate {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
  {s_left : EqSq p p' p0' p1} {s_right : EqSq p3 p3' p4' p5}
  {s_top : EqSq p'' p' p3' p1''} {s_bottom : EqSq p0'' p0' p4' p2''}
  {s_front : EqSq p'' p p3 p0''} {s_back : EqSq p1'' p1 p5 p2''} :
  ((fill_left s_right s_top s_bottom s_front s_back).1 = s_left) ≃ EqCube s_left s_right s_top s_bottom s_front s_back.
Proof. exact (CubeBoundary.near_coordinate (CubeBoundary.along_i (EqGrpd A) s_front s_back s_top s_bottom) (CubeBoundary.cube_i (EqGrpd A) s_front s_back s_top s_bottom) s_left s_right). Defined.

Definition fill_right {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
 
  (s_left : EqSq p p' p0' p1)
  (s_top : EqSq p'' p' p3' p1'')
  (s_bottom : EqSq p0'' p0' p4' p2'')
  (s_front : EqSq p'' p p3 p0'')
  (s_back : EqSq p1'' p1 p5 p2'')
  : ∑ s_right : EqSq p3 p3' p4' p5, EqCube s_left s_right s_top s_bottom s_front s_back.
Proof. exact (CubeBoundary.fill_far (CubeBoundary.along_i (EqGrpd A) s_front s_back s_top s_bottom) (CubeBoundary.cube_i (EqGrpd A) s_front s_back s_top s_bottom) s_left). Defined.

Definition right_coordinate {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
  {s_left : EqSq p p' p0' p1} {s_right : EqSq p3 p3' p4' p5}
  {s_top : EqSq p'' p' p3' p1''} {s_bottom : EqSq p0'' p0' p4' p2''}
  {s_front : EqSq p'' p p3 p0''} {s_back : EqSq p1'' p1 p5 p2''} :
  ((fill_right s_left s_top s_bottom s_front s_back).1 = s_right) ≃ EqCube s_left s_right s_top s_bottom s_front s_back.
Proof. exact ((CubeBoundary.cube_i (EqGrpd A) s_front s_back s_top s_bottom) s_left s_right). Defined.

Definition fill_top {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
 
  (s_left : EqSq p p' p0' p1)
  (s_right : EqSq p3 p3' p4' p5)
  (s_bottom : EqSq p0'' p0' p4' p2'')
  (s_front : EqSq p'' p p3 p0'')
  (s_back : EqSq p1'' p1 p5 p2'')
  : ∑ s_top : EqSq p'' p' p3' p1'', EqCube s_left s_right s_top s_bottom s_front s_back.
Proof. exact (CubeBoundary.fill_near (CubeBoundary.along_j (EqGrpd A) s_front s_back s_left s_right) (CubeBoundary.cube_j (EqGrpd A) s_front s_back s_left s_right) s_bottom). Defined.

Definition top_coordinate {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
  {s_left : EqSq p p' p0' p1} {s_right : EqSq p3 p3' p4' p5}
  {s_top : EqSq p'' p' p3' p1''} {s_bottom : EqSq p0'' p0' p4' p2''}
  {s_front : EqSq p'' p p3 p0''} {s_back : EqSq p1'' p1 p5 p2''} :
  ((fill_top s_left s_right s_bottom s_front s_back).1 = s_top) ≃ EqCube s_left s_right s_top s_bottom s_front s_back.
Proof. exact (CubeBoundary.near_coordinate (CubeBoundary.along_j (EqGrpd A) s_front s_back s_left s_right) (CubeBoundary.cube_j (EqGrpd A) s_front s_back s_left s_right) s_top s_bottom). Defined.

Definition fill_bottom {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
 
  (s_left : EqSq p p' p0' p1)
  (s_right : EqSq p3 p3' p4' p5)
  (s_top : EqSq p'' p' p3' p1'')
  (s_front : EqSq p'' p p3 p0'')
  (s_back : EqSq p1'' p1 p5 p2'')
  : ∑ s_bottom : EqSq p0'' p0' p4' p2'', EqCube s_left s_right s_top s_bottom s_front s_back.
Proof. exact (CubeBoundary.fill_far (CubeBoundary.along_j (EqGrpd A) s_front s_back s_left s_right) (CubeBoundary.cube_j (EqGrpd A) s_front s_back s_left s_right) s_top). Defined.

Definition bottom_coordinate {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
  {s_left : EqSq p p' p0' p1} {s_right : EqSq p3 p3' p4' p5}
  {s_top : EqSq p'' p' p3' p1''} {s_bottom : EqSq p0'' p0' p4' p2''}
  {s_front : EqSq p'' p p3 p0''} {s_back : EqSq p1'' p1 p5 p2''} :
  ((fill_bottom s_left s_right s_top s_front s_back).1 = s_bottom) ≃ EqCube s_left s_right s_top s_bottom s_front s_back.
Proof. exact ((CubeBoundary.cube_j (EqGrpd A) s_front s_back s_left s_right) s_top s_bottom). Defined.

Definition fill_front {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
 
  (s_left : EqSq p p' p0' p1)
  (s_right : EqSq p3 p3' p4' p5)
  (s_top : EqSq p'' p' p3' p1'')
  (s_bottom : EqSq p0'' p0' p4' p2'')
  (s_back : EqSq p1'' p1 p5 p2'')
  : ∑ s_front : EqSq p'' p p3 p0'', EqCube s_left s_right s_top s_bottom s_front s_back.
Proof. exact (CubeBoundary.fill_near (CubeBoundary.along_k (EqGrpd A) s_top s_bottom s_left s_right) (CubeBoundary.cube_k (EqGrpd A) s_top s_bottom s_left s_right) s_back). Defined.

Definition front_coordinate {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
  {s_left : EqSq p p' p0' p1} {s_right : EqSq p3 p3' p4' p5}
  {s_top : EqSq p'' p' p3' p1''} {s_bottom : EqSq p0'' p0' p4' p2''}
  {s_front : EqSq p'' p p3 p0''} {s_back : EqSq p1'' p1 p5 p2''} :
  ((fill_front s_left s_right s_top s_bottom s_back).1 = s_front) ≃ EqCube s_left s_right s_top s_bottom s_front s_back.
Proof. exact (CubeBoundary.near_coordinate (CubeBoundary.along_k (EqGrpd A) s_top s_bottom s_left s_right) (CubeBoundary.cube_k (EqGrpd A) s_top s_bottom s_left s_right) s_front s_back). Defined.

Definition fill_back {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
 
  (s_left : EqSq p p' p0' p1)
  (s_right : EqSq p3 p3' p4' p5)
  (s_top : EqSq p'' p' p3' p1'')
  (s_bottom : EqSq p0'' p0' p4' p2'')
  (s_front : EqSq p'' p p3 p0'')
  : ∑ s_back : EqSq p1'' p1 p5 p2'', EqCube s_left s_right s_top s_bottom s_front s_back.
Proof. exact (CubeBoundary.fill_far (CubeBoundary.along_k (EqGrpd A) s_top s_bottom s_left s_right) (CubeBoundary.cube_k (EqGrpd A) s_top s_bottom s_left s_right) s_front). Defined.

Definition back_coordinate {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
  {s_left : EqSq p p' p0' p1} {s_right : EqSq p3 p3' p4' p5}
  {s_top : EqSq p'' p' p3' p1''} {s_bottom : EqSq p0'' p0' p4' p2''}
  {s_front : EqSq p'' p p3 p0''} {s_back : EqSq p1'' p1 p5 p2''} :
  ((fill_back s_left s_right s_top s_bottom s_front).1 = s_back) ≃ EqCube s_left s_right s_top s_bottom s_front s_back.
Proof. exact ((CubeBoundary.cube_k (EqGrpd A) s_top s_bottom s_left s_right) s_front s_back). Defined.
Local Definition central_left {A} {x : A} (s : EqSq (refl x) (refl x) (refl x) (refl x)) :
  (refl_sq=s) ≃ EqCube s refl_sq refl_sq refl_sq refl_sq refl_sq :=
  left_coordinate (s_left:=s) (s_right:=refl_sq) (s_top:=refl_sq) (s_bottom:=refl_sq) (s_front:=refl_sq) (s_back:=refl_sq).

Local Definition central_right {A} {x : A} (s : EqSq (refl x) (refl x) (refl x) (refl x)) :
  (refl_sq=s) ≃ EqCube refl_sq s refl_sq refl_sq refl_sq refl_sq :=
  right_coordinate (s_left:=refl_sq) (s_right:=s) (s_top:=refl_sq) (s_bottom:=refl_sq) (s_front:=refl_sq) (s_back:=refl_sq).

Local Definition central_bottom {A} {x : A} (s : EqSq (refl x) (refl x) (refl x) (refl x)) :
  (refl_sq=s) ≃ EqCube refl_sq refl_sq refl_sq s refl_sq refl_sq :=
  bottom_coordinate (s_left:=refl_sq) (s_right:=refl_sq) (s_top:=refl_sq) (s_bottom:=s) (s_front:=refl_sq) (s_back:=refl_sq).

Local Definition central_back {A} {x : A} (s : EqSq (refl x) (refl x) (refl x) (refl x)) :
  (refl_sq=s) ≃ EqCube refl_sq refl_sq refl_sq refl_sq refl_sq s :=
  back_coordinate (s_left:=refl_sq) (s_right:=refl_sq) (s_top:=refl_sq) (s_bottom:=refl_sq) (s_front:=refl_sq) (s_back:=s).

(* The top and bottom boundary equalities run from the upper-right composite.
   Division uses their inverses to reindex the top and bottom edges of the back face. *)
Definition of_boundary {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
  {s_left : EqSq p p' p0' p1} {s_right : EqSq p3 p3' p4' p5}
  {s_top : EqSq p'' p' p3' p1''} {s_bottom : EqSq p0'' p0' p4' p2''}
  {s_front : EqSq p'' p p3 p0''} {s_back : EqSq p1'' p1 p5 p2''}
  : (EqSq.paste_horizontal (EqSq.transpose (EqSq.reflect_vertical s_left)) (EqSq.paste_horizontal s_front (EqSq.transpose s_right)) =
      EqSq.change_edges (Eq.div (EqSq.boundary s_top)⁻¹%_eq) (refl p1) (refl p5)
        (Eq.div (EqSq.boundary s_bottom)⁻¹%_eq) s_back)
      ≃ EqCube s_left s_right s_top s_bottom s_front s_back.
Proof.
  revert p p1 p3 p5 s_left s_right s_front s_back.
  elim s_top using (@EqSq_rect A). intro x.
  elim s_bottom using (@EqSq_rect A). intros y p p1 p3 p5 s_left s_right s_front s_back.
  revert p1 s_left p3 s_front p5 s_right s_back.
  refine '(vary_bottom p _ _).
  refine '(vary_right p _ _).
  refine '(vary_bottom p _ _).
  elim p using eq_rect. clear p x. intro x. intro s.
  change ((refl_sq = s) ≃ EqCube refl_sq refl_sq refl_sq refl_sq refl_sq s).
  exact (back_coordinate (s_left:=refl_sq) (s_right:=refl_sq) (s_top:=refl_sq) (s_bottom:=refl_sq) (s_front:=refl_sq) (s_back:=s)).
Defined.

Section Reflexivity.

  Context {A} {a a0 a1 a2 : A}
    {p' : a = a1} {p0 : a0 = a2}
    {p : a = a0} {p1 : a1 = a2}.

  Definition left_right_id (s : EqSq p p' p0 p1) : EqCube s s hr hr hr hr.
  Proof.
    elim s using (@EqSq_rect A). intro x.
    exact (refl_cube _).
  Defined.

  Definition top_bottom_id (s : EqSq p p' p0 p1) : EqCube hr hr s s vr vr.
  Proof.
    elim s using (@EqSq_rect A). intro x.
    exact (refl_cube _).
  Defined.

  Definition front_back_id (s : EqSq p p' p0 p1) : EqCube vr vr vr vr s s.
  Proof.
    elim s using (@EqSq_rect A). intro x.
    exact (refl_cube _).
  Defined.

End Reflexivity.

Section FaceEqualities.

  Context {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
    {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
    {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
    {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
    {s_left : EqSq p p' p0' p1} {s_right : EqSq p3 p3' p4' p5}
    {s_top : EqSq p'' p' p3' p1''} {s_bottom : EqSq p0'' p0' p4' p2''}
    {s_front : EqSq p'' p p3 p0''} {s_back : EqSq p1'' p1 p5 p2''}.

  Definition change_faces {s_left' s_right' s_top' s_bottom' s_front' s_back'}
    (t_left : s_left = s_left') (t_right : s_right = s_right') (t_top : s_top = s_top')
    (t_bottom : s_bottom = s_bottom') (t_front : s_front = s_front') (t_back : s_back = s_back')
    : EqCube s_left s_right s_top s_bottom s_front s_back
    ≃ EqCube s_left' s_right' s_top' s_bottom' s_front' s_back'.
  Proof.
    elim t_left using eq_rect. intro x.
    elim t_right using eq_rect. intro x0.
    elim t_top using eq_rect. intro x1.
    elim t_bottom using eq_rect. intro x2.
    elim t_front using eq_rect. intro x3.
    elim t_back using eq_rect. intro x4.
    exact (id_equiv _).
  Defined.

End FaceEqualities.

Definition cycle_axes {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
  {s_left : EqSq p p' p0' p1} {s_right : EqSq p3 p3' p4' p5}
  {s_top : EqSq p'' p' p3' p1''} {s_bottom : EqSq p0'' p0' p4' p2''}
  {s_front : EqSq p'' p p3 p0''} {s_back : EqSq p1'' p1 p5 p2''}
  : EqCube s_front s_back (EqSq.transpose s_left) (EqSq.transpose s_right) (EqSq.transpose s_top) (EqSq.transpose s_bottom)
    ≃ EqCube s_left s_right s_top s_bottom s_front s_back.
Proof.
  revert p p1 p3 p5 s_left s_right s_front s_back.
  elim s_top using (@EqSq_rect A). intro x.
  elim s_bottom using (@EqSq_rect A). intros y p p1 p3 p5 s_left s_right s_front s_back.
  revert p1 s_left p3 s_front p5 s_right s_back.
  refine '(vary_bottom p _ _).
  refine '(vary_right p _ _).
  refine '(vary_bottom p _ _).
  elim p using eq_rect. clear p x. intro x. intro s.
  exact (central_back s ∘ (central_right s)⁻¹%_equiv).
Defined.

Definition left_right_eq {A} {a a0 a1 a2 : A}
  {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
  {s s' : EqSq p p' p0 p1}
  : (s = s') ≃ EqCube s s' hr hr hr hr.
Proof.
  revert s'.
  elim s using (@EqSq_rect A). intros x s'.
  exact (central_right s').
Defined.

Definition top_bottom_eq {A} {a a0 a1 a2 : A}
  {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
  {s s' : EqSq p p' p0 p1}
: (s = s') ≃ EqCube hr hr s s' vr vr.
Proof.
  revert s'.
  elim s using (@EqSq_rect A). intros x s'.
  exact (central_bottom s').
Defined.

Definition front_back_eq {A} {a a0 a1 a2 : A}
  {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
  {s s' : EqSq p p' p0 p1}
  : (s = s') ≃ EqCube vr vr vr vr s s'.
Proof.
  revert s'.
  elim s using (@EqSq_rect A). intros x s'.
  exact (central_back s').
Defined.

Section SquaresOfEqualities.

  Context {A} {a a0 : A} {r r0 r1 r2 : a = a0}
    {α : r = r0} {α' : r = r1} {α0 : r0 = r2} {α1 : r1 = r2}.

  Definition front_back_refl_faces
    : EqSq α α' α0 α1
      ≃ EqCube (EqSq.vertical_eq α') (EqSq.vertical_eq α0) (EqSq.vertical_eq α) (EqSq.vertical_eq α1) refl_sq refl_sq.
  Proof.
    revert α' α0. elim α using eq_rect. intro r3. elim α1 using eq_rect. intro r4.
    revert r4. elim r3 using eq_rect. intros a1 r4 α' α0.
    exact (left_right_eq ∘ equiv_ap_equiv EqSq.vertical_eq _ _ ∘ EqSq.vertical_eq⁻¹)%_equiv.
  Defined.

  Definition left_right_refl_faces
    : EqSq α α' α0 α1
    ≃ EqCube refl_sq refl_sq (EqSq.horizontal_eq α') (EqSq.horizontal_eq α0) (EqSq.horizontal_eq α) (EqSq.horizontal_eq α1).
  Proof.
    revert α α1. elim α' using eq_rect. intro r3. elim α0 using eq_rect. intro r4.
    revert r3. elim r4 using eq_rect. intros a1 r3 α α1.
    exact (front_back_eq ∘ equiv_ap_equiv EqSq.horizontal_eq _ _ ∘ EqSq.horizontal_eq⁻¹)%_equiv.
  Defined.

  Definition top_bottom_refl_faces : EqSq α α' α0 α1
    ≃ EqCube (EqSq.horizontal_eq α') (EqSq.horizontal_eq α0) refl_sq refl_sq (EqSq.vertical_eq α) (EqSq.vertical_eq α1).
  Proof.
    revert α' α0. elim α using eq_rect. intro r3. elim α1 using eq_rect. intro r4.
    revert r3. elim r4 using eq_rect. intros a1 r3 α' α0.
    exact (left_right_eq ∘ equiv_ap_equiv EqSq.horizontal_eq _ _ ∘ EqSq.vertical_eq⁻¹)%_equiv.
  Defined.

End SquaresOfEqualities.

Definition of_dependent_square
  {A B} {f g : A → B} {a a0 a1 a2 : A}
  {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
  {s : EqSq p p' p0 p1}
  {b : f a = g a} {b0 : f a0 = g a0}
  {b1 : f a1 = g a1} {b2 : f a2 = g a2}
  {q' : Sig.lift (fun x => f x = g x) p' b b1}
  {q0 : Sig.lift (fun x => f x = g x) p0 b0 b2}
  {q : Sig.lift (fun x => f x = g x) p b b0}
  {q1 : Sig.lift (fun x => f x = g x) p1 b1 b2}
  : DepEqSq (fun x => f x = g x) s q q' q0 q1
    ≃ EqCube (EqSq.of_lift q') (EqSq.of_lift q0) (EqSq.of_lift q) (EqSq.of_lift q1)
      (EqSq.map f s) (EqSq.map g s).
Proof.
  revert b b0 b1 b2 q' q0 q q1.
  elim s using (@EqSq_rect A). intros x b b0 b1 b2 q' q0 q q1.
  exact front_back_refl_faces.
Defined.

Definition lift_square {A B : Type} {a a0 : A} {f f0 f1 f2 : A → B}
  {h : f ∼ f0} {h' : f ∼ f1} {h0 : f0 ∼ f2} {h1 : f1 ∼ f2}
  {s : EqSq (h a) (h' a) (h0 a) (h1 a)} {s0 : EqSq (h a0) (h' a0) (h0 a0) (h1 a0)}
  {p : a = a0} :
  EqCube s s0 (EqSq.of_lift (apd h' p)) (EqSq.of_lift (apd h0 p))
    (EqSq.of_lift (apd h p)) (EqSq.of_lift (apd h1 p))
    ≃ Sig.lift (λ a ↦ EqSq (h a) (h' a) (h0 a) (h1 a)) p s s0.
Proof.
  revert s s0. elim p using eq_rect. intros a1 s s0. exact left_right_eq⁻¹%_equiv.
Defined.

Definition reflect_left_right {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
  {s_left : EqSq p p' p0' p1} {s_right : EqSq p3 p3' p4' p5}
  {s_top : EqSq p'' p' p3' p1''} {s_bottom : EqSq p0'' p0' p4' p2''}
  {s_front : EqSq p'' p p3 p0''} {s_back : EqSq p1'' p1 p5 p2''}
  : EqCube s_left s_right s_top s_bottom s_front s_back
    ≃ EqCube s_right s_left (EqSq.reflect_horizontal s_top) (EqSq.reflect_horizontal s_bottom)
        (EqSq.reflect_horizontal s_front) (EqSq.reflect_horizontal s_back).
Proof.
  revert p p1 p3 p5 s_left s_right s_front s_back.
  elim s_top using (@EqSq_rect A). intro x.
  elim s_bottom using (@EqSq_rect A). intros y p p1 p3 p5 s_left s_right s_front s_back.
  revert p3 s_front p5 s_right p1 s_back s_left.
  refine '(vary_right p _ _).
  refine '(vary_bottom p _ _).
  refine '(vary_left p _ _).
  elim p using eq_rect. clear p x. intro x. intro s.
  exact (central_right s ∘ (central_left s)⁻¹%_equiv).
Defined.

Section Concat.

  Context {A : Type}

    {a a0 a1 a2 a3 a4 a5 a6 : A}
    {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
    {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
    {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
    {s_left : EqSq p p' p0' p1} {s_right : EqSq p3 p3' p4' p5}
    {s_top : EqSq p'' p' p3' p1''} {s_bottom : EqSq p0'' p0' p4' p2''}
    {s_front : EqSq p'' p p3 p0''} {s_back : EqSq p1'' p1 p5 p2''}
    (cube : EqCube s_left s_right s_top s_bottom s_front s_back).

  Definition paste_left_right
    {a4' a3' a5' a6' : A}
    {p4'' : a4 = a4'} {p6'' : a6 = a6'} {p5'' : a5 = a5'}
    {p3'' : a3 = a3'} {r4' : a4' = a6'} {r3' : a3' = a5'}
    {r3 : a3' = a4'} {r5 : a5' = a6'}
    {s_top_right : EqSq p3'' p3' r3' p5''} {s_bottom_right : EqSq p4'' p4' r4' p6''}
    {s_front_right : EqSq p3'' p3 r3 p4''} {s_back_right : EqSq p5'' p5 r5 p6''}
    {s_far_right : EqSq r3 r3' r4' r5}
    (right_cube : EqCube s_right s_far_right s_top_right s_bottom_right s_front_right s_back_right)
    : EqCube s_left s_far_right (EqSq.paste_horizontal s_top s_top_right) (EqSq.paste_horizontal s_bottom s_bottom_right)
        (EqSq.paste_horizontal s_front s_front_right) (EqSq.paste_horizontal s_back s_back_right).
  Proof.
    pose (coherence := equality_subdivision_i s_left _ _ _ _ s_front s_back s_top s_bottom
      _ _ _ _ s_front_right s_back_right s_top_right s_bottom_right).
    exact (change_faces (refl s_left) (refl s_far_right)
      (EqSq.horizontal_comparison s_top s_top_right)⁻¹ (EqSq.horizontal_comparison s_bottom s_bottom_right)⁻¹
      (EqSq.horizontal_comparison s_front s_front_right)⁻¹ (EqSq.horizontal_comparison s_back s_back_right)⁻¹
      (CubeBoundary.paste_i (EqGrpd A) _ _ _ _ _ _ _ _ coherence cube right_cube)).
  Defined.

  Definition paste_front_back
    {a1' a2' a5' a6' : A}
    {p1' : a1 = a1'} {p5' : a5 = a5'} {p2' : a2 = a2'}
    {p6' : a6 = a6'} {r1 : a1' = a2'} {r5 : a5' = a6'}
    {r1'' : a1' = a5'} {r2'' : a2' = a6'}
    {s_back_left : EqSq p1 p1' p2' r1} {s_back_right : EqSq p5 p5' p6' r5}
    {s_back_top : EqSq p1'' p1' p5' r1''} {s_back_bottom : EqSq p2'' p2' p6' r2''}
    {s_far_back : EqSq r1'' r1 r5 r2''}
    (back_cube : EqCube s_back_left s_back_right s_back_top s_back_bottom s_back s_far_back)
    : EqCube (EqSq.paste_vertical s_left s_back_left) (EqSq.paste_vertical s_right s_back_right)
        (EqSq.paste_vertical s_top s_back_top) (EqSq.paste_vertical s_bottom s_back_bottom) s_front s_far_back.
  Proof.
    pose (coherence := equality_subdivision_k s_front _ _ _ _ s_top s_bottom s_left s_right
      _ _ _ _ s_back_top s_back_bottom s_back_left s_back_right).
    exact (change_faces (EqSq.vertical_comparison s_left s_back_left)⁻¹
      (EqSq.vertical_comparison s_right s_back_right)⁻¹
      (EqSq.vertical_comparison s_top s_back_top)⁻¹
      (EqSq.vertical_comparison s_bottom s_back_bottom)⁻¹ (refl s_front) (refl s_far_back)
      (CubeBoundary.paste_k (EqGrpd A) _ _ _ _ _ _ _ _ coherence cube back_cube)).
  Defined.

  Definition paste_top_bottom
    {a0' a2' a4' a6' : A}
    {r0' : a0' = a2'} {p0 : a0 = a0'} {p2 : a2 = a2'}
    {r4' : a4' = a6'} {p4 : a4 = a4'} {p6 : a6 = a6'}
    {r0'' : a0' = a4'} {r2'' : a2' = a6'}
    {s_bottom_left : EqSq p0 p0' r0' p2} {s_bottom_right : EqSq p4 p4' r4' p6}
    {s_bottom_front : EqSq p0'' p0 p4 r0''} {s_bottom_back : EqSq p2'' p2 p6 r2''}
    {s_far_bottom : EqSq r0'' r0' r4' r2''}
    (bottom_cube : EqCube s_bottom_left s_bottom_right s_bottom s_far_bottom s_bottom_front s_bottom_back)
    : EqCube (EqSq.paste_horizontal s_left s_bottom_left) (EqSq.paste_horizontal s_right s_bottom_right)
        s_top s_far_bottom (EqSq.paste_vertical s_front s_bottom_front) (EqSq.paste_vertical s_back s_bottom_back).
  Proof.
    pose (coherence := equality_subdivision_j s_top _ _ _ _ s_front s_back s_left s_right
      _ _ _ _ s_bottom_front s_bottom_back s_bottom_left s_bottom_right).
    exact (change_faces
      (EqSq.horizontal_comparison s_left s_bottom_left)⁻¹ (EqSq.horizontal_comparison s_right s_bottom_right)⁻¹
      (refl s_top) (refl s_far_bottom) (EqSq.vertical_comparison s_front s_bottom_front)⁻¹
      (EqSq.vertical_comparison s_back s_bottom_back)⁻¹
      (CubeBoundary.paste_j (EqGrpd A) _ _ _ _ _ _ _ _ coherence cube bottom_cube)).
  Defined.

End Concat.

Definition map_compose {A B C : Type} {a a0 a1 a2 : A}
  {p' : a = a1} {p0 : a0 = a2} {p : a = a0} {p1 : a1 = a2}
  (f : A → B) (g : B → C) (s : EqSq p p' p0 p1)
  : EqCube (EqSq.map (g ∘ f)%_function s) (EqSq.map g (EqSq.map f s))
    (EqSq.vertical_eq (ap_compose f g p')) (EqSq.vertical_eq (ap_compose f g p0))
    (EqSq.vertical_eq (ap_compose f g p)) (EqSq.vertical_eq (ap_compose f g p1)).
Proof.
  elim s using (@EqSq_rect A). intro x.
  exact (refl_cube _).
Defined.

Definition map_id {A : Type} {a a0 a1 a2 : A}
  {p' : a = a1} {p0 : a0 = a2} {p : a = a0} {p1 : a1 = a2}
  (s : EqSq p p' p0 p1)
  : EqCube (EqSq.map (id _) s) s
    (EqSq.vertical_eq (ap_id p')) (EqSq.vertical_eq (ap_id p0))
    (EqSq.vertical_eq (ap_id p)) (EqSq.vertical_eq (ap_id p1)).
Proof.
  elim s using (@EqSq_rect A). intro x.
  exact (refl_cube _).
Defined.

Definition naturality
  {A B : Type} {a a0 a1 a2 : A} (f f' : A → B) (h : f ∼ f')
  {p' : a = a1} {p0 : a0 = a2} {p : a = a0} {p1 : a1 = a2}
  (s : EqSq p p' p0 p1)
  : EqCube (EqSq.map f s) (EqSq.map f' s)
    (EqSq.naturality h p') (EqSq.naturality h p0) (EqSq.naturality h p) (EqSq.naturality h p1).
Proof.
  elim s using (@EqSq_rect A). intro x.
  change (EqCube refl_sq refl_sq (EqSq.vertical_id (h x)) (EqSq.vertical_id (h x)) (EqSq.vertical_id (h x)) (EqSq.vertical_id (h x))).
  generalize (h x).
  generalize (f' x). intros b q.
  elim q using eq_rect. intro b0. exact (refl_cube b0).
Defined.

Local Definition ap_pair_left {A B C} (f : A → B → C) {x x' : A} (p : x=x') (y : B) :
  ap (λ z : A × B ↦ f z.1 z.2) (Sig.path (P:=λ _ : A ↦ B) p (Sig.lift_const (p:=p) (refl y))) = ap (λ a ↦ f a y) p.
Proof.
  elim p using eq_rect. clear p x. intro x.
  exact (refl _).
Defined.
Local Definition ap_pair_right {A B C} (f : A → B → C) (x : A) {y y' : B} (q : y=y') :
  ap (λ z : A × B ↦ f z.1 z.2) (Sig.path (P:=λ _ : A ↦ B) (refl x) (Sig.lift_const (p:=(refl x)) q)) = ap (f x) q.
Proof.
  elim q using eq_rect. intro x0.
  exact (refl _).
Defined.

Definition map_uncurry {A B C} (f : A → B → C)
  {a a' : A} (p : a = a') {b b' : B} (q : b = b')
  : EqCube (EqSq.map (λ z : A × B ↦ f z.1 z.2) (EqSq.product (p:=refl a) (p':=p) (p0:=p) (p1:=refl a')
       (q:=q) (q':=refl b) (q0:=refl b') (q1:=q) (EqSq.horizontal_id p, EqSq.vertical_id q))) (EqSq.map_binary f p q)
    (EqSq.vertical_eq (ap_pair_left f p b)) (EqSq.vertical_eq (ap_pair_left f p b'))
    (EqSq.vertical_eq (ap_pair_right f a q)) (EqSq.vertical_eq (ap_pair_right f a' q)).
Proof.
  elim p using eq_rect. intro x.
  elim q using eq_rect. intro x0.
  exact (refl_cube _).
Defined.

Definition map {A B} {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
  {s_left : EqSq p p' p0' p1} {s_right : EqSq p3 p3' p4' p5}
  {s_top : EqSq p'' p' p3' p1''} {s_bottom : EqSq p0'' p0' p4' p2''}
  {s_front : EqSq p'' p p3 p0''} {s_back : EqSq p1'' p1 p5 p2''}
  (f : A → B) (c : EqCube s_left s_right s_top s_bottom s_front s_back)
  : EqCube (EqSq.map f s_left) (EqSq.map f s_right) (EqSq.map f s_top)
     (EqSq.map f s_bottom) (EqSq.map f s_front) (EqSq.map f s_back).
Proof. exact (CubeImage.map (equality_functor f) (equality_functor_coherence f) c). Defined.

End EqCube.

(** * Dependent equality cubes *)
(* Adapted from Coq-HoTT, theories/Cubical/DPathCube.v (Copyright (c) 2012, the HoTT development team, BSD-2-Clause). *)

Definition DepEqCube@{i j k | i <= k, j <= k}
  {A : Type@{i}} (B : A → Type@{j})
  {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
  {s_left : EqSq@{i} p p' p0' p1}
  {s_right : EqSq@{i} p3 p3' p4' p5}
  {s_top : EqSq@{i} p'' p' p3' p1''}
  {s_bottom : EqSq@{i} p0'' p0' p4' p2''}
  {s_front : EqSq@{i} p'' p p3 p0''}
  {s_back : EqSq@{i} p1'' p1 p5 p2''}
  (cube : EqCube@{i} s_left s_right s_top s_bottom s_front s_back)
  {b : B a} {b0 : B a0} {b1 : B a1} {b2 : B a2}
  {b3 : B a3} {b4 : B a4} {b5 : B a5} {b6 : B a6}
  {q : Sig.lift@{k} B p b b0} {q' : Sig.lift@{k} B p' b b1}
  {q0' : Sig.lift@{k} B p0' b0 b2} {q1 : Sig.lift@{k} B p1 b1 b2}
  {q3 : Sig.lift@{k} B p3 b3 b4} {q3' : Sig.lift@{k} B p3' b3 b5}
  {q4' : Sig.lift@{k} B p4' b4 b6} {q5 : Sig.lift@{k} B p5 b5 b6}
  {q'' : Sig.lift@{k} B p'' b b3} {q0'' : Sig.lift@{k} B p0'' b0 b4}
  {q1'' : Sig.lift@{k} B p1'' b1 b5} {q2'' : Sig.lift@{k} B p2'' b2 b6}
  (t_left : DepEqSq@{i j k} B s_left q q' q0' q1)
  (t_right : DepEqSq@{i j k} B s_right q3 q3' q4' q5)
  (t_top : DepEqSq@{i j k} B s_top q'' q' q3' q1'')
  (t_bottom : DepEqSq@{i j k} B s_bottom q0'' q0' q4' q2'')
  (t_front : DepEqSq@{i j k} B s_front q'' q q3 q0'')
  (t_back : DepEqSq@{i j k} B s_back q1'' q1 q5 q2'') : Type@{j}.
Proof.
  exact (@DisplayedCell.cube (equality_category@{i} A) (Sig.Sig@{k} A B) (@Sig.pr1 A B) (projection_composition@{i j k} B)
    (a,b) (a3,b3) (a0,b0) (a4,b4) (a1,b1) (a5,b5) (a2,b2) (a6,b6)
    p'' p0'' p1'' p2'' p p3 p1 p5 p' p3' p0' p4'
    s_front s_back s_top s_bottom s_left s_right
    q'' q0'' q1'' q2'' q q3 q1 q5 q' q3' q0' q4'
    t_front t_back t_top t_bottom t_left t_right cube).
Defined.

Module DepEqCube.

Definition constant_lifts {A B : Type}
  {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
  {s_left : EqSq p p' p0' p1}
  {s_right : EqSq p3 p3' p4' p5}
  {s_top : EqSq p'' p' p3' p1''}
  {s_bottom : EqSq p0'' p0' p4' p2''}
  {s_front : EqSq p'' p p3 p0''}
  {s_back : EqSq p1'' p1 p5 p2''}
  {cube : EqCube s_left s_right s_top s_bottom s_front s_back}
  {b b0 b1 b2 b3 b4 b5 b6 : B}
  {q : Sig.lift (fun _ => B) p b b0} {q' : Sig.lift (fun _ => B) p' b b1} {q0' : Sig.lift (fun _ => B) p0' b0 b2}
  {q1 : Sig.lift (fun _ => B) p1 b1 b2} {q3 : Sig.lift (fun _ => B) p3 b3 b4} {q3' : Sig.lift (fun _ => B) p3' b3 b5}
  {q4' : Sig.lift (fun _ => B) p4' b4 b6} {q5 : Sig.lift (fun _ => B) p5 b5 b6} {q'' : Sig.lift (fun _ => B) p'' b b3}
  {q0'' : Sig.lift (fun _ => B) p0'' b0 b4} {q1'' : Sig.lift (fun _ => B) p1'' b1 b5} {q2'' : Sig.lift (fun _ => B) p2'' b2 b6}
  {t_left : DepEqSq (fun _ => B) s_left q q' q0' q1}
  {t_right : DepEqSq (fun _ => B) s_right q3 q3' q4' q5}
  {t_top : DepEqSq (fun _ => B) s_top q'' q' q3' q1''}
  {t_bottom : DepEqSq (fun _ => B) s_bottom q0'' q0' q4' q2''}
  {t_front : DepEqSq (fun _ => B) s_front q'' q q3 q0''}
  {t_back : DepEqSq (fun _ => B) s_back q1'' q1 q5 q2''}
  : EqCube
    (DepEqSq.constant_lifts⁻¹%_equiv t_left) (DepEqSq.constant_lifts⁻¹%_equiv t_right) (DepEqSq.constant_lifts⁻¹%_equiv t_top)
    (DepEqSq.constant_lifts⁻¹%_equiv t_bottom) (DepEqSq.constant_lifts⁻¹%_equiv t_front) (DepEqSq.constant_lifts⁻¹%_equiv t_back)
    ≃ DepEqCube (fun _ => B) cube t_left t_right t_top t_bottom t_front t_back.
Proof.
  revert q q' q0' q1 q3 q3' q4' q5 q'' q0'' q1'' q2'' t_left t_right t_top
    t_bottom t_front t_back.
  elim cube using (@EqCube_rect A).
  intros x q q' q0' q1 q3 q3' q4' q5 q'' q0'' q1'' q2'' t_left t_right
    t_top t_bottom t_front t_back.
  exact (id_equiv _).
Defined.

Definition constant {A B : Type}
  {a a0 a1 a2 a3 a4 a5 a6 : A}
  {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
  {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
  {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
  {s_left : EqSq p p' p0' p1}
  {s_right : EqSq p3 p3' p4' p5}
  {s_top : EqSq p'' p' p3' p1''}
  {s_bottom : EqSq p0'' p0' p4' p2''}
  {s_front : EqSq p'' p p3 p0''}
  {s_back : EqSq p1'' p1 p5 p2''}
  {cube : EqCube s_left s_right s_top s_bottom s_front s_back}
  {b b0 b1 b2 b3 b4 b5 b6 : B}
  {q : b = b0} {q' : b = b1} {q0' : b0 = b2}
  {q1 : b1 = b2} {q3 : b3 = b4} {q3' : b3 = b5}
  {q4' : b4 = b6} {q5 : b5 = b6} {q'' : b = b3}
  {q0'' : b0 = b4} {q1'' : b1 = b5} {q2'' : b2 = b6}
  {t_left : EqSq q q' q0' q1}
  {t_right : EqSq q3 q3' q4' q5}
  {t_top : EqSq q'' q' q3' q1''}
  {t_bottom : EqSq q0'' q0' q4' q2''}
  {t_front : EqSq q'' q q3 q0''}
  {t_back : EqSq q1'' q1 q5 q2''}
  : EqCube t_left t_right t_top t_bottom t_front t_back
  ≃ DepEqCube (fun _ => B) cube (DepEqSq.constant t_left) (DepEqSq.constant t_right) (DepEqSq.constant t_top)
     (DepEqSq.constant t_bottom) (DepEqSq.constant t_front) (DepEqSq.constant t_back).
Proof.
  elim cube using (@EqCube_rect A). intro x.
  exact (id_equiv _).
Defined.

Section Kan.
  Context {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
    {p : a = a0} {p' : a = a1} {p0' : a0 = a2} {p1 : a1 = a2}
    {p3 : a3 = a4} {p3' : a3 = a5} {p4' : a4 = a6} {p5 : a5 = a6}
    {p'' : a = a3} {p0'' : a0 = a4} {p1'' : a1 = a5} {p2'' : a2 = a6}
    {s_right : EqSq p3 p3' p4' p5} {s_left : EqSq p p' p0' p1}
    {s_top : EqSq p'' p' p3' p1''} {s_bottom : EqSq p0'' p0' p4' p2''}
    {s_front : EqSq p'' p p3 p0''} {s_back : EqSq p1'' p1 p5 p2''}
    (c : EqCube s_left s_right s_top s_bottom s_front s_back)
    {P : A → Type} {b b0 b1 b2 b3 b4 b5 b6}
    {q : Sig.lift P p b b0} {q' : Sig.lift P p' b b1} {q0' : Sig.lift P p0' b0 b2}
    {q1 : Sig.lift P p1 b1 b2} {q3 : Sig.lift P p3 b3 b4} {q3' : Sig.lift P p3' b3 b5}
    {q4' : Sig.lift P p4' b4 b6} {q5 : Sig.lift P p5 b5 b6} {q'' : Sig.lift P p'' b b3}
    {q0'' : Sig.lift P p0'' b0 b4} {q1'' : Sig.lift P p1'' b1 b5} {q2'' : Sig.lift P p2'' b2 b6}.

  Definition fill_left
    (t_right : DepEqSq P s_right q3 q3' q4' q5)
    (t_top : DepEqSq P s_top q'' q' q3' q1'') (t_bottom : DepEqSq P s_bottom q0'' q0' q4' q2'')
    (t_front : DepEqSq P s_front q'' q q3 q0'') (t_back : DepEqSq P s_back q1'' q1 q5 q2'')
    : ∑ t_left : DepEqSq P s_left q q' q0' q1, DepEqCube P c t_left t_right t_top t_bottom t_front t_back.
  Proof.
    revert b b0 b1 b2 b3 b4 b5 b6
      q q' q0' q1 q3 q3' q4' q5 q'' q0'' q1'' q2''
      t_right t_top t_bottom t_front t_back.
    elim c using (@EqCube_rect A). intro x.
    exact (@EqCube.fill_left (P x)).
  Defined.

  Definition fill_right
    (t_left : DepEqSq P s_left q q' q0' q1)
    (t_top : DepEqSq P s_top q'' q' q3' q1'') (t_bottom : DepEqSq P s_bottom q0'' q0' q4' q2'')
    (t_front : DepEqSq P s_front q'' q q3 q0'') (t_back : DepEqSq P s_back q1'' q1 q5 q2'')
    : ∑ t_right : DepEqSq P s_right q3 q3' q4' q5, DepEqCube P c t_left t_right t_top t_bottom t_front t_back.
  Proof.
    revert b b0 b1 b2 b3 b4 b5 b6
      q q' q0' q1 q3 q3' q4' q5 q'' q0'' q1'' q2''
      t_left t_top t_bottom t_front t_back.
    elim c using (@EqCube_rect A). intro x.
    exact (@EqCube.fill_right (P x)).
  Defined.

  Definition fill_top
    (t_left : DepEqSq P s_left q q' q0' q1) (t_right : DepEqSq P s_right q3 q3' q4' q5)
                                                    (t_bottom : DepEqSq P s_bottom q0'' q0' q4' q2'')
    (t_front : DepEqSq P s_front q'' q q3 q0'') (t_back : DepEqSq P s_back q1'' q1 q5 q2'')
    : ∑ t_top : DepEqSq P s_top q'' q' q3' q1'', DepEqCube P c t_left t_right t_top t_bottom t_front t_back.
  Proof.
    revert b b0 b1 b2 b3 b4 b5 b6
      q q' q0' q1 q3 q3' q4' q5 q'' q0'' q1'' q2''
      t_left t_right t_bottom t_front t_back.
    elim c using (@EqCube_rect A). intro x.
    exact (@EqCube.fill_top (P x)).
  Defined.

  Definition fill_bottom
    (t_left : DepEqSq P s_left q q' q0' q1) (t_right : DepEqSq P s_right q3 q3' q4' q5)
    (t_top : DepEqSq P s_top q'' q' q3' q1'')
    (t_front : DepEqSq P s_front q'' q q3 q0'') (t_back : DepEqSq P s_back q1'' q1 q5 q2'')
    : ∑ t_bottom : DepEqSq P s_bottom q0'' q0' q4' q2'', DepEqCube P c t_left t_right t_top t_bottom t_front t_back.
  Proof.
    revert b b0 b1 b2 b3 b4 b5 b6
      q q' q0' q1 q3 q3' q4' q5 q'' q0'' q1'' q2''
      t_left t_right t_top t_front t_back.
    elim c using (@EqCube_rect A). intro x.
    exact (@EqCube.fill_bottom (P x)).
  Defined.

  Definition fill_front
    (t_left : DepEqSq P s_left q q' q0' q1) (t_right : DepEqSq P s_right q3 q3' q4' q5)
    (t_top : DepEqSq P s_top q'' q' q3' q1'') (t_bottom : DepEqSq P s_bottom q0'' q0' q4' q2'')
                                                    (t_back : DepEqSq P s_back q1'' q1 q5 q2'')
    : ∑ t_front : DepEqSq P s_front q'' q q3 q0'', DepEqCube P c t_left t_right t_top t_bottom t_front t_back.
  Proof.
    revert b b0 b1 b2 b3 b4 b5 b6
      q q' q0' q1 q3 q3' q4' q5 q'' q0'' q1'' q2''
      t_left t_right t_top t_bottom t_back.
    elim c using (@EqCube_rect A). intro x.
    exact (@EqCube.fill_front (P x)).
  Defined.

  Definition fill_back
    (t_left : DepEqSq P s_left q q' q0' q1) (t_right : DepEqSq P s_right q3 q3' q4' q5)
    (t_top : DepEqSq P s_top q'' q' q3' q1'') (t_bottom : DepEqSq P s_bottom q0'' q0' q4' q2'')
    (t_front : DepEqSq P s_front q'' q q3 q0'')
    : ∑ t_back : DepEqSq P s_back q1'' q1 q5 q2'', DepEqCube P c t_left t_right t_top t_bottom t_front t_back.
  Proof.
    revert b b0 b1 b2 b3 b4 b5 b6
      q q' q0' q1 q3 q3' q4' q5 q'' q0'' q1'' q2''
      t_left t_right t_top t_bottom t_front.
    elim c using (@EqCube_rect A). intro x.
    exact (@EqCube.fill_back (P x)).
  Defined.

End Kan.

End DepEqCube.
