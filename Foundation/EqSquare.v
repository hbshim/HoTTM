(** * Ordinary equality squares *)
(* Adapted from Coq-HoTT, theories/Cubical/PathSquare.v (Copyright (c) 2012, the HoTT development team, BSD-2-Clause). *)
From HoTTM.Infra Require Export TrocqBridge.
Local Open Scope equiv_scope.
Local Open Scope eq_scope.
Declare Scope square_scope.
Delimit Scope square_scope with square.

Inductive EqSq@{u} {A:Type@{u}} :
  forall {a a0 a1 a2:A}, (eq@{u} a a0) → (eq@{u} a a1) → (eq@{u} a0 a2) → (eq@{u} a1 a2) → Type@{u} :=
  | refl_sq: forall {x:A}, EqSq (refl@{u} x) (refl@{u} x) (refl@{u} x) (refl@{u} x).

Arguments refl_sq {A x}.
Arguments EqSq {A _ _ _ _}.
Bind Scope square_scope with EqSq.

Module EqSq.

  Definition boundary@{u |} {A : Type@{u}} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    (s : EqSq p p' p0 p1) : (p · p0)%_eq = (p' · p1)%_eq.
  Proof.
    elim s using (@EqSq_rect A). intro a3. exact (refl (refl a3)).
  Defined.

  (* With reflexive vertical edges the unit laws identify the boundary
     with an equality between the two parallel horizontal edges. *)
  Definition boundary_rect {A : Type}
    (P : ∏ (a a0 a1 a2 : A) (p : a = a0) (p' : a = a1)
       (p0 : a0 = a2) (p1 : a1 = a2), (p · p0)%_eq = (p' · p1)%_eq → Type)
    (d : ∏ a, P a a a a (refl a) (refl a) (refl a) (refl a) (refl (refl a))) :
    ∏ a a0 a1 a2 p p' p0 p1 α, P a a0 a1 a2 p p' p0 p1 α.
  Proof.
    intros a a0 a1 a2 p p' p0 p1. revert p p1.
    elim p' using eq_rect. intro a3.
    elim p0 using eq_rect. intros a4 p p1.
    refine '(equiv_rect (eq_translation_equiv (Eq.counit p) (Eq.unit p1)⁻¹%_eq) _ _).
    intro α. elim α using eq_rect. intro r.
    elim r using eq_rect. intro a5. exact (d a5).
  Defined.

  Definition of_boundary@{u |} {A : Type@{u}} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2} :
    ((p · p0)%_eq = (p' · p1)%_eq) ≃ EqSq p p' p0 p1.
  Proof.
    pose (fill := @boundary_rect A
      (λ a a0 a1 a2 p p' p0 p1 _ ↦ EqSq p p' p0 p1) (λ a ↦ refl_sq)).
    equiv_from_qinv.
    refine '{| QuasiInvertibleMap.map := fill a a0 a1 a2 p p' p0 p1; QuasiInvertibleMap.inv := boundary;
               QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
    - exact (boundary_rect (λ a a0 a1 a2 p p' p0 p1 α ↦
        α = boundary (fill a a0 a1 a2 p p' p0 p1 α))
        (λ a ↦ refl (refl (refl a))) a a0 a1 a2 p p' p0 p1).
    - intro s. elim s using (@EqSq_rect A). intro a3.
      exact (refl (refl_sq (x:=a3))).
  Defined.

  Local Definition transpose_cell {A} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    (s : EqSq p p' p0 p1) : EqSq p' p p1 p0.
  Proof.
    elim s using (@EqSq_rect A). intro a3. exact (refl_sq (x:=a3)).
  Defined.

  Definition transpose@{u |} {A : Type@{u}} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2} :
    EqSq p p' p0 p1 ≃ EqSq p' p p1 p0.
  Proof.
    equiv_from_qinv.
    refine '{| QuasiInvertibleMap.map := transpose_cell; QuasiInvertibleMap.inv := transpose_cell;
               QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
    - intro s. elim s using (@EqSq_rect A). intro a3. exact (refl (refl_sq (x:=a3))).
    - intro s. elim s using (@EqSq_rect A). intro a3. exact (refl (refl_sq (x:=a3))).
  Defined.

  Definition boundary_transpose {A} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    (s : EqSq p p' p0 p1) : boundary (transpose s) = (boundary s)⁻¹%_eq.
  Proof.
    elim s using (@EqSq_rect A). intro a3. exact (refl (refl (refl a3))).
  Defined.

  Definition horizontal_eq@{u |} {A : Type@{u}} {a a0 : A} {p p' : a = a0} :
    (p = p') ≃ EqSq p (refl a) (refl a0) p' :=
    (of_boundary ∘ eq_translation_equiv (Eq.counit p) (Eq.unit p')⁻¹%_eq)%_equiv.

  Definition vertical_eq@{u |} {A : Type@{u}} {a a0 : A} {p p' : a = a0} :
    (p = p') ≃ EqSq (refl a) p p' (refl a0) :=
    (transpose ∘ horizontal_eq)%_equiv.

  Definition horizontal_id {A} {a a0 : A} (p : a = a0) :
    EqSq (refl a) p p (refl a0) := vertical_eq (refl p).

  Definition vertical_id {A} {a a0 : A} (p : a = a0) :
    EqSq p (refl a) (refl a0) p := horizontal_eq (refl p).

  Definition reflect_horizontal {A} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2} :
    EqSq p p' p0 p1 ≃ EqSq p⁻¹%_eq p0 p' p1⁻¹%_eq.
  Proof.
    revert p' p0. elim p using eq_rect. intro a3.
    elim p1 using eq_rect. intros a4 p' p0.
    exact (vertical_eq ∘ eq_inversion_equiv p' p0 ∘ vertical_eq⁻¹)%_equiv.
  Defined.

  Definition reflect_vertical {A} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2} :
    EqSq p p' p0 p1 ≃ EqSq p1 p'⁻¹%_eq p0⁻¹%_eq p :=
    (transpose ∘ reflect_horizontal ∘ transpose)%_equiv.

  Definition change_edges {A} {a a0 a1 a2 : A}
    {p r : a = a0} {p' r' : a = a1} {p0 r0 : a0 = a2} {p1 r1 : a1 = a2}
    (α : p = r) (β : p' = r') (γ : p0 = r0) (δ : p1 = r1) :
    EqSq p p' p0 p1 ≃ EqSq r r' r0 r1.
  Proof.
    elim α using eq_rect. intro p2. elim β using eq_rect. intro p2'.
    elim γ using eq_rect. intro p3. elim δ using eq_rect. intro p4.
    exact (id_equiv (EqSq p2 p2' p3 p4)).
  Defined.

  Definition paste_horizontal {A} {a a0 a1 a2 a3 a4 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    {p0' : a0 = a3} {p2 : a2 = a4} {p3 : a3 = a4}
    (s : EqSq p p' p0 p1) (t : EqSq p0' p0 p3 p2) :
    EqSq (p · p0')%_eq p' p3 (p1 · p2)%_eq.
  Proof.
    revert p p1 s. elim t using (@EqSq_rect A). intros a5 p p1 s.
    exact (change_edges (Eq.counit p) (refl p') (refl (refl a5)) (Eq.counit p1) s).
  Defined.

  Definition paste_vertical {A} {a a0 a1 a2 a3 a4 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    {p1' : a1 = a3} {p2 : a2 = a4} {p3 : a3 = a4}
    (s : EqSq p p' p0 p1) (t : EqSq p1 p1' p2 p3) :
    EqSq p (p' · p1')%_eq (p0 · p2)%_eq p3.
  Proof.
    revert p' p0 s. elim t using (@EqSq_rect A). intros a5 p' p0 s.
    exact (change_edges (refl p) (Eq.counit p') (Eq.counit p0) (refl (refl a5)) s).
  Defined.

  Section HorizontalUnits.
    Context {A} {a a0 a1 a2 : A}
      {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
      (s : EqSq p p' p0 p1).

    Definition paste_horizontal_right_id : paste_horizontal s (horizontal_id p0) =
      change_edges (Eq.counit p) (refl p') (refl p0) (Eq.counit p1) s.
    Proof.
      elim s using (@EqSq_rect A). intro a3. exact (refl (refl_sq (x:=a3))).
    Defined.

    Definition paste_horizontal_left_id : paste_horizontal (horizontal_id p') s =
      change_edges (Eq.unit p)⁻¹%_eq (refl p') (refl p0) (Eq.unit p1)⁻¹%_eq s.
    Proof.
      elim s using (@EqSq_rect A). intro a3. exact (refl (refl_sq (x:=a3))).
    Defined.
  End HorizontalUnits.

  Definition paste_horizontal_assoc {A} {a a0 a1 a2 a3 a4 a5 a6 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    {p0' : a0 = a3} {p2 : a2 = a4} {p3 : a3 = a4}
    {p3' : a3 = a5} {p4 : a4 = a6} {p5 : a5 = a6}
    (s : EqSq p p' p0 p1) (t : EqSq p0' p0 p3 p2) (v : EqSq p3' p3 p5 p4) :
    paste_horizontal (paste_horizontal s t) v =
    change_edges (Eq.assoc p p0' p3') (refl p') (refl p5) (Eq.assoc p1 p2 p4)
      (paste_horizontal s (paste_horizontal t v)).
  Proof.
    revert p0' p2 t. elim s using (@EqSq_rect A). intro a7.
    elim v using (@EqSq_rect A). intros a8 p0' p2 t.
    revert t. refine '(equiv_rect horizontal_eq _ _). intro α.
    elim α using eq_rect. intro r. elim r using eq_rect. intro a9.
    exact (refl (refl_sq (x:=a9))).
  Defined.

  (* The missing edge and the witnessing square form a contractible type. *)
  Definition fill_left {A} {a a0 a1 a2 : A}
    (p : a = a0) (p0 : a0 = a2) (p1 : a1 = a2) :
    contr_pred (∑ p' : a = a1, EqSq p p' p0 p1).
  Proof.
    refine '(((p · p0 · p1⁻¹)%_eq, _), _).
    - revert p0. elim p using eq_rect. intro a3.
      elim p1 using eq_rect. intros a4 p0. elim p0 using eq_rect. intro a5.
      exact (refl_sq (x:=a5)).
    - intro filler. elim filler using Sig.Sig_rect. intros p' s.
      elim s using (@EqSq_rect A). intro a3. exact (refl (refl a3, refl_sq)).
  Defined.

  Definition fill_right {A} {a a0 a1 a2 : A}
    (p : a = a0) (p' : a = a1) (p1 : a1 = a2) :
    contr_pred (∑ p0 : a0 = a2, EqSq p p' p0 p1).
  Proof.
    refine '(((p⁻¹ · (p' · p1))%_eq, _), _).
    - revert p'. elim p using eq_rect. intro a3.
      elim p1 using eq_rect. intros a4 p'. elim p' using eq_rect. intro a5.
      exact (refl_sq (x:=a5)).
    - intro filler. elim filler using Sig.Sig_rect. intros p0 s.
      elim s using (@EqSq_rect A). intro a3. exact (refl (refl a3, refl_sq)).
  Defined.

  Definition fill_top {A} {a a0 a1 a2 : A}
    (p' : a = a1) (p0 : a0 = a2) (p1 : a1 = a2) :
    contr_pred (∑ p : a = a0, EqSq p p' p0 p1).
  Proof.
    refine '(((p' · p1 · p0⁻¹)%_eq, _), _).
    - revert p1. elim p' using eq_rect. intro a3.
      elim p0 using eq_rect. intros a4 p1. elim p1 using eq_rect. intro a5.
      exact (refl_sq (x:=a5)).
    - intro filler. elim filler using Sig.Sig_rect. intros p s.
      elim s using (@EqSq_rect A). intro a3. exact (refl (refl a3, refl_sq)).
  Defined.

  Definition fill_bottom {A} {a a0 a1 a2 : A}
    (p : a = a0) (p' : a = a1) (p0 : a0 = a2) :
    contr_pred (∑ p1 : a1 = a2, EqSq p p' p0 p1).
  Proof.
    refine '(((p'⁻¹ · (p · p0))%_eq, _), _).
    - revert p. elim p' using eq_rect. intro a3.
      elim p0 using eq_rect. intros a4 p. elim p using eq_rect. intro a5.
      exact (refl_sq (x:=a5)).
    - intro filler. elim filler using Sig.Sig_rect. intros p1 s.
      elim s using (@EqSq_rect A). intro a3. exact (refl (refl a3, refl_sq)).
  Defined.

  Definition map@{i j k | i <= k, j <= k} {A : Type@{i}} {B : Type@{j}} (f : A → B)
    {a a0 a1 a2 : A} {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    (s : EqSq@{i} p p' p0 p1) : EqSq@{j} (ap@{k} f p) (ap@{k} f p') (ap@{k} f p0) (ap@{k} f p1).
  Proof.
    elim s using (@EqSq_rect A). intro a3. exact (refl_sq (x:=f a3)).
  Defined.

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
    Sig.lift (λ a ↦ f a = g a) p q q0 ≃ EqSq (ap f p) q q0 (ap g p).
  Proof.
    revert q q0. elim p using eq_rect. intros a1 q q0. exact vertical_eq.
  Defined.

  Definition naturality {A B} {f g : A → B} (h : f ∼ g) {a a0 : A} (p : a = a0) :
    EqSq (h a) (ap f p) (ap g p) (h a0).
  Proof.
    elim p using eq_rect. intro a1. exact (vertical_id (h a1)).
  Defined.

  Definition map_binary {A B C} (f : A → B → C) {a a0 : A} (p : a = a0)
    {b b0 : B} (q : b = b0) :
    EqSq (ap (f a) q) (ap (λ a ↦ f a b) p) (ap (λ a ↦ f a b0) p) (ap (f a0) q) :=
    of_lift (apd (λ b ↦ ap (λ a ↦ f a b) p) q).

  Definition of_product_lift {A} {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2} :
    Sig.lift (λ z : A × A ↦ z.1 = z.2)
      (Sig.path (P:=λ _ : A ↦ A) p (Sig.lift_const (p:=p) p1)) p' p0 ≃ EqSq p p' p0 p1.
  Proof.
    revert p' p0. elim p using eq_rect. intro a3.
    elim p1 using eq_rect. intros a4 p' p0. exact vertical_eq.
  Defined.

  (* Pairing two equalities gives an equality of pairs. The same equivalence
     at the next dimension identifies equalities between the paired edges. *)
  Local Definition pair_equalities@{u |} {A B : Type@{u}}
    (a a0 : A) (b b0 : B) : ((a = a0) × (b = b0)) ≃ ((a,b) = (a0,b0)) :=
    ((equiv_sig_eq (a,b) (a0,b0))⁻¹ ∘
      sigma_fiber_equiv (λ p : a = a0 ↦ @lift_const_equiv A B a a0 p b b0))%_equiv.

  Local Definition pair_equivalences@{i j k | i <= k, j <= k}
    {A A' : Type@{i}} {B B' : Type@{j}} (e : Equiv@{i i i} A A') (d : Equiv@{j j j} B B') :
    Equiv@{k k k} (Sig.Sig@{k} A (λ _ ↦ B)) (Sig.Sig@{k} A' (λ _ ↦ B')).
  Proof.
    equiv_from_qinv.
    refine '{| QuasiInvertibleMap.map := λ v ↦ (e v.1, d v.2); QuasiInvertibleMap.inv := λ v ↦ (eqvInv e v.1, eqvInv d v.2);
               QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
    - intro v. elim v using Sig.Sig_rect. intros a b.
      exact (pair_equalities a _ b _ (eqvUnit e a, eqvUnit d b)).
    - intro v. elim v using Sig.Sig_rect. intros a b.
      exact (pair_equalities _ a _ b (eqvCounit e a, eqvCounit d b)).
  Defined.

  Definition product@{i j k | i <= k, j <= k} {A : Type@{i}} {B : Type@{j}}
    {a a0 a1 a2 : A} {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    {b b0 b1 b2 : B} {q : b = b0} {q' : b = b1} {q0 : b0 = b2} {q1 : b1 = b2} :
    Equiv@{k k k} (Sig.Sig@{k} (EqSq@{i} p p' p0 p1) (λ _ ↦ EqSq@{j} q q' q0 q1))
      (EqSq@{k} (Sig.path@{k} (P:=λ _ : A ↦ B) p (Sig.lift_const@{k} (p:=p) q))
                (Sig.path@{k} (P:=λ _ : A ↦ B) p' (Sig.lift_const@{k} (p:=p') q'))
                (Sig.path@{k} (P:=λ _ : A ↦ B) p0 (Sig.lift_const@{k} (p:=p0) q0))
                (Sig.path@{k} (P:=λ _ : A ↦ B) p1 (Sig.lift_const@{k} (p:=p1) q1))).
  Proof.
    revert p' p0. elim p using eq_rect. intro a3. elim p1 using eq_rect. intros a4 p' p0.
    revert q' q0. elim q using eq_rect. intro b3. elim q1 using eq_rect. intros b4 q' q0.
    exact (vertical_eq@{k} ∘ equiv_ap_equiv@{k k k} (pair_equalities@{k} a3 a4 b3 b4) (p',q') (p0,q0)
      ∘ pair_equalities@{k} p' p0 q' q0
      ∘ pair_equivalences@{i j k} vertical_eq@{i}⁻¹%_equiv vertical_eq@{j}⁻¹%_equiv)%_equiv.
  Defined.

End EqSq.

(** * Dependent equality squares *)
(* Adapted from Coq-HoTT, theories/Cubical/DPathSquare.v (Copyright (c) 2012, the HoTT development team, BSD-2-Clause). *)

Definition DepEqSq@{i j k | i <= k, j <= k}
  {A : Type@{i}} (B : A → Type@{j}) {a a0 a1 a2 : A}
  {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
  (s : EqSq@{i} p p' p0 p1) {b : B a} {b0 : B a0} {b1 : B a1} {b2 : B a2}
  (q : Sig.lift@{k} B p b b0) (q' : Sig.lift@{k} B p' b b1)
  (q0 : Sig.lift@{k} B p0 b0 b2) (q1 : Sig.lift@{k} B p1 b1 b2) : Type@{j}.
Proof.
  revert b b0 b1 b2 q q' q0 q1.
  (* The type of fiber squares is the value of this case. *)
  destruct s as [x]. exact (@EqSq@{j} (B x)).
Defined.

Module DepEqSq.

  Definition horizontal_id {A} {B : A → Type} {a a0 : A} {p : a = a0}
    {b : B a} {b0 : B a0} (q : Sig.lift B p b b0) :
    DepEqSq B (EqSq.horizontal_id p) (refl b) q q (refl b0).
  Proof.
    revert b b0 q. elim p using eq_rect. intro a1. exact (@EqSq.horizontal_id (B a1)).
  Defined.

  Definition vertical_id {A} {B : A → Type} {a a0 : A} {p : a = a0}
    {b : B a} {b0 : B a0} (q : Sig.lift B p b b0) :
    DepEqSq B (EqSq.vertical_id p) q (refl b) (refl b0) q.
  Proof.
    revert b b0 q. elim p using eq_rect. intro a1. exact (@EqSq.vertical_id (B a1)).
  Defined.

  Definition of_boundary {A} (B : A → Type) {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
    (α : (p · p0)%_eq = (p' · p1)%_eq) {b : B a} {b0 : B a0} {b1 : B a1} {b2 : B a2}
    {q : Sig.lift B p b b0} {q' : Sig.lift B p' b b1}
    {q0 : Sig.lift B p0 b0 b2} {q1 : Sig.lift B p1 b1 b2} :
    Sig.lift (λ r ↦ Sig.lift B r b b2) α (Sig.lift_concat q q0) (Sig.lift_concat q' q1)
      ≃ DepEqSq B (EqSq.of_boundary α) q q' q0 q1.
  Proof.
    revert a a0 a1 a2 p p' p0 p1 α b b0 b1 b2 q q' q0 q1.
    refine '(@EqSq.boundary_rect A _ _).
    intros a b b0 b1 b2 q q' q0 q1. exact EqSq.of_boundary.
  Defined.

  Definition map {A} {B : A → Type} (f : ∏ a, B a) {a a0 a1 a2 : A}
    {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2} (s : EqSq p p' p0 p1) :
    DepEqSq B s (apd f p) (apd f p') (apd f p0) (apd f p1).
  Proof.
    elim s using (@EqSq_rect A). intro a3. exact (refl_sq (x:=f a3)).
  Defined.

  Section ConstantFamily.
    Context {A B : Type} {a a0 a1 a2 : A}
      {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
      {s : EqSq p p' p0 p1} {b b0 b1 b2 : B}.

    Definition constant {q : b = b0} {q' : b = b1} {q0 : b0 = b2} {q1 : b1 = b2} :
      EqSq q q' q0 q1 ≃ DepEqSq (λ _ ↦ B) s (Sig.lift_const q) (Sig.lift_const q')
        (Sig.lift_const q0) (Sig.lift_const q1).
    Proof.
      elim s using (@EqSq_rect A). intro a3. exact (id_equiv (EqSq q q' q0 q1)).
    Defined.

    Definition constant_lifts {q : Sig.lift (λ _ ↦ B) p b b0} {q' : Sig.lift (λ _ ↦ B) p' b b1}
      {q0 : Sig.lift (λ _ ↦ B) p0 b0 b2} {q1 : Sig.lift (λ _ ↦ B) p1 b1 b2} :
      EqSq (Sig.lift_const_inv q) (Sig.lift_const_inv q') (Sig.lift_const_inv q0) (Sig.lift_const_inv q1)
        ≃ DepEqSq (λ _ ↦ B) s q q' q0 q1.
    Proof.
      revert q q' q0 q1. elim s using (@EqSq_rect A). intros a3 q q' q0 q1.
      exact (id_equiv (EqSq q q' q0 q1)).
    Defined.
  End ConstantFamily.

  Definition of_vertical_eq {A} (B : A → Type) {a a0 : A} {p p' : a = a0} (α : p = p')
    {b : B a} {b0 : B a0} (q : Sig.lift B p b b0) (q' : Sig.lift B p' b b0) :
    Sig.lift (λ r ↦ Sig.lift B r b b0) α q q'
      ≃ DepEqSq B (EqSq.vertical_eq α) (refl b) q q' (refl b0).
  Proof.
    revert q q'. elim α using eq_rect. intro r.
    revert b b0. elim r using eq_rect. intros a1 b b0 q q'. exact EqSq.vertical_eq.
  Defined.

  Definition of_lift {A} {B : A → Type} (f g : ∏ a, B a) {a a0 : A}
    (p : a = a0) (q : f a = g a) (q0 : f a0 = g a0) :
    Sig.lift (λ a ↦ f a = g a) p q q0 ≃
      DepEqSq B (EqSq.horizontal_id p) q (apd f p) (apd g p) q0.
  Proof.
    revert q q0. elim p using eq_rect. intros a1 q q0. exact EqSq.horizontal_eq.
  Defined.

  Definition naturality {A} {B : A → Type} {f g : ∏ a, B a} (h : f ∼ g) {a a0 : A} (p : a = a0) :
    DepEqSq B (EqSq.horizontal_id p) (h a) (apd f p) (apd g p) (h a0) :=
    of_lift f g p (h a) (h a0) (apd h p).

  Definition transport_edges {A} {B : A → Type} {a a0 : A} {p : a = a0}
    {b b' : B a} {b0 b0' : B a0} (q : b = b') (q' : Sig.lift B p b b0)
    (q0 : Sig.lift B p b' b0') (q1 : b0 = b0') :
    DepEqSq B (EqSq.horizontal_id p) q q' q0 q1 ≃
      (transport (λ b ↦ Sig.lift B p b b0') q
        (transport (λ b0 ↦ Sig.lift B p b b0) q1 q') = q0).
  Proof.
    revert b b' b0 b0' q q' q0 q1. elim p using eq_rect. intros a1 b b' b0 b0' q q' q0 q1.
    revert q' q0. elim q using eq_rect. intro b1. elim q1 using eq_rect. intros b2 q' q0.
    exact EqSq.vertical_eq⁻¹%_equiv.
  Defined.

  Section Fillers.
    Context {A} {B : A → Type} {a a0 a1 a2 : A}
      {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2}
      (s : EqSq p p' p0 p1) {b : B a} {b0 : B a0} {b1 : B a1} {b2 : B a2}.

    Definition fill_left (q : Sig.lift B p b b0) (q0 : Sig.lift B p0 b0 b2) (q1 : Sig.lift B p1 b1 b2) :
      contr_pred (∑ q' : Sig.lift B p' b b1, DepEqSq B s q q' q0 q1).
    Proof.
      revert b b0 b1 b2 q q0 q1. elim s using (@EqSq_rect A).
      intro a3. exact (@EqSq.fill_left (B a3)).
    Defined.

    Definition fill_right (q : Sig.lift B p b b0) (q' : Sig.lift B p' b b1) (q1 : Sig.lift B p1 b1 b2) :
      contr_pred (∑ q0 : Sig.lift B p0 b0 b2, DepEqSq B s q q' q0 q1).
    Proof.
      revert b b0 b1 b2 q q' q1. elim s using (@EqSq_rect A).
      intro a3. exact (@EqSq.fill_right (B a3)).
    Defined.

    Definition fill_top (q' : Sig.lift B p' b b1) (q0 : Sig.lift B p0 b0 b2) (q1 : Sig.lift B p1 b1 b2) :
      contr_pred (∑ q : Sig.lift B p b b0, DepEqSq B s q q' q0 q1).
    Proof.
      revert b b0 b1 b2 q' q0 q1. elim s using (@EqSq_rect A).
      intro a3. exact (@EqSq.fill_top (B a3)).
    Defined.

    Definition fill_bottom (q : Sig.lift B p b b0) (q' : Sig.lift B p' b b1) (q0 : Sig.lift B p0 b0 b2) :
      contr_pred (∑ q1 : Sig.lift B p1 b1 b2, DepEqSq B s q q' q0 q1).
    Proof.
      revert b b0 b1 b2 q q' q0. elim s using (@EqSq_rect A).
      intro a3. exact (@EqSq.fill_bottom (B a3)).
    Defined.

    Definition translate_vertical (q : Sig.lift B p b b0) (q1 : Sig.lift B p1 b1 b2) :
      Sig.lift B p' b b1 ≃ Sig.lift B p0 b0 b2.
    Proof.
      revert b b0 b1 b2 q q1. elim s using (@EqSq_rect A).
      intros a3 b b0 b1 b2 q q1. exact (eq_translation_equiv q q1).
    Defined.
  End Fillers.

End DepEqSq.
