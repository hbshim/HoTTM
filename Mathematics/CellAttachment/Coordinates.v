(** A based section of a bouquet is determined by its lifted petals.
    This file proves the uniqueness needed to compare two adjacent stages,
    including the paths witnessing the prescribed values. *)
From HoTTM.Mathematics.CellAttachment Require Export Loop.

Section Coordinates.
  Context {A Y : Type} (j : Bouquet A → Y) (P : Y → Type).
  Local Notation O := (@Bouquet.center A).
  Local Notation B := (λ z ↦ P (j z)).
  Definition petals (v : P (j O)) := ∏ x : A, over P v v (ap j (Bouquet.petal x)).
  Definition unpack (F : ∏ z, B z) : ∑ v, petals v :=
    (F O, λ x ↦ lift_reindex_equiv j P (Bouquet.petal x) (apd F (Bouquet.petal x))).
  Definition pack (t : ∑ v, petals v) := stage j (refl _) P t.1 t.2.
  Definition coordinates : (∏ z, B z) ≃ (∑ v, petals v).
  Proof.
    equiv_from_qinv.
    refine '(@QuasiInvertibleMap.literal _ _
      {| map := unpack;
         inverse := pack;
         unit := _;
         counit := _ |}).
    - intro F. apply (funext_equiv F (pack (unpack F))).
      refine '(@Bouquet.rect A (λ z ↦ F z = pack (unpack F) z) (refl _) _).
      intro x. apply (pointwise F (pack (unpack F)) (Bouquet.petal x) (refl _) (refl _)).
      exact (Equiv.unit (lift_reindex_equiv j P (Bouquet.petal x)) (apd F (Bouquet.petal x)) ·
        (stage_rule j (refl _) P (F O) (unpack F).2 x)⁻¹)%_eq.
    - intros [v d]. apply (ap (Sig.pair v)).
      exact (funext_equiv _ _ (stage_read j P v d)).
  Defined.
End Coordinates.

Section Reading.
  Context {A Y : Type} (j : Bouquet A → Y) {b0 : Y} (a : b0 = j Bouquet.center)
    (P : Y → Type) (u : P b0).
  Local Notation B := (λ z ↦ P (j z)).
  Definition see (F : ∏ z, B z) (r : F Bouquet.center = transport P a u)
    (x : A) : over P u u (based j a x).
  Proof.
    revert u r. elim a using eq_cod_rect. intros v r.
    exact (transport (petals j P) r (unpack j P F).2 x).
  Defined.
  Definition mark (d : ∏ x, over P u u (based j a x)) (F : ∏ z, B z) :=
    ∑ r : F Bouquet.center = transport P a u, ∏ x, see F r x = d x.
End Reading.

Definition compare_marks {A Y : Type} (j : Bouquet A → Y) {b0 : Y}
  (a : b0 = j Bouquet.center) (P : Y → Type) (u : P b0)
  (d : ∏ x, over P u u (based j a x)) :
  ∏ t t' : ∑ F, mark j a P u d F, t = t'.
Proof.
  revert u d. elim a using eq_cod_rect. intros u d.
  pose (M := mark j (refl _) P u d).
  pose (W := λ F ↦ unpack j P F = (u,d)).
  assert (e : ∏ F, W F ≃ M F).
  { intro F. refine '(equiv_compose (sigma_eq_equiv (unpack j P F) (u,d)) _).
    refine '(sigma_fiber_equiv _). intro r.
    exact (equiv_inverse (funext_equiv (transport (petals j P) r (unpack j P F).2) d)). }
  pose (E := equiv_inverse (sigma_fiber_equiv e)).
  pose (C0 := contractible_fiber (coordinates j P) (u,d)).
  intros t t'. apply (equiv_injective E).
  exact ((C0.2 (E t))⁻¹ · C0.2 (E t'))%_eq.
Defined.

Definition mark_stage {A Y : Type} (j : Bouquet A → Y) {b0 : Y}
  (a : b0 = j Bouquet.center) (P : Y → Type) (u : P b0)
  (d : ∏ x, over P u u (based j a x)) :
  mark j a P u d (stage j a P u d).
Proof.
  revert u d. elim a using eq_cod_rect. intros u d.
  refine '(Sig.pair (refl _) _). exact (stage_read j P u d).
Defined.
Definition mark_zero {A Y : Type} (j : Bouquet A → Y) (P : Y → Type) (u : P (j Bouquet.center))
  (d : ∏ x, over P u u (based j (refl _) x)) : (mark_stage j (refl _) P u d).1 = refl u := refl _.


Section Local.
  Context {A Y : Type} (j : Bouquet A → Y) {b0 : Y} (a : b0 = j Bouquet.center)
    (P : Y → Type) (s : ∏ y, P y).
  Local Notation F := (λ z ↦ s (j z)).
  Definition align (x : A) :
    apd s (based j a x) = see j a P (s b0) F (apd s a)⁻¹%_eq x.
  Proof.
    elim a using eq_cod_rect. exact (@apd_reindex_inv _ _ j P _ _ (Bouquet.petal x) s).
  Defined.
  Context (d : ∏ x, over P (s b0) (s b0) (based j a x))
    (l : mark j a P (s b0) d F).
  Definition radial_eq := (apd s a)⁻¹%_eq = l.1.
  Definition observed (r : radial_eq) (x : A) : apd s (based j a x) = d x :=
    (align x · ap (λ t ↦ see j a P (s b0) F t x) r · l.2 x)%_eq.
End Local.

Definition cancel_mark {B : Type} {M : B → Type} {F : B} {l r : M F}
  (p : (F,l) = (F,r)) (w : ap Sig.pr1 p = refl F) : l = r.
Proof.
  pose (q := λ (v : ∑ t, M t) (p : (F,l) = v) ↦ Sig.lift M (ap Sig.pr1 p) l v.2).
  assert (h : ∏ v p, q v p).
  { intros v t. elim t using eq_dom_rect. exact (refl _). }
  exact (transport (λ e ↦ Sig.lift M e l r) w (h _ p)).
Defined.

Definition beta_square {T : Type} {x y : T} (R : T → Type) (L : ∏ t, R t)
  (e : x = y) {u : R x} {v : R y} (c : Sig.lift R e u v)
  (l : L x = u) (r : L y = v) :=
  move_edges R e l r (apd L e) = c.

Definition read_square {T : Type} {x y : T} (R : T → Type) (L : ∏ t, R t)
  (e : x = y) {u z : R x} {v w : R y} (c : Sig.lift R e u v)
  (t : Sig.lift R e z w) (p : L x = z) (q : L y = w)
  (h : beta_square R L e t p q) (r : w = v) :
  beta_square R L e c (p · unique_start R e
    (transport (λ v ↦ Sig.lift R e z v) r t) c)%_eq (q · r)%_eq.
Proof.
  revert u v c r. unfold beta_square in h. elim h using eq_dom_rect.
  clear t h. revert z w p q. elim e. intros a z w p q.
  elim p using eq_dom_rect. elim q using eq_dom_rect.
  intros u v c r. revert c. elim r using eq_dom_rect. intro c. change (u = L a) in c.
  elim c using eq_cod_rect. exact (refl _).
Defined.

Definition comp_square {D Y Z : Type} (f : D → Y) (j : Y → Z) (P : Z → Type)
  {x y : D} (p : x = y) {q : f x = f y} (M : ap f p = q) (s : ∏ z, P z) :
  beta_square (over P (s (j (f x))) (s (j (f y)))) (λ a ↦ apd s a)
    (ap_compose f j p · ap (ap j) M)%_eq
    (compose_lift f j P p M (λ y ↦ s (j y)))
    (@apd_reindex_inv _ _ (j ∘ f) P _ _ p s)
    (@apd_reindex_inv _ _ j P _ _ q s).
Proof. elim M using eq_dom_rect. elim p. intro t. exact (refl _). Defined.

Definition pad_square {T : Type} {x y : T} (R : T → Type) (L : ∏ t, R t)
  (e : x = y) {u : R x} {v : R y} (c : Sig.lift R e u v)
  (l : L x = u) (r : L y = v) (w : beta_square R L e c l r) :
  beta_square R L e c (l · refl u)%_eq (r · refl v)%_eq.
Proof. rewrite <- (Eq.counit l). rewrite <- (Eq.counit r). exact w. Defined.

Section Restrict.
  Context {A B Y : Type} (f : A → B) (j : Bouquet B → Y).
  Local Notation i := (j ∘ send f).
  Local Notation b0 := (j Bouquet.center).
  Definition link (x : A) :=
    (ap_compose (send f) j (Bouquet.petal x) · ap (ap j) (send_petal f x))%_eq.
  Context (P : Y → Type).
  Definition link_lift (G : ∏ z, P (j z)) {u : P b0} (r : G Bouquet.center = u) (x : A) :
    Sig.lift (over P u u) (link x)
      (see i (refl _) P u (λ z ↦ G (send f z)) r x) (see j (refl _) P u G r (f x)).
  Proof.
    elim r using eq_dom_rect. exact (compose_lift (send f) j P (Bouquet.petal x) (send_petal f x) G).
  Defined.
  Definition related (s : ∏ y, P y) {r : s b0 = s b0} (α : refl (s b0) = r) (x : A) :
    beta_square (over P (s b0) (s b0)) (λ p ↦ apd s p) (link x)
      (link_lift (λ z ↦ s (j z)) r x)
      (align i (refl _) P s x · ap (λ t ↦ see i (refl _) P (s b0) (λ z ↦ s (i z)) t x) α)%_eq
      (align j (refl _) P s (f x) · ap (λ t ↦ see j (refl _) P (s b0) (λ z ↦ s (j z)) t (f x)) α)%_eq.
  Proof.
    elim α using eq_dom_rect.
    exact (pad_square _ _ _ _ _ _ (comp_square (send f) j P (Bouquet.petal x) (send_petal f x) s)).
  Defined.
  Definition restrict {u : P b0} (d : ∏ x, over P u u (based i (refl _) x))
    (d' : ∏ y, over P u u (based j (refl _) y))
    (c : ∏ x, Sig.lift (over P u u) (link x) (d x) (d' (f x)))
    (G : ∏ z, P (j z)) (r : mark j (refl _) P u d' G) :
    mark i (refl _) P u d (λ z ↦ G (send f z)).
  Proof.
    refine '(Sig.pair r.1 _). intro x.
    exact (unique_start (over P u u) (link x)
      (transport (λ v ↦ Sig.lift (over P u u) (link x) _ v) (r.2 (f x)) (link_lift G r.1 x)) (c x)).
  Defined.
End Restrict.
