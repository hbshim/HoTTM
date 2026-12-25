From HoTTM.Mathematics.CellAttachment Require Export Approx.
From HoTTM.Foundation Require Export TypeSequence.

Definition homotopy_to {A B : Type} (g : A → B)
  (R : ∏ f : A → B, (f ∼ g) → Type) (r : R g (λ _ ↦ refl _))
  (f : A → B) (h : f ∼ g) : R f h.
Proof.
  refine '(transport (R f) (happly_funext f h) _).
  generalize (funext_equiv f g h). clear h.
  intro e. elim e using eq_cod_rect. exact r.
Defined.

Definition back_lift {Y : Type} (P : Y → Type) {x y : Y} (a : x = y)
  (p : y = y) (u : P x) (d : Sig.lift P (back a p) u u) :
  Sig.lift P p (transport P a u) (transport P a u).
Proof. revert p u d. elim a. intros t p u d. exact d. Defined.
Section Petals.
  Context {A Y : Type} (i : Bouquet A → Y) {b0 : Y} (a : b0 = i Bouquet.center).
  Definition based (x : A) := back a (ap i (Bouquet.petal x)).
  Context (P : Y → Type) (u : P b0) (d : ∏ x, Sig.lift P (based x) u u).
  Definition data (x : A) :=
    Equiv.inverse (lift_reindex_equiv i P (Bouquet.petal x))
      (back_lift P a (ap i (Bouquet.petal x)) u (d x)).
  Definition stage := @Bouquet.rect A (λ z ↦ P (i z)) (transport P a u) data.
  Definition stage_rule x : apd stage (Bouquet.petal x) = data x :=
    @Bouquet.rect_beta_petal A (λ z ↦ P (i z)) (transport P a u) data x.
End Petals.

Definition move_edges {D : Type} (Q : D → Type) {x y : D} (p : x = y)
  {a c : Q x} {b d : Q y} (l : a = c) (r : b = d) (w : Sig.lift Q p a b) : Sig.lift Q p c d.
Proof. destruct l. destruct r. exact w. Defined.

Definition move_away {D : Type} (Q : D → Type) (t : D) {u v : Q t} (r : u = v) :
  move_edges Q (refl t) (refl u) r (refl u) = r.
Proof. destruct r. exact (refl _). Defined.
Definition same_edge {D : Type} (Q : D → Type) (t : D) {u v : Q t} (l r : u = v) :
  move_edges Q (refl t) l r (refl u) = refl v → l = r.
Proof. revert r. elim l using eq_dom_rect. intros r h. exact (h⁻¹ · move_away Q t r)%_eq. Defined.
Definition pointwise {D : Type} {Q : D → Type} (f g : ∏ x, Q x)
  {x y : D} (p : x = y) (l : f x = g x) (r : f y = g y) :
  move_edges Q p l r (apd f p) = apd g p →
  Sig.lift (λ z ↦ f z = g z) p l r.
Proof. revert l r. elim p. intros t l r. exact (same_edge Q t l r). Defined.

From HoTTM.Mathematics.CellAttachment Require Export Disc.
Definition compose_lift {D Y Z : Type} (f : D → Y) (j : Y → Z) (P : Z → Type)
  {x y : D} (p : x = y) {q : f x = f y} (M : ap f p = q) (g : ∏ y, P (j y)) :
  Sig.lift (over P (g (f x)) (g (f y))) (ap_compose f j p · ap (ap j) M)%_eq
    (lift_reindex_equiv (j ∘ f) P p (apd (λ z ↦ g (f z)) p))
    (lift_reindex_equiv j P q (apd g q)).
Proof. elim M using eq_dom_rect. elim p. intro t. exact (refl _). Defined.
Definition unique_start {D : Type} (Q : D → Type) {x y : D} (e : x = y)
  {a a' : Q x} {b : Q y} (c : Sig.lift Q e a b) (c' : Sig.lift Q e a' b) : a = a'.
Proof. revert b c c'. elim e using eq_dom_rect. intros b c c'. exact (c · c'⁻¹)%_eq. Defined.

Definition stage_read {A Y : Type} (i : Bouquet A → Y) (P : Y → Type)
  (u : P (i Bouquet.center)) (d : ∏ x, Sig.lift P (based i (refl _) x) u u) (x : A) :
  lift_reindex_equiv i P (Bouquet.petal x)
    (apd (stage i (refl _) P u d) (Bouquet.petal x)) = d x :=
  (ap (lift_reindex_equiv i P (Bouquet.petal x)) (stage_rule i (refl _) P u d x) ·
    Equiv.counit (lift_reindex_equiv i P (Bouquet.petal x)) (d x))%_eq.

Definition lift_data {D T : Type} (L : D → T) (Q : D → Type) (R : T → Type)
  (d : ∏ x, Q x → R (L x)) {x y : D} (p : x = y) {q : L x = L y}
  (M : ap L p = q) {u : Q x} {v : Q y} (k : Sig.lift Q p u v) :
  Sig.lift R q (d x u) (d y v).
Proof.
  elim M using eq_dom_rect. revert u v k. elim p. intros t u v k. exact (ap (d t) k).
Defined.
