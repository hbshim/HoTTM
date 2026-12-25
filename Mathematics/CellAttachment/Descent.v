(** Descend the actual loop computation witnesses across the colimit. *)
From HoTTM.Mathematics.CellAttachment Require Export Coordinates.
Section Compare.
  Context {A B Y : Type} (f : A → B) (j : Bouquet B → Y)
    (i : Bouquet A → Y) (h : i ∼ (j ∘ send f)) (b0 : Y)
    (a : b0 = i Bouquet.center).
  Local Notation a' := ((a · h Bouquet.center)%_eq).
  Definition Link := ∏ x, based i a x = based j a' (f x).
  Definition Crossing (e : Link) (P : Y → Type) :=
    ∏ (u : P b0) (d : ∏ x, over P u u (based i a x))
      (d' : ∏ y, over P u u (based j a' y))
      (c : ∏ x, Sig.lift (over P u u) (e x) (d x) (d' (f x)))
      (F : ∏ z, P (i z)) (G : ∏ z, P (j z))
      (l : mark i a P u d F) (r : mark j a' P u d' G),
      ∏ z, Sig.lift P (h z) (F z) (G (send f z)).
  Definition Agreement (e : Link) (P : Y → Type) (k : Crossing e P) :=
    ∏ (s : ∏ y, P y) (d : ∏ x, over P (s b0) (s b0) (based i a x))
      (d' : ∏ y, over P (s b0) (s b0) (based j a' y))
      (c : ∏ x, Sig.lift (over P (s b0) (s b0)) (e x) (d x) (d' (f x)))
      (l : mark i a P (s b0) d (λ z ↦ s (i z)))
      (r : mark j a' P (s b0) d' (λ z ↦ s (j z))),
      (∏ z, apd s (h z) = k (s b0) d d' c (λ w ↦ s (i w)) (λ w ↦ s (j w)) l r z) →
      ∏ α : radial_eq i a P s d l,
      ∑ β : radial_eq j a' P s d' r,
        ∏ x, beta_square (over P (s b0) (s b0)) (λ p ↦ apd s p) (e x) (c x)
          (observed i a P s d l α x) (observed j a' P s d' r β (f x)).
End Compare.

Definition reflect_mark {B : Type} {R : B → Type} {M : (∏ z, R z) → Type}
  {F : ∏ z, R z} {l r : M F} (p : (F,l) = (F,r))
  (w : ∏ z, refl (F z) = happly (ap Sig.pr1 p) z) : l = r.
Proof.
  apply (cancel_mark p). apply (equiv_injective (equiv_inverse (funext_equiv F F))).
  exact (funext_equiv _ _ (λ z ↦ (w z)⁻¹%_eq)).
Defined.

Section Connect.
  Context {A B Y : Type} (f : A → B) (j : Bouquet B → Y).
  Definition frame_data (i : Bouquet A → Y) (h : i ∼ (j ∘ send f)) :=
    ∏ (b0 : Y) (a : b0 = i Bouquet.center),
    ∑ e : Link f j i h b0 a, ∏ P, ∑ k : Crossing f j i h b0 a e P, Agreement f j i h b0 a e P k.
  Definition connect : ∏ i h, frame_data i h.
  Proof.
    apply (homotopy_to (j ∘ send f) frame_data).
    intros b0 a. elim a using eq_cod_rect.
    refine '(Sig.pair (link f j) _). intro P.
    pose (i := j ∘ send f).
    pose (path := λ u d d' c F G l r ↦
      compare_marks i (refl _) P u d (F,l) ((λ z ↦ G (send f z)),restrict f j P d d' c G r)).
    refine '(Sig.pair (λ u d d' c F G l r ↦ happly (ap Sig.pr1 (path u d d' c F G l r))) _).
    intros s d d' c l r w.
    pose (p := path _ d d' c (λ z ↦ s (i z)) (λ z ↦ s (j z)) l r).
    pose (m := reflect_mark p w).
    generalize m. clear m w p. intro m. elim m using eq_cod_rect.
    intro α. refine '(Sig.pair α _). intro x.
    exact (read_square _ _ _ (c x) _ _ _ (related f j P s α x) (r.2 (f x))).
  Defined.
End Connect.

Definition follow {D T : Type} (L : D → T) (Q : D → Type) (R : T → Type)
  (d : ∏ x, Q x → R (L x)) (s : ∏ x, Q x) (H : ∏ t, R t)
  {x y : D} (p : x = y) {q : L x = L y} (M : ap L p = q)
  {k : Sig.lift Q p (s x) (s y)} (K : apd s p = k)
  (l : H (L x) = d x (s x)) (r : H (L y) = d y (s y)) :
  beta_square R H q (lift_data L Q R d p M k) l r →
  Sig.lift (λ z ↦ H (L z) = d z (s z)) p l r.
Proof.
  elim K using eq_dom_rect. elim M using eq_dom_rect.
  revert l r. elim p. intros t l r. exact (same_edge R (L t) l r).
Defined.

(** A petal now has both an external label and a recursive input.
    The same comparison of marked sections handles every transition. *)
Section Labelled.
Context (L : Type).
Local Notation S := Nat.succ.
Local Notation O := Nat.zero.
Fixpoint X (n : Nat) : Type :=
  match n with
  | Nat.zero => Zero
  | Nat.succ k => Bouquet (L × X k)
  end.
Definition step : ∏ n, X n → X (S n) :=
  Nat.Nat_rect (λ n ↦ X n → X (S n))
    (Zero_rect (λ _ ↦ X (S O))) (λ _ f ↦ send (λ z ↦ (z.1, f z.2))).
Definition C := TypeSequence.colimit X step.
Local Notation i := (@TypeSequence.incl X step).
Local Notation g := (@TypeSequence.cocone X step).
Definition b : C := i (S O) Bouquet.center.
Definition anchor : ∏ n, b = i (S n) Bouquet.center :=
  Nat.Nat_rect (λ n ↦ b = i (S n) Bouquet.center)
    (refl b) (λ n a ↦ (a · g (S n) Bouquet.center)%_eq).

Definition turns n := based (i (S n)) (anchor n).
Definition layer (P : C → Type) n := ∏ x : X n, P (i n x).
Definition frame n := connect (λ z : L × X n ↦ (z.1, step n z.2)) (i (S (S n))) (i (S n)) (g (S n)) b (anchor n).
Definition coherent n := (frame n).1.
Definition turn (l : L) : C → (b = b) := @TypeSequence.rec X step _
  (λ n x ↦ turns n (l,x)) (λ n x ↦ coherent n (l,x)).
Definition turn_incl l n x : turn l (i n x) = turns n (l,x) := refl _.
Definition turn_cocone l n x : ap (turn l) (g n x) = coherent n (l,x) :=
  TypeSequence.rec_beta_cocone X step _ (λ n x ↦ turns n (l,x)) (λ n x ↦ coherent n (l,x)) n x.

Section Recursive.
  Context (P : C → Type) (u : P b)
    (d : ∏ (l : L) (x : C), P x → Sig.lift P (turn l x) u u).
  Definition methods n (s : layer P n) (z : L × X n) : over P u u (turns n z).
  Proof. destruct z as [l x]. exact (d l (i n x) (s x)). Defined.
  Definition stages : ∏ n, layer P n :=
    Nat.Nat_rect (layer P) (Zero_rect (λ x ↦ P (i O x)))
      (λ n s ↦ stage (i (S n)) (anchor n) P u (methods n s)).
  Definition ops n := methods n (stages n).
  Definition marked n := mark_stage (i (S n)) (anchor n) P u (ops n).
  Definition transition n (x : X n) :=
    Sig.lift P (g n x) (stages n x) (stages (S n) (step n x)).
  Definition compat n (t : ∏ x, transition n x) (z : L × X n) :
    Sig.lift (over P u u) (coherent n z) (ops n z) (ops (S n) (z.1, step n z.2)).
  Proof.
    destruct z as [l x].
    exact (lift_data (turn l) P (over P u u) (d l) (g n x) (turn_cocone l n x) (t x)).
  Defined.
  Definition advance n (t : ∏ x, transition n x) :=
    ((frame n).2 P).1 u (ops n) (ops (S n)) (compat n t)
      (stages (S n)) (stages (S (S n))) (marked n) (marked (S n)).
  Definition glue : ∏ n x, transition n x :=
    Nat.Nat_rect (λ n ↦ ∏ x, transition n x) (Zero_rect (transition O)) advance.
  Definition section : ∏ z, P z := @TypeSequence.rect X step P stages glue.
  Definition beta_b : section b = u := refl _.
  Definition radial n := radial_eq (i (S n)) (anchor n) P section (ops n) (marked n).
  Definition squares n :=
    ((frame n).2 P).2 section (ops n) (ops (S n)) (compat n (glue n)) (marked n) (marked (S n))
      (TypeSequence.rect_beta_cocone X step P stages glue (S n)).
  Definition spokes : ∏ n, radial n :=
    Nat.Nat_rect radial (refl _) (λ n α ↦ (squares n α).1).
  Definition beta_incl n := observed (i (S n)) (anchor n) P section (ops n) (marked n) (spokes n).
  Section AtLabel.
    Context (l : L).
    Definition Rule x := apd section (turn l x) = d l x (section x).
    Definition at_stage n (x : X n) := beta_incl n (l,x).
    Definition overlap n (x : X n) :
      Sig.lift Rule (g n x) (at_stage n x) (at_stage (S n) (step n x)) :=
      follow (turn l) P (over P u u) (d l) section (λ p ↦ apd section p) (g n x) (turn_cocone l n x)
        (TypeSequence.rect_beta_cocone X step P stages glue n x)
        (at_stage n x) (at_stage (S n) (step n x)) ((squares n (spokes n)).2 (l,x)).
    Definition beta_turn : ∏ x : C, apd section (turn l x) = d l x (section x) :=
      @TypeSequence.rect X step Rule at_stage overlap.
  End AtLabel.
End Recursive.

Section Recursion.
  Context (Y : Type) (u : Y) (d : L → C → Y → u = u).
  Definition lifted l x v := (transportconst (turn l x) u · d l x v)%_eq.
  Definition run := section (λ _ ↦ Y) u lifted.
  Definition beta_run l x : ap run (turn l x) = d l x (run x).
  Proof.
    apply (Eq.lcancel (transportconst (turn l x) u)).
    lhs (apd run (turn l x)).
    - inverse. exact (lower_beta run (turn l x)).
    - exact (beta_turn (λ _ ↦ Y) u lifted l x).
  Defined.
End Recursion.
End Labelled.

(** Suppress the unique label for an unlabelled recursive loop. *)
Definition unlabelled := C One.
Definition root := b One.
Definition loop := turn One One.pt.
Section Single.
  Context (P : unlabelled → Type) (u : P root)
    (d : ∏ x, P x → Sig.lift P (loop x) u u).
  Definition petals := One.One_rect (λ l ↦ ∏ x, P x → Sig.lift P (turn One l x) u u) d.
  Definition simple := section One P u petals.
  Definition simple_beta x : apd simple (loop x) = d x (simple x) :=
    beta_turn One P u petals One.pt x.
End Single.
Section SimpleMap.
  Context (Y : Type) (u : Y) (d : unlabelled → Y → u = u).
  Definition map := run One Y u (λ _ ↦ d).
  Definition map_beta x : ap map (loop x) = d x (map x) :=
    beta_run One Y u (λ _ ↦ d) One.pt x.
End SimpleMap.
