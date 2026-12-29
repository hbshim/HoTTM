From HoTTM.Mathematics.CellAttachment Require Import Alignment Batch.

(** A displayed equivalence remains an equivalence on paths even
    when their two endpoints have to be identified separately. *)
Section Frame.
  Context {X Y : Type} (J : X → Y) (A : X → Type) (B : Y → Type)
    (m : ∏ x, A x ≃ B (J x)) {x y : X}
    {u v : Y} (F : J x = u) (G : J y = v)
    {s : A x} {t : A y} {d : B u} {e : B v}
    (l : transport B F (m x s) = d) (r : transport B G (m y t) = e).
  Definition reframe (c : x = y) :
    Sig.lift A c s t ≃ Sig.lift B (move (@eq _) F G (ap J c)) d e.
  Proof.
    destruct l using eq_dom_rect. destruct r using eq_dom_rect.
    destruct F using eq_dom_rect. destruct G using eq_dom_rect.
    clear F G l r u v d e. revert t. elim c using eq_dom_rect. intro t.
    exact (equiv_ap_equiv (m x) s t).
  Defined.
End Frame.

Section Edges.
  Context {Y : Type} (B : Y → Type) {x y u v : Y}
    (F : x = u) (G : y = v) {s : B x} {t : B y} {d : B u} {e : B v}
    (l : transport B F s = d) (r : transport B G t = e).
  Definition align (a : x = y) :
    Sig.lift B a s t ≃ Sig.lift B (move (@eq _) F G a) d e.
  Proof.
    destruct l using eq_dom_rect. destruct r using eq_dom_rect.
    destruct F using eq_dom_rect. destruct G using eq_dom_rect.
    exact (id_equiv _).
  Defined.
End Edges.

Section Action.
  Context {X Y : Type} (J : X → Y) (A : X → Type) (B : Y → Type)
    (m : ∏ x, A x ≃ B (J x)) {x y : X}
    {u v : Y} (F : J x = u) (G : J y = v)
    {s : A x} {t : A y} {d : B u} {e : B v}
    (l : transport B F (m x s) = d) (r : transport B G (m y t) = e)
    (f : ∏ x, A x) (p : f x = s) (q : f y = t).
  Local Notation h := (λ a ↦ m a (f a)).
  Local Notation L := ((ap (λ z ↦ transport B F (m x z)) p · l)%_eq).
  Local Notation R := ((ap (λ z ↦ transport B G (m y z)) q · r)%_eq).
  Definition compare_action (c : x = y) :
    align B F G L R (ap J c) (lift_reindex_equiv J B c (apd h c)) =
    reframe J A B m F G l r c (corrected_action f p q c).
  Proof.
    destruct l using eq_dom_rect. destruct r using eq_dom_rect.
    destruct F using eq_dom_rect. destruct G using eq_dom_rect.
    clear F G l r u v d e.
    destruct p using eq_dom_rect. destruct q using eq_dom_rect.
    elim c using eq_dom_rect. exact (refl _).
  Defined.
  Local Notation a := (λ c : x = y ↦ move (@eq _) F G (ap J c)).
  Local Notation b := (λ c : x = y ↦ lift_reindex_equiv J B c (apd h c)).
  Local Notation k := (λ c : x = y ↦ reframe J A B m F G l r c).
  Definition read_face {c : x = y} {i : Sig.lift B (a c) d e}
    (w : corrected_action f p q c = Equiv.inverse (k c) i) :
    align B F G L R (ap J c) (b c) = i :=
    (compare_action c · ap (k c) w · Equiv.counit (k c) i)%_eq.
  Definition top {c c' : x = y} {i : Sig.lift B (a c) d e} {j : Sig.lift B (a c') d e}
    (w : corrected_action f p q c = Equiv.inverse (k c) i)
    (z : corrected_action f p q c' = Equiv.inverse (k c') j)
    (gamma : ap J c = ap J c') :
    Sig.lift (over B (h x) (h y)) gamma (b c) (b c') ≃
    Sig.lift (over B d e) (ap (move (@eq _) F G) gamma) i j :=
    reframe (move (@eq _) F G) (over B (h x) (h y)) (over B d e)
      (align B F G L R) (refl _) (refl _) (read_face w) (read_face z) gamma.
End Action.

(** Reindexing commutes with the two word operations. Here the inputs
    are arbitrary displayed edges, before a section has been constructed. *)
Section Words.
  Context {X Y : Type} (J : X → Y) (P : Y → Type) {x y z : X}
    {p : x = y} {q : y = z} {a : J x = J y} {b : J y = J z}
    (F : ap J p = a) (G : ap J q = b)
    {u : P (J x)} {v : P (J y)} {w : P (J z)}.
  Local Notation Q := (λ t ↦ P (J t)).
  Context {s : over Q u v p} {t : over Q v w q}
    {d : over P u v a} {e : over P v w b}
    (l : transport (over P u v) F (lift_reindex_equiv J P p s) = d)
    (r : transport (over P v w) G (lift_reindex_equiv J P q t) = e).
  Definition multiply :
    transport (over P u w) (times J F G)
      (lift_reindex_equiv J P (p · q)%_eq (Sig.lift_concat s t)) = Sig.lift_concat d e.
  Proof.
    destruct l using eq_dom_rect. destruct r using eq_dom_rect.
    destruct F using eq_dom_rect. destruct G using eq_dom_rect.
    clear l r F G d e a b. revert v s z q w t.
    elim p using eq_dom_rect. intros v s z q w t. revert w t.
    elim q using eq_dom_rect. intros w t. exact (refl _).
  Defined.
  Definition invert :
    transport (over P v u) (negative J F)
      (lift_reindex_equiv J P p⁻¹%_eq (Sig.lift_inv s)) = Sig.lift_inv d.
  Proof.
    destruct l using eq_dom_rect. destruct F using eq_dom_rect.
    clear l F d a r G e t w b q z. revert v s.
    elim p using eq_dom_rect. intros v s. exact (refl _).
  Defined.
End Words.

Section Constants.
  Context {X T : Type} {x y : X} (a : x = y) {u v : T}.
  Definition constant : (u = v) ≃ Sig.lift (λ _ : X ↦ T) a u v.
  Proof. elim a. intro z. exact (id_equiv _). Defined.
End Constants.

Section ConstantWords.
  Context {X T : Type} {x y z : X} {a : x = y} {b : y = z} {u v w : T}
    {p : u = v} {q : v = w} {s : Sig.lift (λ _ : X ↦ T) a u v}
    {t : Sig.lift (λ _ : X ↦ T) b v w} (l : constant a p = s) (r : constant b q = t).
  Definition constant_multiply :
    constant (a · b)%_eq (p · q)%_eq = Sig.lift_concat s t.
  Proof.
    destruct l using eq_dom_rect. destruct r using eq_dom_rect.
    clear s t l r. revert z b. elim a. intros i z b. elim b. intro j. exact (refl _).
  Defined.
  Definition constant_invert :
    constant a⁻¹%_eq p⁻¹%_eq = Sig.lift_inv s.
  Proof.
    destruct l using eq_dom_rect. clear s l r t b z. elim a. intro i. exact (refl _).
  Defined.
End ConstantWords.

Section Read.
  Context {U T : Type} (A : U → Type) (n : ∏ x, T ≃ A x)
    {x y : U} {p q : T} {u : A x} {v : A y} (l : n x p = u) (r : n y q = v).
  Definition constant_face (c : x = y) : (p = q) ≃ Sig.lift A c u v.
  Proof.
    destruct l using eq_dom_rect. destruct r using eq_dom_rect.
    exact (constant_change A n c p q).
  Defined.
End Read.
Definition forget {X Y : Type} (e : X ≃ Y) {u : X} {y : Y} (a : y = e u) :
  Equiv.inverse e y = u :=
  (ap (Equiv.inverse e) a · (Equiv.unit e u)⁻¹)%_eq.
Definition restored {Y T : Type} (g : Y → T) {x y : Y} {a : x = y} {d : g x = g y}
  (l : apd (B:=λ _ ↦ T) g a = constant a d) : ap g a = d.
Proof.
  revert d l. elim a. intros t d l. exact l.
Defined.
