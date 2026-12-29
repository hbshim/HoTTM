(** Compare lanes over different base paths. Put the second lane over the
    first base path in the presentation and transport it out along the
    specified base equality. The eliminator moves the methods in the
    opposite direction, retaining the comparison of these methods. *)
From HoTTM.Mathematics.CellAttachment Require Import Indexed Disc.

Definition edge_over {I : Type} (F : I → Type) {i j : I} (x : F i) (y : F j) (r : i = j) :=
  transport F r x = y.

Definition reindex {A : Type} {F : A → Type} (P : ∏ a, F a → Type)
  {r s : A} (e : r = s) {x : F r} (d : P r x) : P s (transport F e x).
Proof. revert x d. elim e. intros a x d. exact d. Defined.

Section Routes.
  Context (I V K H : Type) (lo hi : H → K) (idx : V → I)
    (a b : V) (r : idx a = idx b).
  Local Notation J := (idx a = idx b).
  Definition labels (_ : One) := Two × K.
  Definition faces (_ : One) := H.
  Definition left (_ : One) (m : H) : Two × K := (Two.zero, lo m).
  Definition right (_ : One) (m : H) : Two × K := (Two.one, hi m).
  Definition src (_ : One) := a.
  Definition dst (_ : One) := b.
  Definition base (_ : One) := r.
  Local Notation single := One.pt.
  Definition F := Indexed.G labels faces left right idx src dst base.
  Definition pt := Indexed.vertex labels faces left right idx src dst base.
  Definition E := edge_over F (pt a) (pt b).
  Definition pair := Indexed.edge labels faces left right idx src dst base single.
  Definition first (k : K) := pair (Two.zero,k).
  Definition other (k : K) := pair (Two.one,k).
  Definition strip := Indexed.panel labels faces left right idx src dst base single.
  Definition second (s : J) (e : r = s) (k : K) : E s := transport E e (other k).
  Definition film (s : J) (e : r = s) (m : H) :
    transport E e (first (lo m)) = second s e (hi m).
  Proof. elim e using eq_dom_rect. exact (strip m). Defined.

  Section Dependent.
    Context (P : ∏ i, F i → Type) (u : ∏ v, P (idx v) (pt v)).
    Definition R (t : J) : E t → Type :=
      over (P (idx b)) (Indexed.carry labels faces left right idx src dst base P a (u a) t) (u b).
    Context (d : ∏ k, R r (first k)).
    Definition canonical := ∑ l : ∏ k, R r (other k),
      ∏ m, Sig.lift (R r) (strip m) (d (lo m)) (l (hi m)).
    Definition convert (s : J) (e : r = s) (l : ∏ k, R s (second s e k))
      (w : ∏ m, Sig.lift (R s) (film s e m) (reindex R e (d (lo m))) (l (hi m))) : canonical.
    Proof.
      revert l w. elim e using eq_dom_rect. intros l w. exact (l,w).
    Defined.
    Section Algebras.
    Context (s : J) (e : r = s) (l : ∏ k, R s (second s e k))
      (w : ∏ m, Sig.lift (R s) (film s e m) (reindex R e (d (lo m))) (l (hi m))).
    Definition choose (z : Two × K) : R r (pair z).
    Proof. destruct z as [t k].
      exact (Two.Two_rect (λ q ↦ R r (pair (q,k))) (d k) ((convert s e l w).1 k) t).
    Defined.
    Definition line := Indexed.edge labels faces left right idx src dst base.
    Definition sheet := Indexed.panel labels faces left right idx src dst base.
    Definition clauses := One.One_rect (λ t ↦ ∏ k, R r (line t k)) choose.
    Definition panels := One.One_rect (λ t ↦ ∏ m, Sig.lift (R r) (sheet t m)
      (clauses t (left t m)) (clauses t (right t m))) (convert s e l w).2.
    Definition section := Indexed.panel_rect labels faces left right idx src dst base P u clauses panels.
    Definition beta_pt v : section (idx v) (pt v) = u v := refl _.
    Definition observe (t : J) (z : E t) : R t z :=
      Indexed.action labels faces left right idx src dst base P section a t z.
    Definition beta_first k : observe r (first k) = d k :=
      Indexed.beta_lane labels faces left right idx src dst base P u clauses panels single (Two.zero,k).
    End Algebras.
    Definition beta_second (s : J) (e : r = s) (l : ∏ k, R s (second s e k))
      (w : ∏ m, Sig.lift (R s) (film s e m) (reindex R e (d (lo m))) (l (hi m))) k :
      observe s e l w s (second s e k) = l k.
    Proof.
      revert l w. elim e using eq_dom_rect. intros l w.
      exact (Indexed.beta_lane labels faces left right idx src dst base P u
        (clauses r (refl r) l w) (panels r (refl r) l w) single (Two.one,k)).
    Defined.

    Definition follow {A : Type} (S : A → Type) (Q : ∏ a, S a → Type)
      (Z : ∏ a x, Q a x) {t t' : A} (p : t = t') {x : S t} {v : Q t x} (h : Z t x = v) :
      Z t' (transport S p x) = reindex Q p v.
    Proof. revert x v h. elim p. intros c x v h. exact h. Defined.

    Definition image (s : J) (e : r = s) (l : ∏ k, R s (second s e k))
      (w : ∏ m, Sig.lift (R s) (film s e m) (reindex R e (d (lo m))) (l (hi m))) m :=
      move (Sig.lift (R s) (film s e m))
        (follow E R (observe s e l w) e (beta_first s e l w (lo m)))
        (beta_second s e l w (hi m)) (apd (observe s e l w s) (film s e m)).
    Definition beta_film (s : J) (e : r = s) (l : ∏ k, R s (second s e k))
      (w : ∏ m, Sig.lift (R s) (film s e m) (reindex R e (d (lo m))) (l (hi m))) m :
      image s e l w m = w m.
    Proof.
      revert l w. elim e using eq_dom_rect. intros l w.
      exact (Indexed.beta_panel labels faces left right idx src dst base P u
        (clauses r (refl r) l w) (panels r (refl r) l w) single m).
    Defined.
  End Dependent.

  Section Ordinary.
    Context (Y : Type) (f : V → Y) (p q : K → f a = f b) (h : ∏ m, p (lo m) = q (hi m)).
    Definition lanes (_ : One) (z : Two × K) :=
      Two.Two_rect (λ _ ↦ f a = f b) (p z.2) (q z.2) z.1.
    Definition cells (_ : One) := h.
    Definition run := Indexed.panel_rec labels faces left right idx src dst base Y f lanes cells.
    Definition at_pt v : run (idx v) (pt v) = f v := refl _.
    Definition read (t : J) (z : E t) :=
      Equiv.inverse (Indexed.plain labels faces left right idx src dst base Y f a t z (f b))
        (Indexed.action labels faces left right idx src dst base (λ _ _ ↦ Y) run a t z).
    Definition rec_first k : read r (first k) = p k :=
      Indexed.rec_lane labels faces left right idx src dst base Y f lanes cells single (Two.zero,k).
    Definition rec_second (s : J) (e : r = s) k : read s (second s e k) = q k.
    Proof.
      elim e using eq_dom_rect.
      exact (Indexed.rec_lane labels faces left right idx src dst base Y f lanes cells single (Two.one,k)).
    Defined.
    Definition rec_moved (s : J) (e : r = s) k : read s (transport E e (first k)) = p k.
    Proof. elim e using eq_dom_rect. exact (rec_first k). Defined.
    Definition rec_image (s : J) (e : r = s) m :=
      move (@eq _) (rec_moved s e (lo m)) (rec_second s e (hi m))
        (ap (read s) (film s e m)).
    Definition rec_film (s : J) (e : r = s) m : rec_image s e m = h m.
    Proof.
      elim e using eq_dom_rect.
      exact (Indexed.rec_panel labels faces left right idx src dst base Y f lanes cells single m).
    Defined.
  End Ordinary.
End Routes.

(** A comparison at the first label determines the comparison at the
    second. The two laws below change the face and its displayed method
    together, also when the new and old base paths are only identified. *)
Section Substitution.
  Context {A B : Type} (f : B → A) (U : A → Type) (T : B → Type)
    (g : ∏ b, T b ≃ U (f b)) (P : ∏ a, U a → Type).
  Definition pulled b x := P (f b) (g b x).
  Definition leg {b a} (h : f b = a) (x : U a) : T b :=
    Equiv.inverse (g b) (transport U h⁻¹%_eq x).
  Definition method {b a} (h : f b = a) {x : U a} (u : P a x) : pulled b (leg h x).
  Proof.
    revert x u. elim h using eq_dom_rect. intros x u.
    exact (transport (P (f b)) (Equiv.counit (g b) x)⁻¹%_eq u).
  Defined.
  Context {i j : B} {r s : A} (p : i = j) (h : f i = r) (e : r = s).
  Definition comparison := ((ap f p)⁻¹ · h · e)%_eq.
End Substitution.

Section Faces.
  Context {A B : Type} (f : B → A) (U : A → Type) (T : B → Type)
    (g : ∏ b, T b ≃ U (f b)).
  Local Notation L := (leg f U T g).
  Definition face {i j : B} {r s : A} (p : i = j) (h : f i = r) (e : r = s)
    {x : U r} {y : U s} (c : transport U e x = y) :
    transport T p (L h x) = L (comparison f p h e) y.
  Proof.
    revert y c. elim e using eq_dom_rect.
    revert x. elim h using eq_dom_rect.
    elim p. intros b x y c. elim c using eq_dom_rect. exact (refl _).
  Defined.
End Faces.

Definition displayed {A B : Type} (f : B → A) (U : A → Type) (T : B → Type)
  (g : ∏ b, T b ≃ U (f b)) (P : ∏ a, U a → Type)
  {i j : B} {r s : A} (p : i = j) (h : f i = r) (e : r = s)
  {x : U r} {y : U s} (c : transport U e x = y)
  {u : P r x} {v : P s y} (w : Sig.lift (P s) c (reindex P e u) v) :
  Sig.lift (pulled f U T g P j) (face f U T g p h e c)
    (reindex (pulled f U T g P) p (method f U T g P h u))
    (method f U T g P (comparison f p h e) v).
Proof.
  revert y c u v w. elim e using eq_dom_rect.
  revert x. elim h using eq_dom_rect.
  elim p. intros b x y c. elim c using eq_dom_rect.
  intros u v w. exact (ap (@method A B f U T g P b _ (refl _) x) w).
Defined.

Definition change_base {I J : Type} (F : I → Type) (σ : J → I) {x y : J} {a b : I}
  (l : σ x = a) (t : σ y = b) (u : F a) (v : F b) (p : x = y) :
  edge_over (λ j ↦ F (σ j)) (transport F l⁻¹%_eq u) (transport F t⁻¹%_eq v) p ≃
    edge_over F u v (l⁻¹ · ap σ p · t)%_eq.
Proof.
  revert u v. elim l using eq_dom_rect. elim t using eq_dom_rect.
  elim p. intros j u v. exact (id_equiv _).
Defined.
