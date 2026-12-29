(** Extend displayed data from the diagonal of two copies of a sequence.
    At every off-diagonal vertex pull the value back from the closer side.
    In each adjacent square one of its two pairs of parallel edges is then
    given by transport. At a diagonal square both routes compute the given
    joint action. *)
From HoTTM.Mathematics.CellAttachment Require Import Disc.
From HoTTM.Foundation Require Import TypeSequence.
Local Notation S := Nat.succ.
Local Notation O := Nat.zero.

Definition pair_eq {A : Type} {x x' y y' : A} (p : x = x') (q : y = y') :
  (x,y) = (x',y') :> A × A := pair_action (λ a b : A ↦ (a,b) : A × A) p q.

Section Squares.
  Context {A : Type} (P : A × A → Type).
  Definition across {x x' : A} (p : x = x') (y : A) :=
    Sig.lift (λ a ↦ P (a,y)) p.
  Definition down (x : A) {y y' : A} (q : y = y') :=
    Sig.lift (λ b ↦ P (x,b)) q.
  Context {x x' y y' : A} (p : x = x') (q : y = y').
  Definition lower (u : P (x,y')) := transport (λ b ↦ P (x,b)) q⁻¹%_eq u.
  Definition left (v : P (x',y)) := transport (λ a ↦ P (a,y)) p⁻¹%_eq v.
End Squares.
Section Transport.
  Context {A : Type} (P : A × A → Type) {x x' y y' : A} (p : x = x') (q : y = y').
  Definition rising (u : P (x,y')) : down P x q (lower P q u) u.
  Proof. revert u. elim q. intros b u. exact (refl _). Defined.
  Definition crossing (v : P (x',y)) : across P p y (left P p v) v.
  Proof. revert v. elim p. intros a v. exact (refl _). Defined.
End Transport.

Section Routes.
  Context {A : Type} (P : A × A → Type) {x x' y y' : A} (p : x = x') (q : y = y')
    {u : P (x,y)} {v : P (x',y)} {w : P (x,y')} {z : P (x',y')}.
  Definition first (a : across P p y u v) (b : down P x' q v z) :
    Sig.lift P (pair_eq p q) u z.
  Proof.
    revert u v z a b. elim p. intro i. elim q. intros j u v z a b.
    exact (a · b)%_eq.
  Defined.
  Definition second (c : down P x q u w) (d : across P p y' w z) :
    Sig.lift P (pair_eq p q) u z.
  Proof.
    revert u w z c d. elim p. intro i. elim q. intros j u w z c d.
    exact (c · d)%_eq.
  Defined.
  Definition bottom (t : Sig.lift P (pair_eq p q) u z) : across P p y u (lower P q z).
  Proof. revert u z t. elim p. intro i. elim q. intros j u z t. exact t. Defined.
  Definition side (t : Sig.lift P (pair_eq p q) u z) : down P x q u (left P p z).
  Proof. revert u z t. elim p. intro i. elim q. intros j u z t. exact t. Defined.
End Routes.

Section Corners.
  Context {A : Type} (P : A × A → Type) {x x' y y' : A} (p : x = x') (q : y = y')
    {u : P (x,y)} {z : P (x',y')}.
  Definition first_beta (t : Sig.lift P (pair_eq p q) u z) :
    first P p q (bottom P p q t) (rising P q z) = t.
  Proof. revert u z t. elim p. intro i. elim q. intros j u z t. exact (Eq.counit t)⁻¹%_eq. Defined.
  Definition second_beta (t : Sig.lift P (pair_eq p q) u z) :
    second P p q (side P p q t) (crossing P p z) = t.
  Proof. revert u z t. elim p. intro i. elim q. intros j u z t. exact (Eq.counit t)⁻¹%_eq. Defined.
End Corners.

Section Pull.
  Context {A : Type} (P : A × A → Type) {x x' y y' : A} (p : x = x') (q : y = y').
  Definition back_row {w : P (x,y')} {z : P (x',y')} (a : across P p y' w z) :
    across P p y (lower P q w) (lower P q z).
  Proof. revert w z a. elim q. intros b w z a. exact a. Defined.
  Definition back_column {v : P (x',y)} {z : P (x',y')} (b : down P x' q v z) :
    down P x q (left P p v) (left P p z).
  Proof. revert v z b. elim p. intros i v z b. exact b. Defined.
End Pull.
Section Natural.
  Context {A : Type} (P : A × A → Type) {x x' y y' : A} (p : x = x') (q : y = y').
  Definition row {w : P (x,y')} {z : P (x',y')} (a : across P p y' w z) :
    first P p q (back_row P p q a) (rising P q z) = second P p q (rising P q w) a.
  Proof.
    revert w z a. elim p. intro i. elim q. intros j w z a.
    exact ((Eq.counit a)⁻¹ · (Eq.unit a)⁻¹)%_eq.
  Defined.
  Definition column {v : P (x',y)} {z : P (x',y')} (b : down P x' q v z) :
    first P p q (crossing P p v) b = second P p q (back_column P p q b) (crossing P p z).
  Proof.
    revert v z b. elim p. intro i. elim q. intros j v z b.
    exact (Eq.unit b · Eq.counit b)%_eq.
  Defined.
End Natural.

Prod Inductive Diagram (A : Type) (P : A × A → Type) :=
  X : Nat → Type;
  f : ∏ n, X n → X (S n);
  i : ∏ n, X n → A;
  g : ∏ n x, i n x = i (S n) (f n x);
  d : ∏ n x y, P (i n x,i n y);
  beta : ∏ n x y, Sig.lift P (pair_eq (g n x) (g n y)) (d n x y) (d (S n) (f n x) (f n y)).
Export Diagram (Diagram, X, f, i, g, d, beta).
Section Grid.
  Context {A : Type} {P : A × A → Type}.
  Local Notation B := (Diagram A P).
  Definition shift (D : B) : B :=
    Diagram.literal {| X := λ n ↦ X D (S n);
      f := λ n ↦ f D (S n); i := λ n ↦ i D (S n);
      g := λ n ↦ g D (S n); d := λ n ↦ d D (S n);
      beta := λ n ↦ beta D (S n) |}.
  Definition values n m (D : B) := ∏ x : X D n, ∏ y : X D m, P (i D n x,i D m y).
  Definition origin := Nat.Nat_rect (λ m ↦ ∏ D, values O m D)
    (λ D ↦ d D O)
    (λ m next D x y ↦ left P (g D O x) (next (shift D) (f D O x) y)).
  Definition value := Nat.Nat_rect (λ n ↦ ∏ m D, values n m D)
    origin
    (λ n next ↦ Nat.Nat_rect (λ m ↦ ∏ D, values (S n) m D)
      (λ D x y ↦ lower P (g D O y) (next O (shift D) x (f D O y)))
      (λ m _ D ↦ next m (shift D))).

  Definition H n m (D : B) := ∏ (x : X D n) (y : X D m),
    across P (g D n x) (i D m y) (value n m D x y) (value (S n) m D (f D n x) y).
  Definition V n m (D : B) := ∏ (x : X D n) (y : X D m),
    down P (i D n x) (g D m y) (value n m D x y) (value n (S m) D x (f D m y)).
  Definition horizontal := Nat.Nat_rect (λ n ↦ ∏ m D, H n m D)
    (Nat.Nat_rect (λ m ↦ ∏ D, H O m D)
      (λ D x y ↦ bottom P (g D O x) (g D O y) (beta D O x y))
      (λ m _ D x y ↦ crossing P (g D O x) (value O m (shift D) (f D O x) y)))
    (λ n next ↦ Nat.Nat_rect (λ m ↦ ∏ D, H (S n) m D)
      (λ D x y ↦ back_row P (g D (S n) x) (g D O y) (next O (shift D) x (f D O y)))
      (λ m _ D ↦ next m (shift D))).
  Definition vertical := Nat.Nat_rect (λ n ↦ ∏ m D, V n m D)
    (Nat.Nat_rect (λ m ↦ ∏ D, V O m D)
      (λ D x y ↦ side P (g D O x) (g D O y) (beta D O x y))
      (λ m next D x y ↦ back_column P (g D O x) (g D (S m) y) (next (shift D) (f D O x) y)))
    (λ n next ↦ Nat.Nat_rect (λ m ↦ ∏ D, V (S n) m D)
      (λ D x y ↦ rising P (g D O y) (value n O (shift D) x (f D O y)))
      (λ m _ D ↦ next m (shift D))).

  Definition square n m (D : B) := ∏ (x : X D n) (y : X D m),
    first P (g D n x) (g D m y) (horizontal n m D x y) (vertical (S n) m D (f D n x) y) =
    second P (g D n x) (g D m y) (vertical n m D x y) (horizontal n (S m) D x (f D m y)).
  Definition commute := Nat.Nat_rect (λ n ↦ ∏ m D, square n m D)
    (Nat.Nat_rect (λ m ↦ ∏ D, square O m D)
      (λ D x y ↦ (first_beta P (g D O x) (g D O y) (beta D O x y) ·
        (second_beta P (g D O x) (g D O y) (beta D O x y))⁻¹)%_eq)
      (λ m _ D x y ↦ column P (g D O x) (g D (S m) y)
        (vertical O m (shift D) (f D O x) y)))
    (λ n next ↦ Nat.Nat_rect (λ m ↦ ∏ D, square (S n) m D)
      (λ D x y ↦ row P (g D (S n) x) (g D O y)
        (horizontal n O (shift D) x (f D O y)))
      (λ m _ D ↦ next m (shift D))).
  Definition diagonal := Nat.Nat_rect
    (λ n ↦ ∏ (D : B) (x y : X D n), value n n D x y = d D n x y)
    (λ D x y ↦ refl _) (λ _ next D ↦ next (shift D)).
  Definition along n (D : B) (x y : X D n) :=
    first P (g D n x) (g D n y) (horizontal n n D x y) (vertical (S n) n D (f D n x) y).
  Definition agreement := Nat.Nat_rect
    (λ n ↦ ∏ (D : B) (x y : X D n),
      move (Sig.lift P (pair_eq (g D n x) (g D n y)))
        (diagonal n D x y) (diagonal (S n) D (f D n x) (f D n y)) (along n D x y) =
      beta D n x y)
    (λ D x y ↦ first_beta P (g D O x) (g D O y) (beta D O x y))
    (λ _ next D ↦ next (shift D)).
End Grid.

Section Glue.
  Context {A : Type} (P : A × A → Type) {x x' : A} (p : x = x')
    (u : ∏ y, P (x,y)) (v : ∏ y, P (x',y)).
  Definition join_rows {y y' : A} (q : y = y')
    (r : across P p y (u y) (v y)) (s : across P p y' (u y') (v y'))
    {b : down P x q (u y) (u y')} {e : down P x' q (v y) (v y')}
    (l : apd u q = b) (t : apd v q = e)
    (h : first P p q r e = second P p q b s) :
    Sig.lift (λ a ↦ across P p a (u a) (v a)) q r s.
  Proof.
    destruct l using eq_dom_rect. destruct t using eq_dom_rect.
    revert r s h. elim q. intro j.
    revert u v. elim p. intros a u v r s h.
    exact (Eq.counit r · h · Eq.unit s)%_eq.
  Defined.
  Definition assemble (h : ∏ y, across P p y (u y) (v y)) :
    Sig.lift (λ a ↦ ∏ y, P (a,y)) p u v.
  Proof.
    revert u v h. elim p. intros a u v h.
    exact (funext_equiv _ _ h).
  Defined.
End Glue.

Section Read.
  Context {A : Type} (P : A × A → Type) {x x' : A} (p : x = x')
    (u : ∏ y, P (x,y)) (v : ∏ y, P (x',y)).
  Definition project (l : Sig.lift (λ a ↦ ∏ y, P (a,y)) p u v)
    (y : A) : across P p y (u y) (v y).
  Proof. revert u v l. elim p. intros a u v l. exact (happly l y). Defined.
End Read.

Section Evaluation.
  Context {A : Type} (P : A × A → Type).
  Definition project_assemble {x x' : A} (p : x = x') (u : ∏ y, P (x,y)) (v : ∏ y, P (x',y))
    (h : ∏ y, across P p y (u y) (v y)) (y : A) :
    project P p u v (assemble P p u v h) y = h y.
  Proof.
    revert u v h. elim p. intros a u v h.
    exact (happly (happly_funext u h) y).
  Defined.
  Definition evaluate (s : ∏ a b, P (a,b)) {x x' : A} (p : x = x') (y : A) :
    apd (λ a ↦ s a y) p = project P p (s x) (s x') (apd s p) y.
  Proof. elim p. intro a. exact (refl _). Defined.
  Definition along_pair (s : ∏ z, P z) {x x' y y' : A} (p : x = x') (q : y = y') :
    apd s (pair_eq p q) =
    first P p q (apd (λ a ↦ s (a,y)) p) (apd (λ b ↦ s (x',b)) q).
  Proof. elim p. intro a. elim q. intro b. exact (refl _). Defined.
End Evaluation.

Section Extend.
  Context {X : Nat → Type} (f : ∏ n, X n → X (S n)).
  Local Notation C := (TypeSequence.colimit X f).
  Local Notation i := (@TypeSequence.incl X f).
  Local Notation g := (@TypeSequence.cocone X f).
  Context (P : C × C → Type) (d : ∏ n x y, P (i n x,i n y))
    (e : ∏ n x y, Sig.lift P (pair_eq (g n x) (g n y))
      (d n x y) (d (S n) (f n x) (f n y))).
  Definition diagram : Diagram C P :=
    Diagram.literal {| X := X; f := f; i := i; g := g; d := d; beta := e |}.
  Definition data n (x : X n) m y := value n m diagram x y.
  Definition edge n (x : X n) m y := vertical n m diagram x y.
  Definition rows n x := @TypeSequence.rect X f (λ b ↦ P (i n x,b)) (data n x) (edge n x).
  Definition step n x := @TypeSequence.rect_beta_cocone X f
    (λ b ↦ P (i n x,b)) (data n x) (edge n x).
  Definition row_eq n x : ∏ y, across P (g n x) y (rows n x y) (rows (S n) (f n x) y) :=
    @TypeSequence.rect X f _ (λ m y ↦ horizontal n m diagram x y)
      (λ m y ↦ join_rows P (g n x) (rows n x) (rows (S n) (f n x)) (g m y)
        (horizontal n m diagram x y) (horizontal n (S m) diagram x (f m y))
        (step n x m y) (step (S n) (f n x) m y) (commute n m diagram x y)).
  Definition glue n x := assemble P (g n x) (rows n x) (rows (S n) (f n x)) (row_eq n x).
  Definition curried := @TypeSequence.rect X f (λ a ↦ ∏ b, P (a,b)) rows glue.
  Definition section : ∏ z, P z.
  Proof. intro z. elim z using Sig.Sig_rect. exact curried. Defined.
  Definition beta n x y : section (i n x,i n y) = d n x y := diagonal n diagram x y.
  Definition row_beta n x y :
    apd (λ a ↦ curried a y) (g n x) = row_eq n x y :=
    (evaluate P curried (g n x) y ·
      ap (λ k ↦ project P (g n x) (rows n x) (rows (S n) (f n x)) k y)
        (@TypeSequence.rect_beta_cocone X f (λ a ↦ ∏ b, P (a,b)) rows glue n x) ·
      project_assemble P (g n x) (rows n x) (rows (S n) (f n x)) (row_eq n x) y)%_eq.
  Definition beta_pair n x y :
    move (Sig.lift P (pair_eq (g n x) (g n y)))
      (beta n x y) (beta (S n) (f n x) (f n y))
      (apd section (pair_eq (g n x) (g n y))) = e n x y.
  Proof.
    refine '(_ · agreement n diagram x y)%_eq.
    apply (ap (move (Sig.lift P (pair_eq (g n x) (g n y)))
      (beta n x y) (beta (S n) (f n x) (f n y)))).
    refine '(along_pair P section (g n x) (g n y) · _)%_eq.
    exact (pair_action (first P (g n x) (g n y) (v:=rows (S n) (f n x) (i n y)))
      (row_beta n x (i n y)) (step (S n) (f n x) n y)).
  Defined.
End Extend.

(** Extending a section from the colimit of pairs is a right inverse to
    restriction. The proof uses the joint computation on each generating
    cocone, with no truncation of the displayed family. *)
Local Definition moved {A : Type} {x y : A} (p : x = y) :
  move (@eq A) (refl x) p (refl x) = p.
Proof. elim p. intro a. exact (refl _). Defined.

Definition compare {B C : Type} (j : B → C) (P : C → Type)
  (s : ∏ z, P z) (t : ∏ b, P (j b)) {x y : B} (p : x = y)
  {q : j x = j y} (m : ap j p = q) (l : s (j x) = t x) (r : s (j y) = t y)
  (w : move (Sig.lift P q) l r (apd s q) = lift_reindex_eq_equiv j P m (apd t p)) :
  Sig.lift (λ b ↦ s (j b) = t b) p l r.
Proof.
  destruct m using eq_dom_rect. revert l r w. elim p. intros b l r w.
  change (move (@eq _) l r (refl (s (j b))) = refl (t b)) in w.
  change (l = r).
  revert l r w. generalize (t b).
  intros v a c u. destruct a using eq_dom_rect.
  exact (u⁻¹ · moved c)%_eq.
Defined.

Section Pairs.
  Context {X : Nat → Type} (f : ∏ n, X n → X (S n)).
  Local Notation C := (TypeSequence.colimit X f).
  Local Notation i := (@TypeSequence.incl X f).
  Local Notation g := (@TypeSequence.cocone X f).
  Definition pairs n := X n × X n.
  Definition next n (v : pairs n) : pairs (S n) := (f n v.1, f n v.2).
  Definition D := TypeSequence.colimit pairs next.
  Local Notation j := (@TypeSequence.incl pairs next).
  Local Notation h := (@TypeSequence.cocone pairs next).
  Definition leg n (v : pairs n) : C × C := (i n v.1, i n v.2).
  Definition join n (v : pairs n) := pair_eq (g n v.1) (g n v.2).
  Definition pair := @TypeSequence.rec pairs next (C × C) leg join.
  Definition pair_step := @TypeSequence.rec_beta_cocone pairs next (C × C) leg join.
  Context (P : C × C → Type) (t : ∏ a, P (pair a)).
  Definition datum n (x y : X n) := t (j n (x,y)).
  Definition action n (x y : X n) :=
    lift_reindex_eq_equiv pair P (pair_step n (x,y)) (apd t (h n (x,y))).
  Definition extend := section f P datum action.
  Definition unit n (v : pairs n) : extend (pair (j n v)) = t (j n v).
  Proof. destruct v as [x y]. exact (beta f P datum action n x y). Defined.
  Definition seam n (v : pairs n) :
    Sig.lift (λ a ↦ extend (pair a) = t a) (h n v) (unit n v) (unit (S n) (next n v)).
  Proof.
    destruct v as [x y].
    exact (compare pair P extend t (h n (x,y)) (pair_step n (x,y))
      (unit n (x,y)) (unit (S n) (next n (x,y))) (beta_pair f P datum action n x y)).
  Defined.
  Definition restrict : ∏ a, extend (pair a) = t a :=
    @TypeSequence.rect pairs next _ unit seam.
End Pairs.
