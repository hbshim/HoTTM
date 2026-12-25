(** Relative attachment in any positive dimension. Depth zero means
    connecting two points. Suspension adds one dimension. *)
From HoTTM.Mathematics.CellAttachment Require Import Words.
Local Notation O := Nat.zero.
Local Notation S := Nat.succ.

Definition sphere : Nat → Type :=
  Nat.Nat_rect (λ _ ↦ Type) Two (λ _ D ↦ Suspension D).
Definition rim : Nat → Type → Type :=
  Nat.Nat_rect (λ _ ↦ Type → Type) (λ X ↦ ∑ _ : X, X)
    (λ _ R X ↦ ∑ x : X, ∑ y : X, R (x = y)).
Definition outline : ∏ n X, rim n X → sphere n → X.
Proof.
  intro n. elim n using Nat.Nat_rect.
  - intros X r. exact (Two.Two_rect (λ _ ↦ X) r.1 r.2).
  - intros k ih X r. exact (@Suspension_rec (sphere k) X r.1 r.2.1 (ih _ r.2.2)).
Defined.

Definition goal : ∏ n (X Y : Type), (X → Y) → rim n X → Type.
Proof.
  intro n. elim n using Nat.Nat_rect.
  - intros X Y J r. exact (J r.1 = J r.2).
  - intros k ih X Y J r. exact (ih _ _ (@ap X Y J r.1 r.2.1) r.2.2).
Defined.

Definition display : ∏ n (X Y : Type) (J : X → Y) (r : rim n X)
    (P : Y → Type), (∏ x, P (J x)) → goal n X Y J r → Type.
Proof.
  intro n. elim n using Nat.Nat_rect.
  - intros X Y J r P f. exact (over P (f r.1) (f r.2)).
  - intros k ih X Y J r P f.
    exact (ih _ _ (@ap X Y J r.1 r.2.1) r.2.2 (over P (f r.1) (f r.2.1))
      (λ p ↦ lift_reindex_equiv J P p (apd f p))).
Defined.

Definition tip_cap {X Y : Type} (J : X → Y) {x y : X} {z : Y}
  (k : J y = z) (h : J x = z) : J x = J y.
Proof. revert h. elim k using eq_dom_rect. exact (id _). Defined.
Definition Cap n := ∏ (X Y : Type) (J : X → Y) (r : rim n X)
  (z : Y), (∏ t, J (outline n X r t) = z) → goal n X Y J r.
Definition step_cap n (ih : Cap n) {X Y : Type} (J : X → Y) {x y : X} (r : rim n (x = y))
  {z : Y} (k : J y = z) (h : J x = z)
  (d : ∏ t, join (ap J (outline n _ r t)) k = h) : goal n _ _ (@ap X Y J x y) r.
Proof. revert h d. elim k using eq_dom_rect. intros h d. exact (ih _ _ _ r h d). Defined.
Definition cap : ∏ n (X Y : Type) (J : X → Y) (r : rim n X)
  (z : Y), (∏ t, J (outline n X r t) = z) → goal n X Y J r.
Proof.
  intro n. elim n using Nat.Nat_rect.
  - intros X Y J r z H. exact (tip_cap J (H Two.one) (H Two.zero)).
  - intros n0 ih X Y J r z H.
    pose (K := outline (S n0) X r).
    pose (U := @ap X Y J r.1 r.2.1).
    pose (B := outline n0 _ r.2.2).
    pose (s := λ t ↦ side K J H (merid t) (@Suspension_rec_beta_merid (sphere n0) X r.1 r.2.1 B t) (refl _)).
    exact (step_cap n0 ih J r.2.2 (H south) (H north) s).
Defined.

Definition Splitting (A B : Type) := ∑ read : A → B, ∏ b, ∑ a, read a = b.
Definition paste {A B C : Type} (u : Splitting A B) (v : Splitting B C) : Splitting A C.
Proof.
  refine '(Sig.pair (λ a ↦ v.1 (u.1 a)) _).
  intro c. pose (b := v.2 c). pose (a := u.2 b.1).
  exact (Sig.pair a.1 (ap v.1 a.2 · b.2)%_eq).
Defined.

Definition wedges {X Y : Type} (J : X → Y) {x y : X} {z : Y}
  (k : J y = z) (h : J x = z) (P : Y → Type) (f : ∏ a, P (J a)) :=
  ∑ t : P z, ∑ i : over P (f x) t h, over P (f y) t k.
Definition zero_read {X Y : Type} (J : X → Y) {x y : X} {z : Y}
  (k : J y = z) (h : J x = z) (P : Y → Type) (f : ∏ a, P (J a)) :
  Splitting (wedges J k h P f) (over P (f x) (f y) (tip_cap J k h)).
Proof.
  revert h. elim k using eq_dom_rect. intro h.
  refine '(Sig.pair _ _).
  - intros [t [i j]]. change (f y = t) in j. revert i. elim j using eq_dom_rect. exact (id _).
  - intro w. refine '(Sig.pair (f y,(w,refl _)) _). exact (refl _).
Defined.

Definition sections {D X Y : Type} (K : D → X) (J : X → Y) {z : Y} (H : ∏ b, J (K b) = z)
  (P : Y → Type) (f : ∏ a, P (J a)) := ∑ t, ∏ b, row K J H P f t b.
Definition Relative n := ∏ (X Y : Type) (J : X → Y) (r : rim n X)
  (z : Y) (H : ∏ t, J (outline n X r t) = z) (P : Y → Type) (f : ∏ a, P (J a)),
  Splitting (sections (outline n X r) J H P f) (display n X Y J r P f (cap n X Y J r z H)).

Definition begin : Relative O.
Proof.
  intros X Y J r z H P f.
  refine '(paste _ (zero_read J (H Two.one) (H Two.zero) P f)).
  refine '(Sig.pair (λ t : sections (outline O X r) J H P f ↦ (t.1,(t.2 Two.zero,t.2 Two.one))) _).
  intros [t [l r0]]. refine '(Sig.pair (t, Two.Two_rect (row (outline O X r) J H P f t) l r0) _).
  exact (refl _).
Defined.

Section Lower.
  Context (n : Nat) {X Y : Type} (J : X → Y) {x y : X} (r : rim n (x = y)).
  Local Notation U := (@ap X Y J x y).
  Local Notation K := (outline n _ r).
  Context {z : Y} (k : J y = z) (h : J x = z)
    (d : ∏ b, join (U (K b)) k = h) (P : Y → Type) (f : ∏ a, P (J a)).
  Local Notation Q := (over P (f x) (f y)).
  Definition sides (p : x = y) : Q (U p) := lift_reindex_equiv J P p (apd f p).
  Section Raw.
  Context {u : P (J x)} {v : P (J y)} (q : ∏ p : x = y, over P u v (U p)).
  Definition raw_fan :=
    ∑ t : P z, ∑ i : over P u t h, ∑ j : over P v t k,
      ∏ b, triangle P (d b) (q (K b)) i j.
  Definition reduce_raw_fan (ih : Relative n) :
    Splitting raw_fan (display n _ _ U r (over P u v) q (step_cap n (cap n) J r k h d)).
  Proof.
    unfold raw_fan. revert h d. elim k using eq_dom_rect. intros h d.
    pose (R := ih _ _ U r h d (over P u v) q).
    refine '(Sig.pair _ _).
    - intros [t [i [j a]]]. change (v = t) in j. revert i a. elim j using eq_dom_rect.
      intros i a. exact (R.1 (i,a)).
    - intro w. pose (b := R.2 w).
      refine '(Sig.pair (v,(b.1.1,(refl v,b.1.2))) _).
      refine '(ap R.1 _ · b.2)%_eq. exact (sigma_eta b.1)⁻¹%_eq.
  Defined.
  End Raw.
  Definition fan := raw_fan (sides).
  Definition reduce_fan (ih : Relative n) := reduce_raw_fan (sides) ih.
End Lower.

Section Lift.
  Context (n : Nat) {X Y : Type} (J : X → Y) (r : rim (S n) X).
  Local Notation K := (outline (S n) X r).
  Local Notation L := (outline n _ r.2.2).
  Context {z : Y} (H : ∏ b, J (K b) = z) (P : Y → Type) (f : ∏ a, P (J a)).
  Local Notation E := (@Suspension_rec_beta_merid (sphere n) X r.1 r.2.1 L).
  Definition facets (t : sphere n) := side K J H (merid t) (E t) (refl _).
  Local Notation R := (row K J H P f).
  Local Notation V := (fan n J r.2.2 (H south) (H north) facets P f).
  Definition inspect (u : sections K J H P f) : V :=
    (u.1,(u.2 north,(u.2 south,λ b ↦
      convert K J H (merid b) (E b) (refl _) P f (refl _) u.1 (u.2 north) (u.2 south)
        (apd u.2 (merid b))))).
  Definition split : Splitting (sections K J H P f) V.
  Proof.
    refine '(Sig.pair inspect _). intros [t [i [j a]]].
    pose (c := λ b ↦ convert K J H (merid b) (E b) (refl _) P f (refl _) t i j).
    pose (d := λ b ↦ Equiv.inverse (c b) (a b)).
    refine '(Sig.pair (t,@Suspension_rect (sphere n) (R t) i j d) _).
    refine '(ap (λ w ↦ (t,(i,(j,w))) : V) _).
    apply (funext_equiv _ _). intro b.
    exact (ap (c b) (@Suspension_rect_beta_merid (sphere n) (R t) i j d b) ·
      Equiv.counit (c b) (a b))%_eq.
  Defined.
End Lift.

Definition induction : ∏ n, Relative n.
Proof.
  refine '(Nat.Nat_rect Relative begin _).
  intros n ih X Y J r z H P f.
  exact (paste (split n J r H P f)
    (reduce_fan n J r.2.2 (H south) (H north) (facets n J r H) P f ih)).
Defined.

#[qualified] Higher Inductive Fill (n : Nat) (X : Type) (r : rim n X) :=
  | into : X → Fill n X r
  | tip : Fill n X r;
  seam : ∏ t : sphere n, into (outline n X r t) = tip.
Section Filling.
  Context (n : Nat) (X : Type) (r : rim n X).
  Local Notation Y := (Fill n X r).
  Local Notation J := (@Fill.into n X r).
  Local Notation H := (@Fill.seam n X r).
  Local Notation z := (@Fill.tip n X r).
  Definition attached : goal n X Y J r := cap n X Y J r z H.
  Context (P : Y → Type).
  Definition reading (g : ∏ y, P y) : display n X Y J r P (λ x ↦ g (J x)) attached :=
    (induction n X Y J r z H P (λ x ↦ g (J x))).1 (g z, λ t ↦ apd g (H t)).
  Context (f : ∏ x, P (J x)) (w : display n X Y J r P f attached).
  Local Notation A := (induction n X Y J r z H P f).
  Local Notation chosen := ((A.2 w).1).
  Definition section : ∏ y, P y := @Fill.rect n X r P f chosen.1 chosen.2.
  Definition beta_inclusion x : section (J x) = f x := refl _.
  Definition beta : reading section = w.
  Proof.
    refine '(ap A.1 _ · (A.2 w).2)%_eq.
    refine '(_ · (sigma_eta chosen)⁻¹)%_eq.
    apply (ap (Sig.pair chosen.1)).
    exact (funext_equiv _ _ (@Fill.rect_beta_seam n X r P f chosen.1 chosen.2)).
  Defined.
End Filling.

(** Compute the dependent action without reference to any cone. At each
    successor, change the ends of the iterated action to the readings of
    the restriction, using the reindexing rule for dependent application. *)
Definition act : ∏ n (X Y : Type) (J : X → Y) (r : rim n X) (P : Y → Type)
  (g : ∏ y, P y) (a : goal n X Y J r), display n X Y J r P (λ x ↦ g (J x)) a.
Proof.
  intro n. elim n using Nat.Nat_rect.
  - intros X Y J r P g a. exact (apd g a).
  - intros k ih X Y J r P g a.
    pose (U := @ap X Y J r.1 r.2.1).
    pose (Q := over P (g (J r.1)) (g (J r.2.1))).
    pose (raw := λ p : r.1 = r.2.1 ↦ apd g (U p)).
    pose (q := sides J (x:=r.1) (y:=r.2.1) P (λ x ↦ g (J x))).
    pose (m := λ p : r.1 = r.2.1 ↦ compare J g (refl (U p)) (refl _)).
    exact (transport (λ v ↦ display k _ _ U r.2.2 Q v a) (funext_equiv raw q m)
      (ih _ _ U r.2.2 Q (λ p ↦ apd g p) a)).
Defined.
Definition Sound n := ∏ (X Y : Type) (J : X → Y) (r : rim n X)
    (z : Y) (H : ∏ t, J (outline n X r t) = z) (P : Y → Type) (g : ∏ y, P y),
    act n X Y J r P g (cap n X Y J r z H) =
      (induction n X Y J r z H P (λ x ↦ g (J x))).1 (g z, λ t ↦ apd g (H t)).

Definition start_action {X Y : Type} (J : X → Y) {x y : X} {z : Y}
  (k : J y = z) (h : J x = z) (P : Y → Type) (g : ∏ y, P y) :
  apd g (tip_cap J k h) = (zero_read J k h P (λ x ↦ g (J x))).1 (g z,(apd g h,apd g k)).
Proof. revert h. elim k using eq_dom_rect. intro h. exact (refl _). Defined.

Section SoundStep.
  Context (n : Nat) (ih : Sound n) {X Y : Type} (J : X → Y) {x y : X} (r : rim n (x = y)).
  Local Notation U := (@ap X Y J x y).
  Local Notation K := (outline n _ r).
  Context {z : Y} (k : J y = z) (h : J x = z)
    (d : ∏ b, join (U (K b)) k = h) (P : Y → Type) (g : ∏ y, P y).
  Local Notation Q := (over P (g (J x)) (g (J y))).
  Local Notation W := (step_cap n (cap n) J r k h d).
  Definition raw (p : x = y) := apd g (U p).
  Definition original := act n _ _ U r Q (λ a ↦ apd g a) W.
  Definition evaluate (q : ∏ p, Q (U p)) (m : raw ∼ q) :=
    (reduce_raw_fan n J r k h d P q (induction n)).1
      (g z,(apd g h,(apd g k,λ t ↦ tri_action g (d t) (m (K t))))).
  Definition original_eq : original = evaluate raw (λ _ ↦ refl _).
  Proof.
    unfold evaluate, original. revert h d. elim k using eq_dom_rect.
    intros h d. exact (ih _ _ U r h d Q (λ a ↦ apd g a)).
  Defined.
  Definition change_eq (q : ∏ p, Q (U p)) (e : raw = q) :
    transport (λ v ↦ display n _ _ U r Q v W) e original = evaluate q (happly e).
  Proof. elim e using eq_dom_rect. exact original_eq. Defined.
  Definition change_rule (q : ∏ p, Q (U p)) (m : raw ∼ q) :
    transport (λ v ↦ display n _ _ U r Q v W) (funext_equiv raw q m) original = evaluate q m :=
    (change_eq q (funext_equiv raw q m) · ap (evaluate q) (happly_funext raw m))%_eq.
End SoundStep.
