From HoTTM.Mathematics.CellAttachment Require Export Cone.

Higher Inductive Rim :=
  | west : Rim
  | east : Rim;
  upper : west = east;
  lower : west = east.

Section Boundary.
  Context {X : Type} {x y : X} (p q : x = y).
  Definition rim := Rim_rec X x y p q.
  Definition upper_eq : ap rim upper = p := Rim_rec_beta_upper X x y p q.
  Definition lower_eq : ap rim lower = q := Rim_rec_beta_lower X x y p q.
End Boundary.

(** Simultaneous elimination over both edges of the rim, followed by
    reading them back along a pointwise comparison. *)
Definition rebase {D : Type} (L : D → Type) {x y : D} (p : x = y) :=
  λ i j ↦ Sig.lift L p i j.

Definition move_refl {U : Type} {x y : U} (e : x = y) :
  move (@eq U) e e (refl x) = refl y.
Proof. elim e. intro a. exact (refl _). Defined.

Definition move_section {D : Type} (L : D → Type) (u v : ∏ d, L d)
  (h : ∏ d, u d = v d) {x y : D} (p : x = y) :
  move (rebase L p) (h x) (h y) (apd u p) = apd v p.
Proof. elim p. intro a. exact (move_refl (h a)). Defined.

Definition move_pair {U V W : Type} {A B : U → V → Type}
  (R : ∏ i j, A i j → B i j → W) {i i' : U} {j j' : V}
  (l : i = i') (r : j = j') (u : A i j) (v : B i j) :
  R i j u v = R i' j' (move A l r u) (move B l r v).
Proof. destruct l. destruct r. exact (refl _). Defined.

(** The paths in a row are at m, including when the graph comparison
    itself needs a larger level. Leaving both instances to inference in
    rows_beta equated these levels for the two conversions. *)
Section Rows.
  Universes h m.
  Context (L : Rim@{h} → Type@{m}) (A B : L west → L east → Type)
    (U : ∏ i j, Sig.lift L upper i j ≃ A i j)
    (V : ∏ i j, Sig.lift L lower i j ≃ B i j)
    (i : L west) (j : L east) (a : A i j) (b : B i j).
  Definition rows : ∏ r, L r :=
    Rim_rect L i j (Equiv.inverse (U i j) a) (Equiv.inverse (V i j) b).
  Definition rows_beta {W : Type} (R : ∏ i j, A i j → B i j → W)
    (s : ∏ r, L r) (beta : ∏ r, s r = rows r) :
    R (s west) (s east) (U _ _ (apd s upper)) (V _ _ (apd s lower)) = R i j a b.
  Proof.
    refine '(Eq.concat (move_pair (A:=rebase L upper) (B:=rebase L lower)
      (λ k l p q ↦ R k l (U k l p) (V k l q))
      (beta west) (beta east) (apd s upper) (apd s lower)) _).
    exact (pair_action (R i j)
      (ap (U i j) (Eq.concat@{m} (move_section@{_ m _} L s rows beta upper)
        (Rim_rect_beta_upper L i j (Equiv.inverse (U i j) a) (Equiv.inverse (V i j) b))) · Equiv.counit (U i j) a)%_eq
      (ap (V i j) (Eq.concat@{m} (move_section@{_ m _} L s rows beta lower)
        (Rim_rect_beta_lower L i j (Equiv.inverse (U i j) a) (Equiv.inverse (V i j) b))) · Equiv.counit (V i j) b)%_eq).
  Defined.
End Rows.

Section Attachment.
  Context {X Y : Type} (J : X → Y) {x y : X} (p q : x = y)
    {z : Y} (H : ∏ w, J (rim p q w) = z)
    {a b : J x = J y} (F : ap J p = a) (G : ap J q = b).
  Local Notation K := (rim p q).
  Local Notation L := (side K J H upper (upper_eq p q) F).
  Local Notation R := (side K J H lower (lower_eq p q) G).
  Definition surface : a = b := cut L R.

  Section SectionData.
    Context (P : Y → Type) (f : ∏ x, P (J x))
      {d : over P (f x) (f y) a} {e : over P (f x) (f y) b}
      (m : lift_reindex_eq_equiv J P F (apd f p) = d)
      (n : lift_reindex_eq_equiv J P G (apd f q) = e)
      (s : cell P surface d e).
    Local Notation c := (fill P L R d e s).
    Definition apex : P z := c.1.
    Definition band : ∏ w, row K J H P f apex w :=
      rows (row K J H P f apex) (triangle P L d) (triangle P R e)
        (convert K J H upper (upper_eq p q) F P f m apex)
        (convert K J H lower (lower_eq p q) G P f n apex)
        c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2.
  End SectionData.

  Section MapData.
    Universe k.
    Context (T : Type) (u : X → T) {d e : u x = u y}
      (m : ap@{k} u p = d) (n : ap@{k} u q = e) (s : d = e).
    Definition strip : ∏ w, line K T u (u y) w :=
      rows (line K T u (u y)) (λ i j ↦ join d j = i) (λ i j ↦ join e j = i)
        (convert_map@{_ k k} K upper (upper_eq p q) T u m (u y))
        (convert_map@{_ k k} K lower (lower_eq p q) T u n (u y))
        e (refl (u y)) s (refl e).
  End MapData.
End Attachment.

Section Computation.
  Context {X Y : Type} (J : X → Y) {x y : X} (p q : x = y)
    {z : Y} (H : ∏ w, J (rim p q w) = z)
    {a b : J x = J y} (F : ap J p = a) (G : ap J q = b).
  Local Notation K := (rim p q).
  Local Notation L := (side K J H upper (upper_eq p q) F).
  Local Notation R := (side K J H lower (lower_eq p q) G).
  Local Notation S := (surface J p q H F G).

  Section Dependent.
    Context (P : Y → Type) (f : ∏ x, P (J x))
      {d : over P (f x) (f y) a} {e : over P (f x) (f y) b}
      (m : lift_reindex_eq_equiv J P F (apd f p) = d)
      (n : lift_reindex_eq_equiv J P G (apd f q) = e).
    Local Notation U := (convert K J H upper (upper_eq p q) F P f m).
    Local Notation V := (convert K J H lower (lower_eq p q) G P f n).
    Definition observe (t : P z) (w : ∏ b, row K J H P f t b) : cell P S d e :=
      extract P L R d e t (w west) (w east)
        (U t _ _ (apd w upper)) (V t _ _ (apd w lower)).
    Context (s : cell P S d e).
    Local Notation c := (fill P L R d e s).
    Local Notation t := (apex J p q H F G P f s).
    Definition observe_beta (w : ∏ b, row K J H P f t b)
      (beta : ∏ b, w b = band J p q H F G P f m n s b) :
      observe t w = s :=
      (rows_beta (row K J H P f t) (triangle P L d) (triangle P R e)
        (U t) (V t) c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2
        (extract P L R d e t) w beta ·
        unpack P L R d e c · roundtrip P L R d e s)%_eq.
  End Dependent.

  Definition observe_action {P : Y → Type} (g : ∏ y, P y)
    {d : over P (g (J x)) (g (J y)) a} {e : over P (g (J x)) (g (J y)) b}
    (m : lift_reindex_eq_equiv J P F (apd (λ t ↦ g (J t)) p) = d)
    (n : lift_reindex_eq_equiv J P G (apd (λ t ↦ g (J t)) q) = e) :
    adjusted g S (compare J g F m) (compare J g G n) =
    observe P (λ t ↦ g (J t)) m n (g z) (λ b ↦ apd g (H b)) :=
    (read_action g L R (compare J g F m) (compare J g G n) ·
     pair_action (extract P L R d e (g z) (apd g (H west)) (apd g (H east)))
       (side_action K J H upper (upper_eq p q) F g m)
       (side_action K J H lower (lower_eq p q) G g n))%_eq.
End Computation.

Section Ordinary.
  Universes h k. Constraint h <= k.
  Context {X : Type@{h}} {x y : X} (p q : x = y) (T : Type@{k}) (u : X → T)
    {d e : u x = u y} (m : ap@{k} u p = d) (n : ap@{k} u q = e).
  Local Notation K := (rim@{h h h} p q).
  Local Notation U := (convert_map@{h k k} K upper (upper_eq p q) T u m).
  Local Notation V := (convert_map@{h k k} K lower (lower_eq p q) T u n).
  Definition inspect (v : T) (w : ∏ b, line K T u v b) : d = e :=
    cut (U v _ _ (apd w upper)) (V v _ _ (apd w lower)).
  Definition inspect_beta (s : d = e) (w : ∏ b, line K T u (u y) b)
    (beta : ∏ b, w b = strip p q T u m n s b) : inspect (u y) w = s :=
    rows_beta (line K T u (u y)) (λ i j ↦ join d j = i) (λ i j ↦ join e j = i)
      (U (u y)) (V (u y)) e (refl (u y)) s (refl e)
      (pasted (d:=d) (e:=e)) w beta.
End Ordinary.

(** Fix the rim and its two boundary paths at h throughout the comparison.
    Moving the rim to k changes the type of the supplied seam family H. *)
Definition inspect_map@{h k | h <= k} {X Y : Type@{h}} (J : X → Y) {x y : X} (p q : x = y)
  {z : Y} (H : ∏ w, J (rim@{h h h} p q w) = z)
  {a b : J x = J y} (F : ap@{h} J p = a) (G : ap@{h} J q = b)
  {T : Type@{k}} (g : Y → T) {d e : g (J x) = g (J y)}
  (m : ap@{k} (g ∘ J) p = d) (n : ap@{k} (g ∘ J) q = e) :
  corrected@{h k k} g (surface@{h h h h h} J p q H F G) (compare_map@{h h k k} J g F m) (compare_map@{h h k k} J g G n) =
  inspect@{h k} p q T (g ∘ J) m n (g z) (λ b ↦ ap@{k} g (H b)) :=
  (cut_map@{h k k} g (side (rim@{h h h} p q) J H upper (upper_eq p q) F)
      (side (rim@{h h h} p q) J H lower (lower_eq p q) G)
      (compare_map@{h h k k} J g F m) (compare_map@{h h k k} J g G n) ·
   pair_action (pasted (d:=d) (e:=e) (ap@{k} g (H west)) (ap@{k} g (H east)))
     (side_map@{h k} (rim@{h h h} p q) J H upper (upper_eq p q) F g m)
     (side_map@{h k} (rim@{h h h} p q) J H lower (lower_eq p q) G g n))%_eq.
