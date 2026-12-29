(** Two triangles with a common side. The auxiliary composition reduces on
    the right, so contracting that side leaves the original cell literally. *)
From HoTTM.Foundation Require Export BasicHigherInductiveTypes.

Definition join {Y : Type} {x y z : Y} (a : x = y) (k : y = z) : x = z :=
  transport (λ w ↦ x = w) k a.

Definition over {Y : Type} (P : Y → Type) {x y : Y} (u : P x) (v : P y) :=
  λ a : x = y ↦ Sig.lift P a u v.

Definition cell {Y : Type} (P : Y → Type) {x y : Y} {a b : x = y}
  (s : a = b) {u : P x} {v : P y} (d : over P u v a) (e : over P u v b) :=
  Sig.lift (over P u v) s d e.

Definition move {U V : Type} (B : U → V → Type) {u u' : U} {v v' : V}
  (l : u = u') (r : v = v') (c : B u v) : B u' v'.
Proof. destruct l. destruct r. exact c. Defined.

Definition extend {Y : Type} (P : Y → Type) {x y z : Y} {a : x = y} {k : y = z}
  {u : P x} {v : P y} {t : P z} (d : over P u v a) (w : over P v t k) :
  over P u t (join a k).
Proof.
  revert t w. destruct k. intros t w. change (v = t) in w.
  exact (transport (λ i ↦ over P u i a) w d).
Defined.

Definition cut {Y : Type} {x y z : Y} {a b : x = y} {k : y = z} {h : x = z}
  (l : join a k = h) (r : join b k = h) : a = b.
Proof. destruct k. destruct r using eq_dom_rect. exact l. Defined.

Definition triangle {Y : Type} (P : Y → Type) {x y z : Y} {a : x = y}
  {k : y = z} {h : x = z} (l : join a k = h) {u : P x} {v : P y}
  {t : P z} (d : over P u v a) (i : over P u t h) (j : over P v t k) :=
  cell P l (extend P d j) i.

Section Disc.
  Context {Y : Type} (P : Y → Type) {x y z : Y} {a b : x = y}
    {k : y = z} {h : x = z} (l : join a k = h) (r : join b k = h)
    {u : P x} {v : P y} (d : over P u v a) (e : over P u v b).

  Definition cap :=
    ∑ t : P z, ∑ i : over P u t h, ∑ j : over P v t k,
      triangle P l d i j × triangle P r e i j.

  Definition fill (s : cell P (cut l r) d e) : cap.
  Proof.
    unfold cap. revert h r l s. destruct k. intros h r.
    elim r using eq_dom_rect. intros l s.
    exact (v,(e,(refl v,(s,refl e)))).
  Defined.

  Definition read (c : cap) : cell P (cut l r) d e.
  Proof.
    unfold cap in c. revert h r l c. destruct k. intros h r.
    elim r using eq_dom_rect. intros l [t [i [j [m n]]]].
    change (v = t) in j. destruct j using eq_dom_rect.
    change (e = i) in n. destruct n using eq_dom_rect. exact m.
  Defined.

  Definition roundtrip (s : cell P (cut l r) d e) :
    read (fill s) = s.
  Proof.
    unfold read, fill. revert h r l s. destruct k. intros h r.
    elim r using eq_dom_rect. intros l s. exact (refl _).
  Defined.
End Disc.

Definition action {Y : Type} {P : Y → Type} (g : ∏ y, P y) {x y : Y}
  {a b : x = y} (s : a = b) : cell P s (apd g a) (apd g b) :=
  apd (λ w : x = y ↦ apd g w) s.

Definition adjusted {Y : Type} {P : Y → Type} (g : ∏ y, P y) {x y : Y}
  {a b : x = y} (s : a = b) {d : over P (g x) (g y) a} {e : over P (g x) (g y) b}
  (m : apd g a = d) (n : apd g b = e) : cell P s d e :=
  move (cell P s) m n (action g s).

Definition tri_action {Y : Type} {P : Y → Type} (g : ∏ y, P y)
  {x y z : Y} {a : x = y} {k : y = z} {h : x = z} (l : join a k = h)
  {d : over P (g x) (g y) a} (m : apd g a = d) :
  triangle P l d (apd g h) (apd g k).
Proof. destruct m using eq_dom_rect. destruct k. exact (action g l). Defined.

Definition extract {Y : Type} (P : Y → Type) {x y z : Y} {a b : x = y}
  {k : y = z} {h : x = z} (l : join a k = h) (r : join b k = h)
  {u : P x} {v : P y} (d : over P u v a) (e : over P u v b)
  (t : P z) (i : over P u t h) (j : over P v t k)
  (m : triangle P l d i j) (n : triangle P r e i j) : cell P (cut l r) d e :=
  read P l r d e (t,(i,(j,(m,n)))).

Definition read_action {Y : Type} {P : Y → Type} (g : ∏ y, P y)
  {x y z : Y} {a b : x = y} {k : y = z} {h : x = z}
  (l : join a k = h) (r : join b k = h)
  {d : over P (g x) (g y) a} {e : over P (g x) (g y) b}
  (m : apd g a = d) (n : apd g b = e) :
  adjusted g (cut l r) m n =
  extract P l r d e (g z) (apd g h) (apd g k) (tri_action g l m) (tri_action g r n).
Proof.
  destruct m using eq_dom_rect. destruct n using eq_dom_rect.
  destruct k. destruct r using eq_dom_rect. exact (refl _).
Defined.

Definition pair_action {U V W : Type} (F : U → V → W)
  {a b : U} {c d : V} (p : a = b) (q : c = d) : F a c = F b d.
Proof. destruct p. destruct q. exact (refl _). Defined.

Definition unpack {Y : Type} (P : Y → Type) {x y z : Y} {a b : x = y}
  {k : y = z} {h : x = z} (l : join a k = h) (r : join b k = h)
  {u : P x} {v : P y} (d : over P u v a) (e : over P u v b)
  (c : cap P l r d e) :
  extract P l r d e c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2 = read P l r d e c.
Proof. destruct c as [t [i [j [m n]]]]. exact (refl _). Defined.

(** Ordinary maps use exactly the same cut in their codomain. *)
Definition corrected {Y T : Type} (g : Y → T) {x y : Y} {a b : x = y}
  (s : a = b) {d e : g x = g y} (m : ap g a = d) (n : ap g b = e) : d = e :=
  move (@eq _) m n (ap (ap g) s).

Definition tri_map {Y T : Type} (g : Y → T)
  {x y z : Y} {a : x = y} {k : y = z} {h : x = z} (l : join a k = h)
  {d : g x = g y} (m : ap g a = d) : join d (ap g k) = ap g h.
Proof. destruct m using eq_dom_rect. destruct k. exact (ap (ap g) l). Defined.

(** The source cut is at the carrier level i. Only the target cut needs
    the comparison level j. Equating the two blocks a higher codomain. *)
Definition cut_map@{i t j | i <= j, t <= j}
  {Y : Type@{i}} {T : Type@{t}} (g : Y → T) {x y z : Y}
  {a b : x = y} {k : y = z} {h : x = z} (l : join@{i} a k = h) (r : join@{i} b k = h)
  {d e : g x = g y} (m : ap@{j} g a = d) (n : ap@{j} g b = e) :
  corrected@{i t j} g (cut@{i} l r) m n = cut@{j} (tri_map@{i t j} g l m) (tri_map@{i t j} g r n).
Proof.
  destruct m using eq_dom_rect. destruct n using eq_dom_rect.
  destruct k. destruct r using eq_dom_rect. exact (refl _).
Defined.

Definition pasted {T : Type} {a b c : T} {d e : a = b}
  (i : a = c) (j : b = c) (l : join d j = i) (r : join e j = i) : d = e :=
  cut l r.

(** The source of a generated computation equality, with its full type. *)
Definition left_endpoint {T : Type} {x y : T} (_ : x = y) := x.
