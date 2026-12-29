(** Turn the two edge methods of a cone into triangles. The two comparisons
    E and F are the boundary recursor rule and the inclusion's word law. *)
From HoTTM.Mathematics.CellAttachment Require Export Disc.

Definition start {Y : Type} {x y : Y} (k : x = y) : join (refl x) k = k.
Proof. elim k. intro t. exact (refl _). Defined.

Definition at_start {Y : Type} (P : Y → Type) {x z : Y} (k : x = z)
  {u : P x} {t : P z} (i j : over P u t k) :
  (i = j) ≃ triangle P (start k) (refl u) i j.
Proof.
  revert u t i j. elim k. intros a u t i j.
  change (u = t) in j. destruct j using eq_dom_rect. exact (eq_inversion_equiv _ _).
Defined.

Definition at_start_map {T : Type} {u v : T} (i j : u = v) :
  (i = j) ≃ (join (refl u) j = i).
Proof. destruct j using eq_dom_rect. exact (eq_inversion_equiv _ _). Defined.

Definition at_start_action {Y : Type} {P : Y → Type} (g : ∏ y, P y)
  {x z : Y} (k : x = z) :
  tri_action g (start k) (refl _) = at_start P k (apd g k) (apd g k) (refl _).
Proof. elim k. intro t. exact (refl _). Defined.

Definition at_start_image {Y T : Type} (g : Y → T) {x z : Y} (k : x = z) :
  tri_map g (start k) (refl _) = at_start_map (ap g k) (ap g k) (refl _).
Proof. elim k. intro t. exact (refl _). Defined.

Section Cone.
  Context {D X Y : Type} (K : D → X) (J : X → Y) {z : Y}
    (H : ∏ d, J (K d) = z) {x y : D} (w : x = y)
    {p : K x = K y} (E : ap K w = p) {a : J (K x) = J (K y)} (F : ap J p = a).

  Definition side : join a (H y) = H x.
  Proof.
    destruct F using eq_dom_rect. destruct E using eq_dom_rect.
    elim w. intro t. exact (start (H t)).
  Defined.

End Cone.

Section Dependent.
  Context {D X Y : Type} (K : D → X) (J : X → Y) {z : Y}
    (H : ∏ d, J (K d) = z) {x y : D} (w : x = y)
    {p : K x = K y} (E : ap K w = p) {a : J (K x) = J (K y)} (F : ap J p = a).

  Context (P : Y → Type) (f : ∏ x, P (J x))
    {d : over P (f (K x)) (f (K y)) a}
    (m : lift_reindex_eq_equiv J P F (apd f p) = d)
    (t : P z).
  Definition row (b : D) := over P (f (K b)) t (H b).

  Definition convert (i : row x) (j : row y) :
    Sig.lift row w i j ≃ triangle P (side K J H w E F) d i j.
  Proof.
    destruct m using eq_dom_rect. destruct F using eq_dom_rect.
    destruct E using eq_dom_rect. revert i j. elim w. intro b.
    exact (at_start P (H b)).
  Defined.

End Dependent.

Definition line {D X : Type} (K : D → X) (T : Type) (u : X → T) (v : T)
  (b : D) := u (K b) = v.

(** Keep the projection of an edge under K at the boundary level.
    The image under the ordinary map may need a larger comparison level. *)
Section Ordinary.
  Universes h m k.
  Constraint h <= k, m <= k.
  Context {D X : Type@{h}} (K : D → X) {x y : D} (w : x = y)
    {p : K x = K y} (E : ap@{h} K w = p).
  Context (T : Type@{m}) (u : X → T) {e : u (K x) = u (K y)}
    (n : ap@{k} u p = e) (v : T).
  Local Notation L := (line K T u v).
  Definition convert_map (i : L x) (j : L y) :
    Sig.lift@{h m m k} L w i j ≃ (join@{m} e j = i).
  Proof.
    destruct n using eq_dom_rect. destruct E using eq_dom_rect.
    revert i j. elim w. intro b. exact at_start_map.
  Defined.
End Ordinary.

Definition compare {X Y : Type} (J : X → Y) {P : Y → Type} (g : ∏ y, P y)
  {x y : X} {p : x = y} {a : J x = J y} (F : ap J p = a)
  {d : over P (g (J x)) (g (J y)) a}
  (m : lift_reindex_eq_equiv J P F (apd (λ t ↦ g (J t)) p) = d) :
  apd g a = d := (apd_reindex_eq_inv J P F g · m)%_eq.

Definition compare_map {X Y T : Type} (J : X → Y) (g : Y → T)
  {x y : X} {p : x = y} {a : J x = J y} (F : ap J p = a)
  {e : g (J x) = g (J y)} (n : ap (g ∘ J) p = e) :
  ap g a = e := ((ap (ap g) F)⁻¹ · (ap_compose J g p)⁻¹ · n)%_eq.

Section Images.
  Context {D X Y : Type} (K : D → X) (J : X → Y) {z : Y}
    (H : ∏ d, J (K d) = z) {x y : D} (w : x = y)
    {p : K x = K y} (E : ap K w = p) {a : J (K x) = J (K y)} (F : ap J p = a).

  Definition side_action {P : Y → Type} (g : ∏ y, P y)
    {d : over P (g (J (K x))) (g (J (K y))) a}
    (m : lift_reindex_eq_equiv J P F (apd (λ t ↦ g (J t)) p) = d) :
    tri_action g (side K J H w E F) (compare J g F m) =
    convert K J H w E F P (λ t ↦ g (J t)) m (g z) (apd g (H x)) (apd g (H y))
      (apd (λ b ↦ apd g (H b)) w).
  Proof.
    destruct m using eq_dom_rect. destruct F using eq_dom_rect.
    destruct E using eq_dom_rect. elim w. intro b. exact (at_start_action g (H b)).
  Defined.

End Images.

(** Use cumulativity for an ordinary target smaller than the level k
    shared by its path action and the target triangle. *)
Section OrdinaryImages.
  Universes h k.
  Constraint h <= k.
  Context {D X Y : Type@{h}} (K : D → X) (J : X → Y) {z : Y}
    (H : ∏ d, J (K d) = z) {x y : D} (w : x = y)
    {p : K x = K y} (E : ap@{h} K w = p) {a : J (K x) = J (K y)} (F : ap@{h} J p = a).
  Definition side_map {T : Type@{k}} (g : Y → T)
    {e : g (J (K x)) = g (J (K y))} (n : ap@{k} (g ∘ J) p = e) :
    tri_map@{h k k} g (side K J H w E F) (compare_map@{h h k k} J g F n) =
    convert_map@{h k k} K w E T (g ∘ J) n (g z) (ap@{k} g (H x)) (ap@{k} g (H y))
      (apd@{h k k} (B:=line K T (g ∘ J) (g z)) (λ b ↦ ap@{k} g (H b)) w).
  Proof.
    destruct n using eq_dom_rect. destruct F using eq_dom_rect.
    destruct E using eq_dom_rect. elim w. intro b. exact (at_start_image@{h k k} g (H b)).
  Defined.
End OrdinaryImages.
