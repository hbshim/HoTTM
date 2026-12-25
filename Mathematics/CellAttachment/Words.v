(** Word compilation and its compatibility with the public edge rules. *)
From HoTTM.Mathematics.CellAttachment Require Export Boundary.

Definition times {X Y : Type} (f : X → Y) {x y z : X} {p : x = y} {q : y = z}
  {a : f x = f y} {b : f y = f z} (l : ap f p = a) (r : ap f q = b) :
  ap f (p · q)%_eq = (a · b)%_eq :=
  (ap_concat f p q · pair_action Eq.concat l r)%_eq.
Definition negative {X Y : Type} (f : X → Y) {x y : X} {p : x = y}
  {a : f x = f y} (l : ap f p = a) : ap f p⁻¹%_eq = a⁻¹%_eq :=
  (ap_inv f p · ap Eq.inv l)%_eq.

Section Display.
  Context {X Y : Type} (J : X → Y) (P : Y → Type) (f : ∏ t, P (J t))
    {x y z : X} {p : x = y} {q : y = z} {a : J x = J y} {b : J y = J z}
    (F : ap J p = a) (G : ap J q = b).

  Definition edge {d : over P (f x) (f y) a}
    (l : apd f p = Equiv.inverse (lift_reindex_eq_equiv J P F) d) :
    lift_reindex_eq_equiv J P F (apd f p) = d :=
    (ap (lift_reindex_eq_equiv J P F) l ·
     Equiv.counit (lift_reindex_eq_equiv J P F) d)%_eq.

  Context {d : over P (f x) (f y) a} {e : over P (f y) (f z) b}
    (m : lift_reindex_eq_equiv J P F (apd f p) = d)
    (n : lift_reindex_eq_equiv J P G (apd f q) = e).

  Definition product :
    lift_reindex_eq_equiv J P (times J F G) (apd f (p · q)%_eq) = Sig.lift_concat d e.
  Proof.
    destruct m using eq_dom_rect. destruct n using eq_dom_rect.
    destruct F using eq_dom_rect. destruct G using eq_dom_rect.
    clear m n F G d e a b. revert z q. elim p. intros u v q. elim q. intro t. exact (refl _).
  Defined.
  Definition opposite :
    lift_reindex_eq_equiv J P (negative J F) (apd f p⁻¹%_eq) = Sig.lift_inv d.
  Proof.
    destruct m using eq_dom_rect. destruct F using eq_dom_rect.
    elim p. intro t. exact (refl _).
  Defined.
End Display.

Definition dtimes {Y : Type} {P : Y → Type} (g : ∏ y, P y)
  {x y z : Y} {a : x = y} {b : y = z}
  {d : over P (g x) (g y) a} {e : over P (g y) (g z) b}
  (l : apd g a = d) (r : apd g b = e) :
  apd g (a · b)%_eq = Sig.lift_concat d e :=
  (apd_concat g a b · Sig.lift_concat2 l r)%_eq.
Definition dnegative {Y : Type} {P : Y → Type} (g : ∏ y, P y)
  {x y : Y} {a : x = y} {d : over P (g x) (g y) a}
  (l : apd g a = d) : apd g a⁻¹%_eq = Sig.lift_inv d :=
  (apd_inv g a · ap Sig.lift_inv l)%_eq.

Section Coherence.
  Context {X Y : Type} (J : X → Y) {x y z : X} {p : x = y} {q : y = z}
    {a : J x = J y} {b : J y = J z} (F : ap J p = a) (G : ap J q = b).
  Section Ordinary.
    Context {T : Type} (g : Y → T) {d : g (J x) = g (J y)} {e : g (J y) = g (J z)}
      (m : ap (g ∘ J) p = d) (n : ap (g ∘ J) q = e).
    Definition compare_product :
      compare_map J g (times J F G) (times (g ∘ J) m n) =
      times g (compare_map J g F m) (compare_map J g G n).
    Proof.
      destruct m using eq_dom_rect. destruct n using eq_dom_rect.
      destruct F using eq_dom_rect. destruct G using eq_dom_rect.
      clear m n F G d e a b. revert z q. elim p. intros u v q. elim q. intro t. exact (refl _).
    Defined.
    Definition compare_opposite :
      compare_map J g (negative J F) (negative (g ∘ J) m) =
      negative g (compare_map J g F m).
    Proof.
      destruct m using eq_dom_rect. destruct F using eq_dom_rect.
      elim p. intro t. exact (refl _).
    Defined.
  End Ordinary.
  Section Dependent.
    Context {P : Y → Type} (g : ∏ y, P y)
      {d : over P (g (J x)) (g (J y)) a} {e : over P (g (J y)) (g (J z)) b}
      (m : lift_reindex_eq_equiv J P F (apd (λ t ↦ g (J t)) p) = d)
      (n : lift_reindex_eq_equiv J P G (apd (λ t ↦ g (J t)) q) = e).
    Definition compare_dproduct :
      compare J g (times J F G) (product J P (λ t ↦ g (J t)) F G m n) =
      dtimes g (compare J g F m) (compare J g G n).
    Proof.
      destruct m using eq_dom_rect. destruct n using eq_dom_rect.
      destruct F using eq_dom_rect. destruct G using eq_dom_rect.
      clear m n F G d e a b. revert z q. elim p. intros u v q. elim q. intro t. exact (refl _).
    Defined.
    Definition compare_dopposite :
      compare J g (negative J F) (opposite J P (λ t ↦ g (J t)) F m) =
      dnegative g (compare J g F m).
    Proof.
      destruct m using eq_dom_rect. destruct F using eq_dom_rect.
      elim p. intro t. exact (refl _).
    Defined.
  End Dependent.
End Coherence.

(** Changing the two comparisons themselves, with their endpoints fixed. *)
Definition replace {U V W : Type} (R : U → V → W)
  {a b : U} {c d : V} {s : W} (l : a = b) (r : c = d)
  (h : R a c = s) : R b d = s :=
  ((pair_action R l r)⁻¹ · h)%_eq.
