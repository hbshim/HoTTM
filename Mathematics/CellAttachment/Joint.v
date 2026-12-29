(** Two recursive arguments in a based loop. The two values descend
    together along the diagonal of the sequence of pairs. *)
From HoTTM.Mathematics.CellAttachment Require Import Descent.
From HoTTM.Mathematics.CellAttachment Require Diagonal.

Section Pair.
  Context {A : Type} (P : A → Type).
  Definition values (w : A × A) := P w.1 × P w.2.
  Context {x x' y y' : A} (p : x = x') (q : y = y').
  Definition together {a : P x} {a' : P x'} {b : P y} {b' : P y'}
    (l : Sig.lift P p a a') (r : Sig.lift P q b b') :
    Sig.lift values (Diagonal.pair_eq p q) (a,b) (a',b').
  Proof.
    revert a a' b b' l r. elim p. intro i. elim q. intros j a a' b b' l r.
    exact (pair_action (λ v w ↦ (v,w) : P i × P j) l r).
  Defined.
End Pair.
Section Paired.
  Context {A : Type} (P : A → Type) {x x' y y' : A} (p : x = x') (q : y = y').
  Definition together_beta (s : ∏ t, P t)
    {l : Sig.lift P p (s x) (s x')} {r : Sig.lift P q (s y) (s y')}
    (L : apd s p = l) (R : apd s q = r) :
    apd (λ w : A × A ↦ (s w.1,s w.2) : values P w) (Diagonal.pair_eq p q) = together P p q l r.
  Proof.
    elim L using eq_dom_rect. elim R using eq_dom_rect.
    elim p. intro i. elim q. intro j. exact (refl _).
  Defined.
End Paired.

Definition back {T : Type} (R : T → Type) (H : ∏ t, R t)
  {x y : T} (p : x = y) {a : R x} (q : H y = transport R p a) : H x = a.
Proof. revert a q. elim p. intros t a q. exact q. Defined.

Local Notation S := Nat.succ.
Local Notation O := Nat.zero.
Fixpoint X (n : Nat) : Type :=
  match n with
  | Nat.zero => Zero
  | Nat.succ k => Bouquet (X k × X k)
  end.
Definition step : ∏ n, X n → X (S n) :=
  Nat.Nat_rect (λ n ↦ X n → X (S n))
    (Zero_rect (λ _ ↦ X (S O))) (λ _ f ↦ send (λ z ↦ (f z.1, f z.2))).
Definition C := TypeSequence.colimit X step.
Local Notation i := (@TypeSequence.incl X step).
Local Notation g := (@TypeSequence.cocone X step).
Definition b : C := i (S O) Bouquet.center.
Definition anchor : ∏ n, b = i (S n) Bouquet.center :=
  Nat.Nat_rect (λ n ↦ b = i (S n) Bouquet.center)
    (refl b) (λ n a ↦ (a · g (S n) Bouquet.center)%_eq).

Definition turns n := based (i (S n)) (anchor n).
Definition layer (P : C → Type) n := ∏ x : X n, P (i n x).
Definition frame n := connect (Diagonal.next step n) (i (S (S n))) (i (S n)) (g (S n)) b (anchor n).
Definition coherent n := (frame n).1.

Local Notation D := (Diagonal.D step).
Local Notation j := (@TypeSequence.incl (@Diagonal.pairs X) (Diagonal.next step)).
Local Notation h := (@TypeSequence.cocone (@Diagonal.pairs X) (Diagonal.next step)).
Local Notation inc := (Diagonal.pair step).
Definition turn := @TypeSequence.rec (@Diagonal.pairs X) (Diagonal.next step) (b = b) turns coherent.
Definition turn_cocone :=
  @TypeSequence.rec_beta_cocone (@Diagonal.pairs X) (Diagonal.next step) (b = b) turns coherent.
Definition unpack := Diagonal.extend step (λ _ ↦ b = b) turn.
Definition edge (x y : C) := unpack (x,y).
Definition edge_at := Diagonal.restrict step (λ _ ↦ b = b) turn.

Section Recursive.
  Context (P : C → Type) (u : P b)
    (d : ∏ (x y : C), P x → P y → Sig.lift P (edge x y) u u).
  Local Notation R := (over P u u).
  Definition Q (z : D) := values P (inc z).
  Definition method (w : C × C) : values P w → R (unpack w).
  Proof. destruct w as [x y]. intro v. exact (d x y v.1 v.2). Defined.
  Definition datum (z : D) (v : Q z) : R (turn z) :=
    transport R (edge_at z) (method (inc z) v).
  Definition methods n (s : layer P n) (z : X n × X n) : R (turns n z) :=
    datum (j n z) (s z.1,s z.2).
  Definition stages : ∏ n, layer P n :=
    Nat.Nat_rect (layer P) (Zero_rect (λ x ↦ P (i O x)))
      (λ n s ↦ stage (i (S n)) (anchor n) P u (methods n s)).
  Definition ops n := methods n (stages n).
  Definition marked n := mark_stage (i (S n)) (anchor n) P u (ops n).
  Definition transition n (x : X n) :=
    Sig.lift P (g n x) (stages n x) (stages (S n) (step n x)).
  Definition cross n (t : ∏ x, transition n x) (z : X n × X n) :=
    Equiv.inverse (lift_reindex_eq_equiv inc (values P) (Diagonal.pair_step step n z))
      (together P (g n z.1) (g n z.2) (t z.1) (t z.2)).
  Definition compat n (t : ∏ x, transition n x) (z : X n × X n) :=
    lift_data turn Q R datum (h n z) (turn_cocone n z) (cross n t z).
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

  Definition both (w : C × C) : values P w := (section w.1, section w.2).
  Definition paired (z : D) := both (inc z).
  Definition cross_beta n (z : X n × X n) : apd paired (h n z) = cross n (glue n) z :=
    (apd_reindex_eq inc (values P) (Diagonal.pair_step step n z) both ·
      ap (Equiv.inverse (lift_reindex_eq_equiv inc (values P) (Diagonal.pair_step step n z)))
        (together_beta P (g n z.1) (g n z.2) section
          (TypeSequence.rect_beta_cocone X step P stages glue n z.1)
          (TypeSequence.rect_beta_cocone X step P stages glue n z.2)))%_eq.
  Definition AtPair z := apd section (turn z) = datum z (paired z).
  Definition overlap n (z : X n × X n) :
    Sig.lift AtPair (h n z) (beta_incl n z) (beta_incl (S n) (Diagonal.next step n z)) :=
    follow turn Q R datum paired (λ p ↦ apd section p) (h n z) (turn_cocone n z)
      (cross_beta n z) (beta_incl n z) (beta_incl (S n) (Diagonal.next step n z))
      ((squares n (spokes n)).2 z).
  Definition beta_pair : ∏ z, AtPair z :=
    @TypeSequence.rect (@Diagonal.pairs X) (Diagonal.next step) AtPair beta_incl overlap.
  Definition Rule w := apd section (unpack w) = method w (both w).
  Definition at_pair z : Rule (inc z) :=
    back R (λ p ↦ apd section p) (edge_at z) (beta_pair z).
  Definition beta_edge (x y : C) : apd section (edge x y) = d x y (section x) (section y) :=
    Diagonal.extend step Rule at_pair (x,y).
End Recursive.

Section Recursion.
  Context (Y : Type) (u : Y) (d : C → C → Y → Y → u = u).
  Definition lifted x y v w := (transportconst (edge x y) u · d x y v w)%_eq.
  Definition run := section (λ _ ↦ Y) u lifted.
  Definition beta_run x y : ap run (edge x y) = d x y (run x) (run y).
  Proof.
    apply (Eq.lcancel (transportconst (edge x y) u)).
    lhs (apd run (edge x y)).
    - inverse. exact (lower_beta run (edge x y)).
    - exact (beta_edge (λ _ ↦ Y) u lifted x y).
  Defined.
End Recursion.
