(** A labelled loop in fiber i can depend on a point in any specified
    fiber. The entire family advances at once. No order on indices,
    identification of fibers or choice of transports is required. *)
From HoTTM.Mathematics.CellAttachment Require Import Descent.

Local Notation S := Nat.succ.
Local Notation O := Nat.zero.
Section Mixed.
  Context (I : Type) (L : I → Type) (next : ∏ i, L i → I).
  Fixpoint X (n : Nat) : I → Type :=
    match n with
    | Nat.zero => λ _ ↦ Zero
    | Nat.succ k => λ i ↦ Bouquet (∑ l : L i, X k (next i l))
    end.
  Definition labels n i := ∑ l : L i, X n (next i l).
  Definition step : ∏ n i, X n i → X (S n) i :=
    Nat.Nat_rect (λ n ↦ ∏ i, X n i → X (S n) i)
      (λ i ↦ Zero_rect (λ _ ↦ X (S O) i))
      (λ n f i ↦ send (λ z : labels n i ↦ (z.1,f (next i z.1) z.2) : labels (S n) i)).
  Definition at_index i n := X n i.
  Definition advance i n := step n i.
  Definition C i := TypeSequence.colimit (at_index i) (advance i).
  Definition leg i := @TypeSequence.incl (at_index i) (advance i).
  Definition seam i := @TypeSequence.cocone (at_index i) (advance i).
  Definition b i : C i := leg i (S O) Bouquet.center.
  Definition anchor i : ∏ n, b i = leg i (S n) Bouquet.center :=
    Nat.Nat_rect (λ n ↦ b i = leg i (S n) Bouquet.center)
      (refl (b i)) (λ n a ↦ (a · seam i (S n) Bouquet.center)%_eq).
  Definition turns i n := based (leg i (S n)) (anchor i n).
  Definition move_label i n (z : labels n i) : labels (S n) i :=
    (z.1,step n (next i z.1) z.2).
  Definition frame i n := connect (move_label i n) (leg i (S (S n))) (leg i (S n))
    (seam i (S n)) (b i) (anchor i n).
  Definition coherent i n := (frame i n).1.
  Definition turn i (l : L i) : C (next i l) → (b i = b i) :=
    @TypeSequence.rec (at_index (next i l)) (advance (next i l)) _
      (λ n x ↦ turns i n (l,x)) (λ n x ↦ coherent i n (l,x)).
  Definition turn_seam i (l : L i) :=
    @TypeSequence.rec_beta_cocone (at_index (next i l)) (advance (next i l)) (b i = b i)
      (λ n x ↦ turns i n (l,x)) (λ n x ↦ coherent i n (l,x)).

  Section Dependent.
    Context (P : ∏ i, C i → Type) (u : ∏ i, P i (b i))
      (d : ∏ i l (x : C (next i l)), P (next i l) x → Sig.lift (P i) (turn i l x) (u i) (u i)).
    Definition R i := over (P i) (u i) (u i).
    Definition layer n := ∏ i (x : X n i), P i (leg i n x).
    Definition methods n (s : layer n) i (z : labels n i) : R i (turns i n z).
    Proof. destruct z as [l x]. exact (d i l (leg (next i l) n x) (s (next i l) x)). Defined.
    Definition stages : ∏ n, layer n :=
      Nat.Nat_rect layer (λ i ↦ Zero_rect (λ x ↦ P i (leg i O x)))
        (λ n s i ↦ stage (leg i (S n)) (anchor i n) (P i) (u i) (methods n s i)).
    Definition ops i n := methods n (stages n) i.
    Definition marked i n := mark_stage (leg i (S n)) (anchor i n) (P i) (u i) (ops i n).
    Definition transition n i (x : X n i) :=
      Sig.lift (P i) (seam i n x) (stages n i x) (stages (S n) i (step n i x)).
    Definition compat n (t : ∏ i x, transition n i x) i (z : labels n i) :
      Sig.lift (R i) (coherent i n z) (ops i n z) (ops i (S n) (move_label i n z)).
    Proof.
      destruct z as [l x].
      exact (lift_data (turn i l) (P (next i l)) (R i) (d i l)
        (seam (next i l) n x) (turn_seam i l n x) (t (next i l) x)).
    Defined.
    Definition extend n (t : ∏ i x, transition n i x) i :=
      ((frame i n).2 (P i)).1 (u i) (ops i n) (ops i (S n)) (compat n t i)
        (stages (S n) i) (stages (S (S n)) i) (marked i n) (marked i (S n)).
    Definition glue : ∏ n i x, transition n i x :=
      Nat.Nat_rect (λ n ↦ ∏ i x, transition n i x) (λ i ↦ Zero_rect (transition O i)) extend.
    Definition section i : ∏ z, P i z := @TypeSequence.rect (at_index i) (advance i) (P i)
      (λ n ↦ stages n i) (λ n ↦ glue n i).
    Definition beta_b i : section i (b i) = u i := refl _.
    Definition beta_seam i := @TypeSequence.rect_beta_cocone (at_index i) (advance i) (P i)
      (λ n ↦ stages n i) (λ n ↦ glue n i).
    Definition radial i n :=
      radial_eq (leg i (S n)) (anchor i n) (P i) (section i) (ops i n) (marked i n).
    Definition squares i n :=
      ((frame i n).2 (P i)).2 (section i) (ops i n) (ops i (S n)) (compat n (glue n) i)
        (marked i n) (marked i (S n)) (beta_seam i (S n)).
    Definition spokes i : ∏ n, radial i n :=
      Nat.Nat_rect (radial i) (refl _) (λ n α ↦ (squares i n α).1).
    Definition beta_incl i n :=
      observed (leg i (S n)) (anchor i n) (P i) (section i) (ops i n) (marked i n) (spokes i n).
    Section AtLabel.
      Context (i : I) (l : L i).
      Local Notation j := (next i l).
      Definition Rule x := apd (section i) (turn i l x) = d i l x (section j x).
      Definition at_stage n (x : X n j) := beta_incl i n (l,x).
      Definition overlap n (x : X n j) :
        Sig.lift Rule (seam j n x) (at_stage n x) (at_stage (S n) (step n j x)) :=
        follow (turn i l) (P j) (R i) (d i l) (section j) (λ p ↦ apd (section i) p)
          (seam j n x) (turn_seam i l n x) (beta_seam j n x)
          (at_stage n x) (at_stage (S n) (step n j x)) ((squares i n (spokes i n)).2 (l,x)).
      Definition beta_turn : ∏ x : C j, apd (section i) (turn i l x) = d i l x (section j x) :=
        @TypeSequence.rect (at_index j) (advance j) Rule at_stage overlap.
    End AtLabel.
  End Dependent.

  Section Recursion.
    Context (Y : Type) (u : I → Y) (d : ∏ i l, C (next i l) → Y → u i = u i).
    Definition lifted i l x v := (transportconst (turn i l x) (u i) · d i l x v)%_eq.
    Definition run := section (λ _ _ ↦ Y) u lifted.
    Definition beta_run i l x : ap (run i) (turn i l x) = d i l x (run (next i l) x).
    Proof.
      apply (Eq.lcancel (transportconst (turn i l x) (u i))).
      lhs (apd (run i) (turn i l x)).
      - inverse. exact (lower_beta (run i) (turn i l x)).
      - exact (beta_turn (λ _ _ ↦ Y) u lifted i l x).
    Defined.
  End Recursion.
End Mixed.
