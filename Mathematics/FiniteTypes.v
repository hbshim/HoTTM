From HoTTM.Mathematics Require Export Arithmetic.LeastWitness.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.

(** Finite types. An enumeration is data. Finiteness remembers only its mere existence. *)
Definition Enumeration@{u |} (A : Type@{u}) : Type@{u} :=
  ∑ n : Nat@{u}, Equiv A (Fin@{u} n).
(** @math [1.2.50] A finite enumeration exists, without fixing one. *)
Definition is_finite@{u |} (A : Type@{u}) : Type@{u} :=
  PropTrunc@{_ _ u _ _ u} (Enumeration A).

(* Reindexing an enumeration keeps its Fin indices in Type@{0} when the two carriers
   or the supplied equivalence live in different universes. *)
Definition reindex_enumeration {A : Type} {B : Type}
  (e : Equiv A B) {n : ℕ} (v : Equiv B (Fin n)) : Equiv A (Fin n).
Proof.
  refine '(equivalence_from_inverses (λ x ↦ v (e x)) (λ i ↦ Equiv.inverse e (Equiv.inverse v i)) _ _).
  - intro x. exact (map_small_eq (id A) (Equiv.unit e x) · map_small_eq (Equiv.inverse e) (Equiv.unit v (e x)))%_eq.
  - intro i. exact (map_small_eq (Equiv.map v) (Equiv.counit e (Equiv.inverse v i)) · map_small_eq (id (Fin n)) (Equiv.counit v i))%_eq.
Defined.

Definition finite_under_equiv {A : Type} {B : Type} (e : Equiv A B) :
  is_finite A → is_finite B :=
  PropTrunc_rec prop_trunc_is_prop (λ w ↦ ptr (w.1,reindex_enumeration (equiv_inverse e) w.2)).

Definition fin_value {n : ℕ} (i : Fin n) : ℕ :=
  @Nat.Fin_rect (λ _ _ ↦ ℕ) (λ _ ↦ 0) (λ _ _ k ↦ Nat.succ k) n i.
(* The index and its numerical value can live in either order. The
   three case analyses have a common motive bound j. The dependent
   case rule uses two higher levels to quantify over such motives. *)
Definition fin_value_injective@{u v j k h | u <= j, v <= j, j < k, k < h} :
  ∏ n (i l : Fin@{u} n), fin_value@{u v} i = fin_value@{u v} l → i=l.
Proof.
  refine '(Nat.Nat_rect@{u j} (λ n ↦ ∏ i j : Fin n, fin_value i = fin_value j → i=j) _ _).
  - intros i. exact (disprove@{j 0} (Nat.fin_empty@{u 0 h j 0} i)).
  - intros n ih. refine '(NaturalArithmetic.fin_cases@{u j h k 0 j} _ _ _).
    + refine '(NaturalArithmetic.fin_cases@{u j h k 0 j} _ _ _).
      * exact (λ _ ↦ refl _).
      * intros j p. exact (disprove@{j 0} (succ_ne_zero@{v j 0 h j 0} p⁻¹%_eq)).
    + intro i. refine '(NaturalArithmetic.fin_cases@{u j h k 0 j} _ _ _).
      * intro p. exact (disprove@{j 0} (succ_ne_zero@{v j 0 h j 0} p)).
      * intros j p. exact (ap Nat.next (ih i j (ap nat_pred p))).
Defined.
Definition fin_decides_equality (n : ℕ) : equality_decision (Fin n) :=
  λ i j ↦ decide_along (fin_value_injective n i j) (ap fin_value)
              (nat_eq_dec (fin_value i) (fin_value j)).
Definition enumeration_decides_equality {A : Type} (w : Enumeration A) : equality_decision A :=
  λ x y ↦ decide_along (λ p ↦ (Equiv.unit w.2 x · map_small_eq (Equiv.inverse w.2) p · (Equiv.unit w.2 y)⁻¹)%_eq)
    (map_small_eq (Equiv.map w.2)) (fin_decides_equality w.1 (w.2 x) (w.2 y)).
Definition finite_is_set {A : Type} (f : is_finite A) : is_set A.
Proof.
  refine '(PropTrunc_rec _ _ f).
  - intros h k. refine '(funext_equiv _ _ _). intro x.
    refine '(funext_equiv _ _ _). intro y.
    exact (forall_prop (λ p ↦ forall_prop (λ q ↦ prop_is_set (h x y) p q)) _ _).
  - intro w. exact (decidable_equality_is_set (enumeration_decides_equality w)).
Defined.

Definition finite_decides_equality {A : Type} (f : is_finite A) : equality_decision A :=
  λ x y ↦ PropTrunc_rec (HProp.witness (decidability_prop HProp.literal {| carrier := x=y; witness := finite_is_set f x y |}))
    (λ w ↦ enumeration_decides_equality w x y) f.

Section Transposition.
  Context {A} (dec : equality_decision A) (a b : A).
  Definition exchange (x : A) := choose_if (dec x a) b (choose_if (dec x b) a x).
  Definition exchange_left : exchange a = b := choose_yes _ (refl a) _ _.
  Definition exchange_right : exchange b = a.
  Proof.
    elim (dec b a) using Sum.Sum_rect.
    - intro p. exact (choose_yes _ p _ _ · p)%_eq.
    - intro h. exact (choose_no _ h _ _ · choose_yes _ (refl b) _ _)%_eq.
  Defined.
  Definition exchange_fixed x (h : unequal x a) (k : unequal x b) : exchange x = x :=
    (choose_no _ h _ _ · choose_no _ k _ _)%_eq.
  Definition exchange_twice x : exchange (exchange x) = x.
  Proof.
    elim (dec x a) using Sum.Sum_rect.
    - intro p. exact (ap (λ y ↦ exchange (exchange y)) p · ap exchange exchange_left · exchange_right · p⁻¹)%_eq.
    - intro h. elim (dec x b) using Sum.Sum_rect.
      + intro p. exact (ap (λ y ↦ exchange (exchange y)) p · ap exchange exchange_right · exchange_left · p⁻¹)%_eq.
      + intro k. exact (ap exchange (exchange_fixed x h k) · exchange_fixed x h k)%_eq.
  Defined.
  Definition transposition : A ≃ A := quasi_invertible_map_to_equiv
    QuasiInvertibleMap.literal {| map := exchange; inverse := exchange; unit := λ x ↦ (exchange_twice x)⁻¹%_eq;
       counit := exchange_twice |}.
End Transposition.

Definition next_not_first {n : ℕ} (i : Fin n) : unequal (Nat.next i) Nat.first :=
  λ p ↦ succ_ne_zero (ap fin_value p).
Definition tail_index {n : ℕ} (j : Fin (Nat.succ n)) : unequal j Nat.first → Fin n :=
  NaturalArithmetic.fin_cases _ (λ h ↦ disprove (h (refl _))) (λ i _ ↦ i) j.
Definition next_tail {n : ℕ} (j : Fin (Nat.succ n)) :
  ∏ h : unequal j Nat.first, Nat.next (tail_index j h) = j :=
  NaturalArithmetic.fin_cases _ (λ h ↦ disprove (h (refl _))) (λ i _ ↦ refl _) j.

(** Move the image of the first point to the first point before deleting it on each side. *)
Definition finite_injection_bound : ∏ n m : ℕ, ∏ f : Fin n → Fin m, injective f → nat_le n m.
Proof.
  refine '(Nat.Nat_rect (λ n ↦ ∏ m, ∏ f : Fin n → Fin m, injective f → nat_le n m) _ _).
  - intros m f h. exact (m,refl m).
  - intros n ih [|m] f h. exact (disprove (Nat.fin_empty (f Nat.first))).
    pose (e := transposition (fin_decides_equality _) (f Nat.first) Nat.first).
    pose (g := λ i ↦ e (f (Nat.next i))).
    assert (away : ∏ i, unequal (g i) Nat.first).
    { intros i p. apply (next_not_first i). apply h. apply (equiv_injective e).
      exact (p · (exchange_left _ _ _)⁻¹)%_eq. }
    pose (k := λ i ↦ tail_index (g i) (away i)).
    assert (inj : injective k).
    { intros i j p. apply (fin_value_injective _). apply (@ap _ _ nat_pred (Nat.succ (fin_value i)) (Nat.succ (fin_value j))).
      apply (@ap _ _ (@fin_value (Nat.succ n)) (Nat.next i) (Nat.next j)). apply h. apply (equiv_injective e).
      exact ((next_tail _ _)⁻¹ · ap Nat.next p · next_tail _ _)%_eq. }
    exact (NaturalNumber.le_succ (ih m k inj)).
Defined.
Definition fin_cardinality_unique {m n : ℕ} (e : Fin m ≃ Fin n) : m=n :=
  let bound := finite_injection_bound in
  natural_le_antisym m n (bound m n (Equiv.map e) (λ _ _ ↦ equiv_injective e))
    (bound n m (Equiv.inverse e) (λ _ _ ↦ equiv_injective (equiv_inverse e))).

Definition cardinal_description@{u |} (A : Type@{u}) : Type@{u} :=
  ∑ n : Nat@{u}, PropTrunc@{_ _ u _ _ u} (Equiv A (Fin@{u} n)).
Definition cardinal_description_is_prop (A : Type) : is_prop (cardinal_description A).
Proof.
  intros u v. apply (subtype_eq (λ _ ↦ prop_trunc_is_prop)).
  refine '(PropTrunc_rec (nat_is_set _ _) _ u.2). intro e.
  refine '(PropTrunc_rec (nat_is_set _ _) _ v.2). intro f.
  exact (fin_cardinality_unique (equiv_compose (equiv_inverse e) f)).
Defined.
Definition finite_cardinal_description {A : Type} : is_finite A → cardinal_description A :=
  PropTrunc_rec (cardinal_description_is_prop A) (λ w : Enumeration A ↦ (w.1,ptr w.2)).
Definition cardinal {A : Type} (f : is_finite A) : ℕ := (finite_cardinal_description f).1.
Definition cardinal_of_enumeration {A : Type} (f : is_finite A) (n : ℕ) (e : A ≃ Fin n) : cardinal f = n :=
  ap Sig.pr1 (cardinal_description_is_prop A (finite_cardinal_description f) (n,ptr e)).
(** @math [1.2.60] The number of elements survives a change of presentation. *)
Definition cardinal_eq_of_equiv {A : Type} {B : Type} (f : is_finite A) (g : is_finite B) (e : A ≃ B) : cardinal f = cardinal g :=
  PropTrunc_rec (nat_is_set _ _) (λ k ↦ cardinal_of_enumeration f _ (reindex_enumeration e k))
    (finite_cardinal_description g).2.

Definition sum_map {A B C D : Type} (f : A → C) (g : B → D) :
  Sum A B → Sum C D := Sum.Sum_rect _ _ _ (λ x ↦ Sum.inl (f x)) (λ y ↦ Sum.inr (g y)).
Definition sum_equivalence {A B C D} (e : A ≃ C) (d : B ≃ D) : Sum A B ≃ Sum C D.
Proof.
  apply (equivalence_from_inverses (sum_map (Equiv.map e) (Equiv.map d)) (sum_map (Equiv.inverse e) (Equiv.inverse d))).
  - intros [a|b]. exact (ap Sum.inl (Equiv.unit e a)). exact (ap Sum.inr (Equiv.unit d b)).
  - intros [c|v]. exact (ap Sum.inl (Equiv.counit e c)). exact (ap Sum.inr (Equiv.counit d v)).
Defined.

Definition fin_sum : ∏ n m : ℕ, Sum (Fin n) (Fin m) ≃ Fin (n+m).
Proof.
  refine '(Nat.Nat_rect (λ n ↦ ∏ m, Sum (Fin n) (Fin m) ≃ Fin (n+m)) _ _).
  - intro m. apply (equivalence_from_inverses (Sum.Sum_rect _ _ _ (λ i ↦ disprove (Nat.fin_empty i)) (id (Fin m))) Sum.inr).
    + intros [i|j]. exact (disprove (Nat.fin_empty i)). exact (refl _).
    + intro j. exact (refl _).
  - intros n ih m. pose (e := ih m).
    pose (insert := sum_map (@Nat.next n) (id (Fin m))).
    pose (f := Sum.Sum_rect _ _ (λ _ ↦ Fin (Nat.succ (n+m)))
      (NaturalArithmetic.fin_cases _ Nat.first (λ i ↦ Nat.next (e (Sum.inl i))))
      (λ j ↦ Nat.next (e (Sum.inr j)))).
    pose (g := NaturalArithmetic.fin_cases (λ _ : Fin (Nat.succ (n+m)) ↦ Sum (Fin (Nat.succ n)) (Fin m)) (Sum.inl Nat.first)
      (λ k ↦ insert (Equiv.inverse e k))).
    apply (equivalence_from_inverses f g).
    + intros [i|j].
      * revert i. refine '(NaturalArithmetic.fin_cases (λ i ↦ Sum.inl i=g (f (Sum.inl i))) (refl _) _).
        intro i. exact (ap insert (Equiv.unit e (Sum.inl i))).
      * exact (ap insert (Equiv.unit e (Sum.inr j))).
    + refine '(NaturalArithmetic.fin_cases (λ i ↦ f (g i)=i) (refl _) _). intro k.
      assert (s : ∏ t, f (insert t)=Nat.next (e t)).
      { intros [i|j]. exact (refl _). exact (refl _). }
      exact (s _ · ap Nat.next (Equiv.counit e k))%_eq.
Defined.

(** A finite tuple is equivalently a function on a finite index type.
    Both maps compute at the first index and at a successor. *)
Fixpoint finite_tuple (A : Type) (n : ℕ) : Type :=
  match n with Nat.zero => One | Nat.succ k => A × finite_tuple A k end.

Fixpoint tabulate {A : Type} (n : ℕ) : (Fin n → A) → finite_tuple A n :=
  match n with
  | Nat.zero => λ _ ↦ One.pt
  | Nat.succ k => λ f ↦ (f Nat.first, tabulate k (λ i ↦ f (Nat.next i)))
  end.

Fixpoint tuple_entry {A : Type} (n : ℕ) : finite_tuple A n → Fin n → A :=
  match n with
  | Nat.zero => λ _ i ↦ disprove (Nat.fin_empty i)
  | Nat.succ k => λ t ↦ NaturalArithmetic.fin_cases (λ _ ↦ A) t.1 (tuple_entry k t.2)
  end.

Definition entry_tabulate {A : Type} : ∏ n (f : Fin n → A) i, tuple_entry n (tabulate n f) i = f i.
Proof.
  induction n as [|n ih].
  - intros f i. exact (disprove (Nat.fin_empty i)).
  - intro f. refine '(NaturalArithmetic.fin_cases
      (λ i ↦ tuple_entry (Nat.succ n) (tabulate (Nat.succ n) f) i = f i) (refl _) _).
    intro i. exact (ih (λ j ↦ f (Nat.next j)) i).
Defined.

Definition tabulate_entry {A : Type} : ∏ n (t : finite_tuple A n), tabulate n (tuple_entry n t) = t.
Proof.
  induction n as [|n ih].
  - intros [ ]. exact (refl _).
  - intros [x xs]. exact (ap (λ s : finite_tuple A n ↦ @Sig.pair _ (λ _ : A ↦ finite_tuple A n) x s) (ih xs)).
Defined.

Definition finite_tuple_equiv (A : Type) (n : ℕ) : finite_tuple A n ≃ (Fin n → A) :=
  equivalence_from_inverses (tuple_entry n) (tabulate n)
    (λ t ↦ (tabulate_entry n t)⁻¹%_eq) (λ f ↦ funext_equiv _ _ (entry_tabulate n f)).

Definition finite_tuple_identity (A : Type) (n : ℕ) : finite_tuple A n = (Fin n → A) :=
  ua (finite_tuple_equiv A n).

Definition update_entry {A : Type} {n : ℕ} (f : Fin n → A) (i : Fin n) (x : A) (j : Fin n) : A :=
  match fin_decides_equality n i j with Sum.inl _ => x | Sum.inr _ => f j end.

Theorem updated_entry {A : Type} {n : ℕ} (f : Fin n → A) (i : Fin n) (x : A) :
  update_entry f i x i = x.
Proof.
  unfold update_entry. destruct (fin_decides_equality n i i) as [p|absent].
  - exact (refl x).
  - exact (disprove (absent (refl i))).
Defined.

Definition append_entries {A : Type} {m n : ℕ} (f : Fin m → A) (g : Fin n → A) (i : Fin (m+n)) : A :=
  Sum.Sum_rect _ _ (λ _ ↦ A) f g (Equiv.inverse (fin_sum m n) i).

Definition append_constant_entries {A : Type} (m n : ℕ) (x : A) (i : Fin (m+n)) :
  append_entries (λ _ ↦ x) (λ _ ↦ x) i = x.
Proof. unfold append_entries. destruct (Equiv.inverse (fin_sum m n) i); exact (refl x). Defined.

Definition sigma_fin_zero (P : Fin 0 → Type) : (∑ i, P i) ≃ Fin 0 :=
  equivalence_from_inverses Sig.pr1 (λ i ↦ disprove (Nat.fin_empty i))
    (λ u ↦ disprove (Nat.fin_empty u.1))
    (λ i ↦ disprove (Nat.fin_empty i)).
Definition sigma_fin_succ {n : ℕ} (P : Fin (Nat.succ n) → Type) :
  (∑ i, P i) ≃ Sum (P Nat.first) (∑ i, P (Nat.next i)).
Proof.
  pose (f := λ u : ∑ i, P i ↦ NaturalArithmetic.fin_cases
    (λ i ↦ P i → Sum (P Nat.first) (∑ j, P (Nat.next j)))
    Sum.inl (λ i x ↦ Sum.inr (i,x)) u.1 u.2).
  pose (g := Sum.Sum_rect _ _ (λ _ ↦ ∑ i, P i) (λ x ↦ (Nat.first,x))
                        (λ u : ∑ i, P (Nat.next i) ↦ (Nat.next u.1,u.2))).
  apply (equivalence_from_inverses f g).
  - intros [i x]. revert x. revert i. refine '(NaturalArithmetic.fin_cases (λ i ↦ ∏ x : P i, (i,x)=g (f (i,x))) _ _).
    + intro x. exact (refl _).
    + intros i x. exact (refl _).
  - intros [x|[i x]]. exact (refl _). exact (refl _).
Defined.
Definition finite_sum (n : ℕ) : (Fin n → ℕ) → ℕ :=
  Nat.Nat_rect (λ k ↦ (Fin k → ℕ) → ℕ) (λ _ ↦ 0)
    (λ k sum f ↦ f Nat.first + sum (λ i ↦ f (Nat.next i))) n.
Definition enumerate_sigma_fin : ∏ n (P : Fin n → Type) (w : ∏ i, Enumeration (P i)),
  (∑ i, P i) ≃ Fin (finite_sum n (λ i ↦ (w i).1)).
Proof.
  refine '(Nat.Nat_rect (λ n ↦ ∏ P : Fin n → Type, ∏ w : ∏ i, Enumeration (P i),
    (∑ i, P i) ≃ Fin (finite_sum n (λ i ↦ (w i).1))) _ _).
  - intros P w. exact (sigma_fin_zero P).
  - intros n ih P w. exact (equiv_compose (sigma_fin_succ P) (equiv_compose
    (sum_equivalence (w Nat.first).2 (ih (λ i ↦ P (Nat.next i)) (λ i ↦ w (Nat.next i)))) (fin_sum _ _))).
Defined.

(** @math [1.2.70] Finitely many mere inhabitants give a merely inhabited product. *)
Definition finite_choice_fin : ∏ n (P : Fin n → Type),
  (∏ i, PropTrunc (P i)) → PropTrunc (∏ i, P i).
Proof.
  refine '(Nat.Nat_rect (λ n ↦ ∏ P : Fin n → Type, (∏ i, PropTrunc (P i)) → PropTrunc (∏ i, P i)) _ _).
  - intros P h. exact (ptr (λ i ↦ disprove (Nat.fin_empty i))).
  - intros n ih P h. refine '(PropTrunc_rec prop_trunc_is_prop _ (h Nat.first)). intro x.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (ih (λ i ↦ P (Nat.next i)) (λ i ↦ h (Nat.next i)))).
    intro t. exact (ptr (NaturalArithmetic.fin_cases P x t)).
Defined.
Definition finite_sigma {A : Type} (f : is_finite A) (P : A → Type) (h : ∏ a, is_finite (P a)) :
  is_finite (∑ a, P a).
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ f). intros [n e]. revert h. revert P.
  refine '(transport (λ X ↦ ∏ P : X → Type, (∏ x, is_finite (P x)) → is_finite (∑ x, P x))
    (ua (equiv_inverse e)) _). intros P h.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (finite_choice_fin n _ h)).
  intro w. exact (ptr (_,enumerate_sigma_fin n P w)).
Defined.

Definition search_fin : ∏ n (P : Fin n → Type), (∏ i, decidable (P i)) → decidable (∑ i, P i).
Proof.
  refine '(Nat.Nat_rect (λ n ↦ ∏ P : Fin n → Type, (∏ i, decidable (P i)) → decidable (∑ i, P i)) _ _).
  - intros P h. exact (Sum.inr (λ w ↦ Nat.fin_empty w.1)).
  - intros n ih P h. elim (h Nat.first) using Sum.Sum_rect.
    + intro x. exact (Sum.inl (Nat.first,x)).
    + intro absent. elim (ih (λ i ↦ P (Nat.next i)) (λ i ↦ h (Nat.next i))) using Sum.Sum_rect.
      * intros [i x]. exact (Sum.inl (Nat.next i,x)).
      * intro no. apply Sum.inr. intro w. elim (sigma_fin_succ P w) using Sum.Sum_rect.
        exact absent. exact no.
Defined.
Definition search_enumeration {A : Type} (e : Enumeration A) (P : A → Type) (d : ∏ a, decidable (P a)) :
  decidable (∑ a, P a) :=
  decide_along (λ w : ∑ i, P (Equiv.inverse e.2 i) ↦ (Equiv.inverse e.2 w.1,w.2))
    (λ u : ∑ a, P a ↦ (e.2 u.1, transport P (Equiv.unit e.2 _) u.2))
    (search_fin e.1 _ (λ i ↦ d (Equiv.inverse e.2 i))).

Definition prop_enumeration (P : HProp) (d : decidable P) : Enumeration P.
Proof.
  elim d using Sum.Sum_rect.
  - intro p. exists 1. apply (equivalence_from_inverses (λ _ ↦ Nat.first) (λ _ ↦ p)).
    + intro x. apply (HProp.witness P).
    + refine '(NaturalArithmetic.fin_cases (λ i : Fin 1 ↦ Nat.first=i) (refl _) _). intro i. exact (disprove (Nat.fin_empty i)).
  - intro h. exists 0. apply (equivalence_from_inverses (λ x ↦ disprove (h x))
                            (λ i ↦ disprove (Nat.fin_empty i))).
    + intro x. exact (disprove (h x)).
    + intro i. exact (disprove (Nat.fin_empty i)).
Defined.
Definition finite_subset {A} (f : is_finite A) (P : A → HProp) (d : ∏ a, decidable (P a)) :
  is_finite (∑ a, P a) := finite_sigma f _ (λ a ↦ ptr (prop_enumeration (P a) (d a))).

(** Cardinality of a dependent sum is the sum of its fiber cardinalities. *)
(* A dependent pair can be rebuilt from its fields in any universe containing them. *)
Definition repack_total {A : Type} (P : A → Type) :
  Sig A P ≃ Sig A P.
Proof.
  refine '(equivalence_from_inverses (λ z ↦ (z.1,z.2)) (λ z ↦ (z.1,z.2)) _ _).
  - intros [x y]. exact (refl _).
  - intros [x y]. exact (refl _).
Defined.

Definition cardinal_sigma {A : Type} {n : ℕ} (e : Fin n ≃ A) (P : A → Type)
  (h : ∏ x, is_finite (P x)) (total : is_finite (Sig A P)) :
  cardinal total = finite_sum n (λ i ↦ cardinal (h (e i))).
Proof.
  refine '(PropTrunc_rec (nat_is_set _ _) _
    (finite_choice_fin n (λ i ↦ P (e i) ≃ Fin (cardinal (h (e i))))
       (λ i ↦ (finite_cardinal_description (h (e i))).2))).
  intro w. apply cardinal_of_enumeration.
  exact (reindex_enumeration (equiv_inverse (Equivalence.reindex_total e P))
    (reindex_enumeration (repack_total (λ i ↦ P (e i)))
      (enumerate_sigma_fin n (λ i ↦ P (e i)) (λ i ↦ (cardinal (h (e i)),w i))))).
Defined.
Definition sum_constant (n m : ℕ) : finite_sum n (λ _ ↦ m) = n*m.
Proof. elim n using Nat.Nat_rect. exact (refl _). intros k ih. exact (ap (nat_add m) ih). Defined.
Definition finite_product {A : Type} {B : Type} (f : is_finite A) (g : is_finite B) : is_finite (A × B) :=
  finite_sigma f (λ _ ↦ B) (λ _ ↦ g).
(** @math [1.2.80] Count pairs by multiplying. *)
Definition cardinal_product {A : Type} {B : Type} (f : is_finite A) (g : is_finite B) :
  cardinal (finite_product f g) = cardinal f * cardinal g.
Proof.
  refine '(PropTrunc_rec (nat_is_set _ _) _ (finite_cardinal_description f).2). intro e.
  exact (cardinal_sigma (equiv_inverse e) (λ _ ↦ B) (λ _ ↦ g) _ · sum_constant _ _)%_eq.
Defined.

(** A specified enumeration permits selection. With mere finiteness the section is itself truncated. *)
Definition select_preimage {A : Type} {B : Type} (w : Enumeration A) (f : A → B)
  (surj : surjective f) (d : equality_decision B) (b : B) : ∑ a, f a=b.
Proof.
  elim (search_enumeration w (λ a ↦ f a=b) (λ a ↦ d (f a) b)) using Sum.Sum_rect.
  - exact (id _).
  - intro none. apply disprove. refine '(PropTrunc_rec (HProp.witness empty_prop) _ (surj b)).
    intro v. exact (none (Fiber.point v,Fiber.eq v)).
Defined.
Definition finite_surjective_image {A : Type} {B : Type} (f : A → B) (surj : surjective f)
  (fa : is_finite A) (d : equality_decision B) : is_finite B.
Proof.
  refine '(PropTrunc_rec prop_trunc_is_prop _ fa). intro w.
  pose (s := select_preimage w f surj d).
  pose (P := λ a ↦ HProp.literal {| carrier := (s (f a)).1=a; witness := finite_is_set fa _ _ |}).
  pose (t := finite_subset fa P (λ a ↦ finite_decides_equality fa _ _)).
  refine '(finite_under_equiv _ t).
  apply (equivalence_from_inverses (λ u : ∑ a, P a ↦ f u.1)
    (λ b ↦ ((s b).1,ap (λ y ↦ (s y).1) (s b).2))).
  - intro u. apply (subtype_eq (λ a ↦ HProp.witness (P a))). exact u.2⁻¹%_eq.
  - intro b. exact (s b).2.
Defined.

Section FiniteQuotient.
  Context {A : Type} (R : A → A → HProp)
    (laws : EquivalenceRelation.relation_pred (λ x y ↦ HProp.carrier (R x y))) (d : ∏ x y, decidable (R x y)).
  Local Notation Q := (SetQuotient (λ x y ↦ HProp.carrier (R x y))).
  Definition quotient_decides_equality : equality_decision Q :=
    quotient_ind_prop2 (λ x y ↦ decidability_prop HProp.literal {| carrier := x=y; witness := quotient_is_set _ x y |})
      (λ a b ↦ decide_along (quotient_effective R laws a b).2 (quotient_effective R laws a b).1 (d a b)).
  Definition finite_quotient (f : is_finite A) : is_finite Q :=
    finite_surjective_image quot (quotient_surjective _) f quotient_decides_equality.
  Definition quotient_representatives (w : Enumeration A) : ∏ q : Q, ∑ a : A, quot a=q :=
    select_preimage w quot (quotient_surjective _) quotient_decides_equality.
  Definition merely_quotient_representatives (f : is_finite A) : PropTrunc (∏ q : Q, ∑ a : A, quot a=q) :=
    PropTrunc_rec prop_trunc_is_prop (λ w ↦ ptr (quotient_representatives w)) f.
End FiniteQuotient.

Definition fin_bound {n : ℕ} (i : Fin n) : nat_lt (fin_value i) n :=
  @Nat.Fin_rect (λ n i ↦ nat_lt (fin_value i) n) (λ n ↦ (n,refl _))
    (λ n i h ↦ (h.1,ap Nat.succ h.2)) n i.
Definition bounded_index : ∏ n k : ℕ, nat_lt k n → Fin n.
Proof.
  refine '(Nat.Nat_rect (λ n ↦ ∏ k, nat_lt k n → Fin n) _ _).
  - intros k h. exact (disprove (succ_ne_zero h.2)).
  - intros n ih [|k] h. exact Nat.first. exact (Nat.next (ih k (h.1,ap nat_pred h.2))).
Defined.
Definition bounded_value : ∏ n k : ℕ, ∏ h : nat_lt k n, fin_value (bounded_index n k h)=k.
Proof.
  refine '(Nat.Nat_rect (λ n ↦ ∏ k (h : nat_lt k n), fin_value (bounded_index n k h)=k) _ _).
  - intros k h. exact (disprove (succ_ne_zero h.2)).
  - intros n ih [|k] h. exact (refl _). exact (ap Nat.succ (ih k _)).
Defined.
Definition bounded_naturals (n : ℕ) : Fin n ≃ (∑ k : ℕ, nat_lt k n) :=
  @equivalence_from_inverses (Fin n) (∑ k : ℕ, nat_lt k n) (λ i ↦ (fin_value i,fin_bound i)) (λ w ↦ bounded_index n w.1 w.2)
    (λ i ↦ fin_value_injective _ _ _ (bounded_value n _ _)⁻¹%_eq)
    (λ w ↦ @subtype_eq ℕ (λ k ↦ nat_lt k n) (λ k ↦ nat_le_prop (Nat.succ k) n) (@Sig.pair _ (λ k ↦ nat_lt k n) (fin_value (bounded_index n w.1 w.2)) (fin_bound (bounded_index n w.1 w.2))) w (bounded_value n w.1 w.2)).

(** Deleting a specified point from a finite type decreases its cardinal by one. *)
Definition punctured {A : Type} (a : A) := ∑ x : A, unequal x a.
Section DeletePoint.
  Context {A : Type} (a : A).
  Local Notation C := (punctured a).
  Definition restore_point : Sum One C → A := Sum.Sum_rect _ _ _ (λ _ ↦ a) Sig.pr1.
  Definition split_point (x : A) (d : decidable (x=a)) : Sum One C :=
    Sum.Sum_rect _ _ _ (λ _ ↦ Sum.inl One.pt) (λ h ↦ Sum.inr (x,h)) d.
  Definition restore_split x (d : decidable (x=a)) : restore_point (split_point x d)=x.
  Proof. elim d using Sum.Sum_rect. intro p. exact p⁻¹%_eq. intro h. exact (refl _). Defined.
  Definition split_at_point (d : decidable (a=a)) : Sum.inl One.pt=split_point a d.
  Proof. elim d using Sum.Sum_rect. intro p. exact (refl _). intro n. exact (disprove (n (refl a))). Defined.
  Definition split_away x (h : unequal x a) (d : decidable (x=a)) : Sum.inr (x,h)=split_point x d.
  Proof. elim d using Sum.Sum_rect. intro p. exact (disprove (h p)). intro k.
    exact (ap (λ t ↦ Sum.inr (x,t)) (HProp.witness (negation_prop (x=a)) h k)).
  Defined.
  Definition point_and_complement (d : equality_decision A) : Sum One C ≃ A.
  Proof.
    apply (equivalence_from_inverses restore_point (λ x ↦ split_point x (d x a))).
    - intros [[]|[x h]]. exact (split_at_point _). exact (split_away x h _).
    - intro x. apply restore_split.
  Defined.
End DeletePoint.
Definition cardinal_punctured {A : Type} (f : is_finite A) (a : A) (c : is_finite (punctured a)) :
  cardinal f=Nat.succ (cardinal c).
Proof.
  refine '(PropTrunc_rec (nat_is_set _ _) _ (finite_cardinal_description c).2). intro e.
  apply cardinal_of_enumeration.
  refine '(equiv_compose (equiv_inverse (point_and_complement a (finite_decides_equality f))) _).
  exact (equiv_compose (sum_equivalence (prop_enumeration unit_prop (Sum.inl One.pt)).2 e) (fin_sum 1 _)).
Defined.
