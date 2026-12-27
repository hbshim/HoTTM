(** Lagrange, Euler and Fermat in HoTTM. All cardinalities refer to merely finite types.
    Cosets are left cosets of a subgroup, with no normality hypothesis. *)
From HoTTM Require Import Foundation.
From HoTTM Require Import FundamentalTheoremOfArithmetic.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.

(** Finite types. An enumeration is data. Finiteness remembers only its mere existence. *)
Definition Enumeration@{u |} (A : Type@{u}) : Type@{u} :=
  ∑ n : Nat@{u}, Equiv A (Fin@{u} n).
Definition is_finite@{u |} (A : Type@{u}) : Type@{u} :=
  PropTrunc@{_ _ u _ _ u} (Enumeration A).

(* Equality in a small index type can be used at any carrier universe. *)
Definition map_small_eq {A : Type} {B : Type} (f : A → B) {x y : A}
  (p : eq x y) : eq (f x) (f y) := @eq_rect A (λ x y _ ↦ eq (f x) (f y)) (λ _ ↦ refl _) x y p.

Definition equivalence_from_inverses {A B : Type} (f : A → B) (g : B → A)
  (u : ∏ x, x=g (f x)) (v : ∏ y, f (g y)=y) : A ≃ B :=
  quasi_invertible_map_to_equiv QuasiInvertibleMap.literal {| map := f; inverse := g; unit := u; counit := v |}.

(** Unary and binary representations of a natural number. The digit reader
    uses only constructors and arithmetic; the identification belongs here. *)
Module BinaryNaturals.
  Import RocqNumberBridge.BinaryDigits.

  Fixpoint positive_value (p : BinPositive) : ℕ :=
    match p with
    | binOne => 1
    | binEven q => positive_value q + positive_value q
    | binOdd q => Nat.succ (positive_value q + positive_value q)
    end.

  Definition value (x : BinNat) : ℕ :=
    match x with binZero => 0 | binPos p => positive_value p end.

  Fixpoint of_natural (n : ℕ) : BinNat :=
    match n with Nat.zero => binZero | Nat.succ m => successor (of_natural m) end.

  Local Definition double (x : BinNat) :=
    match x with binZero => binZero | binPos p => binPos (binEven p) end.

  Lemma of_natural_double (n : ℕ) : of_natural (n+n) = double (of_natural n).
  Proof.
    induction n as [|n ih].
    - exact (refl _).
    - change (successor (of_natural (n + Nat.succ n)) = double (successor (of_natural n))).
      rewrite (add_succ n n).
      change (successor (successor (of_natural (n+n))) = double (successor (of_natural n))).
      rewrite ih. destruct (of_natural n); exact (refl _).
  Defined.

  Lemma positive_successor_value (p : BinPositive) :
    positive_value (positive_succ p) = Nat.succ (positive_value p).
  Proof.
    induction p as [|p ih|p ih].
    - exact (refl _).
    - exact (refl _).
    - cbn. rewrite ih. exact (ap Nat.succ (add_succ _ _)).
  Defined.

  Lemma value_of_natural (n : ℕ) : value (of_natural n) = n.
  Proof.
    induction n as [|n ih].
    - exact (refl _).
    - refine '(Eq.concat _ (ap Nat.succ ih)).
      change (value (successor (of_natural n)) = Nat.succ (value (of_natural n))).
      destruct (of_natural n) as [|p] > [exact (refl _) | exact (positive_successor_value p)].
  Defined.

  Lemma of_natural_value (x : BinNat) : of_natural (value x) = x.
  Proof.
    destruct x as [|p].
    - exact (refl _).
    - induction p as [|p ih|p ih].
      + exact (refl _).
      + exact ((of_natural_double (positive_value p) · ap double ih)%_eq).
      + exact (ap successor ((of_natural_double (positive_value p) · ap double ih)%_eq)).
  Defined.

  Definition encoding : ℕ ≃ BinNat :=
    equivalence_from_inverses of_natural value (λ n ↦ (value_of_natural n)⁻¹%_eq) of_natural_value.
  Definition carrier_identity : ℕ = BinNat := ua encoding.
End BinaryNaturals.

(* Reindexing an enumeration keeps its Fin indices in Set when the two carriers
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

Definition subtype_eq {A} {P : A → Type} (h : ∏ a, is_prop (P a))
  {u v : ∑ a, P a} (p : u.1=v.1) : u=v :=
  Equiv.inverse (sigma_eq_equiv u v) (@Sig.pair _ _ p (h _ _ _)).

Definition subtype_is_set {A : Type} (s : is_set A) (P : A → HProp) : is_set (∑ x, P x).
Proof.
  intros x y p q. apply (equiv_injective (sigma_eq_equiv x y)).
  apply (subtype_eq (λ t ↦ prop_is_set (HProp.witness (P y.1)) _ _)). apply s.
Defined.

Definition forall_prop {A} {P : A → Type} (h : ∏ a, is_prop (P a)) :
  is_prop (∏ a, P a) := λ f g ↦ funext_equiv _ _ (λ a ↦ h a (f a) (g a)).

Definition disprove {A : Type} (z : Zero) : A := Zero_rect (λ _ ↦ A) z.
Definition unequal {A} (x y : A) := (x=y) → Zero.
Definition decidable (A : Type) := Sum A (A → Zero).
Definition equality_decision (A : Type) := ∏ x y : A, decidable (x=y).

Definition decide_along {A B} (f : A → B) (g : B → A) : decidable A → decidable B.
Proof. intros [a|na]. exact (Sum.inl (f a)). exact (Sum.inr (λ b ↦ na (g b))). Defined.

Definition selected_eq {A : Type} {x y : A} (d : decidable (x=y)) (p : x=y) : x=y.
Proof. elim d using Sum.Sum_rect. exact (λ q ↦ q). exact (λ n ↦ disprove (n p)). Defined.
Definition selected_eq_constant {A : Type} {x y : A} (d : decidable (x=y)) (p q : x=y) :
  selected_eq d p = selected_eq d q.
Proof. elim d using Sum.Sum_rect. intro a. exact (refl _). intro n. exact (disprove (n p)). Defined.
Definition selected_eq_normalizes {A} (d : equality_decision A) {x y : A} (p : x=y) :
  ((selected_eq (d x x) (refl x))⁻¹ · selected_eq (d x y) p)%_eq = p.
Proof. elim p using eq_rect. intro a. exact (Eq.linv _). Defined.
Definition decidable_equality_is_set {A} (d : equality_decision A) : is_set A :=
  λ x y p q ↦ ((selected_eq_normalizes d p)⁻¹ ·
    ap (λ r ↦ ((selected_eq (d x x) (refl x))⁻¹ · r)%_eq)
       (selected_eq_constant (d x y) p q) · selected_eq_normalizes d q)%_eq.

Definition fin_value {n : ℕ} (i : Fin n) : ℕ :=
  @Nat.Fin_rect (λ _ _ ↦ ℕ) (λ _ ↦ 0) (λ _ _ k ↦ Nat.succ k) n i.
Definition fin_value_injective : ∏ n (i j : Fin n), fin_value i = fin_value j → i=j.
Proof.
  refine '(Nat.Nat_rect (λ n ↦ ∏ i j : Fin n, fin_value i = fin_value j → i=j) _ _).
  - intros i. exact (disprove (Nat.fin_empty i)).
  - intros n ih. refine '(FundamentalTheoremOfArithmetic.fin_cases _ _ _).
    + refine '(FundamentalTheoremOfArithmetic.fin_cases _ _ _).
      * exact (λ _ ↦ refl _).
      * intros j p. exact (disprove (succ_ne_zero p⁻¹%_eq)).
    + intro i. refine '(FundamentalTheoremOfArithmetic.fin_cases _ _ _).
      * intro p. exact (disprove (succ_ne_zero p)).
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

Definition choose_if {P A : Type} (d : decidable P) (yes no : A) : A :=
  Sum.Sum_rect _ _ (λ _ ↦ A) (λ _ ↦ yes) (λ _ ↦ no) d.
Definition choose_yes {P A} (d : decidable P) (p : P) (a b : A) : choose_if d a b = a.
Proof. elim d using Sum.Sum_rect. intro h. exact (refl _). intro h. exact (disprove (h p)). Defined.
Definition choose_no {P A} (d : decidable P) (p : P → Zero) (a b : A) : choose_if d a b = b.
Proof. elim d using Sum.Sum_rect. intro h. exact (disprove (p h)). intro h. exact (refl _). Defined.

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

Definition injective {A B} (f : A → B) := ∏ x y, f x=f y → x=y.
Definition next_not_first {n : ℕ} (i : Fin n) : unequal (Nat.next i) Nat.first :=
  λ p ↦ succ_ne_zero (ap fin_value p).
Definition tail_index {n : ℕ} (j : Fin (Nat.succ n)) : unequal j Nat.first → Fin n :=
  FundamentalTheoremOfArithmetic.fin_cases _ (λ h ↦ disprove (h (refl _))) (λ i _ ↦ i) j.
Definition next_tail {n : ℕ} (j : Fin (Nat.succ n)) :
  ∏ h : unequal j Nat.first, Nat.next (tail_index j h) = j :=
  FundamentalTheoremOfArithmetic.fin_cases _ (λ h ↦ disprove (h (refl _))) (λ i _ ↦ refl _) j.

Definition natural_le_antisym : ∏ a b : ℕ, nat_le a b → nat_le b a → a=b.
Proof.
  refine '(Nat.Nat_rect (λ a ↦ ∏ b, nat_le a b → nat_le b a → a=b) _ _).
  - intros [|b] h k. exact (refl _). exact (disprove (succ_ne_zero k.2)).
  - intros a ih [|b] h k. exact (disprove (succ_ne_zero h.2)).
    exact (ap Nat.succ (ih b (h.1,ap nat_pred h.2) (k.1,ap nat_pred k.2))).
Defined.
Definition lt_irreflexive : ∏ n : ℕ, nat_lt n n → Zero :=
  Nat.Nat_rect (λ n ↦ nat_lt n n → Zero) (λ h ↦ succ_ne_zero h.2) (λ n ih h ↦ ih (h.1,ap nat_pred h.2)).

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
  natural_le_antisym m n (finite_injection_bound m n (Equiv.map e) (λ _ _ ↦ equiv_injective e))
    (finite_injection_bound n m (Equiv.inverse e) (λ _ _ ↦ equiv_injective (equiv_inverse e))).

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
      (FundamentalTheoremOfArithmetic.fin_cases _ Nat.first (λ i ↦ Nat.next (e (Sum.inl i))))
      (λ j ↦ Nat.next (e (Sum.inr j)))).
    pose (g := FundamentalTheoremOfArithmetic.fin_cases (λ _ : Fin (Nat.succ (n+m)) ↦ Sum (Fin (Nat.succ n)) (Fin m)) (Sum.inl Nat.first)
      (λ k ↦ insert (Equiv.inverse e k))).
    apply (equivalence_from_inverses f g).
    + intros [i|j].
      * revert i. refine '(FundamentalTheoremOfArithmetic.fin_cases (λ i ↦ Sum.inl i=g (f (Sum.inl i))) (refl _) _).
        intro i. exact (ap insert (Equiv.unit e (Sum.inl i))).
      * exact (ap insert (Equiv.unit e (Sum.inr j))).
    + refine '(FundamentalTheoremOfArithmetic.fin_cases (λ i ↦ f (g i)=i) (refl _) _). intro k.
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
  | Nat.succ k => λ t ↦ FundamentalTheoremOfArithmetic.fin_cases (λ _ ↦ A) t.1 (tuple_entry k t.2)
  end.

Definition entry_tabulate {A : Type} : ∏ n (f : Fin n → A) i, tuple_entry n (tabulate n f) i = f i.
Proof.
  induction n as [|n ih].
  - intros f i. exact (disprove (Nat.fin_empty i)).
  - intro f. refine '(FundamentalTheoremOfArithmetic.fin_cases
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
  pose (f := λ u : ∑ i, P i ↦ FundamentalTheoremOfArithmetic.fin_cases
    (λ i ↦ P i → Sum (P Nat.first) (∑ j, P (Nat.next j)))
    Sum.inl (λ i x ↦ Sum.inr (i,x)) u.1 u.2).
  pose (g := Sum.Sum_rect _ _ (λ _ ↦ ∑ i, P i) (λ x ↦ (Nat.first,x))
                        (λ u : ∑ i, P (Nat.next i) ↦ (Nat.next u.1,u.2))).
  apply (equivalence_from_inverses f g).
  - intros [i x]. revert x. revert i. refine '(FundamentalTheoremOfArithmetic.fin_cases (λ i ↦ ∏ x : P i, (i,x)=g (f (i,x))) _ _).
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

Definition finite_choice_fin : ∏ n (P : Fin n → Type),
  (∏ i, PropTrunc (P i)) → PropTrunc (∏ i, P i).
Proof.
  refine '(Nat.Nat_rect (λ n ↦ ∏ P : Fin n → Type, (∏ i, PropTrunc (P i)) → PropTrunc (∏ i, P i)) _ _).
  - intros P h. exact (ptr (λ i ↦ disprove (Nat.fin_empty i))).
  - intros n ih P h. refine '(PropTrunc_rec prop_trunc_is_prop _ (h Nat.first)). intro x.
    refine '(PropTrunc_rec prop_trunc_is_prop _ (ih (λ i ↦ P (Nat.next i)) (λ i ↦ h (Nat.next i)))).
    intro t. exact (ptr (FundamentalTheoremOfArithmetic.fin_cases P x t)).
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
    + refine '(FundamentalTheoremOfArithmetic.fin_cases (λ i : Fin 1 ↦ Nat.first=i) (refl _) _). intro i. exact (disprove (Nat.fin_empty i)).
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

(** Groups and their homomorphisms. We use left cosets xH throughout. *)
Prod Inductive Group :=
  carrier :> Type; carrier_set : is_set carrier;
  identity : carrier; multiply : carrier → carrier → carrier; inverse : carrier → carrier;
  associative : ∏ x y z, multiply (multiply x y) z = multiply x (multiply y z);
  identity_left : ∏ x, multiply identity x=x;
  identity_right : ∏ x, multiply x identity=x;
  inverse_left : ∏ x, multiply (inverse x) x=identity;
  inverse_right : ∏ x, multiply x (inverse x)=identity.
Prod Inductive GroupHom (G K : Group) :=
  map :> G → K;
  preserves_identity : map (Group.identity G)=Group.identity K;
  preserves_product : ∏ x y, map (Group.multiply G x y)=Group.multiply K (map x) (map y).
Prod Inductive Subgroup (G : Group) :=
  member : G → HProp; contains_identity : member (Group.identity G);
  closed_product : ∏ x y, member x → member y → member (Group.multiply G x y);
  closed_inverse : ∏ x, member x → member (Group.inverse G x).
Definition subgroup_carrier {G} (H : Subgroup G) := ∑ x : G, Subgroup.member H x.
Definition group_is_finite (G : Group) := is_finite (Group.carrier G).

Definition subgroup_group {G : Group} (H : Subgroup G) : Group.
Proof.
  refine '(Group.literal
    {| carrier := (subgroup_carrier H);
       carrier_set := (subtype_is_set (Group.carrier_set G) (Subgroup.member H));
       identity := (Group.identity G,Subgroup.contains_identity H);
       multiply := (λ u v ↦ (Group.multiply G u.1 v.1,Subgroup.closed_product H _ _ u.2 v.2));
       inverse := (λ u ↦ (Group.inverse G u.1,Subgroup.closed_inverse H _ u.2));
       associative := _;
       identity_left := _;
       identity_right := _;
       inverse_left := _;
       inverse_right := _ |}).
  - intros u v w. apply (subtype_eq (λ x ↦ HProp.witness (Subgroup.member H x))). apply (Group.associative G).
  - intro u. apply (subtype_eq (λ x ↦ HProp.witness (Subgroup.member H x))). apply (Group.identity_left G).
  - intro u. apply (subtype_eq (λ x ↦ HProp.witness (Subgroup.member H x))). apply (Group.identity_right G).
  - intro u. apply (subtype_eq (λ x ↦ HProp.witness (Subgroup.member H x))). apply (Group.inverse_left G).
  - intro u. apply (subtype_eq (λ x ↦ HProp.witness (Subgroup.member H x))). apply (Group.inverse_right G).
Defined.
Definition subgroup_inclusion {G : Group} (H : Subgroup G) : GroupHom (subgroup_group H) G :=
  @GroupHom.literal (subgroup_group H) G
    {| map := Sig.pr1;
       preserves_identity := (refl _);
       preserves_product := (λ _ _ ↦ refl _) |}.

Declare Scope fermat_group_scope.
Delimit Scope fermat_group_scope with fermat_group.

Section GroupLaws.
  Context (G : Group).
  Local Infix "⋆" := (Group.multiply G) : fermat_group_scope.
  Local Open Scope fermat_group_scope.
  Local Notation e := (Group.identity G).
  Definition undo_left x y : Group.inverse G x ⋆ (x ⋆ y)=y :=
    ((Group.associative G _ _ _)⁻¹ · ap (λ t ↦ t ⋆ y) (Group.inverse_left G x) · Group.identity_left G y)%_eq.
  Definition group_cancel_left a x y (p : a ⋆ x=a ⋆ y) : x=y :=
    ((undo_left a x)⁻¹ · ap (Group.multiply G (Group.inverse G a)) p · undo_left a y)%_eq.
  Definition group_power (x : G) : ℕ → G :=
    Nat.Nat_rect (λ _ ↦ Group.carrier G) e (λ _ y ↦ x ⋆ y).
  Definition power_add (x : G) (n m : ℕ) : group_power x (n+m)=group_power x n ⋆ group_power x m.
  Proof. elim n using Nat.Nat_rect.
    - exact (Group.identity_left G _)⁻¹%_eq.
    - intros k ih. exact (ap (Group.multiply G x) ih · (Group.associative G _ _ _)⁻¹)%_eq.
  Defined.
  Definition power_one (x : G) : group_power x 1=x := Group.identity_right G x.
  Definition power_multiply (x : G) (n m : ℕ) : group_power x (n*m)=group_power (group_power x m) n.
  Proof. elim n using Nat.Nat_rect. exact (refl _).
    intros k ih. exact (power_add x m (k*m) · ap (Group.multiply G (group_power x m)) ih)%_eq.
  Defined.
  Definition power_identity (n : ℕ) : group_power e n=e :=
    Nat.Nat_rect (λ n ↦ group_power e n=e) (refl e) (λ k ih ↦ (Group.identity_left G _ · ih)%_eq) n.
  Definition power_of_multiple (x : G) (m : ℕ) (p : group_power x m=e) (k : ℕ) :
    group_power x (m*k)=e :=
    (map_small_eq (group_power x) (mul_comm m k) · power_multiply x k m · ap (λ t ↦ group_power t k) p · power_identity k)%_eq.
End GroupLaws.
Definition hom_power {G K} (f : GroupHom G K) (x : G) (n : ℕ) :
  f (group_power G x n)=group_power K (f x) n.
Proof. elim n using Nat.Nat_rect. exact (GroupHom.preserves_identity f).
  intros k ih. exact (GroupHom.preserves_product f x _ · ap (Group.multiply K (f x)) ih)%_eq. Defined.

Section LeftCosets.
  Context {G : Group} (H : Subgroup G).
  Local Notation Hs := (subgroup_carrier H).
  Local Infix "⋆" := (Group.multiply G) : fermat_group_scope.
  Local Open Scope fermat_group_scope.
  Definition coset_relation (x y : G) : HProp.
  Proof. refine 'HProp.literal {| carrier := ∑ h : Hs, x ⋆ h.1=y; witness := _ |}.
    intros u v. apply (subtype_eq (λ _ ↦ Group.carrier_set G _ _)).
    apply (subtype_eq (λ a ↦ HProp.witness (Subgroup.member H a))).
    exact (group_cancel_left G x _ _ (u.2 · v.2⁻¹)%_eq).
  Defined.
  Definition coset_laws : EquivalenceRelation.relation_pred (λ x y ↦ HProp.carrier (coset_relation x y)).
  Proof.
    constructor.
    - intro x. exact ((Group.identity G,Subgroup.contains_identity H), Group.identity_right G x).
    - constructor.
      + intros x y [[h mem] p].
        exists (Group.inverse G h,Subgroup.closed_inverse H h mem).
        exact (ap (λ t ↦ t ⋆ Group.inverse G h) p⁻¹%_eq · Group.associative G _ _ _ ·
               ap (Group.multiply G x) (Group.inverse_right G h) · Group.identity_right G x)%_eq.
      + intros x y z [[h a] p] [[k b] q].
        exists (h ⋆ k,Subgroup.closed_product H h k a b).
        exact ((Group.associative G x h k)⁻¹ · ap (λ t ↦ t ⋆ k) p · q)%_eq.
  Defined.
  Definition Cosets := SetQuotient (λ x y ↦ HProp.carrier (coset_relation x y)).
  Definition coset (x : G) : Cosets := quot x.
  Definition coset_fiber (q : Cosets) := ∑ y : G, q=coset y.
  Definition coset_at (x : G) : Hs ≃ coset_fiber (coset x).
  Proof.
    pose (f := λ h : Hs ↦ @Sig.pair _ (λ y ↦ coset x=coset y) (x ⋆ h.1)
      (@Quotient.cocone _ (λ a b ↦ HProp.carrier (coset_relation a b)) x _ (h,refl _))).
    pose (w := λ v : coset_fiber (coset x) ↦ (quotient_effective coset_relation coset_laws x v.1).1 v.2).
    apply (equivalence_from_inverses f (λ v ↦ (w v).1)).
    - intro h. apply (subtype_eq (λ a ↦ HProp.witness (Subgroup.member H a))).
      exact (group_cancel_left G x _ _ (w (f h)).2⁻¹%_eq).
    - intro v. apply (subtype_eq (λ _ ↦ quotient_is_set _ _ _)). exact (w v).2.
  Defined.
  Definition cosets_equivalent (q : Cosets) : PropTrunc (Hs ≃ coset_fiber q) :=
    quotient_ind_prop (λ q ↦ merely (Hs ≃ coset_fiber q)) (λ x ↦ ptr (coset_at x)) q.
  Definition coset_decision (d : ∏ x, decidable (Subgroup.member H x)) x y : decidable (coset_relation x y).
  Proof.
    refine '(decide_along _ _ (d (Group.multiply G (Group.inverse G x) y))).
    - intro h. exists (Group.multiply G (Group.inverse G x) y,h).
      exact ((Group.associative G _ _ _)⁻¹ · ap (λ t ↦ t ⋆ y) (Group.inverse_right G x) · Group.identity_left G y)%_eq.
    - intros [[a h] p]. exact (transport (λ t ↦ Subgroup.member H t)
        ((undo_left G x a)⁻¹ · ap (Group.multiply G (Group.inverse G x)) p)%_eq h).
  Defined.
  Definition coset_equivalence_from_representative q (v : ∑ a, coset a=q) : Hs ≃ coset_fiber q :=
    transport (λ z ↦ Hs ≃ coset_fiber z) v.2 (coset_at v.1).
  Definition enumerated_coset_equivalence (w : Enumeration (Group.carrier G))
    (d : ∏ x, decidable (Subgroup.member H x)) q : Hs ≃ coset_fiber q :=
    coset_equivalence_from_representative q (quotient_representatives _ coset_laws (coset_decision d) w q).
  Definition coset_decomposition (s : ∏ q, ∑ x, coset x=q) : (Cosets × Hs) ≃ Group.carrier G.
  Proof.
    refine '(equiv_compose (sigma_fiber_equiv (λ q ↦ coset_equivalence_from_representative q (s q))) _).
    apply (equivalence_from_inverses (λ u : ∑ q, coset_fiber q ↦ u.2.1)
      (λ x ↦ (coset x,(x,refl _)))).
    - intros [q [x p]]. revert q p. exact (eq_cod_based_rect (coset x)
        (λ q p ↦ (q,(x,p))=(coset x,(x,refl _)) :> (∑ z, coset_fiber z)) (refl _)).
    - intro x. exact (refl _).
  Defined.
End LeftCosets.

(** Lagrange for a finite subgroup, or equivalently for decidable membership in a finite group. *)
Definition subgroup_decidable {G : Group} (H : Subgroup G) (g : group_is_finite G)
  (h : is_finite (subgroup_carrier H)) (x : G) : decidable (Subgroup.member H x).
Proof.
  refine '(PropTrunc_rec (HProp.witness (decidability_prop (Subgroup.member H x))) _ h). intro w.
  refine '(decide_along _ _ (search_enumeration w (λ v : subgroup_carrier H ↦ v.1=x)
    (λ v ↦ finite_decides_equality g v.1 x))).
  - intros [[y hy] p]. exact (transport (λ a ↦ Subgroup.member H a) p hy).
  - intro hx. exact ((x,hx),refl x).
Defined.
Definition finite_cosets {G : Group} (H : Subgroup G) (g : group_is_finite G) (h : is_finite (subgroup_carrier H)) :=
  finite_quotient (coset_relation H) (coset_laws H) (coset_decision H (subgroup_decidable H g h)) g.
Theorem lagrange {G : Group} (H : Subgroup G) (g : group_is_finite G) (h : is_finite (subgroup_carrier H)) :
  cardinal g = cardinal (finite_cosets H g h) * cardinal h.
Proof.
  refine '(PropTrunc_rec (nat_is_set _ _) _
    (merely_quotient_representatives _ (coset_laws H) (coset_decision H (subgroup_decidable H g h)) g)).
  intro s. pose (q := finite_cosets H g h).
  exact (cardinal_eq_of_equiv g (finite_product q h) (equiv_inverse (coset_decomposition H s)) · cardinal_product q h)%_eq.
Defined.
Definition lagrange_divides {G : Group} (H : Subgroup G) (g : group_is_finite G) (h : is_finite (subgroup_carrier H)) :
  natural_divides (cardinal h) (cardinal g) :=
  (cardinal (finite_cosets H g h),(lagrange H g h · mul_comm _ _)%_eq).

Theorem lagrange_decidable_subgroup {G : Group} (H : Subgroup G)
  (g : group_is_finite G) (d : ∏ x, decidable (Subgroup.member H x)) :
  let h := finite_subset g (Subgroup.member H) d in
  cardinal g = cardinal (finite_cosets H g h) * cardinal h.
Proof. exact (lagrange H g (finite_subset g (Subgroup.member H) d)). Defined.

Definition nat_le_prop (a b : ℕ) : is_prop (nat_le a b) :=
  λ u v ↦ subtype_eq (λ _ ↦ nat_is_set _ _) (cancel_add a _ _ (u.2 · v.2⁻¹)%_eq).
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

(** A first successful test records all preceding failures. *)
(** Fixed-width binary words enumerate the natural numbers below 2ⁿ.
    The leading bit selects one of two consecutive blocks. *)
Fixpoint binary_capacity (n : ℕ) : ℕ :=
  match n with Nat.zero => 1 | Nat.succ k => binary_capacity k + binary_capacity k end.

Definition two_blocks (A : Type) : (Two × A) ≃ Sum A A.
Proof.
  apply (equivalence_from_inverses
    (λ s : Two × A ↦ match s.1 with Two.zero => Sum.inl s.2 | Two.one => Sum.inr s.2 end)
    (Sum.Sum_rect _ _ (λ _ ↦ Two × A) (λ a ↦ (Two.zero,a)) (λ a ↦ (Two.one,a)))).
  - intros [[|] a]; exact (refl _).
  - intros [a|a]; exact (refl _).
Defined.

Definition binary_word_indices : ∏ n, finite_tuple Two n ≃ Fin (binary_capacity n).
Proof.
  induction n as [|n ih].
  - apply (equivalence_from_inverses (λ _ : One ↦ @Nat.first 0) (λ _ ↦ One.pt)).
    + intros [ ]. exact (refl _).
    + refine '(FundamentalTheoremOfArithmetic.fin_cases (λ i ↦ Nat.first=i) (refl _) _).
      intro i. exact (disprove (Nat.fin_empty i)).
  - refine '(equiv_compose (two_blocks _) _).
    refine '(equiv_compose _ (fin_sum (binary_capacity n) (binary_capacity n))).
    apply (equivalence_from_inverses
      (Sum.Sum_rect _ _ (λ _ ↦ _) (λ a ↦ Sum.inl (ih a)) (λ a ↦ Sum.inr (ih a)))
      (Sum.Sum_rect _ _ (λ _ ↦ _) (λ i ↦ Sum.inl (Equiv.inverse ih i)) (λ i ↦ Sum.inr (Equiv.inverse ih i)))).
    + intros [a|a] > [exact (ap Sum.inl (Equiv.unit ih a)) | exact (ap Sum.inr (Equiv.unit ih a))].
    + intros [i|i] > [exact (ap Sum.inl (Equiv.counit ih i)) | exact (ap Sum.inr (Equiv.counit ih i))].
Defined.

(** Move the first entry of a nonempty tuple to the end. *)
Definition rotate_tuple (A : Type) : ∏ n, finite_tuple A (Nat.succ n) ≃ finite_tuple A (Nat.succ n).
Proof.
  induction n as [|n ih].
  - exact (id_equiv _).
  - pose (swap := λ t : A × (A × finite_tuple A n) ↦
      ((t.2.1,(t.1,t.2.2)) : A × (A × finite_tuple A n))).
    assert (twice : ∏ t, swap (swap t) = t).
    { intros [x [y xs]]. exact (refl _). }
    exact (equiv_compose (equivalence_from_inverses swap swap (λ t ↦ (twice t)⁻¹%_eq) twice)
      (sigma_fiber_equiv (λ _ : A ↦ ih))).
Defined.

Definition reverse_tuple (A : Type) : ∏ n, finite_tuple A n ≃ finite_tuple A n.
Proof.
  induction n as [|n ih].
  - exact (id_equiv _).
  - exact (equiv_compose (sigma_fiber_equiv (λ _ : A ↦ ih)) (rotate_tuple A n)).
Defined.

(** The first bit now has weight one. At width eight this is the bit order
    of the eight-bit product in Rocq's [Byte.of_bits] and [Byte.to_bits]. *)
Definition little_endian_word_indices n : finite_tuple Two n ≃ Fin (binary_capacity n) :=
  equiv_compose (reverse_tuple Two n) (binary_word_indices n).

Definition bounded_word_equiv n : finite_tuple Two n ≃ (∑ k : ℕ, nat_lt k (binary_capacity n)) :=
  equiv_compose (binary_word_indices n) (bounded_naturals (binary_capacity n)).


Definition first_witness (P : ℕ → Type) (n : ℕ) := P n × (∏ k, nat_lt k n → P k → Zero).
Definition first_below (P : ℕ → Type) (d : ∏ i, decidable (P i)) :
  ∏ n, Sum (∑ i, nat_lt i n × first_witness P i) ((∑ i, nat_lt i n × P i) → Zero).
Proof.
  refine '(Nat.Nat_rect (λ n ↦ Sum (∑ i, nat_lt i n × first_witness P i) ((∑ i, nat_lt i n × P i) → Zero)) _ _).
  - apply Sum.inr. intros [i [h _]]. exact (succ_ne_zero h.2).
  - intros n [w|none].
    + apply Sum.inl. exists w.1. exact ((Nat.succ w.2.1.1,(add_succ _ _ · ap Nat.succ w.2.1.2)%_eq),w.2.2).
    + elim (d n) using Sum.Sum_rect.
      * intro p. apply Sum.inl. exists n. exact ((0,add_zero _),(p,λ k h t ↦ none (k,(h,t)))).
      * intro hn. apply Sum.inr. intros [i [h p]].
        elim (le_cases (a:=i) (b:=n) (h.1,ap nat_pred h.2)) using Sum.Sum_rect.
        -- intro e. exact (hn (transport P e p)).
        -- intro k. exact (none (i,(k,p))).
Defined.

Definition le_transitive {a b c : ℕ} (h : nat_le a b) (k : nat_le b c) : nat_le a c :=
  (h.1+k.1,((add_assoc a h.1 k.1)⁻¹ · ap (λ t ↦ t+k.1) h.2 · k.2)%_eq).
Definition first_unique (P : ℕ → HProp) : is_prop (∑ n, first_witness (λ k ↦ HProp.carrier (P k)) n).
Proof.
  intros [a [p ha]] [b [q hb]].
  apply (subtype_eq (λ n ↦ HProp.witness (and (P n) HProp.literal {| carrier := _;
    witness := forall_prop (λ i ↦ forall_prop (λ _ ↦ HProp.witness (negation_prop (P i)))) |}))).
  elim (compare_gap a b) using Sum.Sum_rect.
  - intro h. elim (le_cases h) using Sum.Sum_rect. exact (id _).
    intro lt. exact (disprove (hb a lt p)).
  - intro lt. exact (disprove (ha b lt q)).
Defined.

Section Periods.
  Context (G : Group) (x : G).
  Local Notation power := (group_power G x).
  Local Notation e := (Group.identity G).
  Definition returns (k : ℕ) := power (Nat.succ k)=e.
  Definition power_gap {a b : ℕ} (h : nat_lt a b) (p : power a=power b) : returns h.1 :=
    group_cancel_left G (power a) _ e
      ((power_add G x a (Nat.succ h.1))⁻¹ · map_small_eq power (add_succ a h.1 · h.2)%_eq ·
       p⁻¹ · (Group.identity_right G _)⁻¹)%_eq.
  Definition distinct_powers n (no : ∏ d, nat_lt d n → returns d → Zero) :
    injective (λ i : Fin (Nat.succ n) ↦ power (fin_value i)).
  Proof.
    assert (strict : ∏ a b : ℕ, nat_le b n → nat_lt a b → power a=power b → Zero).
    { intros a b bound h p. refine '(no h.1 _ (power_gap h p)).
      refine '(le_transitive _ bound). exists a. exact (ap Nat.succ (add_comm h.1 a) · h.2)%_eq. }
    intros i j p. apply fin_value_injective.
    pose (bi := NaturalNumber.le_pred (fin_bound i)). pose (bj := NaturalNumber.le_pred (fin_bound j)).
    elim (compare_gap (fin_value i) (fin_value j)) using Sum.Sum_rect.
    - intro h. elim (le_cases h) using Sum.Sum_rect. exact (id _).
      intro lt. exact (disprove (strict _ _ bj lt p)).
    - intro lt. exact (disprove (strict _ _ bi lt p⁻¹%_eq)).
  Defined.
  Definition least_return (g : group_is_finite G) : ∑ k, first_witness returns k.
  Proof.
    refine '(PropTrunc_rec (first_unique (λ i ↦ HProp.literal {| carrier := returns i; witness := Group.carrier_set G _ _ |})) _ g).
    intros [n a]. elim (first_below returns (λ i ↦ finite_decides_equality g _ _) n) using Sum.Sum_rect.
    - intro w. exact (w.1,w.2.2).
    - intro none. apply disprove. apply (lt_irreflexive n).
      apply (finite_injection_bound _ _ (λ i ↦ a (power (fin_value i)))).
      intros i j p. exact (distinct_powers n (λ d h t ↦ none (d,(h,t))) i j (equiv_injective a p)).
  Defined.
  Definition element_order (g : group_is_finite G) : ℕ := Nat.succ (least_return g).1.
  Definition power_order (g : group_is_finite G) : power (element_order g)=e := (least_return g).2.1.
  Definition power_remainder (g : group_is_finite G) (n : ℕ) :
    ∑ r, nat_lt r (element_order g) × (power n=power r).
  Proof.
    pose (v := natural_division n (least_return g).1). exists v.2.1. apply Sig.pair. exact v.2.2.2.
    exact (map_small_eq power v.2.2.1 · power_add G x _ _ ·
      ap (λ t ↦ Group.multiply G t (power v.2.1)) (power_of_multiple G x _ (power_order g) v.1) ·
      Group.identity_left G _)%_eq.
  Defined.
End Periods.

Theorem element_order_divides_iff (G : Group) (x : G) (g : group_is_finite G) (n : ℕ) :
  natural_divides (element_order G x g) n ↔ (group_power G x n=Group.identity G).
Proof.
  pose (k := (least_return G x g).1). apply Sig.pair.
  - intros [d p]. exact (map_small_eq (group_power G x) p · power_of_multiple G x _ (power_order G x g) d)%_eq.
  - intro h. elim (natural_division n k) using Sig.Sig_rect. intros d [r [p bound]].
    assert (ret : group_power G x r=Group.identity G).
    { refine '(_ · h)%_eq. exact ((Group.identity_left G _)⁻¹ ·
        ap (λ v ↦ Group.multiply G v (group_power G x r)) (power_of_multiple G x _ (power_order G x g) d)⁻¹%_eq ·
        (power_add G x _ _)⁻¹ · map_small_eq (group_power G x) p⁻¹%_eq)%_eq. }
    assert (zero : r=0).
    { revert ret. revert bound. elim r using Nat.Nat_rect.
      - intros _ _. exact (refl _).
      - intros j _ b v. exact (disprove ((least_return G x g).2.2 j (b.1,ap nat_pred b.2) v)). }
    exact (d,(p · ap (nat_add (Nat.succ k*d)) zero · add_zero _)%_eq).
Defined.

Inductive GeneratedBy {G : Group} (x : G) : G → Type :=
| generator_word : GeneratedBy x x
| identity_word : GeneratedBy x (Group.identity G)
| product_word {a b} : GeneratedBy x a → GeneratedBy x b → GeneratedBy x (Group.multiply G a b)
| inverse_word {a} : GeneratedBy x a → GeneratedBy x (Group.inverse G a).
Arguments generator_word {G x}.
Arguments identity_word {G x}.
Arguments product_word {G x a b} _ _.
Arguments inverse_word {G x a} _.
Definition cyclic_subgroup {G : Group} (x : G) : Subgroup G.
Proof.
  refine '(@Subgroup.literal G
    {| member := (λ a ↦ merely (GeneratedBy x a));
       contains_identity := (ptr identity_word);
       closed_product := _;
       closed_inverse := _ |}).
  - intros a b u v. refine '(PropTrunc_rec prop_trunc_is_prop _ u). intro p.
    exact (PropTrunc_rec prop_trunc_is_prop (λ q ↦ ptr (product_word p q)) v).
  - intros a h. exact (PropTrunc_rec prop_trunc_is_prop (λ p ↦ ptr (inverse_word p)) h).
Defined.
Definition cyclic_least {G : Group} (x : G) (H : Subgroup G) (hx : Subgroup.member H x) :
  ∏ a, Subgroup.member (cyclic_subgroup x) a → Subgroup.member H a.
Proof. intros a h. refine '(PropTrunc_rec (HProp.witness (Subgroup.member H a)) _ h). intro w.
  elim w using GeneratedBy_rect.
  - exact hx.
  - exact (Subgroup.contains_identity H).
  - intros u v _ hu _ hv. exact (Subgroup.closed_product H u v hu hv).
  - intros u _ hu. exact (Subgroup.closed_inverse H u hu).
Defined.
Definition power_word {G : Group} (x : G) (n : ℕ) : GeneratedBy x (group_power G x n) :=
  Nat.Nat_rect (λ n ↦ GeneratedBy x (group_power G x n)) identity_word (λ k h ↦ product_word generator_word h) n.

Section CyclicOrder.
  Universe u.
  Context (G : Group@{u}) (x : G) (g : group_is_finite G).
  Local Notation power := (group_power G x).
  Let k : ℕ := element_order G x g.
  Let H : Subgroup@{u u} G := cyclic_subgroup x.
  Definition inverse_power (n : ℕ) : ∑ d, power d = Group.inverse G (power n).
  Proof.
    pose (v := power_remainder G x g n). pose (d := Nat.succ v.2.1.1). exists d.
    apply (group_cancel_left G (power n)). refine '(_ · (Group.inverse_right G _)⁻¹)%_eq.
    exact (ap (λ t ↦ Group.multiply G t (power d)) v.2.2 · (power_add G x _ _)⁻¹ ·
      map_small_eq power (add_succ v.1 v.2.1.1 · v.2.1.2)%_eq · power_order G x g)%_eq.
  Defined.
  Definition word_exponent {z} (w : GeneratedBy x z) : ∑ n, power n=z.
  Proof. elim w using GeneratedBy_rect.
    - exact (1,power_one G x).
    - exact (0,refl _).
    - intros a b _ [i p] _ [j q]. exists (i+j).
      exact (power_add G x i j · ap (λ t ↦ Group.multiply G t (power j)) p · ap (Group.multiply G a) q)%_eq.
    - intros a _ [i p]. pose (v := inverse_power i). exact (v.1,(v.2 · ap (Group.inverse G) p)%_eq).
  Defined.
  Definition cyclic_index (z : subgroup_carrier H) : ∑ i : Fin k, power (fin_value i)=z.1.
  Proof.
    refine '(@PropTrunc_rec (GeneratedBy x z.1) (∑ i : Fin k, power (fin_value i)=z.1) _ _ z.2).
    - intros u v. apply (subtype_eq (λ i ↦ Group.carrier_set G _ _)).
      exact (distinct_powers G x _ (least_return G x g).2.2 u.1 v.1 (u.2 · v.2⁻¹)%_eq).
    - intro w. pose (a := word_exponent w). pose (v := power_remainder G x g a.1).
      exists (bounded_index k v.1 v.2.1).
      exact (map_small_eq power (bounded_value _ _ _) · v.2.2⁻¹ · a.2)%_eq.
  Defined.
  Definition enumerate_cyclic : Fin k ≃ subgroup_carrier H.
  Proof.
    pose (f := λ i : Fin k ↦ @Sig.pair _ (λ z ↦ Subgroup.member H z)
      (power (fin_value i)) (ptr (power_word x (fin_value i)))).
    apply (equivalence_from_inverses f (λ z ↦ (cyclic_index z).1)).
    - intro i. exact (distinct_powers G x _ (least_return G x g).2.2 _ _ (cyclic_index (f i)).2⁻¹%_eq).
    - intro z. apply (subtype_eq (λ a ↦ HProp.witness (Subgroup.member H a))). exact (cyclic_index z).2.
  Defined.
  Definition cyclic_finite : is_finite (subgroup_carrier H) := ptr (k,equiv_inverse enumerate_cyclic).
  Definition order_is_cyclic_cardinal : k=cardinal cyclic_finite := refl _.
  Theorem finite_group_power : power (cardinal g)=Group.identity G.
  Proof. pose (d := lagrange_divides H g cyclic_finite).
    exact (map_small_eq power d.2 · power_of_multiple G x k (power_order G x g) d.1)%_eq.
  Defined.
End CyclicOrder.

(** Congruence is the original witness-bearing divisibility of a difference.
    A nonzero modulus makes the cofactor unique by integer cancellation. *)
Local Open Scope formal_difference_scope.
(* Use the proved integer ring laws in symbolic calculations. *)
Local Opaque integer_add integer_neg integer_mul absolute.
Definition integer_subtract (a b : Integer) := a ⊕ integer_neg b.
Definition modular_congruence (m : ℕ) (a b : Integer) := divides integer_ring (of_nat m) (integer_subtract a b).
Definition multiple_shift (m : ℕ) (a b : Integer) := ∑ k : Integer, a=b ⊕ of_nat m ⊗ k.
Definition add_subtract (a b : Integer) : b ⊕ integer_subtract a b=a :=
  (FundamentalTheoremOfArithmetic.integer_add_swap _ _ _ · ap (integer_add a) (integer_add_neg b) · integer_add_zero a)%_eq.
Definition congruence_shift m a b : modular_congruence m a b ↔ multiple_shift m a b.
Proof.
  apply Sig.pair.
  - intros [k p]. exact (k,((add_subtract a b)⁻¹ · ap (integer_add b) p)%_eq).
  - intros [k p]. exists k. apply (cancel_integer_add b).
    exact (add_subtract a b · p)%_eq.
Defined.
Definition reverse_shift m a b (k : Integer) (p : a=b ⊕ of_nat m ⊗ k) :
  b=a ⊕ of_nat m ⊗ integer_neg k.
Proof.
  rewrite p. rewrite (mul_neg (of_nat m) k). rewrite (integer_add_assoc b (of_nat m ⊗ k) (integer_neg (of_nat m ⊗ k))).
  rewrite (integer_add_neg (of_nat m ⊗ k)). exact (integer_add_zero b)⁻¹%_eq.
Defined.
Definition modular_refl m a : modular_congruence m a a :=
  (congruence_shift _ _ _).2 (of_nat 0,((integer_add_zero a)⁻¹ ·
    ap (integer_add a) (integer_mul_zero (of_nat m))⁻¹%_eq)%_eq).
Definition modular_sym m a b (h : modular_congruence m a b) : modular_congruence m b a :=
  let s := (congruence_shift _ _ _).1 h in (congruence_shift _ _ _).2 (integer_neg s.1,reverse_shift m a b s.1 s.2).
Definition modular_trans m a b c (h : modular_congruence m a b) (j : modular_congruence m b c) :
  modular_congruence m a c.
Proof.
  pose (r := (congruence_shift _ _ _).1 h). pose (s := (congruence_shift _ _ _).1 j).
  apply (congruence_shift _ _ _).2. exists (s.1 ⊕ r.1).
  exact (r.2 · ap (λ t ↦ t ⊕ of_nat m ⊗ r.1) s.2 · integer_add_assoc _ _ _ ·
         ap (integer_add c) (integer_distrib _ _ _)⁻¹%_eq)%_eq.
Defined.
Definition nonzero_embedding {m : ℕ} (nz : unequal m 0) : unequal (of_nat m) (of_nat 0) :=
  λ p ↦ nz (of_nat_injective m 0 p).
Definition multiple_is_prop (m a : Integer) (nz : unequal m (of_nat 0)) : is_prop (divides integer_ring m a).
Proof. intros u v. apply (subtype_eq (λ k ↦ integer_set _ _)).
  exact (integer_cancel m nz _ _ (u.2⁻¹ · v.2)%_eq). Defined.
Definition congruence_prop m (nz : unequal m 0) a b : HProp :=
  HProp.literal {| carrier := modular_congruence m a b; witness := multiple_is_prop _ _ (nonzero_embedding nz) |}.
Definition congruence_laws m : EquivalenceRelation.relation_pred (modular_congruence m) :=
  (modular_refl m, (modular_sym m, modular_trans m)).
Definition Residue (m : ℕ) : Set := SetQuotient (modular_congruence m).
Definition residue (m : ℕ) (a : Integer) : Residue m := quot a.
Definition residue_effective m (nz : unequal m 0) a b :
  (residue m a=residue m b) ↔ modular_congruence m a b :=
  quotient_effective (congruence_prop m nz) (congruence_laws m) a b.

Definition add_respects_congruence m a b (h : modular_congruence m a b) c :
  modular_congruence m (a ⊕ c) (b ⊕ c).
Proof. elim ((congruence_shift _ _ _).1 h) using Sig.Sig_rect. intros k p. apply (congruence_shift _ _ _).2. exists k.
  rewrite p, (integer_add_assoc b c (of_nat m ⊗ k)), (integer_add_assoc b (of_nat m ⊗ k) c).
  exact (ap (integer_add b) (integer_add_comm _ _)).
Defined.
Definition mul_respects_congruence m a b (h : modular_congruence m a b) c :
  modular_congruence m (a ⊗ c) (b ⊗ c).
Proof. elim ((congruence_shift _ _ _).1 h) using Sig.Sig_rect. intros k p. apply (congruence_shift _ _ _).2. exists (k ⊗ c).
  rewrite p. exact (FundamentalTheoremOfArithmetic.integer_distrib_right _ _ _ ·
    ap (integer_add (b ⊗ c)) (integer_mul_assoc _ _ _))%_eq.
Defined.
Definition commuted_congruence m (op : Integer → Integer → Integer) (comm : ∏ x y, op x y=op y x)
  (left : ∏ a b, modular_congruence m a b → ∏ c, modular_congruence m (op a c) (op b c)) :
  ∏ c a b, modular_congruence m a b → modular_congruence m (op c a) (op c b).
Proof. intros c a b h. rewrite (comm c a). rewrite (comm c b). exact (left a b h c). Defined.
Definition neg_as_product (x : Integer) : integer_neg x=x ⊗ integer_neg (of_nat 1) :=
  (ap integer_neg (integer_mul_one x)⁻¹%_eq · (mul_neg x _)⁻¹)%_eq.
Definition neg_respects_congruence m a b (h : modular_congruence m a b) :
  modular_congruence m (integer_neg a) (integer_neg b).
Proof. rewrite (neg_as_product a). rewrite (neg_as_product b). exact (mul_respects_congruence m a b h _). Defined.

Definition residue_add m : Residue m → Residue m → Residue m :=
  quotient_binary_operation integer_add (add_respects_congruence m)
    (commuted_congruence m _ integer_add_comm (add_respects_congruence m)).
Definition residue_mul m : Residue m → Residue m → Residue m :=
  quotient_binary_operation integer_mul (mul_respects_congruence m)
    (commuted_congruence m _ integer_mul_comm (mul_respects_congruence m)).
Definition residue_neg m : Residue m → Residue m :=
  quotient_map _ _ integer_neg (neg_respects_congruence m).

Section QuotientRing.
  Context (m : ℕ).
  Local Notation Q := (Residue m).
  Local Notation q := (residue m).
  Local Definition law1 (f g : Q → Q) (p : ∏ x, f (q x)=g (q x)) : ∏ x, f x=g x :=
    quotient_ind_prop (λ x ↦ HProp.literal {| carrier := _; witness := quotient_is_set _ (f x) (g x) |}) p.
  Local Definition law2 (f g : Q → Q → Q) (p : ∏ x y, f (q x) (q y)=g (q x) (q y)) : ∏ x y, f x y=g x y :=
    quotient_ind_prop2 (λ x y ↦ HProp.literal {| carrier := _; witness := quotient_is_set _ (f x y) (g x y) |}) p.
  Local Definition law3 (f g : Q → Q → Q → Q) (p : ∏ x y z, f (q x) (q y) (q z)=g (q x) (q y) (q z)) :
    ∏ x y z, f x y z=g x y z := quotient_ind_prop3 (λ x y z ↦ HProp.literal {| carrier := _; witness := quotient_is_set _ (f x y z) (g x y z) |}) p.
End QuotientRing.
(* Residue m fixes a concrete quotient in Set. Share its ring laws across uses
   so that comparing two units does not expand independently instantiated laws. *)
Monomorphic Definition residue_ring (m : ℕ) : CommutativeRing@{Set}.
Proof.
  refine '(CommutativeRing.literal
    {| carrier := (Residue m);
       carrier_set := (quotient_is_set _);
       zero := (residue m (of_nat 0));
       one := (residue m (of_nat 1));
       add := (residue_add m);
       neg := (residue_neg m);
       mul := (residue_mul m);
       add_comm := _;
       add_assoc := _;
       add_zero := _;
       add_neg := _;
       mul_comm := _;
       mul_assoc := _;
       mul_one := _;
       distrib := _ |}).
  - apply (law2 m). exact (λ a b ↦ ap (residue m) (integer_add_comm a b)).
  - apply (law3 m). exact (λ a b c ↦ ap (residue m) (integer_add_assoc a b c)).
  - apply (law1 m). exact (λ a ↦ ap (residue m) (integer_add_zero a)).
  - apply (law1 m). exact (λ a ↦ ap (residue m) (integer_add_neg a)).
  - apply (law2 m). exact (λ a b ↦ ap (residue m) (integer_mul_comm a b)).
  - apply (law3 m). exact (λ a b c ↦ ap (residue m) (integer_mul_assoc a b c)).
  - apply (law1 m). exact (λ a ↦ ap (residue m) (integer_mul_one a)).
  - apply (law3 m). exact (λ a b c ↦ ap (residue m) (integer_distrib a b c)).
Defined.

(** Only the zero multiple can be the difference between two bounded remainders. *)
Definition positive_shift_impossible (m r s t : ℕ) (bound : nat_lt r m)
  (p : of_nat r=of_nat s ⊕ of_nat m ⊗ of_nat (Nat.succ t)) : Zero.
Proof.
  pose (v := of_nat_injective r (s+m*Nat.succ t)
    (p · ap (integer_add (of_nat s)) (of_nat_mul _ _)⁻¹%_eq · (of_nat_add _ _)⁻¹)%_eq).
  apply (lt_irreflexive r). refine '(le_transitive bound _). exists (s+m*t).
  exact (add_swap m s (m*t) · ap (nat_add s) (mul_succ m t)⁻¹%_eq · v⁻¹)%_eq.
Defined.
Definition bounded_residue_unique (m r s : ℕ) (br : nat_lt r m) (bs : nat_lt s m)
  (h : modular_congruence m (of_nat r) (of_nat s)) : r=s.
Proof.
  elim ((congruence_shift _ _ _).1 h) using Sig.Sig_rect. intro k. revert k.
  refine '(integer_sign_cases (λ k ↦ of_nat r=of_nat s ⊕ of_nat m ⊗ k → r=s) _ _).
  - intros [|t] p.
    + exact (of_nat_injective _ _ (p · ap (integer_add _) (integer_mul_zero _) · integer_add_zero _)%_eq).
    + exact (disprove (positive_shift_impossible m r s t br p)).
  - intros [|t] p.
    + pose (z := ((FundamentalTheoremOfArithmetic.zero_add _)⁻¹ · integer_add_neg (of_nat 0))%_eq :
                   integer_neg (of_nat 0)=of_nat 0).
      exact (of_nat_injective _ _ (p · ap (λ k ↦ of_nat s ⊕ of_nat m ⊗ k) z ·
        ap (integer_add _) (integer_mul_zero _) · integer_add_zero _)%_eq).
    + pose (q := reverse_shift m _ _ _ p).
      exact (disprove (positive_shift_impossible m s r t bs
        (q · ap (λ k ↦ of_nat r ⊕ of_nat m ⊗ k) (neg_neg _))%_eq)).
Defined.

Section Remainders.
  Context (m : ℕ) (nz : unequal m 0).
  Definition standard_remainder (a : Integer) : ∑ r : ℕ, nat_lt r m × modular_congruence m a (of_nat r).
  Proof.
    pose (v := integer_division a (of_nat m) (nonzero_embedding nz)).
    exists v.2.1. apply Sig.pair.
    - exact (transport (nat_lt v.2.1) (abs_nat m) v.2.2.2).
    - apply (congruence_shift _ _ _).2. exists v.1. exact (v.2.2.1 · integer_add_comm _ _)%_eq.
  Defined.
  Definition remainder_invariant a b (h : modular_congruence m a b) :
    (standard_remainder a).1=(standard_remainder b).1 :=
    let u := standard_remainder a in let v := standard_remainder b in
    bounded_residue_unique m _ _ u.2.1 v.2.1
      (modular_trans m _ a _ (modular_sym m _ _ u.2.2) (modular_trans m a b _ h v.2.2)).
  Definition residue_index : Residue m → Fin m :=
    Quotient.rec _ _ (decidable_equality_is_set (fin_decides_equality m))
      (λ a ↦ bounded_index m (standard_remainder a).1 (standard_remainder a).2.1)
      (λ a b h ↦ fin_value_injective m _ _
        (bounded_value m _ _ · remainder_invariant a b h · (bounded_value m _ _)⁻¹)%_eq).
  Definition residue_fin_equiv : Residue m ≃ Fin m.
  Proof.
    apply (equivalence_from_inverses residue_index (λ i ↦ residue m (of_nat (fin_value i)))).
    - refine '(quotient_ind_prop (λ z ↦ HProp.literal {| carrier := z=residue m (of_nat (fin_value (residue_index z))); witness := quotient_is_set _ _ _ |}) _).
      intro a. pose (v := standard_remainder a).
      exact (Quotient.cocone v.2.2 · ap (λ k ↦ residue m (of_nat k)) (bounded_value _ _ v.2.1)⁻¹%_eq)%_eq.
    - intro i. pose (v := standard_remainder (of_nat (fin_value i))). apply fin_value_injective.
      exact (bounded_value m v.1 v.2.1 · bounded_residue_unique m _ _ v.2.1 (fin_bound i)
              (modular_sym m _ _ v.2.2))%_eq.
  Defined.
  Definition finite_residues : is_finite (Residue m) := ptr (m,residue_fin_equiv).
  Definition residue_cardinal : cardinal finite_residues=m := refl _.
End Remainders.

(** Identification of underlying types. The residue ring operations are defined on
    Residue m. The chosen equivalence computes the two representative maps. *)
Definition residue_eq_fin m (nz : unequal m 0) : Residue m = Fin m :=
  ua (residue_fin_equiv m nz).

Definition residue_decides_equality m (nz : unequal m 0) : equality_decision (Residue m).
Proof. rewrite (residue_eq_fin m nz). exact (fin_decides_equality m). Defined.

Definition standard_representative (m : ℕ) (nz : unequal m 0) (q : Residue m) :
  ∑ r : ℕ, nat_lt r m × ((residue m (of_nat r)=q) ×
    (∏ s, nat_lt s m → residue m (of_nat s)=q → r=s)).
Proof.
  pose (e := residue_fin_equiv m nz). pose (i := e q). exists (fin_value i). apply Sig.pair.
  - exact (fin_bound i).
  - pose (p := (Equiv.unit e q)⁻¹%_eq : residue m (of_nat (fin_value i))=q). apply Sig.pair. exact p.
    intros s h v. exact (bounded_residue_unique m _ _ (fin_bound i) h ((residue_effective m nz _ _).1 (p · v⁻¹)%_eq)).
Defined.

Prod Inductive RingHom (R S : CommutativeRing) :=
  map :> R → S; preserves_zero : map (CommutativeRing.zero R)=CommutativeRing.zero S;
  preserves_one : map (CommutativeRing.one R)=CommutativeRing.one S;
  preserves_add : ∏ x y, map (CommutativeRing.add R x y)=CommutativeRing.add S (map x) (map y);
  preserves_neg : ∏ x, map (CommutativeRing.neg R x)=CommutativeRing.neg S (map x);
  preserves_mul : ∏ x y, map (CommutativeRing.mul R x y)=CommutativeRing.mul S (map x) (map y).
Definition residue_hom m : RingHom integer_ring (residue_ring m) :=
  @RingHom.literal integer_ring (residue_ring m)
    {| map := (residue m);
       preserves_zero := (refl _);
       preserves_one := (refl _);
       preserves_add := (λ _ _ ↦ refl _);
       preserves_neg := (λ _ ↦ refl _);
       preserves_mul := (λ _ _ ↦ refl _) |}.
Definition ring_power (R : CommutativeRing) (x : R) : ℕ → R :=
  Nat.Nat_rect (λ _ ↦ CommutativeRing.carrier R) (CommutativeRing.one R) (λ _ y ↦ CommutativeRing.mul R x y).
Definition hom_ring_power {R S} (f : RingHom R S) (x : R) (n : ℕ) :
  f (ring_power R x n)=ring_power S (f x) n.
Proof. elim n using Nat.Nat_rect. exact (RingHom.preserves_one f).
  intros k ih. exact (RingHom.preserves_mul f x _ · ap (CommutativeRing.mul S (f x)) ih)%_eq. Defined.
Definition residue_power m (a : Integer) n := hom_ring_power (residue_hom m) a n.

(** An inverse is part of the unit witness. Its uniqueness makes that witness type a proposition. *)
Declare Scope fermat_ring_scope.
Delimit Scope fermat_ring_scope with fermat_ring.
Section RingLaws.
  Context (R : CommutativeRing).
  Local Notation "1" := (CommutativeRing.one R) : fermat_ring_scope.
  Local Notation "0" := (CommutativeRing.zero R) : fermat_ring_scope.
  Local Open Scope fermat_ring_scope.
  Local Infix "⊞" := (CommutativeRing.add R) (at level 50, left associativity) : fermat_ring_scope.
  Local Infix "⊠" := (CommutativeRing.mul R) (at level 40, left associativity) : fermat_ring_scope.
  Definition left_one (x : R) : 1 ⊠ x=x := (CommutativeRing.mul_comm R _ _ · CommutativeRing.mul_one R x)%_eq.
  Definition left_zero (x : R) : 0 ⊞ x=x := (CommutativeRing.add_comm R _ _ · CommutativeRing.add_zero R x)%_eq.
  Definition additive_group : Group :=
    Group.literal
      {| carrier := R;
         carrier_set := (CommutativeRing.carrier_set R);
         identity := 0;
         multiply := (CommutativeRing.add R);
         inverse := (CommutativeRing.neg R);
         associative := (CommutativeRing.add_assoc R);
         identity_left := left_zero;
         identity_right := (CommutativeRing.add_zero R);
         inverse_left := (λ x ↦ (CommutativeRing.add_comm R _ _ · CommutativeRing.add_neg R x)%_eq);
         inverse_right := (CommutativeRing.add_neg R) |}.
  Definition times_zero (x : R) : x ⊠ 0=0.
  Proof. apply (group_cancel_left additive_group (x ⊠ 0)).
    exact ((CommutativeRing.distrib R x 0 0)⁻¹ · ap (CommutativeRing.mul R x) (left_zero 0) ·
           (CommutativeRing.add_zero R _)⁻¹)%_eq.
  Defined.
  Definition ring_interchange (a b c d : R) : (a ⊠ b) ⊠ (c ⊠ d)=(a ⊠ c) ⊠ (b ⊠ d).
  Proof.
    pose (assoc := CommutativeRing.mul_assoc R). pose (mul := CommutativeRing.mul R).
    exact (assoc a b _ · ap (mul a) ((assoc b c d)⁻¹ · ap (λ t ↦ t ⊠ d) (CommutativeRing.mul_comm R b c) · assoc c b d)%_eq · (assoc a c _)⁻¹)%_eq.
  Defined.
  Definition inverse_unique (a b c : R) (p : 1=a ⊠ b) (q : 1=a ⊠ c) : b=c :=
    ((CommutativeRing.mul_one R b)⁻¹ · ap (CommutativeRing.mul R b) q ·
     (CommutativeRing.mul_assoc R b a c)⁻¹ ·
     ap (λ t ↦ t ⊠ c) (CommutativeRing.mul_comm R b a · p⁻¹)%_eq · left_one c)%_eq.
  Definition unit_is_prop (x : R) : is_prop (unit R x) :=
    λ u v ↦ @subtype_eq _ (λ k ↦ 1=x ⊠ k) (λ k ↦ CommutativeRing.carrier_set R _ _) u v
      (inverse_unique x _ _ u.2 v.2).
  Definition ring_unit_product {x y : R} (u : unit R x) (v : unit R y) : unit R (x ⊠ y) :=
    (u.1 ⊠ v.1,((CommutativeRing.mul_one R 1)⁻¹ ·
      ap (λ t ↦ t ⊠ 1) u.2 · ap (CommutativeRing.mul R (x ⊠ u.1)) v.2 · ring_interchange x u.1 y v.1)%_eq).
  Definition Units := ∑ x : R, unit R x.
  Definition unit_value (u : Units) : R := u.1.
  Definition units_group : Group.
  Proof.
    refine '(Group.literal
      {| carrier := Units;
         carrier_set := (subtype_is_set (CommutativeRing.carrier_set R) (λ x ↦ HProp.literal {| carrier := _; witness := unit_is_prop x |}));
         identity := (1,one_unit R);
         multiply := (λ u v ↦ (u.1 ⊠ v.1,ring_unit_product u.2 v.2));
         inverse := (λ u ↦ (u.2.1,(u.1,(u.2.2 · CommutativeRing.mul_comm R _ _)%_eq)));
         associative := _;
         identity_left := _;
         identity_right := _;
         inverse_left := _;
         inverse_right := _ |}).
    - intros u v w. apply (subtype_eq unit_is_prop). apply (CommutativeRing.mul_assoc R).
    - intro u. apply (subtype_eq unit_is_prop). apply left_one.
    - intro u. apply (subtype_eq unit_is_prop). apply (CommutativeRing.mul_one R).
    - intro u. apply (subtype_eq unit_is_prop). exact (CommutativeRing.mul_comm R _ _ · u.2.2⁻¹)%_eq.
    - intro u. apply (subtype_eq unit_is_prop). exact u.2.2⁻¹%_eq.
  Defined.
  Definition unit_value_product (u v : Units) : unit_value (Group.multiply units_group u v)=u.1 ⊠ v.1 := refl _.
  Definition unit_value_power (u : Units) (n : ℕ) : unit_value (group_power units_group u n)=ring_power R u.1 n.
  Proof. elim n using Nat.Nat_rect. exact (refl _).
    intros k ih. exact (ap (CommutativeRing.mul R u.1) ih).
  Defined.
  Definition decide_unit (f : is_finite (CommutativeRing.carrier R)) (a : R) : decidable (unit R a) :=
    PropTrunc_rec (HProp.witness (decidability_prop HProp.literal {| carrier := _; witness := unit_is_prop a |}))
      (λ w ↦ search_enumeration w (λ b ↦ 1=a ⊠ b) (λ b ↦ finite_decides_equality f _ _)) f.
  Definition finite_units (f : is_finite (CommutativeRing.carrier R)) : group_is_finite units_group :=
    finite_subset f (λ x ↦ HProp.literal {| carrier := _; witness := unit_is_prop x |}) (decide_unit f).
  Definition unit_power_cardinal (f : is_finite (CommutativeRing.carrier R)) (a : R) (u : unit R a) :
    ring_power R a (cardinal (finite_units f))=1 :=
    ((unit_value_power (a,u) _)⁻¹ · ap unit_value (finite_group_power units_group (a,u) (finite_units f)))%_eq.
End RingLaws.

(** A Bézout combination equal to one is independent of the sign chosen for a gcd. *)
Definition coprime (a b : Integer) := PropTrunc (∑ s t : Integer, of_nat 1=a ⊗ s ⊕ b ⊗ t).
Definition coprime_gcd_unit (a b : Integer) (d : BezoutGCD integer_ring a b) :
  coprime a b ↔ unit integer_ring (BezoutGCD.gcd d).
Proof.
  pose (g := BezoutGCD.gcd d). pose (s := BezoutGCD.left_coefficient d).
  pose (t := BezoutGCD.right_coefficient d). apply Sig.pair.
  - refine '(PropTrunc_rec (unit_is_prop integer_ring g) _). intros [u [v p]].
    exact (transport (divides integer_ring g) p⁻¹%_eq (divides_sum g _ _
      (divides_multiple g a u (BezoutGCD.divides_left d)) (divides_multiple g b v (BezoutGCD.divides_right d)))).
  - intros [c h]. apply ptr. exists (s ⊗ c). exists (t ⊗ c).
    exact (h · ap (λ z ↦ z ⊗ c) (BezoutGCD.identity d) · FundamentalTheoremOfArithmetic.integer_distrib_right _ _ c ·
      ap (λ z ↦ z ⊕ (b ⊗ t) ⊗ c) (integer_mul_assoc a s c) ·
      ap (integer_add (a ⊗ (s ⊗ c))) (integer_mul_assoc b t c))%_eq.
Defined.
Definition coprime_normalized_gcd (a b : Integer) :
  coprime a b ↔ (absolute (BezoutGCD.gcd (integer_bezout a b))=1).
Proof.
  pose (v := coprime_gcd_unit a b (integer_bezout a b)).
  exact ((λ c ↦ integer_unit_abs _ (v.1 c)),(λ p ↦ v.2 (unit_of_abs_one _ p))).
Defined.

Definition residue_unit_coprime (m : ℕ) (nz : unequal m 0) (a : Integer) :
  unit (residue_ring m) (residue m a) ↔ coprime a (of_nat m).
Proof.
  apply Sig.pair.
  - intros [c p]. refine '(PropTrunc_rec prop_trunc_is_prop _
      (quotient_surjective (modular_congruence m) c)). intro v.
    pose (s := Fiber.point v).
    pose (e := (p · ap (residue_mul m (residue m a)) (Fiber.eq v)⁻¹%_eq)%_eq :
              residue m (of_nat 1)=residue m (a ⊗ s)).
    pose (q := (congruence_shift m _ _).1 ((residue_effective m nz _ _).1 e)).
    exact (ptr (s,(q.1,q.2))).
  - refine '(PropTrunc_rec (unit_is_prop (residue_ring m) _) _).
    intros [s [t p]]. exists (residue m s).
    exact ((residue_effective m nz _ _).2 ((congruence_shift m _ _).2 (t,p))).
Defined.
Definition totient (m : ℕ) (nz : unequal m 0) : ℕ :=
  cardinal (finite_units (residue_ring m) (finite_residues m nz)).
Theorem euler_theorem (m : ℕ) (nz : unequal m 0) (a : Integer) (h : coprime a (of_nat m)) :
  modular_congruence m (ring_power integer_ring a (totient m nz)) (of_nat 1).
Proof.
  exact ((residue_effective m nz (ring_power integer_ring a (totient m nz)) (of_nat 1)).1
    (residue_power m a _ · unit_power_cardinal (residue_ring m) (finite_residues m nz) _
      ((residue_unit_coprime m nz a).2 h))%_eq).
Defined.
Definition euler_divisibility (m : ℕ) (h : nat_lt 1 m) (a : Integer) (cop : coprime a (of_nat m)) :
  divides integer_ring (of_nat m) (integer_subtract
    (ring_power integer_ring a (totient m (FundamentalTheoremOfArithmetic.greater_one_nonzero h))) (of_nat 1)) :=
  euler_theorem m _ a cop.

Definition mod_zero_iff (m : ℕ) (nz : unequal m 0) (a : Integer) :
  (residue m a=residue m (of_nat 0)) ↔ divides integer_ring (of_nat m) a.
Proof.
  pose (v := residue_effective m nz a (of_nat 0)). pose (s := congruence_shift m a (of_nat 0)).
  apply Sig.pair.
  - intro p. elim (s.1 (v.1 p)) using Sig.Sig_rect. intros k q.
    exact (k,(q · FundamentalTheoremOfArithmetic.zero_add _)%_eq).
  - intros [k q]. apply v.2. apply s.2. exists k.
    exact (q · (FundamentalTheoremOfArithmetic.zero_add _)⁻¹)%_eq.
Defined.
Definition prime_coprime (p : ℕ) (pr : natural_prime p) (a : Integer)
  (nd : divides integer_ring (of_nat p) a → Zero) : coprime a (of_nat p).
Proof.
  pose (d := integer_bezout a (of_nat p)). pose (g := BezoutGCD.gcd d).
  pose (c := BezoutGCD.divides_right d). apply (coprime_gcd_unit _ _ d).2.
  elim ((natural_prime_irreducible p pr).2.2 g c.1 c.2) using Sum.Sum_rect.
  - exact (id _).
  - intros [v h]. apply disprove. apply nd.
    refine '(divides_trans integer_ring (of_nat p) g a _ (BezoutGCD.divides_left d)).
    exists v. exact ((integer_mul_one g)⁻¹ · ap (integer_mul g) h · (integer_mul_assoc g c.1 v)⁻¹ ·
      ap (λ z ↦ z ⊗ v) c.2⁻¹%_eq)%_eq.
Defined.

Prod Inductive FieldStructure (R : CommutativeRing) :=
  nontrivial : unequal (CommutativeRing.one R) (CommutativeRing.zero R);
  invert_nonzero : ∏ x : R, unequal x (CommutativeRing.zero R) → unit R x.
Definition prime_residue_field (p : ℕ) (pr : natural_prime p) : FieldStructure (residue_ring p).
Proof.
  pose (nz := FundamentalTheoremOfArithmetic.greater_one_nonzero pr.1).
  refine 'FieldStructure.literal {| nontrivial := _; invert_nonzero := _ |}.
  - intro h. apply (succ_ne_zero (n:=0)). refine '(bounded_residue_unique p 1 0 pr.1 _ ((residue_effective p nz _ _).1 h)).
    exact (Nat.succ pr.1.1,pr.1.2).
  - refine '(quotient_ind_prop (λ z ↦ HProp.literal {| carrier := unequal z (residue p (of_nat 0)) → unit (residue_ring p) z;
      witness := forall_prop (λ _ ↦ unit_is_prop (residue_ring p) z) |}) _).
    intros a h. apply (residue_unit_coprime p nz a).2.
    apply (prime_coprime p pr a). intro d. exact (h ((mod_zero_iff p nz a).2 d)).
Defined.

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

Section FiniteFields.
  Context {R : CommutativeRing} (K : FieldStructure R).
  Definition unit_nonzero (x : R) (u : unit R x) : unequal x (CommutativeRing.zero R) :=
    λ p ↦ FieldStructure.nontrivial K (u.2 · ap (λ t ↦ CommutativeRing.mul R t u.1) p ·
              CommutativeRing.mul_comm R _ _ · times_zero R _)%_eq.
  Definition field_units_nonzero : Units R ≃ punctured (CommutativeRing.zero R).
  Proof.
    refine '(@equivalence_from_inverses (Units R) (punctured (CommutativeRing.zero R))
      (λ u ↦ (u.1,unit_nonzero u.1 u.2)) (λ v ↦ (v.1,FieldStructure.invert_nonzero K v.1 v.2)) _ _).
    - intro u. apply (subtype_eq (unit_is_prop R)). exact (refl _).
    - intro v. apply (subtype_eq (λ x ↦ HProp.witness (negation_prop (x=CommutativeRing.zero R)))). exact (refl _).
  Defined.
  Context (f : is_finite (CommutativeRing.carrier R)).
  Definition field_cardinal_units : cardinal f=Nat.succ (cardinal (finite_units R f)).
  Proof.
    pose (c := finite_under_equiv field_units_nonzero (finite_units R f)).
    exact (cardinal_punctured f _ c · ap Nat.succ (cardinal_eq_of_equiv c _ (equiv_inverse field_units_nonzero)))%_eq.
  Defined.
  Theorem finite_field_power (x : R) : ring_power R x (cardinal f)=x.
  Proof.
    refine '(map_small_eq (ring_power R x) field_cardinal_units · _)%_eq.
    elim (finite_decides_equality f x (CommutativeRing.zero R)) using Sum.Sum_rect.
    - intro p. exact (ap (λ t ↦ CommutativeRing.mul R t _) p · CommutativeRing.mul_comm R _ _ ·
        times_zero R _ · p⁻¹)%_eq.
    - intro h. exact (ap (CommutativeRing.mul R x) (unit_power_cardinal R f x (FieldStructure.invert_nonzero K x h)) ·
        CommutativeRing.mul_one R x)%_eq.
  Defined.
End FiniteFields.

Section Fermat.
  Context (p : ℕ) (pr : natural_prime p).
  Let nz : unequal p 0 := FundamentalTheoremOfArithmetic.greater_one_nonzero pr.1.
  Definition prime_units_nonzero := field_units_nonzero (prime_residue_field p pr).
  Theorem totient_prime : totient p nz=nat_pred p.
  Proof. exact (ap nat_pred (field_cardinal_units (prime_residue_field p pr) (finite_residues p nz)))⁻¹%_eq. Defined.
  Theorem fermat_little_nondivisible (a : Integer) (h : divides integer_ring (of_nat p) a → Zero) :
    modular_congruence p (ring_power integer_ring a (nat_pred p)) (of_nat 1).
  Proof.
    rewrite <- totient_prime. exact (euler_theorem p nz a (prime_coprime p pr a h)).
  Defined.
  Theorem fermat_little_theorem (a : Integer) : modular_congruence p (ring_power integer_ring a p) a.
  Proof.
    exact ((residue_effective p nz _ _).1
      (residue_power p a p · finite_field_power (prime_residue_field p pr) (finite_residues p nz) (residue p a))%_eq).
  Defined.
End Fermat.

(** Computation at quotient representatives and computation of a bounded residue are different operations. *)
Local Transparent integer_add integer_neg integer_mul absolute.
Example natural_numerals_compute : (2 : ℕ)=Nat.succ (Nat.succ Nat.zero) := refl _.
Example specified_cardinal_computes : cardinal (ptr (3,id_equiv (Fin 3)) : is_finite (Fin 3))=3 := refl _.
Example additive_power_computes : group_power (additive_group integer_ring) (of_nat 3) 4=of_nat 12 := refl _.
Example quotient_product_computes (m : ℕ) (a b : Integer) :
  residue_mul m (residue m a) (residue m b)=residue m (a ⊗ b) := refl _.
Example negative_remainder_computes :
  fin_value (residue_index 5 (λ p ↦ succ_ne_zero p) (residue 5 (integer_neg (of_nat 17))))=3 := refl _.
Example negative_residue_mod_five : residue 5 (integer_neg (of_nat 17))=residue 5 (of_nat 3).
Proof. apply (equiv_injective (residue_fin_equiv 5 (λ p ↦ succ_ne_zero p))). exact (refl _). Defined.
Example two_to_the_fourth_mod_five :
  modular_congruence 5 (ring_power integer_ring (of_nat 2) 4) (of_nat 1).
Proof. apply (congruence_shift _ _ _).2. exact (of_nat 3,refl _). Defined.

(** Reduction modulo a positive integer. All bounded representatives below
    refer to the quotient ring constructed above. *)
Definition residue_natural m (n : ℕ) := residue m (of_nat n).

Definition residue_representatives {m} (nz : unequal m 0) (P : Residue m → Type)
  (h : ∏ i : Fin m, P (residue_natural m (fin_value i))) (z : Residue m) : P z :=
  let e := residue_fin_equiv m nz in transport P (Equiv.unit e z)⁻¹%_eq (h (e z)).

Definition residue_section {m} (nz : unequal m 0) : RightInverse (residue m) :=
  {| RightInverse.inverse := λ z ↦ of_nat (standard_representative m nz z).1;
     RightInverse.counit := λ z ↦ (standard_representative m nz z).2.2.1 |}.

Definition residue_congruence_reduction {m n} (multiple : natural_divides m n) a b :
  modular_congruence n a b → modular_congruence m a b :=
  divides_trans integer_ring (of_nat m) (of_nat n) _
    (of_nat multiple.1,(ap of_nat multiple.2 · of_nat_mul _ _)%_eq).
Definition residue_reduction {m n} (multiple : natural_divides m n) : Residue n → Residue m :=
  quotient_map _ _ (id Integer) (residue_congruence_reduction multiple).

(** Divisibility of the moduli makes reduction a ring homomorphism. The
    operations commute with reduction on representatives by computation. *)
Definition residue_reduction_hom {m n} (d : natural_divides m n) :
  RingHom (residue_ring n) (residue_ring m).
Proof.
  pose (f := residue_reduction d).
  refine '(@RingHom.literal (residue_ring n) (residue_ring m)
    {| map := f;
       preserves_zero := (refl _);
       preserves_one := (refl _);
       preserves_add := _;
       preserves_neg := _;
       preserves_mul := _ |}).
  - exact (quotient_ind_prop2 (λ x y ↦ HProp.literal {| carrier := f (residue_add n x y) = residue_add m (f x) (f y);
      witness := quotient_is_set _ _ _ |}) (λ _ _ ↦ refl _)).
  - exact (quotient_ind_prop (λ x ↦ HProp.literal {| carrier := f (residue_neg n x) = residue_neg m (f x);
      witness := quotient_is_set _ _ _ |}) (λ _ ↦ refl _)).
  - exact (quotient_ind_prop2 (λ x y ↦ HProp.literal {| carrier := f (residue_mul n x y) = residue_mul m (f x) (f y);
      witness := quotient_is_set _ _ _ |}) (λ _ _ ↦ refl _)).
Defined.

Definition residue_remainder m n q r (division : n = r + m*q) :
  residue_natural m n = residue_natural m r :=
  Quotient.cocone ((congruence_shift m _ _).2
    (of_nat q, (ap of_nat division · of_nat_add r (m*q) ·
      ap (integer_add (of_nat r)) (of_nat_mul m q))%_eq)).

Definition residue_square m (x : Residue m) := residue_mul m x x.
Definition residue_cube m (x : Residue m) := residue_mul m (residue_square m x) x.

Definition square_remainder m i q r (h : i*i = r + m*q) :
  residue_square m (residue_natural m i) = residue_natural m r :=
  ((ap (residue m) (of_nat_mul i i))⁻¹ · residue_remainder m _ q r h)%_eq.
Definition cube_remainder m i q r (h : (i*i)*i = r + m*q) :
  residue_cube m (residue_natural m i) = residue_natural m r :=
  (ap (λ z ↦ residue_mul m z (residue_natural m i)) (ap (residue m) (of_nat_mul i i))⁻¹%_eq ·
   (ap (residue m) (of_nat_mul (i*i) i))⁻¹ · residue_remainder m _ q r h)%_eq.

Definition bounded_residue_injective {m} (nz : unequal m 0) {r s}
  (hr : nat_lt r m) (hs : nat_lt s m) :
  residue_natural m r = residue_natural m s → r = s :=
  λ p ↦ bounded_residue_unique m r s hr hs ((residue_effective m nz _ _).1 p).

(** Congruences checked on the quotient apply to integer representatives. *)
Definition integer_square_reduction m
  (square_fixed : ∏ x : Residue m, residue_square m x = x) (a b : Integer)
  (p : a = b ⊗ b) : residue m a = residue m b :=
  (ap (residue m) p · square_fixed (residue m b))%_eq.

(* Expose the cases of a concrete Fin n in their numerical order. *)
Local Ltac2 rec finite_cases () :=
  first [ exact (λ i ↦ disprove (Nat.fin_empty i))
        | refine '(FundamentalTheoremOfArithmetic.fin_cases _ _ _);
          Control.focus 2 2 finite_cases ].

Definition square_residues_seven (x : Residue 7) :
  Sum (residue_square 7 x = residue_natural 7 0)
    (Sum (residue_square 7 x = residue_natural 7 1)
      (Sum (residue_square 7 x = residue_natural 7 2) (residue_square 7 x = residue_natural 7 4))).
Proof.
  revert x. apply (residue_representatives succ_ne_zero). finite_cases ().
  - exact (Sum.inl (square_remainder 7 0 0 0 (refl _))).
  - exact (Sum.inr (Sum.inl (square_remainder 7 1 0 1 (refl _)))).
  - exact (Sum.inr (Sum.inr (Sum.inr (square_remainder 7 2 0 4 (refl _))))).
  - exact (Sum.inr (Sum.inr (Sum.inl (square_remainder 7 3 1 2 (refl _))))).
  - exact (Sum.inr (Sum.inr (Sum.inl (square_remainder 7 4 2 2 (refl _))))).
  - exact (Sum.inr (Sum.inr (Sum.inr (square_remainder 7 5 3 4 (refl _))))).
  - exact (Sum.inr (Sum.inl (square_remainder 7 6 5 1 (refl _)))).
Defined.

Definition cube_residues_seven (x : Residue 7) :
  Sum (residue_cube 7 x = residue_natural 7 0)
    (Sum (residue_cube 7 x = residue_natural 7 1) (residue_cube 7 x = residue_natural 7 6)).
Proof.
  revert x. apply (residue_representatives succ_ne_zero). finite_cases ().
  - exact (Sum.inl (cube_remainder 7 0 0 0 (refl _))).
  - exact (Sum.inr (Sum.inl (cube_remainder 7 1 0 1 (refl _)))).
  - exact (Sum.inr (Sum.inl (cube_remainder 7 2 1 1 (refl _)))).
  - exact (Sum.inr (Sum.inr (cube_remainder 7 3 3 6 (refl _)))).
  - exact (Sum.inr (Sum.inl (cube_remainder 7 4 9 1 (refl _)))).
  - exact (Sum.inr (Sum.inr (cube_remainder 7 5 17 6 (refl _)))).
  - exact (Sum.inr (Sum.inr (cube_remainder 7 6 30 6 (refl _)))).
Defined.

(* Distinct bounded numerals determine distinct residue classes. *)
Local Ltac2 distinct_residues m r s p dr ds :=
  let h := open_constr:(@bounded_residue_injective $m succ_ne_zero $r $s ($dr, refl _) ($ds, refl _) $p) in
  let rec cancel h := first [ exact (disprove (succ_ne_zero $h)) |
    exact (disprove (succ_ne_zero (Eq.inv $h))) | cancel constr:(ap nat_pred $h) ] in cancel h.

Theorem square_and_cube_mod_seven (m n p : Integer) (s : m = n ⊗ n) (c : m = (p ⊗ p) ⊗ p) :
  Sum (residue 7 m = residue_natural 7 0) (residue 7 m = residue_natural 7 1).
Proof.
  pose (hs := ap (residue 7) s). pose (hc := ap (residue 7) c).
  destruct (square_residues_seven (residue 7 n)) as [z|[o|t]].
  - exact (Sum.inl (hs · z)%_eq).
  - exact (Sum.inr (hs · o)%_eq).
  - destruct (cube_residues_seven (residue 7 p)) as [z|[o|six]].
    + exact (Sum.inl (hc · z)%_eq).
    + exact (Sum.inr (hc · o)%_eq).
    + destruct t as [two|four].
      * distinct_residues constr:(7) constr:(2) constr:(6) constr:(((hs · two)⁻¹ · hc · six)%_eq) constr:(4) constr:(0).
      * distinct_residues constr:(7) constr:(4) constr:(6) constr:(((hs · four)⁻¹ · hc · six)%_eq) constr:(2) constr:(0).
Defined.
(** Cubes modulo nine of integers prime to three have residues 1 or 8. *)
Definition reduce_nine_to_three : Residue 9 → Residue 3 :=
  @residue_reduction 3 9 (3,refl _).

Definition cube_residues_nine (x : Residue 9) :
  Sum (reduce_nine_to_three x = residue_natural 3 0)
    (Sum (residue_cube 9 x = residue_natural 9 1) (residue_cube 9 x = residue_natural 9 8)).
Proof.
  revert x. apply (residue_representatives succ_ne_zero). finite_cases ().
  - exact (Sum.inl (residue_remainder 3 0 0 0 (refl _))).
  - exact (Sum.inr (Sum.inl (cube_remainder 9 1 0 1 (refl _)))).
  - exact (Sum.inr (Sum.inr (cube_remainder 9 2 0 8 (refl _)))).
  - exact (Sum.inl (residue_remainder 3 3 1 0 (refl _))).
  - exact (Sum.inr (Sum.inl (cube_remainder 9 4 7 1 (refl _)))).
  - exact (Sum.inr (Sum.inr (cube_remainder 9 5 13 8 (refl _)))).
  - exact (Sum.inl (residue_remainder 3 6 2 0 (refl _))).
  - exact (Sum.inr (Sum.inl (cube_remainder 9 7 38 1 (refl _)))).
  - exact (Sum.inr (Sum.inr (cube_remainder 9 8 56 8 (refl _)))).
Defined.

Definition zero_residue_product m a b (h : residue m a = residue_natural m 0) :
  residue m (a ⊗ b) = residue_natural m 0 :=
  (ap (λ z ↦ residue_mul m z (residue m b)) h ·
   ap (residue m) (integer_mul_comm (of_nat 0) b · integer_mul_zero b)%_eq)%_eq.

Definition unit_cube_mod_nine (a : Integer) (nonzero_class : unequal (residue 3 a) (residue_natural 3 0)) :
  Sum (residue_cube 9 (residue 9 a) = residue_natural 9 1) (residue_cube 9 (residue 9 a) = residue_natural 9 8).
Proof. destruct (cube_residues_nine (residue 9 a)) as [zero|h] > [exact (disprove (nonzero_class zero)) | exact h]. Defined.

Definition sum_remainder m a b q r (h : a+b = r + m*q) :
  residue_add m (residue_natural m a) (residue_natural m b) = residue_natural m r :=
  ((ap (residue m) (of_nat_add a b))⁻¹ · residue_remainder m _ q r h)%_eq.

Local Lemma sum_of_unit_cubes (u v w : Residue 9)
  (a : Sum (u = residue_natural 9 1) (u = residue_natural 9 8))
  (b : Sum (v = residue_natural 9 1) (v = residue_natural 9 8))
  (c : Sum (w = residue_natural 9 1) (w = residue_natural 9 8)) :
  unequal (residue_add 9 u v) w.
Proof.
  destruct a as [a|a]; destruct b as [b|b]; destruct c as [c|c].
  all: intro h.
  all: pose (k := ((ap (λ z ↦ residue_add 9 z v) a · ap (residue_add 9 _) b)⁻¹ · h · c)%_eq).
  - distinct_residues constr:(9) constr:(2) constr:(1)
      constr:(((sum_remainder 9 1 1 0 2 (refl _))⁻¹ · k)%_eq) constr:(6) constr:(7).
  - distinct_residues constr:(9) constr:(2) constr:(8)
      constr:(((sum_remainder 9 1 1 0 2 (refl _))⁻¹ · k)%_eq) constr:(6) constr:(0).
  - distinct_residues constr:(9) constr:(0) constr:(1)
      constr:(((sum_remainder 9 1 8 1 0 (refl _))⁻¹ · k)%_eq) constr:(8) constr:(7).
  - distinct_residues constr:(9) constr:(0) constr:(8)
      constr:(((sum_remainder 9 1 8 1 0 (refl _))⁻¹ · k)%_eq) constr:(8) constr:(0).
  - distinct_residues constr:(9) constr:(0) constr:(1)
      constr:(((sum_remainder 9 8 1 1 0 (refl _))⁻¹ · k)%_eq) constr:(8) constr:(7).
  - distinct_residues constr:(9) constr:(0) constr:(8)
      constr:(((sum_remainder 9 8 1 1 0 (refl _))⁻¹ · k)%_eq) constr:(8) constr:(0).
  - distinct_residues constr:(9) constr:(7) constr:(1)
      constr:(((sum_remainder 9 8 8 1 7 (refl _))⁻¹ · k)%_eq) constr:(1) constr:(7).
  - distinct_residues constr:(9) constr:(7) constr:(8)
      constr:(((sum_remainder 9 8 8 1 7 (refl _))⁻¹ · k)%_eq) constr:(1) constr:(0).
Defined.

Theorem fermat_cube_obstruction (a b c : Integer)
  (nonzero : unequal (residue 3 ((a ⊗ b) ⊗ c)) (residue_natural 3 0)) :
  unequal (((a ⊗ a) ⊗ a) ⊕ ((b ⊗ b) ⊗ b)) ((c ⊗ c) ⊗ c).
Proof.
  assert (za : unequal (residue 3 a) (residue_natural 3 0)).
  { intro h. exact (nonzero (zero_residue_product 3 _ c (zero_residue_product 3 a b h))). }
  assert (zb : unequal (residue 3 b) (residue_natural 3 0)).
  { intro h. apply nonzero. apply (zero_residue_product 3 _ c).
    exact (ap (residue 3) (integer_mul_comm a b) · zero_residue_product 3 b a h)%_eq. }
  assert (zc : unequal (residue 3 c) (residue_natural 3 0)).
  { intro h. exact (nonzero (ap (residue 3) (integer_mul_comm _ c) · zero_residue_product 3 c _ h)%_eq). }
  intro p. exact (sum_of_unit_cubes _ _ _ (unit_cube_mod_nine a za)
    (unit_cube_mod_nine b zb) (unit_cube_mod_nine c zc) (ap (residue 9) p)).
Defined.
