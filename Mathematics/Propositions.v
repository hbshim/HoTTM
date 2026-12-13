(** * Propositions, contractibility and embeddings *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Universes/HProp.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export TruncationLevels.
From HoTTM.Mathematics Require Import EquivalenceIdentity.

Definition stable_unit_equiv@{a z h t | a <= t, z <= t, t < h}
  {A : Type@{a}} (p : ∏ x y : A, x = y) (s : ((A → Zero@{z}) → Zero@{z}) → A) :
  Equiv@{a t t} A ((A → Zero@{z}) → Zero@{z}).
Proof.
  (* The double negation is the carrier of the target proposition at level t. *)
  refine '(Logic.iff_hprop_eq_equiv@{a t t h}
    {| HProp.carrier := A; HProp.witness := p |}
    {| HProp.carrier := ((A → Zero@{z}) → Zero@{z} : Type@{t}); HProp.witness := _ |}
    (λ x n ↦ n x, s)).
  intros f g. refine '(funext_equiv@{t z t h} f g _).
  intro n. exact (match f n with end).
Defined.

Definition prop_pointwise_eq_equiv (A : Type) :
  truncated (trunc_index_S minus_two) A ≃ (∏ x y : A, x = y) :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := prop_of_eq_contr; QuasiInvertibleMap.inverse := equality_is_contractible_of_prop;
    QuasiInvertibleMap.unit := λ h ↦ truncated_witness_unique _ A h _;
    QuasiInvertibleMap.counit := λ h ↦ (Logic.HProp.witness (Logic.propositionality_prop _)) _ h |}.

Definition inhabited_contr_prop (A : Type) : truncated (trunc_index_S minus_two) A ≃ (A → is_contractible A) :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := λ (h : truncated (trunc_index_S minus_two) A) (x : A) ↦
    @Sig.pair A (λ a ↦ ∏ y, a = y) x (prop_of_eq_contr h x);
    QuasiInvertibleMap.inverse := λ (c : A → is_contractible A) ↦ equality_is_contractible_of_prop
      (λ x y ↦ (((c x).2 x)⁻¹ · (c x).2 y)%_eq);
    QuasiInvertibleMap.unit := λ h ↦ truncated_witness_unique _ _ h _;
    QuasiInvertibleMap.counit := λ c ↦ funext_equiv _ _ (λ x ↦ (Logic.HProp.witness (Logic.contractibility_prop _)) _ _) |}.

Definition diagonal_prop {A : Type} (e : is_equiv (λ a : A ↦ (a, a))) :
  ∏ x y : A, x = y :=
  λ x y ↦ let p := HalfAdjointEquivalence.counit _ e (x, y) in
    ((ap (@Sig.pr1 A (λ _ ↦ A)) p)⁻¹ · ap (@Sig.pr2 A (λ _ ↦ A)) p)%_eq.

Definition prop_diagonal {A : Type} (h : ∏ x y : A, x = y) : A ≃ (A × A).
Proof.
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := λ a : A ↦ (a, a); QuasiInvertibleMap.inverse := @Sig.pr1 A (λ _ ↦ A);
    QuasiInvertibleMap.unit := λ x ↦ refl x; QuasiInvertibleMap.counit := _ |}.
  intros [x y]. exact (ap (Sig.pair x) (h x y)).
Defined.

Definition embedding_of_ap_section {A B : Type} (f : A → B)
  (s : ∏ x y, f x = f y → x = y) (h : ∏ x y p, ap f (s x y p) = p) :
  truncated_map (trunc_index_S minus_two) f.
Proof.
  intro b. apply equality_is_contractible_of_prop. intros [x p] [y q].
  apply (Equiv.inverse (Fiber.eq_equiv _ _)). refine '(s x y (p · q⁻¹)%_eq, _).
  exact (rwhisker (h x y (p · q⁻¹)%_eq) q · cancel_inverse_then_right p q)%_eq.
Defined.

Definition contractibility_equiv_point_and_all_equal (A : Type) : is_contractible A ≃ (A × (∏ x y : A, x = y)).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ s : is_contractible A ↦ (s.1, λ x y ↦ ((s.2 x)⁻¹ · s.2 y)%_eq);
    QuasiInvertibleMap.inverse := λ t : A × (∏ x y : A, x = y) ↦ @Sig.pair A (λ a ↦ ∏ y, a = y) t.1 (t.2 t.1);
    QuasiInvertibleMap.unit := λ s ↦ (Logic.HProp.witness (Logic.contractibility_prop _)) _ _; QuasiInvertibleMap.counit := _ |}.
  intros [a h]. exact (ap (Sig.pair a) ((Logic.HProp.witness (Logic.propositionality_prop _)) _ h)).
Defined.

Definition hprop_iff_equiv {A B : Type} (h : ∏ x y : A, x = y) (k : ∏ x y : B, x = y) :
  (A ↔ B) ≃ (A ≃ B).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := Logic.iff_hprop_eq_equiv
               {| HProp.carrier := A; HProp.witness := h |} {| HProp.carrier := B; HProp.witness := k |};
             QuasiInvertibleMap.inverse := iff_equiv;
             QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [f g]. exact (refl _).
  - intro e. apply (Equiv.inverse (equiv_eq_equiv_map_eq _ _)). exact (refl _).
Defined.

Definition equiv_inhabited_prop_one {A : Type} (h : ∏ x y : A, x = y) (a : A) : A ≃ 1 :=
  equiv_contr_contr (a, h a) one_contr.

Definition equiv_empty {A : Type} (n : A → 0) : A ≃ 0.
Proof.
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := n; QuasiInvertibleMap.inverse := λ z : 0 ↦ match z with end;
    QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intro x. elim (n x) using Zero_rect.
  - intros [].
Defined.

Definition decidable_prop_cases {A : Type} (h : ∏ x y : A, x = y) (d : A + (A → 0)) :
  (A ≃ 1) + (A ≃ 0) :=
  match d with Sum.inl a => Sum.inl (equiv_inhabited_prop_one h a) | Sum.inr n => Sum.inr (equiv_empty n) end.

Definition stable_prop_proof_unique {A : Type} (h k : (((A → 0) → 0) → A) × truncated (trunc_index_S minus_two) A) : h = k.
Proof.
  revert h k. intros [f c] [g d].
  exact (ap (λ t ↦ (t,c)) (funext_equiv _ _ (λ x ↦ prop_of_eq_contr c (f x) (g x))) ·
    ap (Sig.pair g) (truncated_witness_unique _ A c d))%_eq.
Defined.

Definition stable_unit_characterization (A : Type) :
  is_equiv (λ (a : A) (n : A → 0) ↦ n a) ≃ ((((A → 0) → 0) → A) × truncated (trunc_index_S minus_two) A).
Proof.
  apply (Logic.iff_hprop_eq_equiv {| HProp.carrier := _; HProp.witness := λ a b ↦ hae_unique a b |}
    {| HProp.carrier := _; HProp.witness := stable_prop_proof_unique |}). refine '(_, _).
  - intro h. pose (e := equiv_sigma_isequiv _ _ ((λ (a : A) (n : A → 0) ↦ n a), h)).
    refine '(Equiv.inverse e, _). apply equality_is_contractible_of_prop. intros a b.
    apply (equiv_injective e).
    rewrite <- (funext _ _).
    intro n.
    elim (n a) using Zero_rect.
  - intros [s h]. exact ((Equiv.inverse (equiv_sigma_isequiv _ _) (stable_unit_equiv (prop_of_eq_contr h) s)).2).
Defined.

(** ** Families of propositions and changes of universe *)

Definition forall_hprop {I : Type} (P : I → HProp) : HProp :=
  {| HProp.carrier := ∏ i, P i; HProp.witness := λ f g ↦ funext_equiv _ _ (λ i ↦ HProp.witness (P i) (f i) (g i)) |}.

(** Rebundling a proposition in a higher universe preserves its carrier judgmentally. *)
Definition lift_hprop@{i j | i <= j} (P : HProp@{i}) : HProp@{j} :=
  {| HProp.carrier := (HProp.carrier P : Type@{j});
     HProp.witness := λ x y ↦ @eq_rect@{i j} (HProp.carrier P)
       (λ a b _ ↦ @eq@{j} (HProp.carrier P) a b) (λ a ↦ refl a) x y (HProp.witness P x y) |}.

(** Restrict a given logical principle from level j to level i. Both maps
    take the large-universe witness as data and are constructive in it. *)
Definition dne_at@{i j +} (d : DNE) (P : HProp@{i}) : (¬ ¬ P) → P :=
  λ n ↦ d (lift_hprop@{i j} P) (λ k ↦ initial_to _ (n (λ p ↦ initial_to _ (k p)))).

Definition decide_at@{i j +} (l : LEM) (P : HProp@{i}) : decidability_prop P.
Proof.
  elim (l (lift_hprop@{i j} P)) using Sum.Sum_rect.
  - intro p. exact (Sum.inl p).
  - intro k. exact (Sum.inr (λ p ↦ initial_to _ (k p))).
Defined.

(** A decidable large proposition has a representative in any universe. *)
Definition decided_truth (P : HProp) (d : decidability_prop P) : HProp :=
  Sum.Sum_rect _ _ (λ _ ↦ HProp) (λ _ ↦ unit_prop) (λ _ ↦ empty_prop) d.

Definition decided_truth_spec (P : HProp) (d : decidability_prop P) : decided_truth P d ↔ P.
Proof.
  elim d using Sum.Sum_rect.
  - intro p. exact (λ _ ↦ p, λ _ ↦ One.pt).
  - intro n. exact (initial_to P, n).
Defined.
