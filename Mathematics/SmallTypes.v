(** * Small representatives and local smallness *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Universes/Smallness.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export UnivalentFamilies.

Prod Inductive Small@{i j h | i <= h, j <= h} (X : Type@{j}) :=
  carrier : Type@{i};
  equiv : Equiv@{i j h} carrier X.
Export Small (Small(..)).

Definition small_witness_unique@{i j h +} {X : Type@{j}} (s t : Small@{i j h} X) : s = t.
Proof.
  elim s using Small.Small_rect. intros S u.
  elim t using Small.Small_rect. intros T v.
  pose (C := ending_equiv_contr S).
  pose (E := sigma_fiber_equiv (λ Z : Type@{i} ↦ equiv_postcompose_equiv u Z)).
  pose (C' := @retract_contr (ContractibleType.literal {| carrier := _; center := C.1; contraction := C.2 |})
    (_, @SplitEpi.literal _ _
      {| map := (Equiv.map E);
         inverse := (Equiv.inverse E);
         counit := (Equiv.counit E) |})).
  exact (ap (λ w : ∑ Z : Type@{i}, Equiv@{i j h} Z X ↦ @Small.literal X {| carrier := w.1; equiv := w.2 |})
    ((ContractibleType.contraction C' (S, u))⁻¹ · ContractibleType.contraction C' (T, v))%_eq).
Defined.

Definition small_in@{i j k +} (X : Type@{i}) : Small@{i j k} X :=
  Small.literal {| carrier := X; equiv := id_equiv X |}.

Definition small_under_equiv@{i j k l h +} {A : Type@{j}} {B : Type@{l}}
  (e : Equiv@{j l h} A B) (s : Small@{i j h} A) : Small@{k l h} B :=
  Small.literal {| carrier := Small.carrier s; equiv := equiv_compose (Small.equiv s) e |}.

Definition small_sigma@{i j k +} {A : Type@{j}} (P : A → Type@{j})
  (s : Small@{i j k} A) (t : ∏ a, Small@{i j k} (P a)) : Small@{i j k} (∑ a : A, P a).
Proof.
  refine 'Small.literal {| carrier := ∑ a : Small.carrier s, Small.carrier (t (Small.equiv s a));
             equiv := _ |}.
  exact (equiv_compose (sigma_fiber_equiv (λ a ↦ Small.equiv (t (Small.equiv s a))))
                       (sigma_reindex (Small.equiv s) P)).
Defined.

Definition small_codomain_fibers@{i j k +} {X Y : Type@{j}} (f : X → Y)
  (s : Small@{i j k} Y) (t : ∏ y, Small@{i j k} (Fiber.Fiber f y)) : Small@{i j k} X :=
  small_under_equiv (total_fibers f) (small_sigma _ s t).

Definition small_contr@{i j k +} {A : Type@{j}} (c : is_contractible A) : Small@{i j k} A :=
  Small.literal {| carrier := One@{i}; equiv := equiv_contr_contr one_contr c |}.

Definition small_if_inhabited_small@{i j k +} {X : Type@{j}}
  (resize : ∏ P : Type@{k}, (∏ x y : P, x = y) → Small@{i k k} P)
  (s : X → Small@{i j k} X) : Small@{i j k} X.
Proof.
  pose (w := resize (Small@{i j k} X) small_witness_unique).
  pose (f := λ t : Small@{i j k} X ↦ small_under_equiv (fiber_sigma s t)
    (small_sigma (λ x : X ↦ s x = t)
      (@Small.literal X {| carrier := (Small.carrier t); equiv := (Small.equiv t) |})
      (λ x ↦ small_contr (equality_is_contractible (s x, small_witness_unique (s x)) (s x) t)))).
  pose (z := small_codomain_fibers s w f).
  exact (@Small.literal X {| carrier := (Small.carrier z); equiv := (Small.equiv z) |}).
Defined.

Definition truncated_small_carrier@{i j k +} {X : Type@{j}}
  (s : Small@{i j k} X) (n : trunc_index@{Set}) : truncated n X → truncated n (Small.carrier s) :=
  truncated_equiv n (equiv_inverse (Small.equiv s)).

(** The natural number counts iterations and has its own universe. *)
Fixpoint locally_small@{i j k d | i < k, j <= k} (n : Nat@{d})
  (X : Type@{j}) : Type@{k} :=
  match n with
  | Nat.zero => Small@{i j k} X
  | Nat.succ m => ∏ x y : X, locally_small m (x = y)
  end.

Definition locally_small_unique@{i j k d +} (n : Nat@{d}) :
  ∏ (X : Type@{j}) (s t : locally_small@{i j k d} n X), s = t.
Proof.
  induction n as [|m ih].
  - exact (λ X ↦ @small_witness_unique X).
  - intros X s t. refine '(funext_equiv _ _ _). intro x. refine '(funext_equiv _ _ _). intro y. exact (ih (x = y) _ _).
Defined.

Fixpoint locally_small_in@{i j k d +}
  (n : Nat@{d}) : ∏ X : Type@{i}, locally_small@{i j k d} n X :=
  match n with
  | Nat.zero => small_in
  | Nat.succ m => λ (X : Type@{i}) (x y : X) ↦ locally_small_in m (x = y)
  end.

Fixpoint locally_small_equiv@{i j l k d +} (n : Nat@{d}) :
  ∏ {A : Type@{j}} {B : Type@{l}}, Equiv@{j l k} A B → locally_small@{i j k d} n A → locally_small@{i l k d} n B :=
  match n with
  | Nat.zero => λ A B ↦ @small_under_equiv A B
  | Nat.succ m => λ (A : Type@{j}) (B : Type@{l}) (e : Equiv@{j l k} A B) s x y ↦
      @locally_small_equiv m _ _ (equiv_inverse
        (equiv_ap_equiv (equiv_inverse e) x y)) (s (Equiv.inverse e x) (Equiv.inverse e y))
  end.

Definition locally_small_of_small@{i j k d +} (n : Nat@{d})
  {X : Type@{j}} (s : Small@{i j k} X) : locally_small@{i j k d} n X :=
  locally_small_equiv n (Small.equiv s) (locally_small_in n (Small.carrier s)).

Fixpoint locally_small_succ@{i j k d +} (n : Nat@{d}) :
  ∏ X : Type@{j}, locally_small@{i j k d} n X → locally_small@{i j k d} (Nat.succ n) X :=
  match n with
  | Nat.zero => λ X s ↦ locally_small_of_small (Nat.succ Nat.zero) s
  | Nat.succ m => λ X s x y ↦ locally_small_succ m (x = y) (s x y)
  end.

Fixpoint locally_small_sigma@{i j k d +} (n : Nat@{d}) :
  ∏ (A : Type@{j}) (P : A → Type@{j}), locally_small@{i j k d} n A →
  (∏ a, locally_small@{i j k d} n (P a)) → locally_small@{i j k d} n (∑ a : A, P a) :=
  match n with
  | Nat.zero => @small_sigma
  | Nat.succ m => λ A P s t x y ↦ locally_small_equiv m
      (equiv_inverse (sigma_eq_equiv x y))
      (locally_small_sigma m _ _ (s x.1 y.1) (λ p ↦ t y.1 (transport P p x.2) y.2))
  end.

Definition locally_small_fibers@{i j k d +} (n : Nat@{d})
  {X Y : Type@{j}} (f : X → Y) (s : locally_small@{i j k d} n Y)
  (t : ∏ y, locally_small@{i j k d} n (Fiber.Fiber f y)) : locally_small@{i j k d} n X :=
  locally_small_equiv n (total_fibers f) (locally_small_sigma n Y _ s t).

(** Prop resizing is an explicit premise at the base of this induction. *)
Fixpoint locally_small_truncated@{i j k +}
  (resize : ∏ P : Type@{j}, (∏ x y : P, x = y) → Small@{i j k} P) (n : trunc_index@{Set}) :
  ∏ X : Type@{j}, truncated (trunc_index_S n) X → locally_small@{i j k Set} (index_nat n) X :=
  match n with
  | minus_two => λ X h ↦ resize X (prop_of_eq_contr h)
  | trunc_index_S m => λ X h x y ↦ locally_small_truncated resize m (x = y) (h x y)
  end.
