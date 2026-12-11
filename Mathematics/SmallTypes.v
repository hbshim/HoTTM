(** * Small representatives and local smallness *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Universes/Smallness.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export UnivalentFamilies.

Prod Inductive Small@{i j h | i <= h, j <= h} (X : Type@{j}) := {
  small_carrier : Type@{i};
  small_equiv : Equiv@{i j h} small_carrier X
}.
Export Small (Small(..), small_carrier_pred).
Notation small_carrier := Small.small_carrier (only parsing).
Notation small_equiv := Small.small_equiv (only parsing).
Arguments small_carrier {X} _.
Arguments small_equiv {X} _.

Definition small_witness_unique@{i j h +} {X : Type@{j}} (s t : Small@{i j h} X) : s = t.
Proof.
  elim s using Small.Small_rect. intros S u.
  elim t using Small.Small_rect. intros T v.
  pose (C := ending_equiv_contr S).
  pose (E := sigma_fiber_equiv (λ Z : Type@{i} ↦ equiv_postcompose_equiv u Z)).
  pose (C' := @retract_contr (Build_Contr _ C.1 C.2)
    (_, Build_SplitEpi _ _ (eqv E) (eqvInv E) (eqvCounit E))).
  exact (ap (λ w : ∑ Z : Type@{i}, Equiv@{i j h} Z X ↦ Build_Small X w.1 w.2)
    ((iscontr C' (S, u))⁻¹ · iscontr C' (T, v))%_eq).
Defined.

Definition small_in@{i j k | i <= j, j <= k} (X : Type@{i}) : Small@{i j k} X :=
  {| small_carrier := X; small_equiv := id_equiv X |}.

Definition small_under_equiv@{i j k l h | i <= k, k <= h, j <= h, l <= h} {A : Type@{j}} {B : Type@{l}}
  (e : Equiv@{j l h} A B) (s : Small@{i j h} A) : Small@{k l h} B :=
  {| small_carrier := small_carrier s; small_equiv := equiv_compose (small_equiv s) e |}.

Definition small_sigma@{i j k | i <= k, j <= k} {A : Type@{j}} (P : A → Type@{j})
  (s : Small@{i j k} A) (t : ∏ a, Small@{i j k} (P a)) : Small@{i j k} (∑ a : A, P a).
Proof.
  refine '{| small_carrier := ∑ a : small_carrier s, small_carrier (t (small_equiv s a));
             small_equiv := _ |}.
  exact (equiv_compose@{i k j k} (sigma_fiber_equiv@{i i j k i k} (λ a ↦ small_equiv (t (small_equiv s a))))
                       (sigma_reindex@{i j j k j k} (small_equiv s) P)).
Defined.

Definition small_codomain_fibers@{i j k | i <= k, j <= k} {X Y : Type@{j}} (f : X → Y)
  (s : Small@{i j k} Y) (t : ∏ y, Small@{i j k} (Fiber.Fiber f y)) : Small@{i j k} X :=
  small_under_equiv (total_fibers f) (small_sigma@{i j k} _ s t).

Definition small_contr@{i j k | i <= k, j <= k} {A : Type@{j}} (c : contr_pred A) : Small@{i j k} A :=
  {| small_carrier := One.One@{i}; small_equiv := equiv_contr_contr one_contr c |}.

Definition small_if_inhabited_small@{i j k +} {X : Type@{j}}
  (resize : ∏ P : Type@{k}, (∏ x y : P, x = y) → Small@{i k k} P)
  (s : X → Small@{i j k} X) : Small@{i j k} X.
Proof.
  pose (w := resize (Small@{i j k} X) small_witness_unique).
  pose (f := λ t : Small@{i j k} X ↦ small_under_equiv (fiber_sigma s t)
    (small_sigma@{i k k} (λ x : X ↦ s x = t)
      (Build_Small@{i k k} X (small_carrier t) (small_equiv t))
      (λ x ↦ small_contr (paths_contr (s x, small_witness_unique (s x)) (s x) t)))).
  pose (z := small_codomain_fibers s w f).
  exact (Build_Small X (small_carrier z) (small_equiv z)).
Defined.

Definition truncated_small_carrier@{i j k | i <= k, j <= k} {X : Type@{j}}
  (s : Small@{i j k} X) (n : trunc_index@{Set}) : truncated n X → truncated n (small_carrier s) :=
  truncated_equiv@{j i k} n (equiv_inverse@{i j k} (small_equiv s)).

(** The natural number counts iterations and has its own universe. *)
Fixpoint locally_small@{i j k d | i < k, j <= k} (n : Nat.Nat@{d})
  (X : Type@{j}) : Type@{k} :=
  match n with
  | Nat.zero => Small@{i j k} X
  | Nat.succ m => ∏ x y : X, locally_small m (x = y)
  end.

Definition locally_small_unique@{i j k d +} (n : Nat.Nat@{d}) :
  ∏ (X : Type@{j}) (s t : locally_small@{i j k d} n X), s = t.
Proof.
  induction n as [|m ih].
  - exact (λ X ↦ @small_witness_unique X).
  - intros X s t. apply (eqv (funext_equiv _ _)). intro x. apply (eqv (funext_equiv _ _)). intro y. exact (ih (x = y) _ _).
Defined.

Fixpoint locally_small_in@{i j k d | i <= j, j <= k, i < k}
  (n : Nat.Nat@{d}) : ∏ X : Type@{i}, locally_small@{i j k d} n X :=
  match n with
  | Nat.zero => small_in@{i j k}
  | Nat.succ m => λ (X : Type@{i}) (x y : X) ↦ locally_small_in m (x = y)
  end.

Fixpoint locally_small_equiv@{i j l k d | i < k, j <= k, l <= k} (n : Nat.Nat@{d}) :
  ∏ {A : Type@{j}} {B : Type@{l}}, Equiv@{j l k} A B → locally_small@{i j k d} n A → locally_small@{i l k d} n B :=
  match n with
  | Nat.zero => λ A B ↦ @small_under_equiv@{i j i l k} A B
  | Nat.succ m => λ (A : Type@{j}) (B : Type@{l}) (e : Equiv@{j l k} A B) s x y ↦
      @locally_small_equiv m _ _ (equiv_inverse@{l j k}
        (equiv_ap_equiv@{l j k} (equiv_inverse@{j l k} e) x y)) (s (eqvInv e x) (eqvInv e y))
  end.

Definition locally_small_of_small@{i j k d | i < k, j <= k} (n : Nat.Nat@{d})
  {X : Type@{j}} (s : Small@{i j k} X) : locally_small@{i j k d} n X :=
  locally_small_equiv@{i i j k d} n (small_equiv s) (locally_small_in@{i i k d} n (small_carrier s)).

Fixpoint locally_small_succ@{i j k d | i < k, j <= k} (n : Nat.Nat@{d}) :
  ∏ X : Type@{j}, locally_small@{i j k d} n X → locally_small@{i j k d} (Nat.succ@{d} n) X :=
  match n with
  | Nat.zero => λ X s ↦ locally_small_of_small (Nat.succ@{d} Nat.zero@{d}) s
  | Nat.succ m => λ X s x y ↦ locally_small_succ m (x = y) (s x y)
  end.

Fixpoint locally_small_sigma@{i j k d | i < k, j <= k} (n : Nat.Nat@{d}) :
  ∏ (A : Type@{j}) (P : A → Type@{j}), locally_small@{i j k d} n A →
  (∏ a, locally_small@{i j k d} n (P a)) → locally_small@{i j k d} n (∑ a : A, P a) :=
  match n with
  | Nat.zero => @small_sigma@{i j k}
  | Nat.succ m => λ A P s t x y ↦ locally_small_equiv@{i j j k d} m
      (equiv_inverse@{j j j} (equiv_sig_eq@{j j j} x y))
      (locally_small_sigma m _ _ (s x.1 y.1) (λ p ↦ t y.1 (transport P p x.2) y.2))
  end.

Definition locally_small_fibers@{i j k d | i < k, j <= k} (n : Nat.Nat@{d})
  {X Y : Type@{j}} (f : X → Y) (s : locally_small@{i j k d} n Y)
  (t : ∏ y, locally_small@{i j k d} n (Fiber.Fiber f y)) : locally_small@{i j k d} n X :=
  locally_small_equiv@{i j j k d} n (total_fibers f) (locally_small_sigma n Y _ s t).

(** Prop resizing is an explicit premise at the base of this induction. *)
Fixpoint locally_small_truncated@{i j k | i < k, j <= k}
  (resize : ∏ P : Type@{j}, (∏ x y : P, x = y) → Small@{i j k} P) (n : trunc_index@{Set}) :
  ∏ X : Type@{j}, truncated@{j} (trunc_index_S@{Set} n) X → locally_small@{i j k Set} (index_nat@{Set Set} n) X :=
  match n with
  | minus_two => λ X h ↦ resize X (prop_of_paths_contr@{j Set} h)
  | trunc_index_S m => λ X h x y ↦ locally_small_truncated resize m (x = y) (h x y)
  end.
