(** * Rigid types, automorphisms and their components *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Universes/Rigid.v, theories/Universes/Automorphisms.v, theories/Universes/BAut.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export Propositions Decidability.
From HoTTM.Mathematics Require Import FamiliesAndBundles.

(** ** Rigid types *)

Definition rigid (A : Type) := ∏ f g : A ≃ A, Equiv.map f ∼ Equiv.map g.

Definition rigid_aut_contr {A : Type} (h : rigid A) : is_contractible (A ≃ A) :=
  (id_equiv A, λ e ↦ Equiv.inverse (equiv_eq_equiv_map_eq _ _) (funext_equiv _ _ (h (id_equiv A) e))).

Definition rigid_prop {A : Type} (h : ∏ x y : A, x = y) : rigid A :=
  λ f g x ↦ h (f x) (g x).

Definition aut_homomorphism {A B : Type} (M : (A → A) → (B → B))
  (one : M (id A) ∼ id B) (mul : ∏ f g, M (g ∘ f) ∼ (M g ∘ M f)) (e : A ≃ A) : B ≃ B :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := M (Equiv.map e); QuasiInvertibleMap.inverse := M (Equiv.inverse e);
    QuasiInvertibleMap.unit := λ b ↦ ((one b)⁻¹ · ap (λ h ↦ M h b) (funext_equiv _ _ (Equiv.unit e)) · mul _ _ b)%_eq;
    QuasiInvertibleMap.counit := λ b ↦ ((mul _ _ b)⁻¹ · ap (λ h ↦ M h b) (funext_equiv _ _ (Equiv.counit e)) · one b)%_eq |}.

(** ** Automorphisms of the universe *)

(** A universe automorphism exchanging Unit and Empty implies excluded middle
    for small propositions. The proof derives the decision from the map. *)

Definition prop_product_carrier {A P : Type} (h : ∏ x y : P, x = y) (p : P) : (P × A) ≃ A.
Proof.
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := @Sig.pr2 P (λ _ ↦ A);
    QuasiInvertibleMap.inverse := λ x : A ↦ (p, x); QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := λ x ↦ refl x |}.
  intros [q x]. exact (ap (λ u : P ↦ (u, x)) (h q p)).
Defined.

Definition aut_inhabited_empty@{i +} (f : Type@{i} ≃ Type@{i}) (A : Type@{i}) (a : A)
  (swap : f A = Zero@{i}) : ∏ (P : Type@{i}) (h : ∏ x y : P, x = y), decidable P.
Proof.
  assert (stability : ∏ (P : Type@{i}) (h : ∏ x y : P, x = y), stable P).
  { intros P h nn.
    assert (neg : f (P × A) → Zero@{i}).
    { intros z. apply nn. intro p.
      exact (transport (λ T : Type@{i} ↦ T) (ap (Equiv.map f) (ua (prop_product_carrier h p)) · swap)%_eq z). }
    pose (q := equiv_injective f (ua (equiv_empty neg) · swap⁻¹)%_eq).
    exact (@Sig.pr1 P (λ _ ↦ A) (Equiv.inverse (idtoequiv q) a)). }
  intros P h. apply (stability (decidable P) (decidable_prop_unique h)).
  intro k. exact (k (Sum.inr (λ p ↦ k (Sum.inl p)))).
Defined.

Definition swap_decided {T : Type} (a b : T)
  (at_a : ∏ x, decidable (x = a)) (at_b : ∏ x, decidable (x = b)) (x : T) : T :=
  match at_a x with Sum.inl _ => b | Sum.inr _ => match at_b x with Sum.inl _ => a | Sum.inr _ => x end end.

Definition swap_decided_left {T : Type} (a b : T)
  (at_a : ∏ x, decidable (x = a)) (at_b : ∏ x, decidable (x = b)) :
  swap_decided a b at_a at_b a = b.
Proof.
  unfold swap_decided. elim (at_a a) using Sum.Sum_rect > [ intro p | intro n ].
  exact (refl b).
  elim (n (refl a)) using Zero_rect.
Defined.

Definition swap_decided_involution {T : Type} (a b : T) (ne : a = b → 0)
  (at_a : ∏ x, decidable (x = a)) (at_b : ∏ x, decidable (x = b)) :
  ∏ x, swap_decided a b at_a at_b (swap_decided a b at_a at_b x) = x.
Proof.
  pose (f := swap_decided a b at_a at_b). pose (l := swap_decided_left a b at_a at_b).
  assert (r : f b = a).
  { change (swap_decided a b at_a at_b b = a). unfold swap_decided. elim (at_a b) using Sum.Sum_rect > [ intro p | intro n ].
  elim (ne p⁻¹%_eq) using Zero_rect.
    elim (at_b b) using Sum.Sum_rect > [ intro p | intro k ]. exact (refl _). elim (k (refl b)) using Zero_rect. }
  intro x. change (f (f x) = x).
  elim (at_a x) using Sum.Sum_rect > [ intro p | intro n ].
  - exact (ap (f ∘ f) p · ap f l · r · p⁻¹)%_eq.
  - elim (at_b x) using Sum.Sum_rect > [ intro p | intro m ].
    + exact (ap (f ∘ f) p · ap f r · l · p⁻¹)%_eq.
    + assert (fixed : f x = x).
      { change (swap_decided a b at_a at_b x = x). unfold swap_decided. elim (at_a x) using Sum.Sum_rect > [ intro p | intros _ ].
      elim (n p) using Zero_rect.
        elim (at_b x) using Sum.Sum_rect > [ intro p | intros _ ]. elim (m p) using Zero_rect. exact (refl x). }
      exact (ap f fixed · fixed)%_eq.
Defined.

Definition eq_to_rigid_type {A X : Type} (r : rigid A) (p q : X = A) : p = q.
Proof.
  apply (equiv_injective (univalence_equiv X A)).
  pose (e := idtoequiv p). pose (d := idtoequiv q).
  apply (Equiv.inverse (equiv_eq_equiv_map_eq e d)). rewrite <- (funext _ _). intro x.
  exact ((r (equiv_compose (equiv_inverse e) d) (id_equiv A) (e x))⁻¹ · ap (Equiv.map d) (Equiv.unit e x)⁻¹%_eq)%_eq.
Defined.

Definition swap_rigid_types@{i +}
  (A B : Type@{i}) (a : rigid A) (b : rigid B) (ne : A ≃ B → 0) : Type@{i} ≃ Type@{i}.
Proof.
  pose (d := λ X : Type@{i} ↦ lem {| HProp.carrier := X = A; HProp.witness := eq_to_rigid_type a |}).
  pose (k := λ X : Type@{i} ↦ lem {| HProp.carrier := X = B; HProp.witness := eq_to_rigid_type b |}).
  exact (equiv_involution (swap_decided A B d k) (swap_decided_involution A B (λ p ↦ ne (idtoequiv p)) d k)).
Defined.

Definition swap_rigid_types_left@{i +}
  (A B : Type@{i}) (a : rigid A) (b : rigid B) (ne : A ≃ B → 0) :
  swap_rigid_types A B a b ne A = B :=
  swap_decided_left A B _ _.

Definition lem_from_aut_unit_empty@{i +} (f : Type@{i} ≃ Type@{i})
  (swap : f One.One@{i} = Zero@{i}) :
  ∏ (P : Type@{i}) (h : ∏ x y : P, x = y), decidable P.
Proof.
  assert (stability : ∏ (P : Type@{i}) (h : ∏ x y : P, x = y), stable P).
  { intros P h nn.
    assert (neg : f P → Zero@{i}).
    { intros z. apply nn. intro p.
      exact (transport (λ T : Type@{i} ↦ T)
        (ap (Equiv.map f) (ua (equiv_inhabited_prop_one h p)) · swap)%_eq z). }
    pose (q := equiv_injective f (ua (equiv_empty neg) · swap⁻¹)%_eq).
    exact (transport (λ T : Type@{i} ↦ T) q⁻¹%_eq One.pt@{i}). }
  intros P h. apply (stability (decidable P) (decidable_prop_unique h)).
  intro k. exact (k (Sum.inr (λ p ↦ k (Sum.inl p)))).
Defined.

Definition equiv_hprop_idprod {A P : Type} (h : ∏ x y : P, x=y) (a : PropTrunc A) :
  P ↔ (P × A = A) :=
  (λ p ↦ ua (prop_product_carrier h p),λ q ↦ PropTrunc_rec h (λ x ↦ (transport (λ T : Type ↦ T) q⁻¹%_eq x).1) a).

Definition lem_from_aut_type_inhabited_empty@{i +} (f : Type@{i} ≃ Type@{i}) (A : Type@{i}) (a : PropTrunc A)
  (swap : f A = Zero@{i}) : ∏ (P : Type@{i}) (h : ∏ x y : P, x=y), decidable P :=
  λ P h ↦ PropTrunc_rec (decidable_prop_unique h) (λ x ↦ aut_inhabited_empty f A x swap P h) a.

Definition aut_moves_empty_double_negation@{i +} (g : Type@{i} ≃ Type@{i})
  (moves : g Zero@{i} = Zero@{i} → 0) :
  ((∏ (P : Type@{i}) (h : ∏ x y : P, x = y), decidable P) → 0) → 0.
Proof.
  intro n. apply moves. apply ua. apply equiv_empty. intro z.
  exact (n (aut_inhabited_empty (equiv_inverse g) (g Zero@{i}) z (Equiv.unit g Zero@{i})⁻¹%_eq)).
Defined.

Definition aut_moves_lem_double_negation@{i j +} (g : Type@{j} ≃ Type@{j})
  (moves : g (∏ (P : Type@{i}) (h : ∏ x y : P, x = y), decidable P) =
    (∏ (P : Type@{i}) (h : ∏ x y : P, x = y), decidable P) → 0) :
  ((∏ (P : Type@{i}) (h : ∏ x y : P, x = y), decidable P) → 0) → 0.
Proof.
  intro n. pose (p := (ua (equiv_empty n) : (∏ (P : Type@{i}) (h : ∏ x y : P, x = y), decidable P) = Zero@{j})).
  apply (aut_moves_empty_double_negation g).
  - intro fixed. apply moves. exact (ap (Equiv.map g) p · fixed · p⁻¹)%_eq.
  - intros large. apply n. intros P h. exact (large P h).
Defined.

(** ** The component of a type *)

Definition type_component@{u s | u < s} (X : Type@{u}) : Type@{s} :=
  Sig.Sig@{s} (Type@{u}) (λ Z ↦ PropTrunc@{s} (@eq@{s} (Type@{u}) Z X)).

Definition component_point (X : Type) : type_component X := (X,ptr (refl X)).

Definition pointed_component (X : Type) : PointedType := {| PointedType.carrier := type_component X; point := component_point X |}.

Local Definition carrier_eq_equiv {X} (Z W : type_component X) : (Z=W) ≃ (Z.1=W.1) :=
  subtype_eq_equiv (λ _ ↦ prop_trunc_is_prop) Z W.

Definition component_eq_equiv {X} (Z W : type_component X) : (Z.1 ≃ W.1) ≃ (Z=W) :=
  equiv_compose (equiv_inverse (univalence_equiv Z.1 W.1)) (equiv_inverse (carrier_eq_equiv Z W)).

Definition component_eq_carrier {X} (Z W : type_component X) (f : Z.1 ≃ W.1) :
  ap Sig.pr1 (component_eq_equiv Z W f) = ua f :=
  (subtype_project (λ _ ↦ prop_trunc_is_prop) (component_eq_equiv Z W f) · Equiv.counit (carrier_eq_equiv Z W) (ua f))%_eq.

Definition transport_component_eq {X} (Z W : type_component X) (f : Z.1 ≃ W.1) (z : Z.1) :
  transport ((@Sig.pr1 _ (λ Z ↦ PropTrunc (Z = X)))) (component_eq_equiv Z W f) z = f z :=
  (transport_compose (λ T : Type ↦ T) ((@Sig.pr1 _ (λ Z ↦ PropTrunc (Z = X)))) (component_eq_equiv Z W f) z ·
  ap (λ p ↦ transport (λ T : Type ↦ T) p z) (component_eq_carrier Z W f) · transport_ua f z)%_eq.

Definition component_carrier_truncated {n X} (h : truncated n X) (Z : type_component X) : truncated n Z.1 :=
  PropTrunc_rec (truncated_witness_unique n Z.1) (λ p : Z.1=X ↦ transport (truncated n) p⁻¹%_eq h) Z.2.

Definition truncated_component (n : trunc_index@{Set}) (X : Type) (h : truncated (trunc_index_S n) X) :
  truncated (trunc_index_S (trunc_index_S n)) (type_component X) :=
  λ Z W ↦ truncated_equiv (trunc_index_S n) (component_eq_equiv Z W) (truncated_equiv_space n (component_carrier_truncated h W)).

Definition component_product_right (X A : Type) (Z : type_component X) : type_component (X × A) :=
  (Z.1 × A,PropTrunc_rec prop_trunc_is_prop (λ p : Z.1=X ↦ ptr (ap (λ T ↦ T × A) p)) Z.2).
