(** * Sections of dependent function spaces *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Types/Forall.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Import TruncationLevels.

(* Evaluation in the proof and extensionality in the endpoints can use
   independent witnesses of univalence. Keep both levels on open paths. *)
Definition funext_concat@{i j hpaths kfun heval | i <= kfun, j <= kfun, kfun < hpaths, kfun < heval}
  {A : Type@{i}} {P : A → Type@{j}} {f g k : ∏ a, P a} (h : f ∼ g) (d : g ∼ k) :
  funext_equiv@{i j kfun hpaths} _ _ (λ a ↦ (h a · d a)%_eq) = (funext_equiv _ _ h · funext_equiv _ _ d)%_eq.
Proof.
  apply (equiv_injective (HoTTM.Foundation.Equivalence.happly_equivalence@{i j kfun heval} _ _)).
  exact (happly_funext _ _ · funext_equiv@{i j kfun heval} _ _ (λ a ↦ ((horizontal_eq_composition (happly (happly_funext f h) a)
    (happly (happly_funext g d) a))⁻¹ · (happly_concat _ _ a)⁻¹)%_eq))%_eq.
Defined.

Definition funext_inv@{i j hpaths kfun heval | i <= kfun, j <= kfun, kfun < hpaths, kfun < heval}
  {A : Type@{i}} {P : A → Type@{j}} {f g : ∏ a, P a} (h : f ∼ g) :
  funext_equiv@{i j kfun hpaths} _ _ (λ a ↦ (h a)⁻¹%_eq) = (funext_equiv _ _ h)⁻¹%_eq.
Proof.
  apply (equiv_injective (HoTTM.Foundation.Equivalence.happly_equivalence@{i j kfun heval} _ _)).
  exact (happly_funext _ _ · funext_equiv@{i j kfun heval} _ _ (λ a ↦ ((ap Eq.inv (happly (happly_funext f h) a))⁻¹ ·
    (happly_inverse _ a)⁻¹)%_eq))%_eq.
Defined.

Definition transport_forall {A} (B : A → Type) (C : ∏ a, B a → Type) {x y} (p : x=y) (s : ∏ b, C x b) :
  transport (λ a ↦ ∏ b, C a b) p s ∼
    (λ b ↦ transport (C y) (transport_counit B p b)
      (transport_section_value B C p (transport B p⁻¹%_eq b) (s (transport B p⁻¹%_eq b)))).
Proof.
  revert s. elim p using eq_rect. clear x y p. intros x s. exact (λ _ ↦ refl _).
Defined.

(* The constructor case here allows a motive in the maximum of independent
   universes. Giving that maximum a fresh name in eq_rect changes the exported context. *)
Definition transport_forall_constant {A B} (C : A → B → Type) {x y} (p : x=y) (f : ∏ b, C x b) :
  transport (λ z ↦ ∏ b, C z b) p f ∼ (λ b ↦ transport (λ z ↦ C z b) p (f b)).
Proof.
  revert x y p f. intros lhs rhs [x] f. clear lhs rhs. exact (λ _ ↦ refl _).
Defined.

Definition apd_transport_sections {A B} (C : A → B → Type) {x y} (p : x=y)
  (s : ∏ b, C x b) {a b} (q : a=b) :
  apd (transport (λ z ↦ ∏ b, C z b) p s) q =
  ((ap (transport (C y) q) (transport_forall_constant C p s a) ·
    transport_two_orders C p q (s a) · ap (transport (λ z ↦ C z b) p) (apd s q)) ·
    (transport_forall_constant C p s b)⁻¹)%_eq.
Proof.
  revert s a b q.
  elim p using eq_rect.
  clear x y p.
  intros x s a b q.
  elim q using eq_rect.
  clear a b q.
  intros x0.
  exact (refl _).
Defined.

Definition ap_evaluation {A} {B : A → Type} {f g : ∏ x, B x} (p : f=g) (a : A) :
  ap (λ k ↦ k a) p = happly p a.
Proof.
  revert a. elim p using eq_rect. clear f g p. intros x a. exact (refl _).
Defined.

Definition ap_dependent_evaluation {A} {B : A → Type} {C : ∏ a, B a → Type} {f g : ∏ a b, C a b}
  (p : f=g) (a : A) (b : B a) : ap (λ k ↦ k a b) p = happly (happly p a) b.
Proof.
  revert a b. elim p using eq_rect. clear f g p. intros x a b. exact (refl _).
Defined.

Definition happly_ap_section {A B} {C : B → Type} {x y : A} (p : x=y) (f : ∏ a : A, ∏ b, C b) :
  ap f p = funext_equiv _ _ (λ b ↦ ap (λ a ↦ f a b) p).
Proof.
  revert f.
  elim p using eq_rect.
  clear x y p.
  intros x f.
  exact ((funext_happly _ (refl _))⁻¹%_eq).
Defined.

Definition ap_precompose {B Q} {P : Q → Type} {f g : ∏ q, P q} (h : f=g) (i : B → Q) :
  ap (λ k ↦ λ b ↦ k (i b)) h = funext_equiv _ _ (λ b ↦ happly h (i b)).
Proof.
  revert i.
  elim h using eq_rect.
  clear f g h.
  intros x i.
  exact ((funext_happly _ (refl _))⁻¹%_eq).
Defined.

Definition lift_section_equiv {A} (B : A → Type) (C : ∏ x, B x → Type) {x y} (p : x=y)
  (f : ∏ b, C x b) (g : ∏ b, C y b) :
  (∏ b, transport_section_value B C p b (f b) = g (transport B p b)) ≃ Sig.lift (λ z ↦ ∏ b, C z b) p f g.
Proof.
  revert f g.
  elim p using eq_rect.
  clear x y p.
  intros x f g.
  exact (equiv_inverse (HoTTM.Foundation.Equivalence.happly_equivalence f g)).
Defined.

Definition reindex_sections {A B : Type} {P : A → Type} {Q : B → Type}
  (f : B → A) (g : ∏ b, P (f b) → Q b) (h : ∏ a, P a) : ∏ b, Q b := λ b ↦ g b (h (f b)).

Definition ap_reindex_sections@{hpaths heval +} {A B} {P : A → Type} {Q : B → Type} (f : B → A)
  (g : ∏ b, P (f b) → Q b) {s t : ∏ a, P a} (h : s ∼ t) :
  ap (reindex_sections f g) (funext_equiv@{_ _ _ hpaths} _ _ h) = funext_equiv _ _ (λ b ↦ ap (g b) (h (f b))).
Proof.
  refine '(equiv_rect (HoTTM.Foundation.Equivalence.happly_equivalence@{_ _ _ heval} s t) (λ k ↦ ap (reindex_sections f g) (funext_equiv _ _ k) =
    funext_equiv _ _ (λ b ↦ ap (g b) (k (f b)))) _ h).
  intro p.
  revert h.
  elim p using eq_rect.
  clear s t p.
  intros x h.
  exact (ap (ap (reindex_sections f g)) (funext_happly _ (refl _)) · (funext_happly _ (refl _))⁻¹)%_eq.
Defined.

Definition reindex_sections_compose {A B C} {P : A → Type} {Q : B → Type} {R : C → Type}
  (f : B → A) (h : ∏ b, P (f b) → Q b) (g : C → B) (k : ∏ c, Q (g c) → R c) (s : ∏ a, P a) :
  reindex_sections g k (reindex_sections f h s) ∼ reindex_sections (f ∘ g) (λ c ↦ k c ∘ h (g c)) s := λ _ ↦ refl _.

Definition reindex_sections_along_equiv {A B} {P : A → Type} {Q : B → Type} (e : A ≃ B)
  (k : ∏ a, P a → Q (e a)) (s : ∏ a, P a) : ∏ b, Q b :=
  λ b ↦ transport Q (Equiv.counit e b) (k (Equiv.inverse e b) (s (Equiv.inverse e b))).

Definition section_map_equiv {A B} {P : A → Type} {Q : B → Type} (e : B ≃ A)
  (k : ∏ b, P (e b) ≃ Q b) : (∏ a, P a) ≃ (∏ b, Q b).
Proof.
  pose (fiber_map := λ s : ∏ b, P (e b) ↦ λ b ↦ k b (s b)).
  pose (fiber_inv := λ s : ∏ b, Q b ↦ λ b ↦ Equiv.inverse (k b) (s b)).
  refine '(equiv_compose _ (quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := fiber_map; QuasiInvertibleMap.inverse := fiber_inv;
    QuasiInvertibleMap.unit := λ s ↦ funext_equiv _ _ (λ b ↦ Equiv.unit (k b) (s b));
    QuasiInvertibleMap.counit := λ s ↦ funext_equiv _ _ (λ b ↦ Equiv.counit (k b) (s b)) |})).
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := λ s b ↦ s (e b);
    QuasiInvertibleMap.inverse := reindex_sections_along_equiv (P:=λ b ↦ P (e b)) (Q:=P) e (λ b ↦ id (P (e b)));
    QuasiInvertibleMap.unit := λ s ↦ funext_equiv _ _ (λ a ↦ (apd s (Equiv.counit e a))⁻¹%_eq);
    QuasiInvertibleMap.counit := λ s ↦ funext_equiv _ _ (equiv_rect_beta e P s) |}.
Defined.

Definition section_map_iff {A} {P Q : A → Type} (k : ∏ a, P a ↔ Q a) :
  (∏ a, P a) ↔ (∏ a, Q a) := (λ f a ↦ (k a).1 (f a), λ g a ↦ (k a).2 (g a)).

Definition iterated_funext_equiv {A} {B : A → Type} {P : ∏ a, B a → Type} (f g : ∏ a b, P a b) :
  (∏ a b, f a b = g a b) ≃ (f=g) :=
  equiv_compose (section_map_equiv (id_equiv A) (λ a ↦ funext_equiv (f a) (g a)))
    (funext_equiv f g).

Definition sections_over_contr {A} (c : is_contractible A) (P : A → Type) : (∏ a, P a) ≃ P c.1.
Proof.
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := λ f : ∏ a, P a ↦ f c.1;
    QuasiInvertibleMap.inverse := λ v a ↦ transport P (c.2 a) v; QuasiInvertibleMap.unit := λ f ↦ funext_equiv _ _ (λ a ↦ (apd f (c.2 a))⁻¹%_eq);
    QuasiInvertibleMap.counit := _ |}.
  intro v. pose (w := equality_is_contractible c c.1 c.1).
  exact (ap (λ p ↦ transport P p v) ((w.2 _)⁻¹ · w.2 (refl c.1))%_eq).
Defined.

Definition swap_arguments_equiv {A B : Type} (P : A → B → Type) : (∏ a b, P a b) ≃ (∏ b a, P a b) :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := λ f b a ↦ f a b; QuasiInvertibleMap.inverse := λ f a b ↦ f b a;
    QuasiInvertibleMap.unit := λ f ↦ refl f; QuasiInvertibleMap.counit := λ f ↦ refl f |}.
