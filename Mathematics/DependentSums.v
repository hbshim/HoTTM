(** * Dependent sums and their fibers *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Types/Sigma.v, theories/HFiber.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export EquivalenceAlgebra.

(** ** Dependent sums *)

Definition sigma_reindex {A B : Type} (e : A ≃ B) (P : B → Type) :
  (∑ a : A, P (e a)) ≃ (∑ b : B, P b).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ s : ∑ a : A, P (e a) ↦ @Sig.pair B P (e s.1) s.2;
             QuasiInvertibleMap.inv := λ s : ∑ b : B, P b ↦ @Sig.pair A (λ a ↦ P (e a)) (eqvInv e s.1)
                         (transport P (eqvCounit e s.1)⁻¹%_eq s.2);
             QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [a u]. apply (eqvInv (equiv_sig_eq _ _)).
    refine '(eqvUnit e a, _).
    exact (transport_compose P (eqv e) (eqvUnit e a) u ·
      ap (λ r ↦ transport P r u) (eqvRCoh e a))%_eq.
  - intros [b v]. apply (eqvInv (equiv_sig_eq _ _)).
    exact (eqvCounit e b, transport_counit P (eqvCounit e b) v).
Defined.

Definition sigma_subtype_paths {A : Type} {P : A → Type}
  (h : ∏ x (u v : P x), u = v) (s t : ∑ x : A, P x) : (s = t) ≃ (s.1 = t.1).
Proof.
  apply (equiv_compose (equiv_sig_eq s t)).
  apply (@equiv_sigma_contractible _ (λ p : s.1 = t.1 ↦
    let c := paths_contr (t.2, h t.1 t.2) (transport P p s.2) t.2 in
    {| contr := transport P p s.2 = t.2; contr_base := c.1; iscontr := c.2 |})).
Defined.

Definition sigma_path_from_inverse_lift {A} {P : A → Type} (s t : ∑ a, P a)
  (d : ∑ p : s.1=t.1, s.2=transport P p⁻¹%_eq t.2) : s=t.
Proof.
  revert s t d. intros [a x] [b y] [p h]. cbn in p, h.
  revert x y h.
  elim p using eq_rect.
  clear a b p.
  intros x0 x y h.
  exact (ap (Sig.pair _) h).
Defined.

Definition lift_dependent_section {A} (B : A → Type) (C : (∑ a, B a) → Type) {x y} (p : x=y)
  (f : ∏ b, C (x,b)) (g : ∏ b, C (y,b)) :
  (∏ b, transport C (Sig.path p (refl (transport B p b))) (f b) =
    g (transport B p b)) ≃
  (∏ b, transport_section_value B (λ a d ↦ C (a,d)) p b (f b)=g (transport B p b)).
Proof.
  revert f g. elim p using eq_rect. clear x y p. intros x f g. exact (id_equiv _).
Defined.

Definition pr2_path {A} {P : A → Type} {s t : ∑ x, P x} (p : s=t) :
  Sig.lift P ((ap Sig.pr1) p) s.2 t.2.
Proof.
  elim p using eq_rect. clear s t p. intros x. exact (refl _).
Defined.

Definition sigma_path_fiber {A} {P : A → Type} {a b} {x : P a} {y : P b}
  (p : a=b) (q : Sig.lift P p x y) :
  pr2_path (Sig.path p q) =
    (ap (λ s ↦ transport P s x) (Sig.ap_pr1_path p q) · q)%_eq.
Proof.
  revert x y q.
  elim p using eq_rect.
  clear a b p.
  intros x0 x y q.
  revert y q.
  apply (eq_dom_rect x).
  exact (refl _).
Defined.

Definition sigma_path_eta {A} {P : A → Type} {s t : ∑ x, P x} (p : s=t) :
  eqvInv (equiv_sig_eq s t) ((ap Sig.pr1) p,pr2_path p)=p.
Proof.
  elim p using eq_rect. clear s t p. intros s. elim s using Sig.Sig_rect. intros a b. exact (refl _).
Defined.

Definition transport_sigma_path_base {A} {P : A → Type} {a b} {x : P a} {y : P b}
  (p : a=b) (q : Sig.lift P p x y) (Q : A → Type) (z : Q a) :
  transport (λ t : ∑ a, P a ↦ Q t.1) (Sig.path p q) z = transport Q p z :=
  (transport_compose Q Sig.pr1 (Sig.path p q) z ·
  ap (λ t ↦ transport Q t z) (Sig.ap_pr1_path p q))%_eq.

Definition ap_exist {A} (P : A → Type) (a : A) {x y : P a} (q : x=y) :
  ap (@Sig.pair A P a) q = Sig.path (refl a) q.
Proof.
  elim q using eq_rect. clear x y q. intros x. exact (refl _).
Defined.

(* The constructor case here allows a motive in the maximum of independent
   universes. Giving that maximum a fresh name in eq_rect changes the exported context. *)
Definition transport_along_base_change {A} (B : A → Type) (C : (∑ a, B a) → Type)
  {a b} (p : a=b) (s : B a) (v : C (a,s)) :
  transport_section_value B (λ x y ↦ C (x,y)) p s v = transport C
    (Sig.path p (refl (transport B p s))) v.
Proof.
  revert a b p s v. intros lhs rhs [x] s v. clear lhs rhs. exact (refl _).
Defined.

Definition transport_along_sigma_path {A} (B : A → Type) (C : ∏ a, B a → Type) {a b}
  (p : a=b) {x : B a} {y : B b} (q : Sig.lift B p x y) (v : C a x) :
  transport_over_lift B C p q v = transport (λ s : ∑ a, B a ↦ C s.1 s.2) (Sig.path p q) v.
Proof.
  revert x y q v.
  elim p using eq_rect.
  clear a b p.
  intros x0 x y q v.
  revert y q.
  apply (eq_dom_rect x).
  exact (refl _).
Defined.

Definition transport_sigma {A} (B : A → Type) (C : ∏ a, B a → Type) {a b}
  (p : a=b) (s : ∑ x, C a x) :
  transport (λ a ↦ ∑ x, C a x) p s =
  @Sig.pair (B b) (C b) (transport B p s.1) (transport_section_value B C p s.1 s.2).
Proof.
  revert s. elim p using eq_rect. clear a b p. intros x s. exact (sigma_eta _).
Defined.

Definition sigma_map {A B} {P : A → Type} {Q : B → Type} (f : A → B)
  (k : ∏ a, P a → Q (f a)) (s : ∑ a, P a) : ∑ b, Q b := (f s.1, k s.1 s.2).

Definition sigma_map_equiv {A B} {P : A → Type} {Q : B → Type} (e : A ≃ B)
  (k : ∏ a, P a ≃ Q (e a)) : (∑ a, P a) ≃ (∑ b, Q b) :=
  equiv_compose (Equivalence.sigma_fiber_equiv k) (sigma_reindex e Q).

Definition sigma_map_iff {A} {P Q : A → Type} (k : ∏ a, P a ↔ Q a) :
  (∑ a, P a) ↔ (∑ a, Q a) :=
  (sigma_map (id A) (λ a ↦ (k a).1),sigma_map (id A) (λ a ↦ (k a).2)).

Local Definition unassociate {A} {B : A → Type} (P : (∑ a, B a) → Type) :
  (∑ s, P s) → (∑ a, ∑ b, P (a,b)).
Proof.
  intros [[a b] d]. exact (a,(b,d)).
Defined.

Definition sigma_assoc_equiv {A} {B : A → Type} (P : (∑ a, B a) → Type) :
  (∑ a, ∑ b, P (a,b)) ≃ (∑ s, P s).
Proof.
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := λ s : ∑ a, ∑ b, P (a,b) ↦
    @Sig.pair _ P (s.1,s.2.1) s.2.2; QuasiInvertibleMap.inv := unassociate P; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [a [b d]]. exact (refl _).
  - intros [[a b] d]. exact (refl _).
Defined.

Definition sigma_swap_equiv {A B} (P : A → B → Type) : (∑ a, ∑ b, P a b) ≃ (∑ b, ∑ a, P a b).
Proof.
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := λ s : ∑ a, ∑ b, P a b ↦ @Sig.pair B (λ b ↦ ∑ a, P a b) s.2.1 (@Sig.pair A (λ a ↦ P a s.2.1) s.1 s.2.2);
    QuasiInvertibleMap.inv := λ s : ∑ b, ∑ a, P a b ↦ @Sig.pair A (λ a ↦ ∑ b, P a b) s.2.1 (@Sig.pair B (P s.2.1) s.1 s.2.2); QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |};
    intros [a [b d]]; exact (refl _).
Defined.

Definition sigma_rect_equiv {A} {B : A → Type} (P : (∑ a, B a) → Type) :
  (∏ a b, P (a,b)) ≃ (∏ s, P s).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ f s ↦ match s as t return P t with Sig.pair a b => f a b end;
    QuasiInvertibleMap.inv := λ g a b ↦ g (a,b); QuasiInvertibleMap.unit := λ f ↦ refl f; QuasiInvertibleMap.counit := _ |}.
  intro g. trocq_path (funext _ _). intros [a b]. exact (refl _).
Defined.

Definition pair_sections {X} {A : X → Type} (P : ∏ x, A x → Type)
  (s : ∑ f : ∏ x, A x, ∏ x, P x (f x)) : ∏ x, ∑ a, P x a := λ x ↦ (s.1 x,s.2 x).

Definition sigma_sections_equiv {X} {A : X → Type} (P : ∏ x, A x → Type) :
  (∑ f : ∏ x, A x, ∏ x, P x (f x)) ≃ (∏ x, ∑ a, P x a).
Proof.
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := pair_sections P;
    QuasiInvertibleMap.inv := λ g ↦ (λ x ↦ (g x).1, λ x ↦ (g x).2); QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [f g]. exact (refl _).
  - intro g. trocq_path (funext _ _). intro x. exact ((sigma_eta (g x))⁻¹%_eq).
Defined.

Definition disjoint_sigma_is_prop {A} {P : A → Type} (h : ∏ a, ∏ x y : P a, x=y)
  (d : ∏ a b, P a → P b → a=b) (s t : ∑ a, P a) : s=t :=
  eqvInv (sigma_subtype_paths h s t) (d s.1 t.1 s.2 t.2).

Definition subtype_project {A} {P : A → Type} (h : ∏ a, ∏ x y : P a, x=y)
  {s t : ∑ a, P a} (p : s=t) : ap Sig.pr1 p = sigma_subtype_paths h s t p.
Proof.
  elim p using eq_rect. clear s t p. intros s. elim s using Sig.Sig_rect. intros a b. exact (refl _).
Defined.

Definition subtype_path_refl {A} {P : A → Type} (h : ∏ a, ∏ x y : P a, x=y)
  (s : ∑ a, P a) : eqvInv (sigma_subtype_paths h s s) (refl s.1) = refl s :=
  (ap (eqvInv (sigma_subtype_paths h s s)) (subtype_project h (refl s)) · (eqvUnit (sigma_subtype_paths h s s) (refl s))⁻¹)%_eq.

Definition subtype_path_eta {A} {P : A → Type} (h : ∏ a, ∏ x y : P a, x=y)
  {s t : ∑ a, P a} (p : s=t) : eqvInv (sigma_subtype_paths h s t) (ap Sig.pr1 p) = p :=
  (ap (eqvInv (sigma_subtype_paths h s t)) (subtype_project h p) · (eqvUnit (sigma_subtype_paths h s t) p)⁻¹)%_eq.

Definition subtype_path_base {A} {P : A → Type} (h : ∏ a, ∏ x y : P a, x=y)
  {s t : ∑ a, P a} (p : s.1=t.1) : ap Sig.pr1 (eqvInv (sigma_subtype_paths h s t) p) = p :=
  (subtype_project h (eqvInv (sigma_subtype_paths h s t) p) · eqvCounit (sigma_subtype_paths h s t) p)%_eq.

(** ** Fibers and total spaces *)

Definition fiber_projection {A : Type} (P : A → Type) (a : A) :
  Fiber.Fiber (@Sig.pr1 A P) a ≃ P a.
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ w : Fiber.Fiber (@Sig.pr1 A P) a ↦
      transport P (Fiber.eq w) (Fiber.pt w).2;
    QuasiInvertibleMap.inv := λ v : P a ↦ {| Fiber.pt := @Sig.pair A P a v; Fiber.eq := refl a |};
    QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := λ v ↦ refl v |}.
  intros [[x u] p]. cbn in p. revert a p.
  apply (eq_dom_rect x). exact (refl _).
Defined.

Local Definition singleton_contract@{i |} {B : Type@{i}} {a b : B} (p : a = b) :
  @Sig.pair B (λ y ↦ a = y) b p = (a, refl a).
Proof.
  elim p using eq_rect. clear a b p. intros x. exact (refl _).
Defined.

Definition total_fibers {A B : Type} (f : A → B) : (∑ y : B, Fiber.Fiber f y) ≃ A.
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ w : ∑ y : B, Fiber.Fiber f y ↦ Fiber.pt w.2;
    QuasiInvertibleMap.inv := λ x : A ↦ @Sig.pair B (Fiber.Fiber f) (f x)
      {| Fiber.pt := x; Fiber.eq := refl (f x) |};
    QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := λ x ↦ refl x |}.
  intros [y [x p]].
  exact (ap (λ s : ∑ y : B, f x = y ↦ @Sig.pair B (Fiber.Fiber f) s.1
    {| Fiber.pt := x; Fiber.eq := s.2 |}) (singleton_contract p)).
Defined.

Definition fiber_sigma {A B : Type} (f : A → B) (y : B) :
  (∑ x : A, f x = y) ≃ Fiber.Fiber f y.
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ s : ∑ x : A, f x = y ↦ {| Fiber.pt := s.1; Fiber.eq := s.2 |};
             QuasiInvertibleMap.inv := λ w : Fiber.Fiber f y ↦ @Sig.pair A (λ x ↦ f x = y) (Fiber.pt w) (Fiber.eq w);
             QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [a p]. exact (refl _).
  - intros [a p]. exact (refl _).
Defined.
