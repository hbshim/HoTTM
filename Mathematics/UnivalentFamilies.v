(** * Univalence, transport and universe levels *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Universes/UniverseLevel.v, theories/Types/Universe.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export TruncationLevels EquivalenceIdentity.

(** ** Cumulativity *)

(** Both bounding levels remain available to callers. Strict lifting
    specializes the weak inequality to a strict one at the call site. *)

Definition lift_type@{i j | i <= j} (A : Type@{i}) : Type@{j} := A.

(** ** Transport and univalence *)

Definition transport_idtoequiv {A B : Type} (p : A = B) (a : A) :
  transport (λ X : Type ↦ X) p a = idtoequiv p a.
Proof.
  revert a. elim p using eq_rect. clear A B p. intros x a. exact (refl _).
Defined.

Definition universe_two_eq {A B : Type} (p q : A = B) :
  (p = q) ≃ (idtoequiv p = idtoequiv q) :=
  equiv_ap_equiv (univalence_equiv A B) p q.

Definition two_swap (x : 2) : 2 := match x with 0_2 => 1_2 | 1_2 => 0_2 end.

Definition two_swap_involution (x : 2) : two_swap (two_swap x) = x.
Proof.
  revert x. intros [|]; exact (refl _).
Defined.

Definition transport_by_inverse_eq {A B : Type} (p : A = B) (b : B) :
  transport (λ T : Type ↦ T) p⁻¹%_eq b = Equiv.inverse (idtoequiv p) b.
Proof.
  revert b. elim p using eq_rect. clear A B p. intros x b. exact (refl _).
Defined.

Definition truncated_equiv_space (n : trunc_index@{Set}) {A B : Type}
  (h : truncated (trunc_index_S n) B) : truncated (trunc_index_S n) (A ≃ B) :=
  λ e d ↦ truncated_equiv n (equiv_inverse (equiv_eq_equiv_map_eq e d))
    (truncated_forall (trunc_index_S n) (λ _ : A ↦ h) (Equiv.map e) (Equiv.map d)).

Definition action_section_beta {X Y Z : Type} (e : X ≃ Y) (F : X → Z) (G : Y → Z)
  (h : F ∼ (G ∘ Equiv.map e)) (x : X) :
  (h (Equiv.inverse e (e x)) · ap G (Equiv.counit e (e x)))%_eq = (ap F (Equiv.unit e x)⁻¹%_eq · h x)%_eq.
Proof.
  pose (p := (Equiv.unit e x)⁻¹%_eq).
  assert (q : ap (Equiv.map e) p = Equiv.counit e (e x)).
  { exact (ap_inv (Equiv.map e) (Equiv.unit e x) · ap Eq.inv (Equiv.right_coherence e x) · Eq.invol _)%_eq. }
  exact (lwhisker _ (ap (ap G) q⁻¹%_eq · (ap_compose (Equiv.map e) G p)⁻¹)%_eq · (naturality h p)⁻¹)%_eq.
Defined.

Definition right_whisker_based_loop {X : Type} (x : X) (u : x = x) (s : u = refl x) (h : u = u) :
  h = ((Eq.unit u)⁻¹ · rwhisker s⁻¹%_eq u · rwhisker h u · rwhisker s u · Eq.unit u)%_eq.
Proof.
  revert h. refine '(eq_cod_based_rect (refl x) (λ u s ↦ ∏ h : u = u,
    h = ((Eq.unit u)⁻¹ · rwhisker s⁻¹%_eq u · rwhisker h u · rwhisker s u · Eq.unit u)%_eq) _ u s).
  intro h. apply Eq.inv.
  exact ((Eq.counit _)⁻¹ · (Eq.counit _)⁻¹ · Eq.unit _ · whisker_refl_right h)%_eq.
Defined.

Definition left_whisker_based_loop {X : Type} (x : X) (u : x = x) (s : u = refl x) (h : u = u) :
  h = (Eq.counit u · lwhisker u s⁻¹%_eq · lwhisker u h · lwhisker u s · (Eq.counit u)⁻¹)%_eq.
Proof.
  revert h. refine '(eq_cod_based_rect (refl x) (λ u s ↦ ∏ h : u = u,
    h = (Eq.counit u · lwhisker u s⁻¹%_eq · lwhisker u h · lwhisker u s · (Eq.counit u)⁻¹)%_eq) _ u s).
  intro h. apply Eq.inv.
  exact ((Eq.counit _)⁻¹ · (Eq.counit _)⁻¹ · Eq.unit _ · whisker_refl_left h)%_eq.
Defined.

Definition idtoequiv_inverse {A B : Type} (p : A = B) :
  idtoequiv p⁻¹%_eq = equiv_inverse (idtoequiv p).
Proof.
  elim p using eq_rect.
  clear A B p.
  intros x.
  apply (Equiv.inverse (equiv_eq_equiv_map_eq _ _)).
  exact (refl _).
Defined.

Definition idtoequiv_concat {A B C : Type} (p : A = B) (q : B = C) :
  idtoequiv (p · q)%_eq = equiv_compose (idtoequiv p) (idtoequiv q).
Proof.
  revert q.
  elim p using eq_rect.
  clear A B p.
  intros x q.
  elim q using eq_rect.
  clear x C q.
  intros x.
  apply (Equiv.inverse (equiv_eq_equiv_map_eq _ _)).
  exact (refl _).
Defined.

Definition ua_compose {A B C : Type} (e : A ≃ B) (d : B ≃ C) :
  ua (equiv_compose e d) = (ua e · ua d)%_eq.
Proof.
  apply (equiv_injective (univalence_equiv _ _)).
  exact (ua_counit _ · ap (λ k ↦ equiv_compose k d) (ua_counit e)⁻¹%_eq ·
    ap (equiv_compose (idtoequiv (ua e))) (ua_counit d)⁻¹%_eq ·
    (idtoequiv_concat (ua e) (ua d))⁻¹)%_eq.
Defined.

Definition ua_inverse {A B : Type} (e : A ≃ B) : ua (equiv_inverse e) = (ua e)⁻¹%_eq :=
  equiv_injective (univalence_equiv _ _)
    (ua_counit _ · ap equiv_inverse (ua_counit e)⁻¹%_eq · (idtoequiv_inverse (ua e))⁻¹)%_eq.

Definition transport_ua {A B : Type} (e : A ≃ B) (a : A) :
  transport (λ X : Type ↦ X) (ua e) a = e a :=
  (transport_idtoequiv (ua e) a · ap (λ d : A ≃ B ↦ d a) (ua_counit e))%_eq.

Definition transport_ua_beta {A B : Type} (p : A = B) (z : A) :
  transport_ua (idtoequiv p) z =
  (ap (λ s : A = B ↦ transport (λ T : Type ↦ T) s z) (ua_unit p)⁻¹%_eq · transport_idtoequiv p z)%_eq :=
  action_section_beta (univalence_equiv A B) _ (λ d : A ≃ B ↦ d z) (λ q ↦ transport_idtoequiv q z) p.

Definition transport_family_ua {A : Type} (P : A → Type) {x y : A} (p : x = y)
  (e : P x ≃ P y) (q : ap P p = ua e) (u : P x) : transport P p u = e u :=
  (transport_compose (λ X : Type ↦ X) P p u ·
  ap (λ r ↦ transport (λ X : Type ↦ X) r u) q · transport_ua e u)%_eq.

Definition transport_ua_inverse {A B : Type} (e : A ≃ B) (b : B) :
  transport (λ T : Type ↦ T) (ua e)⁻¹%_eq b = Equiv.inverse e b :=
  (transport_by_inverse_eq (ua e) b · ap (λ d : A ≃ B ↦ Equiv.inverse d b) (ua_counit e))%_eq.

Definition transport_ua_inverse_beta {A B : Type} (p : A = B) (z : B) :
  transport_ua_inverse (idtoequiv p) z =
  (ap (λ s : A = B ↦ transport (λ T : Type ↦ T) s⁻¹%_eq z) (ua_unit p)⁻¹%_eq · transport_by_inverse_eq p z)%_eq :=
  action_section_beta (univalence_equiv A B) _ (λ d : A ≃ B ↦ Equiv.inverse d z) (λ q ↦ transport_by_inverse_eq q z) p.

Definition transport_ua_section {A B : Type} (e : A ≃ B) (z : A) :
  (ap (transport (λ T : Type ↦ T) (ua e)⁻¹%_eq) (transport_ua e z) · transport_ua_inverse e (e z) ·
  (Equiv.unit e z)⁻¹)%_eq = transport_unit (λ T : Type ↦ T) (ua e) z.
Proof.
  unfold transport_ua, transport_ua_inverse. generalize (ua_counit e). cbv beta iota zeta. generalize (ua e).
  intros p.
  revert e.
  apply (eq_dom_rect (idtoequiv p)).
  revert z.
  elim p using eq_rect.
  clear A B p.
  intros x z.
  exact (refl _).
Defined.

Definition transport_arrow_ua {A B C : Type} (e : A ≃ B) (f : A → C) :
  transport (λ T : Type ↦ T → C) (ua e) f = f ∘ Equiv.inverse e.
Proof.
  assert (h : ∏ (T : Type) (p : A = T),
    transport (λ X : Type ↦ X → C) p f = f ∘ Equiv.inverse (idtoequiv p)).
  { apply (eq_dom_rect A). exact (refl _). }
  exact (h B (ua e) · ap (λ d : A ≃ B ↦ f ∘ Equiv.inverse d) (ua_counit e))%_eq.
Defined.

Definition univalent_transport (P : Type → Type) {A B : Type} (e : A ≃ B) :
  P A → P B := transport P (ua e).

Definition univalent_transport_id (P : Type → Type) (A : Type) (a : P A) :
  univalent_transport P (id_equiv A) a = a :=
  ap (λ p : A = A ↦ transport P p a) (ua_id_equiv A).

Definition equiv_homotopy_ua {A B : Type} (e d : A ≃ B) : (Equiv.map e ∼ Equiv.map d) ≃ (ua e = ua d) :=
  equiv_compose (funext_equiv _ _)
    (equiv_compose (equiv_inverse (equiv_eq_equiv_map_eq e d))
      (equiv_ap_equiv (equiv_inverse (univalence_equiv A B)) e d)).

Definition homotopy_ua_refl {A B : Type} (e : A ≃ B) :
  equiv_homotopy_ua e e (λ x ↦ refl (e x)) = refl (ua e).
Proof.
  revert e. intros [f g t c a].
  pose (e := {| Equiv.map := f; Equiv.inverse := g; Equiv.unit := t; Equiv.counit := c; Equiv.right_coherence := a |}).
  pose (k := equiv_eq_equiv_map_eq e e).
  assert (p : funext_equiv _ _ (λ x ↦ refl (e x)) = refl (Equiv.map e)).
  { exact (funext_happly (Equiv.map e) (refl (Equiv.map e))). }
  exact (ap (λ h ↦ ap (@ua A B) (Equiv.inverse k h)) p ·
         ap (ap (@ua A B)) (Equiv.unit k (refl e))⁻¹%_eq)%_eq.
Defined.

Definition equiv_three_eq {A B : Type} (e d : A ≃ B) (p q : Equiv.map e ∼ Equiv.map d) :
  (p ∼ q) ≃ (equiv_homotopy_ua e d p = equiv_homotopy_ua e d q) :=
  equiv_compose (funext_equiv p q) (equiv_ap_equiv (equiv_homotopy_ua e d) p q).

Definition transport_ua_retraction {A B : Type} (e : A ≃ B) (z : B) :
  (ap (transport (λ T : Type ↦ T) (ua e)) (transport_ua_inverse e z) · transport_ua e (Equiv.inverse e z) ·
  Equiv.counit e z)%_eq = transport_counit (λ T : Type ↦ T) (ua e) z.
Proof.
  unfold transport_ua, transport_ua_inverse. generalize (ua_counit e). cbv beta iota zeta. generalize (ua e).
  intros p.
  revert e.
  apply (eq_dom_rect (idtoequiv p)).
  revert z.
  elim p using eq_rect.
  clear A B p.
  intros x z.
  exact (refl _).
Defined.

Definition equiv_induction {A : Type} (P : ∏ B : Type, (A ≃ B) → Type)
  (d : P A (id_equiv A)) (B : Type) (e : A ≃ B) : P B e.
Proof.
  pathelim e. intros p. clear e. revert B p. apply (eq_dom_rect A). exact d.
Defined.

Definition transport_equivalence_action@{u +} {A : Type@{u}} (P : Type@{u} → Type) (E : ∏ B : Type@{u}, A ≃ B → P A ≃ P B)
  (base_action : Equiv.map (E A (id_equiv A)) ∼ id (P A)) (B : Type@{u}) (e : Equiv@{u u u} A B) :
  idtoequiv (ap P (ua e)) = E B e.
Proof.
  revert B e. apply (equiv_induction (λ B e ↦ idtoequiv (ap P (ua e)) = E B e)).
  refine '(ap (λ p ↦ idtoequiv (ap P p)) (ua_id_equiv A) · _)%_eq.
  apply (Equiv.inverse (equiv_eq_equiv_map_eq _ _)). exact (funext_equiv _ _ (λ x ↦ (base_action x)⁻¹%_eq)).
Defined.

Definition transport_equiv_codomain@{u +} {B C : Type@{u}} (A : Type) (e : Equiv@{u u u} B C) :
  idtoequiv (ap (λ X : Type@{u} ↦ A ≃ X) (ua e)) = equiv_postcompose_equiv e A.
Proof.
  apply (transport_equivalence_action (λ X : Type@{u} ↦ A ≃ X) (λ Z d ↦ equiv_postcompose_equiv d A)).
  intro d. apply (Equiv.inverse (equiv_eq_equiv_map_eq _ _)). exact (refl _).
Defined.

Definition transport_product_right@{u +} {B C : Type@{u}} (A : Type) (e : Equiv@{u u u} B C) :
  idtoequiv (ap (λ X : Type@{u} ↦ A × X) (ua e)) = sigma_fiber_equiv (λ _ : A ↦ e).
Proof.
  apply (transport_equivalence_action (λ X : Type@{u} ↦ A × X) (λ Z d ↦ sigma_fiber_equiv (λ _ : A ↦ d))).
  intros [x y]. exact (refl _).
Defined.

Definition transport_product_left@{u +} {B C : Type@{u}} (A : Type) (e : Equiv@{u u u} B C) :
  idtoequiv (ap (λ X : Type@{u} ↦ X × A) (ua e)) = sigma_reindex e (λ _ ↦ A).
Proof.
  apply (transport_equivalence_action (λ X : Type@{u} ↦ X × A) (λ Z d ↦ sigma_reindex d (λ _ ↦ A))).
  intros [x y]. exact (refl _).
Defined.

Definition ua_loop_postcompose@{i +} {A C : Type@{i}} (p : ∏ a : A, a = a) (g : Equiv@{i i i} A C) :
  equiv_homotopy_ua g g (λ a ↦ ap (Equiv.map g) (p a)) =
  ((Eq.unit (ua g))⁻¹ · rwhisker (ua_id_equiv A)⁻¹%_eq (ua g) ·
    rwhisker (equiv_homotopy_ua (id_equiv A) (id_equiv A) p) (ua g) ·
    rwhisker (ua_id_equiv A) (ua g) · Eq.unit (ua g))%_eq.
Proof.
  revert C g. apply equiv_induction.
  exact (ap (Equiv.map (equiv_homotopy_ua (id_equiv A) (id_equiv A))) (funext_equiv _ _ (λ a ↦ ap_id (p a))) ·
    right_whisker_based_loop A (ua (id_equiv A)) (ua_id_equiv A)
      (equiv_homotopy_ua (id_equiv A) (id_equiv A) p))%_eq.
Defined.

Definition equiv_induction_beta {A : Type} (P : ∏ B : Type, (A ≃ B) → Type)
  (d : P A (id_equiv A)) : equiv_induction P d A (id_equiv A) = d.
Proof.
  refine '(equiv_rect_beta (univalence_equiv A A) (P A)
    (eq_dom_rect A (λ B p ↦ P B (idtoequiv p)) d A) (refl A)).
Defined.

Definition equiv_induction_inv {A : Type} (P : ∏ B : Type, (B ≃ A) → Type)
  (d : P A (id_equiv A)) (B : Type) (e : B ≃ A) : P B e.
Proof.
  exact (equiv_rect (univalence_equiv B A) (P B)
    (eq_cod_based_rect A (λ B p ↦ P B (idtoequiv p)) d B) e).
Defined.

Definition ua_loop_precompose@{i +} {A B : Type@{i}} (p : ∏ b : B, b = b) (g : Equiv@{i i i} A B) :
  equiv_homotopy_ua g g (λ a ↦ p (g a)) =
  (Eq.counit (ua g) · lwhisker (ua g) (ua_id_equiv B)⁻¹%_eq ·
    lwhisker (ua g) (equiv_homotopy_ua (id_equiv B) (id_equiv B) p) ·
    lwhisker (ua g) (ua_id_equiv B) · (Eq.counit (ua g))⁻¹)%_eq.
Proof.
  revert A g. apply equiv_induction_inv.
  exact (left_whisker_based_loop B (ua (id_equiv B)) (ua_id_equiv B)
    (equiv_homotopy_ua (id_equiv B) (id_equiv B) p)).
Defined.

Definition inverse_equiv_induction_beta {A : Type} (P : ∏ B : Type, B ≃ A → Type) (d : P A (id_equiv A)) :
  equiv_induction_inv P d A (id_equiv A) = d.
Proof.
  refine '(equiv_rect_beta (univalence_equiv A A) (P A)
    (eq_cod_based_rect A (λ B p ↦ P B (idtoequiv p)) d A) (refl A)).
Defined.

Definition based_equiv_contr@{u +} (A : Type@{u}) : is_contractible (∑ B : Type@{u}, A ≃ B).
Proof.
  refine '(@Sig.pair _ _ (@Sig.pair _ (λ B : Type@{u} ↦ A ≃ B) A (id_equiv A)) _).
  intros [B e].
  revert B e.
  apply (equiv_induction (λ B e ↦ _ = @Sig.pair _ (λ T ↦ A ≃ T) B e)).
  exact (refl _).
Defined.

Definition ending_equiv_contr@{u +} (A : Type@{u}) : is_contractible (∑ B : Type@{u}, B ≃ A).
Proof.
  refine '(@Sig.pair _ _ (@Sig.pair _ (λ B : Type@{u} ↦ B ≃ A) A (id_equiv A)) _).
  intros [B e].
  revert B e.
  apply (equiv_induction_inv (λ B e ↦ _ = @Sig.pair _ (λ T ↦ T ≃ A) B e)).
  exact (refl _).
Defined.

Definition equiv_transport_unique (P : Type → Type)
  (T U : ∏ A B : Type, (A ≃ B) → P A → P B)
  (t : ∏ A, T A A (id_equiv A) ∼ id (P A)) (u : ∏ A, U A A (id_equiv A) ∼ id (P A))
  {A B : Type} (e : A ≃ B) : T A B e ∼ U A B e :=
  equiv_induction (λ B e ↦ T A B e ∼ U A B e) (λ x ↦ (t A x · (u A x)⁻¹)%_eq) B e.

Definition universe_eq_is_truncated (n : trunc_index@{Set}) {A B : Type}
  (h : truncated (trunc_index_S n) B) : truncated (trunc_index_S n) (A = B) :=
  truncated_equiv _ (equiv_inverse (univalence_equiv A B)) (truncated_equiv_space n h).

Definition universe_not_set@{i j | i < j} :
  (∏ (A B : Type@{i}) (p q : @Equality.eq@{j} Type@{i} A B), p = q) → Zero@{Set}.
Proof.
  intro h. pose (s := equiv_involution@{i} (A := Two.Two@{i}) two_swap two_swap_involution).
  pose (p := h (Two.Two@{i}) (Two.Two@{i}) (ua@{i i j} s) (refl _)).
  assert (r : Two.one@{i} = Two.zero@{i}).
  { exact (ap (λ e : Two.Two@{i} ≃ Two.Two@{i} ↦ e Two.zero@{i})
      ((ua_counit s)⁻¹ · ap (@idtoequiv (Two.Two@{i}) (Two.Two@{i})) p)%_eq). }
  exact (two_one_ne_zero r).
Defined.
