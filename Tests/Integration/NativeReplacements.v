(** The former comparison statements are checked at their canonical HoTTM interfaces. *)
(* Mathematical references and adapted statements from Coq-HoTT.
   Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
   See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM Require Import Foundation.
From HoTTM.Mathematics Require DecidablePropositions.
From HoTTM.Mathematics Require Import IdentityFamilies FunctionSpaces UniverseSymmetries QuotientClasses SequentialColimits.
Import HoTTM.Foundation.Equivalence.

Example check_equiv_moveR_Mp
  {A : Type} {x y z : A} (p : x = z) (q : y = z) (r : y = x)
: (p = (r⁻¹ · q)%_eq) ≃ ((r · p)%_eq = q).
Proof. exact (equiv_map_eq (concat_left_equiv r _) p q). Qed.

Example check_equiv_moveR_pM
  {A : Type} {x y z : A} (p : x = z) (q : y = z) (r : y = x)
: (r = (q · p⁻¹)%_eq) ≃ ((r · p)%_eq = q).
Proof. exact (equiv_map_eq (concat_right_equiv p _) r q). Qed.

Example check_equiv_moveR_Vp
  {A : Type} {x y z : A} (p : x = z) (q : y = z) (r : x = y)
: (p = (r · q)%_eq) ≃ ((r⁻¹ · p)%_eq = q).
Proof. exact (equiv_map_eq (equiv_inverse (concat_left_equiv r _)) p q). Qed.

Example check_equiv_moveR_pV
  {A : Type} {x y z : A} (p : z = x) (q : y = z) (r : y = x)
: (r = (q · p)%_eq) ≃ ((r · p⁻¹)%_eq = q).
Proof. exact (equiv_map_eq (equiv_inverse (concat_right_equiv p _)) r q). Qed.

Example check_equiv_moveL_Mp
  {A : Type} {x y z : A} (p : x = z) (q : y = z) (r : y = x)
: ((r⁻¹ · q)%_eq = p) ≃ (q = (r · p)%_eq).
Proof. exact (eq_equiv_map (concat_left_equiv r _) p q). Qed.

Example check_equiv_moveL_pM
  {A : Type} {x y z : A} (p : x = z) (q : y = z) (r : y = x) :
  ((q · p⁻¹)%_eq = r) ≃ (q = (r · p)%_eq).
Proof. exact (eq_equiv_map (concat_right_equiv p _) r q). Qed.

Example check_equiv_moveL_Vp
  {A : Type} {x y z : A} (p : x = z) (q : y = z) (r : x = y)
: ((r · q)%_eq = p) ≃ (q = (r⁻¹ · p)%_eq).
Proof. exact (eq_equiv_map (equiv_inverse (concat_left_equiv r _)) p q). Qed.

Example check_equiv_moveL_pV
  {A : Type} {x y z : A} (p : z = x) (q : y = z) (r : y = x)
: ((q · p)%_eq = r) ≃ (q = (r · p⁻¹)%_eq).
Proof. exact (eq_equiv_map (equiv_inverse (concat_right_equiv p _)) r q). Qed.

Example check_equiv_moveL_1M {A : Type} {x y : A} (p q : x = y) :
  ((p · q⁻¹)%_eq = (refl _)) ≃ (p = q).
Proof. revert p. elim q using eq_rect. intros a p. exact (concat_left_equiv (Eq.counit p) _). Qed.

Example check_equiv_moveL_M1 {A : Type} {x y : A} (p q : x = y) :
  ((q⁻¹ · p)%_eq = (refl _)) ≃ (p = q).
Proof. revert p. elim q using eq_rect. intros a p. exact (concat_left_equiv (Eq.unit p)⁻¹%_eq _). Qed.

Example check_equiv_moveL_1V {A : Type} {x y : A} (p : x = y) (q : y = x) :
  ((p · q)%_eq = (refl _)) ≃ (p = q⁻¹%_eq).
Proof. revert p. elim q using eq_rect. intros a p. exact (concat_left_equiv (Eq.counit p) _). Qed.

Example check_equiv_moveL_V1 {A : Type} {x y : A} (p : x = y) (q : y = x) :
  ((q · p)%_eq = (refl _)) ≃ (p = q⁻¹%_eq).
Proof. revert p. elim q using eq_rect. intros a p. exact (concat_left_equiv (Eq.unit p)⁻¹%_eq _). Qed.

Example check_equiv_moveR_M1 {A : Type} {x y : A} (p q : x = y) :
  ((refl _) = (p⁻¹ · q)%_eq) ≃ (p = q).
Proof. revert q. elim p using eq_rect. intros a q. exact (concat_right_equiv (Eq.unit q) _). Qed.

Example check_equiv_moveR_1M {A : Type} {x y : A} (p q : x = y) :
  ((refl _) = (q · p⁻¹)%_eq) ≃ (p = q).
Proof. revert q. elim p using eq_rect. intros a q. exact (concat_right_equiv (Eq.counit q)⁻¹%_eq _). Qed.

Example check_equiv_moveR_1V {A : Type} {x y : A} (p : x = y) (q : y = x) :
  ((refl _) = (q · p)%_eq) ≃ (p⁻¹%_eq = q).
Proof. revert q. elim p using eq_rect. intros a q. exact (concat_right_equiv (Eq.counit q)⁻¹%_eq _). Qed.

Example check_equiv_moveR_V1 {A : Type} {x y : A} (p : x = y) (q : y = x) :
  ((refl _) = (p · q)%_eq) ≃ (p⁻¹%_eq = q).
Proof. revert q. elim p using eq_rect. intros a q. exact (concat_right_equiv (Eq.unit q) _). Qed.

Example check_equiv_moveR_transport_p {A : Type} (P : A → Type) {x y : A}
  (p : x = y) (u : P x) (v : P y)
: (u = transport P p⁻¹%_eq v) ≃ (transport P p u = v).
Proof. exact (transport_eq_equiv P p u v). Qed.

Example check_equiv_moveR_transport_V {A : Type} (P : A → Type) {x y : A}
  (p : y = x) (u : P x) (v : P y)
: (u = transport P p v) ≃ (transport P p⁻¹%_eq u = v).
Proof. exact (inverse_transport_eq_equiv P p u v). Qed.

Example check_equiv_moveL_transport_V {A : Type} (P : A → Type) {x y : A}
  (p : x = y) (u : P x) (v : P y)
: (transport P p u = v) ≃ (u = transport P p⁻¹%_eq v).
Proof. exact (equiv_inverse (transport_eq_equiv P p u v)). Qed.

Example check_equiv_moveL_transport_p {A : Type} (P : A → Type) {x y : A}
  (p : y = x) (u : P x) (v : P y)
: (transport P p⁻¹%_eq u = v) ≃ (u = transport P p v).
Proof. exact (equiv_inverse (inverse_transport_eq_equiv P p u v)). Qed.

Example check_hset_path_collapsible {A : Type} (c : ∏ x y : A, Collapsible (x = y))
  (x y : A) (p q : x = y) : p = q.
Proof. exact (based_collapsible_eq x (c x) y p q). Qed.

Example check_concat_p1_1p {A : Type} {x y : A} (p : x = y)
  : (p · (refl _))%_eq = ((refl _) · p)%_eq.
Proof. exact ((Eq.counit p)⁻¹ · (Eq.unit p)⁻¹)%_eq. Qed.

Example check_concat_1p_p1 {A : Type} {x y : A} (p : x = y)
  : ((refl _) · p)%_eq = (p · (refl _))%_eq.
Proof. exact (Eq.unit p · Eq.counit p)%_eq. Qed.

Example check_inv_Vp {A : Type} {x y z : A} (p : y = x) (q : y = z) :
  (p⁻¹ · q)⁻¹%_eq = (q⁻¹ · p)%_eq.
Proof. exact (invconcat_to_concatinv p⁻¹%_eq q · lwhisker q⁻¹%_eq (Eq.invol p))%_eq. Qed.

Example check_inv_pV {A : Type} {x y z : A} (p : x = y) (q : z = y) :
  (p · q⁻¹)⁻¹%_eq = (q · p⁻¹)%_eq.
Proof. exact (invconcat_to_concatinv p q⁻¹%_eq · rwhisker (Eq.invol q) p⁻¹%_eq)%_eq. Qed.

Example check_inv_VV {A : Type} {x y z : A} (p : y = x) (q : z = y) :
  (p⁻¹ · q⁻¹)⁻¹%_eq = (q · p)%_eq.
Proof. exact (invconcat_to_concatinv p⁻¹%_eq q⁻¹%_eq · horizontal_eq_composition (Eq.invol q) (Eq.invol p))%_eq. Qed.

Example check_moveR_Mp {A : Type} {x y z : A} (p : x = z) (q : y = z) (r : y = x) :
  p = (r⁻¹ · q)%_eq → (r · p)%_eq = q.
Proof. exact (Equiv.map (equiv_map_eq (concat_left_equiv r _) p q)). Qed.

Example check_moveR_pM {A : Type} {x y z : A} (p : x = z) (q : y = z) (r : y = x) :
  r = (q · p⁻¹)%_eq → (r · p)%_eq = q.
Proof. exact (Equiv.map (equiv_map_eq (concat_right_equiv p _) r q)). Qed.

Example check_moveR_Vp {A : Type} {x y z : A} (p : x = z) (q : y = z) (r : x = y) :
  p = (r · q)%_eq → (r⁻¹ · p)%_eq = q.
Proof. exact (Equiv.map (equiv_map_eq (equiv_inverse (concat_left_equiv r _)) p q)). Qed.

Example check_moveR_pV {A : Type} {x y z : A} (p : z = x) (q : y = z) (r : y = x) :
  r = (q · p)%_eq → (r · p⁻¹)%_eq = q.
Proof. exact (@Eq.codiv _ _ _ _ r q p). Qed.

Example check_moveL_Mp {A : Type} {x y z : A} (p : x = z) (q : y = z) (r : y = x) :
  (r⁻¹ · q)%_eq = p → q = (r · p)%_eq.
Proof. exact (Equiv.map (eq_equiv_map (concat_left_equiv r _) p q)). Qed.

Example check_moveL_pM {A : Type} {x y z : A} (p : x = z) (q : y = z) (r : y = x) :
  (q · p⁻¹)%_eq = r → q = (r · p)%_eq.
Proof. exact (Equiv.map (eq_equiv_map (concat_right_equiv p _) r q)). Qed.

Example check_moveL_1M {A : Type} {x y : A} (p q : x = y) :
  (p · q⁻¹)%_eq = (refl _) → p = q.
Proof. exact (Equiv.map (check_equiv_moveL_1M p q)). Qed.

Example check_moveL_M1 {A : Type} {x y : A} (p q : x = y) :
  (q⁻¹ · p)%_eq = (refl _) → p = q.
Proof. exact (Equiv.map (check_equiv_moveL_M1 p q)). Qed.

Example check_moveL_1V {A : Type} {x y : A} (p : x = y) (q : y = x) :
  (p · q)%_eq = (refl _) → p = q⁻¹%_eq.
Proof. exact (Equiv.map (check_equiv_moveL_1V p q)). Qed.

Example check_moveL_V1 {A : Type} {x y : A} (p : x = y) (q : y = x) :
  (q · p)%_eq = (refl _) → p = q⁻¹%_eq.
Proof. exact (Equiv.map (check_equiv_moveL_V1 p q)). Qed.

Example check_moveR_M1 {A : Type} {x y : A} (p q : x = y) :
  (refl _) = (p⁻¹ · q)%_eq → p = q.
Proof. exact (Equiv.map (check_equiv_moveR_M1 p q)). Qed.

Example check_moveR_1M {A : Type} {x y : A} (p q : x = y) :
  (refl _) = (q · p⁻¹)%_eq → p = q.
Proof. exact (Equiv.map (check_equiv_moveR_1M p q)). Qed.

Example check_moveR_1V {A : Type} {x y : A} (p : x = y) (q : y = x) :
  (refl _) = (q · p)%_eq → p⁻¹%_eq = q.
Proof. exact (Equiv.map (check_equiv_moveR_1V p q)). Qed.

Example check_moveR_V1 {A : Type} {x y : A} (p : x = y) (q : y = x) :
  (refl _) = (p · q)%_eq → p⁻¹%_eq = q.
Proof. exact (Equiv.map (check_equiv_moveR_V1 p q)). Qed.

Example check_moveR_transport_p {A : Type} (P : A → Type) {x y : A}
  (p : x = y) (u : P x) (v : P y)
  : u = (transport P p⁻¹%_eq v) → (transport P p u) = v.
Proof. exact (Equiv.map (transport_eq_equiv P p u v)). Qed.

Example check_moveR_transport_V {A : Type} (P : A → Type) {x y : A}
  (p : y = x) (u : P x) (v : P y)
  : u = (transport P p v) → (transport P p⁻¹%_eq u) = v.
Proof. exact (Equiv.map (inverse_transport_eq_equiv P p u v)). Qed.

Example check_moveL_transport_V {A : Type} (P : A → Type) {x y : A}
  (p : x = y) (u : P x) (v : P y)
  : (transport P p u) = v → u = (transport P p⁻¹%_eq v).
Proof. exact (Equiv.inverse (transport_eq_equiv P p u v)). Qed.

Example check_moveL_transport_p {A : Type} (P : A → Type) {x y : A}
  (p : y = x) (u : P x) (v : P y)
  : (transport P p⁻¹%_eq u) = v → u = (transport P p v).
Proof. exact (Equiv.inverse (inverse_transport_eq_equiv P p u v)). Qed.

Example check_path_in_class_of {A} (R : PropRelation A A) (z : SetQuotient (λ x y ↦ HProp.carrier (R x y))) (b : A) :
  quotient_class R z b → z=quot b.
Proof. exact (Equiv.map (id_equiv (z=quot b))). Qed.

Example check_seq_pair_shift {X : Nat.Nat@{Set} → Type}
  (s : ∏ n, X n → X (Nat.succ n)) (p : ∑ n, X n) : ∑ n, X n.
Proof. exact (TypeSequence.F X s p). Qed.

Example check_path_forall_1@{i j k u | i <= k, j <= k, k < u}
  {A : Type@{i}} {P : A → Type@{j}} (f : ∏ a, P a) :
  funext_equiv@{i j k u} f f (λ a ↦ refl (f a)) = refl@{k} f.
Proof. exact (funext_happly f (refl f)). Qed.

Example check_dpath_forall_constant {A B} (C : A → B → Type) {x y} (p : x=y)
  (f : ∏ b, C x b) (g : ∏ b, C y b) :
  (∏ b, Sig.lift (λ z ↦ C z b) p (f b) (g b)) ≃ Sig.lift (λ z ↦ ∏ b, C z b) p f g.
Proof. exact (@lift_forall_domain_equiv A B C x y p f g). Qed.

Example check_functor_forall_equiv_pb_beta {A B} (e : A ≃ B) (P : B → Type) (f : ∏ a, P (e a)) a :
  reindex_sections_along_equiv (P:=λ x ↦ P (e x)) (Q:=P) e (λ x ↦ id (P (e x))) f (e a) = f a.
Proof. exact (equiv_rect_beta e P f a). Qed.

Example check_transport_paths_Flr {A : Type} {f : A → A} {x1 x2 : A}
  (p : x1 = x2) (q : f x1 = x1)
  : transport (fun x => f x = x) p q = ((ap f p)⁻¹ · q · p)%_eq.
Proof. exact (transport_eq_between_maps (f:=f) (g:=id _) p q · ap_binary (λ s t ↦ (s⁻¹ · q · t)%_eq) (refl _) (ap_id p))%_eq. Qed.

Example check_transport_paths_lFr {A : Type} {f : A → A} {x1 x2 : A}
  (p : x1 = x2) (q : x1 = f x1)
  : transport (fun x => x = f x) p q = (p⁻¹ · q · (ap f p))%_eq.
Proof. exact (transport_eq_between_maps (f:=id _) (g:=f) p q · ap_binary (λ s t ↦ (s⁻¹ · q · t)%_eq) (ap_id p) (refl _))%_eq. Qed.

Example check_transport_paths_FFl {A B C : Type} {f : A → B} {g : B → C}
  {x1 x2 : A} {y : C} (p : x1 = x2) (q : g (f x1) = y)
  : transport (fun x => g (f x) = y) p q = ((ap g (ap f p))⁻¹ · q)%_eq.
Proof. exact (transport_eq_from_map (f:=(g ∘ f)) p q · ap (λ s ↦ (s⁻¹ · q)%_eq) (ap_compose f g p))%_eq. Qed.

Example check_transport_paths_FFlr {A B : Type} {f : A → B} {g : B → A} {x1 x2 : A}
  (p : x1 = x2) (q : g (f x1) = x1)
  : transport (fun x => g (f x) = x) p q = ((ap g (ap f p))⁻¹ · q · p)%_eq.
Proof. exact (transport_eq_between_maps (f:=(g ∘ f)) (g:=id _) p q · ap_binary (λ s t ↦ (s⁻¹ · q · t)%_eq) (ap_compose f g p) (ap_id p))%_eq. Qed.

Example check_transport_paths_lFFr {A B : Type} {f : A → B} {g : B → A} {x1 x2 : A}
  (p : x1 = x2) (q : x1 = g (f x1))
  : transport (fun x => x = g (f x)) p q = (p⁻¹ · q · (ap g (ap f p)))%_eq.
Proof. exact (transport_eq_between_maps (f:=id _) (g:=(g ∘ f)) p q · ap_binary (λ s t ↦ (s⁻¹ · q · t)%_eq) (ap_id p) (ap_compose f g p))%_eq. Qed.

Example check_transport_paths_FFr {A B C : Type} {f : A → B} {g : B → C}
  {x1 x2 : A} {y : C} (p : x1 = x2) (q : y = g (f x1))
  : transport (fun x => y = g (f x)) p q = (q · (ap g (ap f p)))%_eq.
Proof. exact (transport_eq_to_map (g:=(g ∘ f)) p q · lwhisker q (ap_compose f g p))%_eq. Qed.

Example check_transport_paths_FFFl {A B C D : Type}
  {f : A → B} {g : B → C} {h : C → D} {x1 x2 : A} {y : D}
  (p : x1 = x2) (q : h (g (f x1)) = y)
  : transport (fun x => h (g (f x)) = y) p q = ((ap h (ap g (ap f p)))⁻¹ · q)%_eq.
Proof. exact (transport_eq_from_map (f:=(h ∘ (g ∘ f))) p q · ap (λ s ↦ (s⁻¹ · q)%_eq) (ap_compose (g ∘ f) h p · ap (ap h) (ap_compose f g p))%_eq)%_eq. Qed.

Example check_transport_paths_FFFlr {A B C : Type}
  {f : A → B} {g : B → C} {h : C → A} {x1 x2 : A}
  (p : x1 = x2) (q : h (g (f x1)) = x1)
  : transport (fun x => h (g (f x)) = x) p q = ((ap h (ap g (ap f p)))⁻¹ · q · p)%_eq.
Proof. exact (transport_eq_between_maps (f:=(h ∘ (g ∘ f))) (g:=id _) p q · ap_binary (λ s t ↦ (s⁻¹ · q · t)%_eq) (ap_compose (g ∘ f) h p · ap (ap h) (ap_compose f g p))%_eq (ap_id p))%_eq. Qed.

Example check_transport_paths_FFlFr {A B C : Type}
  {f : A → B} {g : B → C} {h : A → C} {x1 x2 : A}
  (p : x1 = x2) (q : g (f x1) = h x1)
  : transport (fun x => g (f x) = h x) p q = ((ap g (ap f p))⁻¹ · q · (ap h p))%_eq.
Proof. exact (transport_eq_between_maps (f:=(g ∘ f)) (g:=h) p q · ap_binary (λ s t ↦ (s⁻¹ · q · t)%_eq) (ap_compose f g p) (refl _))%_eq. Qed.

Example check_transport_paths_FlFFr {A B C : Type}
  {f : A → C} {g : B → C} {h : A → B} {x1 x2 : A}
  (p : x1 = x2) (q : f x1 = g (h x1))
  : transport (fun x => f x = g (h x)) p q = ((ap f p)⁻¹ · q · (ap g (ap h p)))%_eq.
Proof. exact (transport_eq_between_maps (f:=f) (g:=(g ∘ h)) p q · ap_binary (λ s t ↦ (s⁻¹ · q · t)%_eq) (refl _) (ap_compose h g p))%_eq. Qed.

Example check_transport_paths_lFFFr {A B C : Type}
  {f : A → B} {g : B → C} {h : C → A} {x1 x2 : A}
  (p : x1 = x2) (q : x1 = h (g (f x1)))
  : transport (fun x => x = h (g (f x))) p q = (p⁻¹ · q · ap h (ap g (ap f p)))%_eq.
Proof. exact (transport_eq_between_maps (f:=id _) (g:=(h ∘ (g ∘ f))) p q · ap_binary (λ s t ↦ (s⁻¹ · q · t)%_eq) (ap_id p) (ap_compose (g ∘ f) h p · ap (ap h) (ap_compose f g p))%_eq)%_eq. Qed.

Example check_transport_paths_FFFr {A B C D : Type}
  {f : A → B} {g : B → C} {h : C → D} {x1 x2 : A} {y : D}
  (p : x1 = x2) (q : y = h (g (f x1)))
  : transport (fun x => y = h (g (f x))) p q = (q · ap h (ap g (ap f p)))%_eq.
Proof. exact (transport_eq_to_map (g:=(h ∘ (g ∘ f))) p q · lwhisker q (ap_compose (g ∘ f) h p · ap (ap h) (ap_compose f g p))%_eq)%_eq. Qed.

Example check_transport_paths_FFFlFr {A B C D : Type}
  {f : A → B} {g : B → C} {h : C → D} {k : A → D} {x1 x2 : A}
  (p : x1 = x2) (q : h (g (f x1)) = k x1)
  : transport (fun x => h (g (f x)) = k x) p q = ((ap h (ap g (ap f p)))⁻¹ · q · (ap k p))%_eq.
Proof. exact (transport_eq_between_maps (f:=(h ∘ (g ∘ f))) (g:=k) p q · ap_binary (λ s t ↦ (s⁻¹ · q · t)%_eq) (ap_compose (g ∘ f) h p · ap (ap h) (ap_compose f g p))%_eq (refl _))%_eq. Qed.

Example check_transport_paths_FFlFFr {A B B' C : Type}
  {f : A → B} {f' : A → B'} {g : B → C} {g' : B' → C} {x1 x2 : A}
  (p : x1 = x2) (q : g (f x1) = g' (f' x1))
  : transport (fun x => g (f x) = g' (f' x)) p q = ((ap g (ap f p))⁻¹ · q · (ap g' (ap f' p)))%_eq.
Proof. exact (transport_eq_between_maps (f:=(g ∘ f)) (g:=(g' ∘ f')) p q · ap_binary (λ s t ↦ (s⁻¹ · q · t)%_eq) (ap_compose f g p) (ap_compose f' g' p))%_eq. Qed.

Example check_equiv_concat_lr {A} {x x' y y' : A} (p : x'=x) (q : y=y') :
  (x=y) ≃ (x'=y').
Proof. exact (eq_translation_equiv p⁻¹%_eq q). Qed.

Example check_equiv_p1_1q {A : Type} {x y : A} {p q : x = y}
  : (p = q) ≃ ((p · (refl _))%_eq = ((refl _) · q)%_eq).
Proof. exact (eq_translation_equiv (Eq.counit p) (Eq.unit q)⁻¹%_eq). Qed.

Example check_equiv_1p_q1 {A : Type} {x y : A} {p q : x = y}
  : (p = q) ≃ (((refl _) · p)%_eq = (q · (refl _))%_eq).
Proof. exact (eq_translation_equiv (Eq.unit p)⁻¹%_eq (Eq.counit q)). Qed.

Example check_moveR_moveL_transport_V {A : Type} (P : A → Type) {x y : A}
           (p : x = y) (u : P x) (v : P y) (q : transport P p u = v)
  : Equiv.map (transport_eq_equiv P p u v) (Equiv.inverse (transport_eq_equiv P p u v) q) = q.
Proof. exact (Equiv.counit (transport_eq_equiv P p u v) q). Qed.

Example check_moveL_moveR_transport_p {A : Type} (P : A → Type) {x y : A}
           (p : x = y) (u : P x) (v : P y) (q : u = transport P p⁻¹%_eq v)
  : Equiv.inverse (transport_eq_equiv P p u v) (Equiv.map (transport_eq_equiv P p u v) q) = q.
Proof. exact ((Equiv.unit (transport_eq_equiv P p u v) q)⁻¹%_eq). Qed.

Example check_moveR_moveL_transport_p {A : Type} (P : A → Type) {x y : A}
           (p : y = x) (u : P x) (v : P y) (q : transport P p⁻¹%_eq u = v)
  : Equiv.map (inverse_transport_eq_equiv P p u v) (Equiv.inverse (inverse_transport_eq_equiv P p u v) q) = q.
Proof. exact (Equiv.counit (inverse_transport_eq_equiv P p u v) q). Qed.

Example check_moveL_moveR_transport_V {A : Type} (P : A → Type) {x y : A}
           (p : y = x) (u : P x) (v : P y) (q : u = transport P p v)
  : Equiv.inverse (inverse_transport_eq_equiv P p u v) (Equiv.map (inverse_transport_eq_equiv P p u v) q) = q.
Proof. exact ((Equiv.unit (inverse_transport_eq_equiv P p u v) q)⁻¹%_eq). Qed.

Example check_pr1_path {A} {P : A → Type} {s t : ∑ x, P x} (p : s=t) : s.1=t.1.
Proof. exact (ap Sig.pr1 p). Qed.

Example check_pr1_path_1 {A} {P : A → Type} (s : ∑ x, P x) : (ap Sig.pr1) (refl s)=refl s.1.
Proof. exact (refl _). Qed.

Example check_pr1_path_pp {A} {P : A → Type} {s t u : ∑ x, P x} (p : s=t) (q : t=u) :
  (ap Sig.pr1) (p · q)%_eq = ((ap Sig.pr1) p · (ap Sig.pr1) q)%_eq.
Proof. exact (ap_concat Sig.pr1 p q). Qed.

Example check_pr1_path_V {A} {P : A → Type} {s t : ∑ x, P x} (p : s=t) :
  (ap Sig.pr1) p⁻¹%_eq = ((ap Sig.pr1) p)⁻¹%_eq.
Proof. exact (ap_inv Sig.pr1 p). Qed.

Example check_BAut_pr1 {X} (Z : type_component X) : Type.
Proof. exact Z.1. Qed.

Example check_trunc_carrier_member {n X} (h : truncated n X) (Z : type_component X) : truncated n Z.1.
Proof. exact (component_carrier_truncated h Z). Qed.

Example check_equiv_iff_prop {A B : Type} (h : ∏ x y : A, x = y) (k : ∏ x y : B, x = y) (d : A ↔ B) : A ≃ B :=
  Logic.iff_hprop_eq_equiv HProp.literal {| carrier := A; witness := h |}
    HProp.literal {| carrier := B; witness := k |} d.

Example check_pack_prod {A B} (P : A × B → Type) (s : A × B) : P s → P (s.1,s.2) :=
  transport P (sigma_eta s).
Example check_unpack_prod {A B} (P : A × B → Type) (s : A × B) : P (s.1,s.2) → P s :=
  transport P (sigma_eta s)⁻¹%_eq.

Example check_eta2_sigma {A} {B : A → Type} {P : ∏ a, B a → Type} (s : ∑ a, ∑ b, P a b) :
  (s.1,(s.2.1,s.2.2)) = s :=
  (ap (Sig.pair s.1) (sigma_eta s.2)⁻¹ · (sigma_eta s)⁻¹)%_eq.

Example check_eta3_sigma {A} {B : A → Type} {C : ∏ a, B a → Type}
  {P : ∏ a b, C a b → Type} (s : ∑ a, ∑ b, ∑ c, P a b c) :
  (s.1,(s.2.1,(s.2.2.1,s.2.2.2))) = s :=
  (ap (Sig.pair s.1) (ap (Sig.pair s.2.1) (sigma_eta s.2.2)⁻¹ · (sigma_eta s.2)⁻¹) · (sigma_eta s)⁻¹)%_eq.

Module DecisionCompletion.
  Derive Completions DecidablePropositions.DecidableProp.DecidableProp.
  Example remaining_law (A : Type) (d : Decidability.decidable A) :
    decision_completion A d = DecidablePropositions.DecidableProp.pred A d := refl _.
  Example completed_decision (A : Type) (d : Decidability.decidable A) :
    DecidablePropositions.DecidableProp.pred A d = Logic.is_prop A := refl _.
End DecisionCompletion.
