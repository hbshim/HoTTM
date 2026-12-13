(** * Congruence, homotopies and cancellation *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Basics/PathGroupoids.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export MapRelations.

Definition transport_eq_target {A : Type} {x y z : A} (q : y = z) (p : x = y) :
  transport (λ t ↦ x = t) q p = (p · q)%_eq.
Proof.
  revert x p. elim q using eq_rect. intros a x p. exact (Eq.counit p).
Defined.

Definition transport_eq_source {A : Type} {x y z : A} (p : x = y) (q : x = z) :
  transport (λ t ↦ t = z) p q = (p⁻¹ · q)%_eq.
Proof.
  revert z q. elim p using eq_rect. intros a z q. exact (Eq.unit q)⁻¹%_eq.
Defined.

Definition cancel_inverse_left {A : Type} {x y z : A} (p : x = y) (q : x = z) :
  (p · (p⁻¹ · q))%_eq = q.
Proof.
  simplify_concat. refl.
Defined.

Definition cancel_inverse_right {A : Type} {x y z : A} (p : x = y) (q : y = z) :
  ((p · q) · q⁻¹)%_eq = p :=
  ((Eq.assoc _ _ _)⁻¹ · ap (λ r ↦ (p · r)%_eq) (Eq.rinv q) · (Eq.counit p)⁻¹)%_eq.

Definition cancel_inverse_then_right {A : Type} {x y z : A} (p : x = z) (q : y = z) :
  ((p · q⁻¹) · q)%_eq = p.
Proof.
  simplify_concat. refl.
Defined.

(** Moving transport across an equality and its inverse orientation.
    Both maps compute to the identity on a reflexive base equality. *)
Definition transport_eq_equiv@{i j k | i <= k, j <= k}
  {A : Type@{i}} (P : A → Type@{j}) {x y : A} (p : x = y) :
  ∏ u v, (u = transport@{k} P p⁻¹%_eq v) ≃ (transport@{k} P p u = v).
Proof.
  elim p using eq_rect. intros a u v. exact (id_equiv (u = v)).
Defined.

Definition inverse_transport_eq_equiv@{i j k | i <= k, j <= k}
  {A : Type@{i}} (P : A → Type@{j}) {x y : A} (p : y = x) :
  ∏ u v, (u = transport@{k} P p v) ≃ (transport@{k} P p⁻¹%_eq u = v).
Proof.
  elim p using eq_rect. intros a u v. exact (id_equiv (u = v)).
Defined.

Definition transport_eq_map_inv {A : Type} (P : A → Type) {x y : A}
           (p : x = y) (u : P x) (v : P y) (q : u = (transport P p⁻¹%_eq v))
  : (Equiv.map (transport_eq_equiv P p u v) q)⁻¹%_eq = Equiv.inverse (inverse_transport_eq_equiv P p v u) q⁻¹%_eq.
Proof.
  revert u v q. elim p using eq_rect. clear x y p. intros x u v q. exact (refl _).
Defined.

Definition inverse_transport_eq_map_inv {A : Type} (P : A → Type) {x y : A}
           (p : y = x) (u : P x) (v : P y) (q : u = (transport P p v))
  : (Equiv.map (inverse_transport_eq_equiv P p u v) q)⁻¹%_eq = Equiv.inverse (transport_eq_equiv P p v u) q⁻¹%_eq.
Proof.
  revert u v q. elim p using eq_rect. clear y x p. intros x u v q. exact (refl _).
Defined.

Definition transport_eq_inverse_map_inv {A : Type} (P : A → Type) {x y : A}
           (p : x = y) (u : P x) (v : P y) (q : (transport P p u) = v)
  : (Equiv.inverse (transport_eq_equiv P p u v) q)⁻¹%_eq = Equiv.map (inverse_transport_eq_equiv P p v u) q⁻¹%_eq.
Proof.
  revert u v q. elim p using eq_rect. clear x y p. intros x u v q. exact (refl _).
Defined.

Definition inverse_transport_eq_inverse_map_inv {A : Type} (P : A → Type) {x y : A}
           (p : y = x) (u : P x) (v : P y) (q : (transport P p⁻¹%_eq u) = v)
  : (Equiv.inverse (inverse_transport_eq_equiv P p u v) q)⁻¹%_eq = Equiv.map (transport_eq_equiv P p v u) q⁻¹%_eq.
Proof.
  revert u v q. elim p using eq_rect. clear y x p. intros x u v q. exact (refl _).
Defined.

Definition whisker_ap_concat_left {A B : Type} (f : A → B) {w : B} {x y z : A}
  (r : w = f x) (p : x = y) (q : y = z) :
  (r · (ap f (p · q)%_eq))%_eq = ((r · ap f p) · (ap f q))%_eq.
Proof.
  exact (lwhisker r (ap_concat f p q) · Eq.assoc _ _ _)%_eq.
Defined.

Definition whisker_ap_concat_right {A B : Type} (f : A → B) {x y z : A} {w : B}
  (p : x = y) (q : y = z) (r : f z = w) :
  ((ap f (p · q)%_eq) · r)%_eq = ((ap f p) · (ap f q · r))%_eq.
Proof.
  exact (rwhisker (ap_concat f p q) r · (Eq.assoc _ _ _)⁻¹)%_eq.
Defined.

Definition ap_const {A B : Type} (b : B) {x y : A} (p : x = y) :
  ap (λ _ : A ↦ b) p = refl b.
Proof.
  elim p using eq_rect. clear x y p. intros x. exact (refl _).
Defined.

Definition ap_homotopic {A B : Type} {f g : A → B} (p : ∏ x, f x = g x) {x y : A} (q : x = y)
  : (ap f q) = ((p x) · (ap g q) · (p y)⁻¹)%_eq.
Proof.
  exact ((Eq.codiv (naturality p q)⁻¹%_eq)⁻¹%_eq).
Defined.

Definition naturality_to_identity {A : Type} {f : A → A} (p : ∏ x, f x = x) {x y : A} (q : x = y) :
  ((ap f q) · (p y))%_eq = ((p x) · q)%_eq.
Proof.
  exact (naturality p q · lwhisker _ (ap_id q))%_eq.
Defined.

Definition ap_homotopic_to_identity {A : Type} {f : A → A} (p : ∏ x, f x = x) {x y : A} (q : x = y)
  : (ap f q) = ((p x) · q · (p y)⁻¹)%_eq.
Proof.
  exact ((Eq.codiv (naturality p q · lwhisker _ (ap_id q))⁻¹%_eq)⁻¹%_eq).
Defined.

Definition naturality_from_identity {A : Type} {f : A → A} (p : ∏ x, x = f x) {x y : A} (q : x = y) :
  ((p x) · (ap f q))%_eq =  (q · (p y))%_eq.
Proof.
  exact ((naturality (f := id A) p q)⁻¹ · rwhisker (ap_id q) _)%_eq.
Defined.

Definition apd_natural {A : Type} {B : A → Type} {f g : ∏ x, B x}
  (p : ∏ x, f x = g x) {x y : A} (q : x = y)
  : (apd f q · p y)%_eq = (ap (transport B q) (p x) · apd g q)%_eq.
Proof.
  elim q using eq_rect.
  clear x y q.
  intros x.
  exact (Eq.unit _ · (ap_id _)⁻¹ · Eq.counit _)%_eq.
Defined.

Definition apd_homotopic {A : Type} {B : A → Type} {f g : ∏ x, B x}
  (p : ∏ x, f x = g x) {x y : A} (q : x = y)
  : apd f q = (ap (transport B q) (p x) · apd g q · (p y)⁻¹)%_eq.
Proof.
  exact ((Eq.codiv (apd_natural p q)⁻¹%_eq)⁻¹%_eq).
Defined.

Definition square_whisker_left {A : Type} {a b c d e : A} {u : a = b} {v : b = d}
  {s : a = c} {t : c = d} (h : (u · v)%_eq = (s · t)%_eq) (r : e = a) :
  ((r · u) · v)%_eq = ((r · s) · t)%_eq :=
  ((Eq.assoc r u v)⁻¹ · lwhisker r h · Eq.assoc r s t)%_eq.

Definition square_whisker_right {A : Type} {a b c d e : A} {u : a = b} {v : b = d}
  {s : a = c} {t : c = d} (h : (u · v)%_eq = (s · t)%_eq) (r : d = e) :
  (u · (v · r))%_eq = (s · (t · r))%_eq :=
  (Eq.assoc u v r · rwhisker h r · (Eq.assoc s t r)⁻¹)%_eq.

Definition square_whisker_both {A : Type} {a b c d e f : A} {u : a = b} {v : b = d}
  {s : a = c} {t : c = d} (h : (u · v)%_eq = (s · t)%_eq) (r : e = a) (q : d = f) :
  ((r · u) · (v · q))%_eq = ((r · s) · (t · q))%_eq := square_whisker_right (square_whisker_left h r) q.

Definition unit_loop {A : Type} {x : A} (p : x = x) (q : p = refl x) :
  (Eq.unit p · q)%_eq = ap (λ t ↦ (refl x · t)%_eq) q.
Proof.
  revert p q. apply (eq_cod_based_rect (refl x)). exact (refl _).
Defined.

Definition counit_loop {A : Type} {x : A} (p : x = x) (q : p = refl x) :
  ((Eq.counit p)⁻¹ · q)%_eq = ap (λ t ↦ (t · refl x)%_eq) q.
Proof.
  revert p q. apply (eq_cod_based_rect (refl x)). exact (refl _).
Defined.

Definition happly_concat {A} {B:A→Type} {f f' f'' : ∏ x, B x}
  (h:f=f') (h':f'=f'') (x:A)
: happly (h · h')%_eq x = (happly h x · happly h' x)%_eq.
Proof.
  revert h' x.
  elim h using eq_rect.
  clear f f' h.
  intros x0 h' x.
  revert x.
  elim h' using eq_rect.
  clear x0 f'' h'.
  intros x0 x.
  exact (refl _).
Defined.

Definition happly_inverse {A} {B:A→Type} {f g : ∏ x, B x} (h:f=g) (x:A)
  : happly (h⁻¹%_eq) x = (happly h x)⁻¹%_eq.
Proof.
  revert x. elim h using eq_rect. clear f g h. intros x0 x. exact (refl _).
Defined.

(* The constructor case here allows a motive in the maximum of independent
   universes. Giving that maximum a fresh name in eq_rect changes the exported context. *)
Definition happly_precompose {A B C} (f : A → B) {g g' : ∏ x:B, C x} (p : g = g') a
: happly (ap (fun h : ∏ x:B, C x => (λ x ↦ h (f x))) p) a = happly p (f a).
Proof.
  revert g g' p a. intros lhs rhs [x] a. clear lhs rhs. exact (refl _).
Defined.

Definition happly_postcompose {A B C} (f : ∏ x, B x → C) {g g' : ∏ x:A, B x} (p : g = g') a
: happly (ap (fun h : ∏ x:A, B x => λ x ↦ f x (h x)) p) a = ap (f a) (happly p a).
Proof.
  revert a. elim p using eq_rect. clear g g' p. intros x a. exact (refl _).
Defined.
