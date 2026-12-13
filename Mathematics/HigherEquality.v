(** * Whiskering, interchange and coherence *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Basics/PathGroupoids.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export Transport.

Definition horizontal_rinv {A : Type} {x y : A} (p q : x = y) (r : p = q) :
  (horizontal_eq_composition r (ap Eq.inv r) · Eq.rinv q)%_eq = Eq.rinv p.
Proof.
  elim r using eq_rect.
  clear p q r.
  intros t.
  elim t using eq_rect.
  clear x y t.
  intros x.
  exact (refl _).
Defined.

Definition horizontal_linv {A : Type} {x y : A} (p q : x = y) (r : p = q) :
  (horizontal_eq_composition (ap Eq.inv r) r · Eq.linv q)%_eq = Eq.linv p.
Proof.
  elim r using eq_rect.
  clear p q r.
  intros t.
  elim t using eq_rect.
  clear x y t.
  intros x.
  exact (refl _).
Defined.

Definition horizontal_emap_rinv {A B : Type} (f : A → B) {x y : A} (p : x = y) (q : f x = f y) (r : ap f p = q) :
  (ap_right_difference f p p · (horizontal_eq_composition r (ap Eq.inv r) · Eq.rinv q))%_eq = ap (ap f) (Eq.rinv p).
Proof.
  revert q r.
  apply (eq_dom_rect (ap f p)).
  elim p using eq_rect.
  clear x y p.
  intros x.
  exact (refl _).
Defined.

Definition horizontal_emap_linv {A B : Type} (f : A → B) {x y : A} (p : x = y) (q : f x = f y) (r : ap f p = q) :
  (ap_left_difference f p p · (horizontal_eq_composition (ap Eq.inv r) r · Eq.linv q))%_eq = ap (ap f) (Eq.linv p).
Proof.
  revert q r.
  apply (eq_dom_rect (ap f p)).
  elim p using eq_rect.
  clear x y p.
  intros x.
  exact (refl _).
Defined.

Definition rwhisker_refl {A : Type} {x y : A} {p q : x = y} (h : p = q) :
  ((((Eq.counit p)⁻¹))⁻¹ · rwhisker h (refl _) · ((Eq.counit q)⁻¹))%_eq = h.
Proof.
  revert q h.
  apply (eq_dom_rect p).
  elim p using eq_rect.
  clear x y p.
  intros x.
  exact (refl _).
Defined.

Definition lwhisker_refl {A : Type} {x y : A} {p q : x = y} (h : p = q) :
  ((Eq.unit p) ⁻¹ · lwhisker (refl _) h · Eq.unit q)%_eq = h.
Proof.
  revert q h.
  apply (eq_dom_rect p).
  elim p using eq_rect.
  clear x y p.
  intros x.
  exact (refl _).
Defined.

Definition whisker_refl_right {A : Type} {x : A} (h : refl x = refl x) : rwhisker h (refl x) = h.
Proof.
  exact (((Eq.counit _)⁻¹ · Eq.unit _)⁻¹ · rwhisker_refl h)%_eq.
Defined.

Definition whisker_refl_left {A : Type} {x : A} (h : refl x = refl x) : lwhisker (refl x) h = h.
Proof.
  exact (((Eq.counit _)⁻¹ · Eq.unit _)⁻¹ · lwhisker_refl h)%_eq.
Defined.

Definition horizontal_cancel_left {A : Type} {x y z : A} {p p' : x = y} {q q' : y = z}
  (a : p = p') (r s : q = q') : horizontal_eq_composition a r = horizontal_eq_composition a s → r = s.
Proof.
  revert r s.
  elim a using eq_rect.
  clear p p' a.
  intros p r s.
  revert z q q' r s.
  elim p using eq_rect.
  clear x y p.
  intros x.
  intros z q q' r s h.
  exact ((lwhisker_refl r)⁻¹ · ap (λ v ↦ ((Eq.unit q)⁻¹ · v · Eq.unit q')%_eq) h · lwhisker_refl s)%_eq.
Defined.

Definition horizontal_cancel_right {A : Type} {x y z : A} {p p' : x = y} {q q' : y = z}
  (a b : p = p') (s : q = q') : horizontal_eq_composition a s = horizontal_eq_composition b s → a = b.
Proof.
  elim s using eq_rect.
  clear q q' s.
  intros q.
  revert x p p' a b.
  elim q using eq_rect.
  clear y z q.
  intros z.
  intros x p p' a b h.
  assert (k : ∏ v : p = p', horizontal_eq_composition v (refl (refl z)) = rwhisker v (refl z)).
  { intro v.
  revert a b h.
  elim v using eq_rect.
  clear p p' v.
  intros x0 a b h.
  exact (refl _). }
  pose (t := ((k a)⁻¹ · h · k b)%_eq).
  exact ((rwhisker_refl a)⁻¹ · ap (λ v ↦ ((Eq.counit p)⁻¹⁻¹ · v · (Eq.counit p')⁻¹)%_eq) t · rwhisker_refl b)%_eq.
Defined.

Definition lwhisker_cancel_inverse {A} {x y z : A} (p : x = y)
           {q q' : y = z} (r : q = q')
: (((Eq.assoc p⁻¹%_eq p q · ap (λ t ↦ (t · q)%_eq) (Eq.linv p) · Eq.unit q)%_eq)⁻¹ · lwhisker p⁻¹%_eq (lwhisker p r) · (Eq.assoc p⁻¹%_eq p q' · ap (λ t ↦ (t · q')%_eq) (Eq.linv p) · Eq.unit q')%_eq)%_eq
  = r.
Proof.
  revert q' r.
  apply (eq_dom_rect q).
  revert q.
  elim p using eq_rect.
  clear x y p.
  intros x q.
  elim q using eq_rect.
  clear x z q.
  intros x.
  exact (refl _).
Defined.

Definition lwhisker_cancel {A} {x y z : A} (p : y = x)
           {q q' : y = z} (r : q = q')
: ((cancel_inverse_left p q)⁻¹ · lwhisker p (lwhisker p⁻¹%_eq r) · cancel_inverse_left p q')%_eq
  = r.
Proof.
  revert q' r.
  apply (eq_dom_rect q).
  revert q.
  elim p using eq_rect.
  clear y x p.
  intros x q.
  elim q using eq_rect.
  clear x z q.
  intros x.
  exact (refl _).
Defined.

Definition rwhisker_cancel {A} {x y z : A} {p p' : x = y}
           (r : p = p') (q : y = z)
: ((cancel_inverse_right p q)⁻¹ · rwhisker (rwhisker r q) q⁻¹%_eq · cancel_inverse_right p' q)%_eq
  = r.
Proof.
  revert p' r.
  apply (eq_dom_rect p).
  revert q.
  elim p using eq_rect.
  clear x y p.
  intros x q.
  elim q using eq_rect.
  clear x z q.
  intros x.
  exact (refl _).
Defined.

Definition rwhisker_cancel_inverse {A} {x y z : A} {p p' : x = y}
           (r : p = p') (q : z = y)
: ((cancel_inverse_then_right p q)⁻¹ · rwhisker (rwhisker r q⁻¹%_eq) q · cancel_inverse_then_right p' q)%_eq
  = r.
Proof.
  revert p' r.
  apply (eq_dom_rect p).
  revert q.
  elim p using eq_rect.
  clear x y p.
  intros x q.
  elim q using eq_rect.
  clear z x q.
  intros x.
  exact (refl _).
Defined.

Definition assoc_natural_left {A} {w x y z : A}
  {p p' : w = x} (h : p = p') (q : x = y) (r : y = z)
  : (rwhisker h (q · r)%_eq · Eq.assoc p' q r)%_eq
    = (Eq.assoc p q r · rwhisker (rwhisker h q) r)%_eq.
Proof.
  revert p' h.
  apply (eq_dom_rect p).
  revert q r.
  elim p using eq_rect.
  clear w x p.
  intros x q r.
  revert r.
  elim q using eq_rect.
  clear x y q.
  intros x r.
  elim r using eq_rect.
  clear x z r.
  intros x.
  exact (refl _).
Defined.

Definition assoc_natural_middle {A} {w x y z : A}
  (p : w = x) {q q' : x = y} (h : q = q') (r : y = z)
  : (lwhisker p (rwhisker h r) · Eq.assoc p q' r)%_eq
    = (Eq.assoc p q r · rwhisker (lwhisker p h) r)%_eq.
Proof.
  revert q' h.
  apply (eq_dom_rect q).
  revert q r.
  elim p using eq_rect.
  clear w x p.
  intros x q r.
  revert r.
  elim q using eq_rect.
  clear x y q.
  intros x r.
  elim r using eq_rect.
  clear x z r.
  intros x.
  exact (refl _).
Defined.

Definition assoc_natural_right {A} {w x y z : A}
  (p : w = x) (q : x = y) {r r' : y = z} (h : r = r')
  : (lwhisker p (lwhisker q h) · Eq.assoc p q r')%_eq
    = (Eq.assoc p q r · lwhisker (p · q)%_eq h)%_eq.
Proof.
  revert r' h.
  apply (eq_dom_rect r).
  revert q r.
  elim p using eq_rect.
  clear w x p.
  intros x q r.
  revert r.
  elim q using eq_rect.
  clear x y q.
  intros x r.
  elim r using eq_rect.
  clear x z r.
  intros x.
  exact (refl _).
Defined.

Definition interchange {A : Type} {x y z : A} {p q r : x = y} {s t u : y = z}
  (a : p = q) (b : q = r) (c : s = t) (d : t = u) :
  ((a · b) ·₂ (c · d))%_eq = ((a ·₂ c) · (b ·₂ d))%_eq.
Proof.
  revert b c d.
  elim a using eq_rect.
  clear p q a.
  intros x0 b c d.
  revert c d.
  elim b using eq_rect.
  clear x0 r b.
  intros x0 c d.
  revert d.
  elim c using eq_rect.
  clear s t c.
  intros x1 d.
  elim d using eq_rect.
  clear x1 u d.
  intros x1.
  exact (refl _).
Defined.

Definition concat_whisker {A} {x y z : A} (p p' : x = y) (q q' : y = z) (a : p = p') (b : q = q') :
  ((rwhisker a q) · (lwhisker p' b))%_eq = ((lwhisker p b) · (rwhisker a q'))%_eq.
Proof.
  revert b.
  elim a using eq_rect.
  clear p p' a.
  intros x0 b.
  elim b using eq_rect.
  clear q q' b.
  intros x1.
  exact (refl _).
Defined.

Definition pentagon {A : Type} {v w x y z : A} (p : v = w) (q : w = x) (r : x = y) (s : y = z)
  : (lwhisker p (Eq.assoc q r s)
      · Eq.assoc p (q · r)%_eq s
      · rwhisker (Eq.assoc p q r) s)%_eq
  = (Eq.assoc p q (r · s)%_eq · Eq.assoc (p · q)%_eq r s)%_eq.
Proof.
  revert q r s.
  elim p using eq_rect.
  clear v w p.
  intros x0 q r s.
  revert r s.
  elim q using eq_rect.
  clear x0 x q.
  intros x r s.
  revert s.
  elim r using eq_rect.
  clear x y r.
  intros x s.
  elim s using eq_rect.
  clear x z s.
  intros x.
  exact (refl _).
Defined.

Definition triangle {A : Type} {x y z : A} (p : x = y) (q : y = z)
  : (Eq.assoc p (refl _) q · rwhisker (((Eq.counit p)⁻¹%_eq)) q)%_eq
  = lwhisker p (Eq.unit q).
Proof.
  revert q.
  elim p using eq_rect.
  clear x y p.
  intros x q.
  elim q using eq_rect.
  clear x z q.
  intros x.
  exact (refl _).
Defined.

Definition eckmann_hilton {A : Type} {x:A} (p q : (refl _) = (refl _) :> (x = x)) : (p · q)%_eq = (q · p)%_eq.
Proof.
  exact ((rwhisker_refl p ·₂ lwhisker_refl q)⁻¹
  · (((Eq.counit _)⁻¹%_eq) ·₂ ((Eq.counit _)⁻¹%_eq))
  · (Eq.unit _ ·₂ Eq.unit _)
  · (concat_whisker _ _ _ _ p q)
  · (Eq.unit _ ·₂ Eq.unit _)⁻¹
  · (((Eq.counit _)⁻¹%_eq) ·₂ ((Eq.counit _)⁻¹%_eq))⁻¹
  · (lwhisker_refl q ·₂ rwhisker_refl p))%_eq.
Defined.

Definition ap_horizontal_composition {A B} (f:A→B) {x y z:A} {p p':x=y} {q q':y=z} (r:p=p') (s:q=q')
  : (ap (ap f)) (r ·₂ s)%_eq = (ap_concat f p q
                      · ((ap (ap f)) r ·₂ (ap (ap f)) s)
                      · (ap_concat f p' q')⁻¹)%_eq.
Proof.
  revert p' r.
  apply (eq_dom_rect p).
  revert q' s.
  apply (eq_dom_rect q).
  revert q.
  elim p using eq_rect.
  clear x y p.
  intros x q.
  elim q using eq_rect.
  clear x z q.
  intros x.
  exact (refl _).
Defined.

Definition apd_congruence {A : Type} {B : A → Type} {x y : A} {p q : x = y}
  (f : ∏ x, B x) (r : p = q)
  : apd f p = (transport_congruence B r (f x) · apd f q)%_eq.
Proof.
  elim r using eq_rect. clear p q r. intros x0. exact ((Eq.unit _)⁻¹%_eq).
Defined.

Definition apd_two_const {A B : Type} (f : A → B) {x y : A} {p q : x = y} (r : p = q) :
  apd_congruence f r = (lower_beta f p · horizontal_eq_composition (transport_constant_congruence r (f x)) (ap (ap f) r)
    · (Eq.assoc _ _ _)⁻¹ · lwhisker (transport_congruence (λ _ : A ↦ B) r (f x)) (lower_beta f q)⁻¹%_eq)%_eq.
Proof.
  elim r using eq_rect.
  clear p q r.
  intros p.
  elim p using eq_rect.
  clear x y p.
  intros x.
  exact (refl _).
Defined.

Definition apd_two_concat {A : Type} (B : A → Type) (f : ∏ x, B x) {x y : A}
  {p q s : x = y} (r : p = q) (t : q = s) :
  apd_congruence f (r · t)%_eq = (apd_congruence f r · lwhisker (transport_congruence B r (f x)) (apd_congruence f t)
    · Eq.assoc _ _ _ · rwhisker (ap_concat (λ v ↦ transport B v (f x)) r t)⁻¹%_eq (apd f s))%_eq.
Proof.
  revert s t.
  elim r using eq_rect.
  clear p q r.
  intros p.
  intros s t.
  elim t using eq_rect.
  clear p s t.
  intros p.
  elim p using eq_rect.
  clear x y p.
  intros x.
  exact (refl _).
Defined.

(* The constructor case here allows a motive in the maximum of independent
   universes. Giving that maximum a fresh name in eq_rect changes the exported context. *)
Definition ap_binary_congruence {A B C} (f : A → B → C) {x x' y y'}
  {p p' : x = x'} (r : p = p') {q q' : y = y'} (s : q = q')
  : ap_binary f p q = ap_binary f p' q'.
Proof.
  revert p p' r q q' s. intros lhs rhs [x0] q q' s. clear lhs rhs.
  revert q q' s. intros lhs rhs [x1]. clear lhs rhs.
  exact (refl _).
Defined.

Definition transport_change_inverse {A B : Type} (p q : A = B) (r : q = p) (z : A) :
  (ap (transport (λ T : Type ↦ T) q⁻¹%_eq) (ap (λ s ↦ transport (λ T : Type ↦ T) s z) r) ·
  ap (λ s ↦ transport (λ T : Type ↦ T) s (transport (λ T : Type ↦ T) p z)) (ap Eq.inv r) ·
  transport_unit (λ T : Type ↦ T) p z)%_eq = transport_unit (λ T : Type ↦ T) q z.
Proof.
  revert z.
  elim r using eq_rect.
  clear q p r.
  intros t z.
  revert z.
  elim t using eq_rect.
  clear A B t.
  intros x z.
  exact (refl _).
Defined.

Definition transport_change_forward {A B : Type} (p q : A = B) (r : q = p) (z : B) :
  (ap (transport (λ T : Type ↦ T) q) (ap (λ s ↦ transport (λ T : Type ↦ T) s⁻¹%_eq z) r) ·
  ap (λ s ↦ transport (λ T : Type ↦ T) s (transport (λ T : Type ↦ T) p⁻¹%_eq z)) r ·
  transport_counit (λ T : Type ↦ T) p z)%_eq = transport_counit (λ T : Type ↦ T) q z.
Proof.
  revert z.
  elim r using eq_rect.
  clear q p r.
  intros t z.
  revert z.
  elim t using eq_rect.
  clear A B t.
  intros x z.
  exact (refl _).
Defined.
