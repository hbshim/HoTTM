(** * Transport in families and dependent congruence *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Basics/PathGroupoids.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Export PathAlgebra.

Definition transport_concat {A : Type} (B : A → Type) {x y z : A}
  (p : x = y) (q : y = z) (b : B x) :
  transport B (p · q)%_eq b = transport B q (transport B p b).
Proof.
  revert z q b. elim p using eq_rect. intros x' z' q.
  elim q using eq_rect. intros y' b. exact (refl b).
Defined.

Definition transport_counit {A : Type} (B : A → Type) {x y : A} (p : x = y) (b : B y) :
  transport B p (transport B p⁻¹%_eq b) = b.
Proof.
  revert b. elim p using eq_rect. intros x' b. exact (refl b).
Defined.

Definition transport_unit {A : Type} (B : A → Type) {x y : A} (p : x = y) (b : B x) :
  transport B p⁻¹%_eq (transport B p b) = b.
Proof.
  revert b. elim p using eq_rect. intros x' b. exact (refl b).
Defined.

Definition transport_assoc {A : Type} (P : A → Type)
  {x y z w : A} (p : x = y) (q : y = z) (r : z = w)
  (u : P x)
  : (ap (λ e ↦ (transport P e u)) (Eq.assoc p q r)
    · (transport_concat P (p · q)%_eq r u) · ap (transport P r) (transport_concat P p q u))%_eq
  = ((transport_concat P p (q · r)%_eq u) · (transport_concat P q r ((transport P p u))))%_eq.
Proof.
  revert q r u.
  elim p using eq_rect.
  clear x y p.
  intros x q r u.
  revert r u.
  elim q using eq_rect.
  clear x z q.
  intros x r u.
  revert u.
  elim r using eq_rect.
  clear x w r.
  intros x u.
  exact (refl _).
Defined.

Definition transport_triangle {A} (P : A → Type) {x y:A} (p:x=y) (z:P x)
  : transport_counit P p (transport P p z)
  = ap (transport P p) (transport_unit P p z).
Proof.
  revert z. elim p using eq_rect. clear x y p. intros x z. exact (refl _).
Defined.

Definition transport_inverse_triangle {A} (P : A → Type) {x y : A} (p : x = y) (z : P y)
  : transport_unit P p (transport P p⁻¹%_eq z)
    = ap (transport P p⁻¹%_eq) (transport_counit P p z).
Proof.
  revert z. elim p using eq_rect. clear x y p. intros x z. exact (refl _).
Defined.

Definition transport_move_beta {A : Type} (P : A → Type) {x y : A} (p : x = y) (u : P x) (v : P y)
  (e : transport P p u = v) :
  (ap (transport P p) (Equiv.inverse (transport_eq_equiv P p u v) e) · transport_counit P p v)%_eq = e.
Proof.
  revert v e.
  revert u.
  elim p using eq_rect.
  clear x y p.
  intros x u.
  apply (eq_dom_rect u).
  exact (refl _).
Defined.

Definition transport_unit_refl {A} (P : A → Type) {x y : A}
           (p : x = y) (u : P x)
  : (λ P p u v ↦ Equiv.inverse (transport_eq_equiv P p u v)) P p u ((transport P p u)) (refl _) = (transport_unit P p u)⁻¹%_eq.
Proof.
  revert u. elim p using eq_rect. clear x y p. intros x u. exact (refl _).
Defined.

Definition based_induction_transport {A : Type} (P : A → Type) {x y : A} (p : x = y) (u : P x) :
  eq_dom_rect x (λ z _ ↦ P z) u y p = transport P p u.
Proof.
  revert u. elim p using eq_rect. clear x y p. intros x u. exact (refl _).
Defined.

Definition ending_induction_transport {A : Type} (P : A → Type) {x y : A} (p : x = y) (u : P y) :
  eq_cod_based_rect y (λ z _ ↦ P z) u x p = transport P p⁻¹%_eq u.
Proof.
  revert u. elim p using eq_rect. clear x y p. intros x u. exact (refl _).
Defined.

(* The constructor case here allows a motive in the maximum of independent
   universes. Giving that maximum a fresh name in eq_rect changes the exported context. *)
Definition transport_section_value {A : Type} (B : A → Type) (C : ∏ a:A, B a → Type)
  {x1 x2 : A} (p : x1 = x2) (y : B x1) (z : C x1 y)
  : C x2 ((transport B p y)).
Proof.
  revert x1 x2 p y z. intros lhs rhs [x] y z. clear lhs rhs. exact z.
Defined.

Definition transport_two_sections {A : Type} (B C : A → Type) (D : ∏ a:A, B a → C a → Type)
  {x1 x2 : A} (p : x1 = x2) (y : B x1) (z : C x1) (w : D x1 y z)
  : D x2 (transport B p y) (transport C p z).
Proof.
  revert x1 x2 p y z w. intros lhs rhs [x] y z w. clear lhs rhs. exact w.
Defined.

Definition transport_over_lift {A : Type} (B : A → Type) (C : ∏ a : A, B a → Type)
  {a1 a2 : A} (pA : a1 = a2)
  {b1 : B a1} {b2 : B a2} (pB : transport B pA b1 = b2)
  (c1 : C a1 b1)
  : C a2 b2.
Proof.
  exact (transport (C a2) pB (transport_section_value B C pA b1 c1)).
Defined.

Definition ap_binary {A B C} (f : A → B → C) {x x' y y'} (p : x = x') (q : y = y')
  : f x y = f x' y'.
Proof.
  exact (ap (λ a ↦ f a y) p · ap (f x') q)%_eq.
Defined.

Definition ap_binary_inv {A B C} (f : A → B → C) {x x' y y'} (p : x = x') (q : y = y')
  : ap_binary f p⁻¹%_eq q⁻¹%_eq = (ap_binary f p q)⁻¹%_eq.
Proof.
  revert x x' p q. intros lhs rhs [x] q. clear lhs rhs.
  revert y y' q. intros lhs rhs [x0]. clear lhs rhs.
  exact (refl _).
Defined.

Definition ap_binary_concat {A B C} (f : A → B → C) {x x' x'' y y' y''}
  (p : x = x') (p' : x' = x'') (q : y = y') (q' : y' = y'')
  : ap_binary f (p · p')%_eq (q · q')%_eq = (ap_binary f p q · ap_binary f p' q')%_eq.
Proof.
  revert x x' p p' q q'. intros lhs rhs [x] p' q q'. clear lhs rhs.
  revert x x'' p' q q'. intros lhs rhs [x] q q'. clear lhs rhs.
  revert y y' q q'. intros lhs rhs [x0] q'. clear lhs rhs.
  revert x0 y'' q'. intros lhs rhs [x0]. clear lhs rhs.
  exact (refl _).
Defined.

Definition ap_binary_postcompose {A B C D} (f : A → B → C) (g : C → D) {x x' y y'}
  (p : x = x') (q : y = y')
  : ap_binary (λ x y ↦ g (f x y)) p q = ap g (ap_binary f p q).
Proof.
  revert x x' p q. intros lhs rhs [x] q. clear lhs rhs.
  revert y y' q. intros lhs rhs [x0]. clear lhs rhs.
  exact (refl _).
Defined.

Definition ap_binary_precompose {A B C D E} (f : A → B → C) (g : D → A) (h : E → B)
  {x x' y y'}
  (p : x = x') (q : y = y')
  : ap_binary (λ x y ↦ f (g x) (h y)) p q = ap_binary f (ap g p) (ap h q).
Proof.
  revert x x' p q. intros lhs rhs [x] q. clear lhs rhs.
  revert y y' q. intros lhs rhs [x0]. clear lhs rhs.
  exact (refl _).
Defined.

Definition ap_binary_by_partial_maps {A B C} (f : A → B → C) {x x' : A} {y y' : B} (p : x = x') (q : y = y')
  : ap_binary f p q = (ap (λ x ↦ f x y) p · ap (λ y ↦ f x' y) q)%_eq.
Proof.
  exact (refl _).
Defined.

Definition apply_dependent_pair {A : Type} {B : A → Type} {C : Type} (f : ∏ x, B x → C)
  {x x' : A} (p : x = x') {y : B x} {y' : B x'} (q : transport B p y = y') :
  f x y = f x' y'.
Proof.
  revert y' q.
  revert y.
  elim p using eq_rect.
  clear x x' p.
  intros x y.
  intros y' q.
  exact (ap (f _ ) q).
Defined.

Definition apply_dependent_base {A : Type} {B C : A → Type} (f : ∏ x, B x → C x)
  {x x' : A} (p : x = x') {y : B x} {y' : B x'} (q : transport B p y = y') :
  transport C p (f x y) = f x' y'.
Proof.
  revert y' q.
  revert y.
  elim p using eq_rect.
  clear x x' p.
  intros x y.
  intros y' q.
  exact (ap (f _) q).
Defined.

Definition apply_dependent_fibers {A : Type} {B : A → Type} {C : ∏ x, B x → Type} (f : ∏ x y, C x y)
  {x x' : A} (p : x = x') {y : B x} {y' : B x'} (q : transport B p y = y') :
  transport (C x') q (transport_section_value B C p y (f x y)) = f x' y'.
Proof.
  revert y' q.
  revert y.
  elim p using eq_rect.
  clear x x' p.
  intros x y.
  intros y' q.
  exact (apd (f _) q).
Defined.

Definition transport_binary {A B} (P : A → B → Type) {x1 x2 : A} {y1 y2 : B}
  (p : x1 = x2) (q : y1 = y2) (z : P x1 y1)
  : P x2 y2.
Proof.
  exact (transport (λ x ↦ P x y2) p (transport (P x1) q z)).
Defined.

Definition transport_binary_concat {A B} (P : A → B → Type) {x1 x2 x3 : A} {y1 y2 y3 : B}
  (p1 : x1 = x2) (p2 : x2 = x3) (q1 : y1 = y2) (q2 : y2 = y3) (z : P x1 y1)
  : transport_binary P (p1 · p2)%_eq (q1 · q2)%_eq z
    = transport_binary P p2 q2 (transport_binary P p1 q1 z).
Proof.
  revert x1 x2 p1 p2 q1 q2 z. intros lhs rhs [x] p2 q1 q2 z. clear lhs rhs.
  revert x x3 p2 q1 q2 z. intros lhs rhs [x] q1 q2 z. clear lhs rhs.
  revert y1 y2 q1 q2 z. intros lhs rhs [x0] q2 z. clear lhs rhs.
  revert x0 y3 q2 z. intros lhs rhs [x0] z. clear lhs rhs.
  exact (refl _).
Defined.

Definition transport_binary_reindex {A B A' B'} (P : A → B → Type) (f : A' → A) (g : B' → B)
  {x1 x2 : A'} {y1 y2 : B'} (p : x1 = x2) (q : y1 = y2) (z : P (f x1) (g y1))
  : transport_binary (λ x y ↦ P (f x) (g y)) p q z
   = transport_binary P (ap f p) (ap g q) z.
Proof.
  revert q z.
  elim p using eq_rect.
  clear x1 x2 p.
  intros x q z.
  revert z.
  elim q using eq_rect.
  clear y1 y2 q.
  intros x0 z.
  exact (refl _).
Defined.

Definition transport_binary_naturality {A B} {P Q : A → B → Type}
  {a1 a2 : A} {b1 b2 : B} (p : a1 = a2) (q : b1 = b2)
  (f : ∏ {a b}, P a b → Q a b) (x : P a1 b1)
  : f (transport_binary P p q x) = transport_binary Q p q (f x).
Proof.
  revert a1 a2 p q f x. intros lhs rhs [x0] q f x. clear lhs rhs.
  revert b1 b2 q f x. intros lhs rhs [x1] f x. clear lhs rhs.
  exact (refl _).
Defined.

Definition transport_congruence {A : Type} (P : A → Type) {x y : A} {p q : x = y}
  (r : p = q) (z : P x)
  : (transport P p z) = (transport P q z).
Proof.
  exact (ap (λ s ↦ transport P s z) r).
Defined.

Definition happly_transport_congruence {A : Type} (Q : A → Type) {x y : A} {p q : x = y}
  (r : p = q) (z : Q x)
  : transport_congruence Q r z = happly (ap (transport Q) r) z.
Proof.
  revert z. elim r using eq_rect. clear p q r. intros x0 z. exact (refl _).
Defined.

Definition transport_congruence_naturality {A : Type} (P : A → Type) {x y : A} {p q : x = y}
  {z w : P x} (r : p = q) (s : z = w)
  : (ap (transport P p) s  ·  transport_congruence P r w)%_eq
    = (transport_congruence P r z  ·  ap (transport P q) s)%_eq.
Proof.
  revert s.
  elim r using eq_rect.
  clear p q r.
  intros x0 s.
  exact ((Eq.counit _)⁻¹ · (Eq.unit _)⁻¹)%_eq.
Defined.

Definition transport_unit_coherence {A : Type} (P : A → Type) {a b : A} (p : a = b) (x : P a)
  : transport_concat P p (refl _) x = transport_congruence P (((Eq.counit p)⁻¹%_eq)) x.
Proof.
  revert x. elim p using eq_rect. clear a b p. intros x0 x. exact (refl _).
Defined.

Lemma ap_transport {A} {P Q : A → Type} {x y : A} (p : x = y) (f : ∏ x, P x → Q x) (z : P x) :
  f y (transport P p z) = (transport Q p (f x z)).
Proof.
  revert f z. elim p using eq_rect. clear x y p. intros x f z. exact (refl _).
Defined.

Lemma transport_section_naturality {A : Type}
      (B : A → Type) (C1 C2 : ∏ a : A, B a → Type)
      (f : ∏ a b, C1 a b → C2 a b)
      {x1 x2 : A} (p : x1 = x2) (y : B x1) (z : C1 x1 y)
: f x2 ((transport B p y)) (transport_section_value B C1 p y z)
  = transport_section_value B C2 p y (f x1 y z).
Proof.
  revert x1 x2 p y z. intros lhs rhs [x] y z. clear lhs rhs. exact (refl _).
Defined.

Lemma transport_two_sections_naturality {A : Type}
      (B C : A → Type) (D1 D2 : ∏ a, B a → C a → Type)
      (f : ∏ a b c, D1 a b c → D2 a b c)
      {x1 x2 : A} (p : x1 = x2) (y : B x1) (z : C x1) (w : D1 x1 y z)
: f x2 (transport B p y) (transport C p z) (transport_two_sections B C D1 p y z w)
  = transport_two_sections B C D2 p y z (f x1 y z w).
Proof.
  revert x1 x2 p y z w. intros lhs rhs [x] y z w. clear lhs rhs. exact (refl _).
Defined.

Lemma transport_naturality_inverse {X} (Y : X → Type) {x1 x2 : X} (p : x1 = x2)
      {y1 y2 : Y x2} (q : y1 = y2)
: ap (transport Y p) (ap (transport Y p⁻¹%_eq) q) =
  (transport_counit Y p y1 · q · (transport_counit Y p y2)⁻¹)%_eq.
Proof.
  revert y1 y2 q.
  elim p using eq_rect.
  clear x1 x2 p.
  intros x y1 y2 q.
  elim q using eq_rect.
  clear y1 y2 q.
  intros x0.
  exact (refl _).
Defined.

Definition transport_section_inverse {X} (P : X → Type) (f : ∏ x, P x)
      {x1 x2 : X} (p : x1 = x2)
: (ap (transport P p) (apd f p⁻¹%_eq) · apd f p)%_eq = transport_counit P p (f x2).
Proof.
  elim p using eq_rect. clear x1 x2 p. intros x. exact (refl _).
Defined.

Definition apd_concat {A} {P : A → Type} (f : ∏ x, P x)
           {x y z : A} (p : x = y) (q : y = z)
  : apd f (p · q)%_eq
    = (transport_concat P p q (f x) · ap (transport P q) (apd f p) · apd f q)%_eq.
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

Definition apd_inverse {A} {P : A → Type} (f : ∏ x, P x)
           {x y : A} (p : x = y)
  : apd f p⁻¹%_eq = (λ P p u v ↦ Equiv.map (inverse_transport_eq_equiv P p u v)) _ _ _ _ (apd f p)⁻¹%_eq.
Proof.
  elim p using eq_rect. clear x y p. intros x. exact (refl _).
Defined.

Definition transport_constant_congruence {A B : Type} {x1 x2 : A} {p q : x1 = x2}
  (r : p = q) (y : B)
  : transportconst p y = (transport_congruence (λ _ ↦ B) r y · transportconst q y)%_eq.
Proof.
  revert y. elim r using eq_rect. clear p q r. intros x y. exact ((Eq.unit _)⁻¹%_eq).
Defined.

Definition transport_constant_fiber {A : Type} (B : A → Type) (C : Type)
  {x1 x2 : A} (p : x1 = x2) (y : B x1) (z : C)
  : transport_section_value B (λ _ _ ↦ C) p y z = z.
Proof.
  revert x1 x2 p y z. intros lhs rhs [x] y z. clear lhs rhs. exact (refl _).
Defined.

Definition transport_d_constant_base {A B : Type} (C : A → B → Type) {x x' : A} (p : x = x') (b : B) (z : C x b) :
  transport_section_value (λ _ ↦ B) C p b z =
  transport (λ t ↦ C t (transport (λ _ : A ↦ B) p b)) p
    (transport (C x) (transportconst p b)⁻¹%_eq z).
Proof.
  revert x x' p b z. intros lhs rhs [x] b z. clear lhs rhs. exact (refl _).
Defined.

Definition transport_dd_constant {A : Type} (B : A → Type) (C : Type) {a a' : A} (p : a = a')
  (b : B a) (b' : B a') (q : transport B p b = b') (c : C) :
  transport_over_lift B (λ _ _ ↦ C) p q c = c.
Proof.
  revert b' q.
  revert b c.
  elim p using eq_rect.
  clear a a' p.
  intros x b c.
  apply (eq_dom_rect b).
  exact (refl _).
Defined.

Definition transport_d_reindex {A A' : Type} (B : A' → Type) (C : ∏ x : A', B x → Type) (f : A → A')
  {x y : A} (p : x = y) (b : B (f x)) (z : C (f x) b) :
  transport_section_value (λ x ↦ B (f x)) (λ x ↦ C (f x)) p b z =
  transport (C (f y)) (transport_compose B f p b)⁻¹%_eq (transport_section_value B C (ap f p) b z).
Proof.
  revert x y p b z. intros lhs rhs [x] b z. clear lhs rhs. exact (refl _).
Defined.

Definition transport_d_section {A : Type} (B : A → Type) (f : ∏ x, B x) (C : ∏ x, B x → Type)
  {x y : A} (p : x = y) (z : C x (f x)) :
  transport (C y) (apd f p) (transport_section_value B C p (f x) z) =
  transport (λ x ↦ C x (f x)) p z.
Proof.
  revert x y p z. intros lhs rhs [x] z. clear lhs rhs. exact (refl _).
Defined.

Definition transport_two_orders {A B : Type} (C : A → B → Type)
  {x x' : A} (p : x = x') {y y' : B} (q : y = y') (z : C x y) :
  transport (C x') q (transport (λ t ↦ C t y) p z) =
  transport (λ t ↦ C t y') p (transport (C x) q z).
Proof.
  revert y y' q z.
  elim p using eq_rect.
  clear x x' p.
  intros x y y' q z.
  revert z.
  elim q using eq_rect.
  clear y y' q.
  intros x0 z.
  exact (refl _).
Defined.

Definition apd_reindex {A B : Type} {P : B → Type} (g : A → B) (f : ∏ b, P b) {x y : A} (p : x = y) :
  apd (λ x ↦ f (g x)) p = (transport_compose P g p (f (g x)) · apd f (ap g p))%_eq.
Proof.
  elim p using eq_rect. clear x y p. intros x. exact (refl _).
Defined.

Definition apd_reindex_inv {A B : Type} {P : B → Type} (g : A → B) (f : ∏ b, P b) {x y : A} (p : x = y) :
  apd f (ap g p) = ((transport_compose P g p (f (g x)))⁻¹ · apd (λ x ↦ f (g x)) p)%_eq.
Proof.
  elim p using eq_rect. clear x y p. intros x. exact (refl _).
Defined.

Definition horizontal_ap {A B : Type} {u v w : B} (f : A → u = v) (g : A → v = w) {x y : A} (p : x = y) :
  horizontal_eq_composition (ap f p) (ap g p) = ap (λ t ↦ (f t · g t)%_eq) p.
Proof.
  elim p using eq_rect. clear x y p. intros x. exact (refl _).
Defined.

Definition ap_right_difference {A B : Type} (f : A → B) {a0 a1 a0' : A} (p : a0 = a1) (q : a0' = a1)
  : ap f (p · q⁻¹)%_eq = (ap f p · (ap f q)⁻¹)%_eq.
Proof.
  exact (ap_concat f p q⁻¹%_eq · ((refl _) ·₂ ap_inv f q))%_eq.
Defined.

Definition ap_left_difference {A B : Type} (f : A → B) {a0 a1 a1' : A} (p : a0 = a1) (q : a0 = a1')
  : ap f (p⁻¹ · q)%_eq = ((ap f p)⁻¹ · ap f q)%_eq.
Proof.
  exact (ap_concat f p⁻¹%_eq q · (ap_inv f p ·₂ (refl _)))%_eq.
Defined.

Lemma ap_counit {A B} (f : A → B) {a b : A} (p : a = b)
  : (ap_concat f p (refl _) · ((Eq.counit (ap f p))⁻¹))%_eq = ap (ap f) (((Eq.counit p)⁻¹%_eq)).
Proof.
  elim p using eq_rect. clear a b p. intros x. exact (refl _).
Defined.

Lemma ap_unit {A B} (f : A → B) {a b : A} (p : a = b)
  : (ap_concat f (refl _) p · Eq.unit (ap f p))%_eq = ap (ap f) (Eq.unit p).
Proof.
  elim p using eq_rect. clear a b p. intros x. exact (refl _).
Defined.

Lemma ap_right_inverse_law {A B} (f : A → B) {x y : A} (p : x = y)
  : (ap_right_difference f p p · Eq.rinv (ap f p))%_eq = ap (ap f) (Eq.rinv p).
Proof.
  elim p using eq_rect. clear x y p. intros x. exact (refl _).
Defined.

Lemma ap_left_inverse_law {A B} (f : A → B) {x y : A} (p : x = y)
  : (ap_left_difference f p p · Eq.linv (ap f p))%_eq
  = ap (ap f) (Eq.linv p).
Proof.
  elim p using eq_rect. clear x y p. intros x. exact (refl _).
Defined.
