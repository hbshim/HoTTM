From HoTTM.Foundation Require Export DependentEquality.

Notation is_equiv := HalfAdjointEquivalence.
(* Notation "f ':' A '≃' B" := (@is_equiv A B f) (at level 70, no associativity). *)

Module Equiv.
Inductive Equiv (A B:Type) := {
  map :> A → B;
  inverse : B → A;
  unit : (id A) ∼ (inverse ∘ map);
  counit : (map ∘ inverse) ∼ (id B);
  right_coherence : ∏ (x:A), ap map (unit x) = (counit (map x))⁻¹%_eq
}.

Arguments map {A B} _.
Arguments inverse {A B} _.
Arguments unit {A B} _.
Arguments counit {A B} _.
Arguments right_coherence {A B} _.
End Equiv.
Export Equiv (Equiv(..), Equiv_rect, Equiv_rec, Equiv_ind, Equiv_sind).
Export (coercions) Equiv.

Notation "A '≃' B" := (Equiv A B): type_scope.

Definition equiv_left_coherence@{i j k | i <= k, j <= k}
  {A : Type@{i}} {B : Type@{j}} (e : Equiv@{i j k} A B)
  : ∏ (y:B), ap (Equiv.inverse e) (Equiv.counit e y) = (Equiv.unit e (Equiv.inverse e y))⁻¹%_eq :=
  (coherence_reciprocity (Equiv.unit e) (Equiv.counit e)).2 (Equiv.right_coherence e).

Definition idtoequiv@{u +} {A B: Type@{u}} : (A = B) → (A ≃ B).
Proof.
  intros p. elim p. intro A0.
  refine '{|
             Equiv.map := id A0;
             Equiv.inverse := id A0;
             Equiv.unit := (λ x ↦ (refl x));
             Equiv.counit := (λ x ↦ (refl x));
             Equiv.right_coherence := _
           |}.
  intros x0. cbv. exact (refl (refl x0)).
Defined.

(********************)
(* Univalence Axiom *)
(********************)

Axiom ua     : ∏ {A B:Type}, (A≃B) → (A=B).
Axiom ua_unit : ∏ {A B:Type}, (id (A=B)) ∼ ((@ua A B)∘(@idtoequiv A B)).
Axiom ua_counit : ∏ {A B:Type}, ((@idtoequiv A B) ∘ (@ua A B)) ∼ (id (A≃B)).
Axiom ua_right_coherence : ∏ {A B:Type} (p:A=B),
  ap idtoequiv (ua_unit p) = (ua_counit (idtoequiv p))⁻¹%_eq.

Definition univalence_equiv (A B:Type) : (A=B) ≃ (A≃B) :=
  {|
    Equiv.map       := @idtoequiv A B;
    Equiv.inverse    := @ua      A B;
    Equiv.unit   := @ua_unit  A B;
    Equiv.counit := @ua_counit  A B;
    Equiv.right_coherence   := @ua_right_coherence  A B
  |}.

Definition equiv_induction_by_eq (A B:Type) (C:(A≃B)→Type) :=
  (λ H e ↦ (@transport (A≃B) C (idtoequiv (ua e)) e (ua_counit e) (H (ua e)))):
    (∏ (p:A=B), C (idtoequiv p)) → ∏ (e:A≃B), (C e).

Include HoTTM.Infra.Tactics.pathelim.
Include HoTTM.Infra.Tactics.sig_eq_elim.

Definition id_equiv (A:Type): (A≃A).
Proof.
  construct.
  - exact (id A).
  - exact (id A).
  - exact (λ x ↦ (refl x)).
  - exact (λ x ↦ (refl x)).
  - exact (λ x ↦ ap_id (refl x)).
Defined.

Definition ua_id_equiv (A:Type) :=
  (ua_unit (refl A))⁻¹%_eq : (ua (id_equiv A)) = (refl A).

Theorem equiv_sigma_isequiv (A B:Type):
  (∑ (f:A→B), is_equiv f) ≃ (Equiv A B).
Proof.
  construct.
  - intros H. elim H. intros f h.
    pose (ϵ := HalfAdjointEquivalence.counit f h).
    pose (c := HalfAdjointEquivalence.right_coherence f h).
    exact {| Equiv.map := f; Equiv.inverse := HalfAdjointEquivalence.inverse f h; Equiv.unit := RightCoherence.unit ϵ c;
             Equiv.counit := ϵ; Equiv.right_coherence := RightCoherence.witness ϵ c |}.
  - intros e. elim e. intros f g η ϵ c.
    exact (f, {| HalfAdjointEquivalence.inverse := g; HalfAdjointEquivalence.counit := ϵ;
                 HalfAdjointEquivalence.right_coherence := {| RightCoherence.unit := η; RightCoherence.witness := c |} |}).
  - intros H. elim H. intros f h. elim h. intros g ϵ c.
    elim c. intros η coherence. exact (refl _).
  - intros e. elim e. intros f g η ϵ c. exact (refl _).
  - intros H. elim H. intros f h. elim h. intros g ϵ c.
    elim c. intros η coherence. exact (refl _).
Defined.

Definition quasi_invertible_map_to_equiv {A B : Type} (m : QuasiInvertibleMap A B) : A ≃ B :=
  equiv_sigma_isequiv A B (QuasiInvertibleMap.map m, quasi_inverse_to_half_adjoint (QuasiInvertibleMap.map m) (quasi_invertible_map_quasi_inverse m)).

Ltac2 Notation "equiv_from_qinv" := apply quasi_invertible_map_to_equiv.

Definition equiv_to_quasi_invertible_map {A B : Type} (e : A ≃ B) : QuasiInvertibleMap A B :=
  {| QuasiInvertibleMap.map := Equiv.map e; QuasiInvertibleMap.inverse := Equiv.inverse e;
     QuasiInvertibleMap.unit := Equiv.unit e; QuasiInvertibleMap.counit := Equiv.counit e |}.

(* Separate a quasi-invertible map into its function and inverse data. *)
Definition sigma_quasi_inverse_iff_equiv {A B : Type} : (∑ f : A → B, QuasiInverse f) ↔ (A ≃ B) :=
  (λ s ↦ quasi_invertible_map_to_equiv (sigma_to_quasi_invertible_map s),
   λ e ↦ quasi_invertible_map_to_sigma (equiv_to_quasi_invertible_map e)).

Definition equiv_compose@{i j k h | i <= h, j <= h, k <= h} {A : Type@{i}} {B : Type@{j}} {C : Type@{k}}
  (e : Equiv@{i j h} A B) (d : Equiv@{j k h} B C) : Equiv@{i k h} A C.
Proof.
  refine '{| Equiv.map := Equiv.map d ∘ Equiv.map e; Equiv.inverse := Equiv.inverse e ∘ Equiv.inverse d;
    Equiv.unit := λ x ↦ (Equiv.unit e x · ap (Equiv.inverse e) (Equiv.unit d (e x)))%_eq;
    Equiv.counit := λ z ↦ (ap (Equiv.map d) (Equiv.counit e (Equiv.inverse d z)) · Equiv.counit d z)%_eq;
    Equiv.right_coherence := _ |}.
  intro x. pose (u := Equiv.unit d (e x)).
  pose (v := Equiv.counit e (Equiv.inverse d (d (e x)))).
  pose (n := naturality (f := id B) (g := Equiv.map e ∘ Equiv.inverse e)
    (λ y ↦ (Equiv.counit e y)⁻¹%_eq) u).
  assert (h : ap (Equiv.map e) (Equiv.unit e x · ap (Equiv.inverse e) u)%_eq = (u · v⁻¹)%_eq).
  { exact (ap_concat (Equiv.map e) _ _ ·
           horizontal_eq_composition (Equiv.right_coherence e x) (ap_compose (Equiv.inverse e) (Equiv.map e) u)⁻¹%_eq ·
           n⁻¹ · rwhisker (ap_id u) v⁻¹%_eq)%_eq. }
  exact (ap_compose (Equiv.map e) (Equiv.map d) _ · ap (ap (Equiv.map d)) h · ap_concat (Equiv.map d) u v⁻¹%_eq ·
    horizontal_eq_composition (Equiv.right_coherence d (e x)) (ap_inv (Equiv.map d) v) ·
    (invconcat_to_concatinv (ap (Equiv.map d) v) (Equiv.counit d (d (e x))))⁻¹)%_eq.
Defined.

Definition equiv_inverse@{i j k | i <= k, j <= k}
  {A : Type@{i}} {B : Type@{j}} (e : Equiv@{i j k} A B) : Equiv@{j i k} B A :=
  {| Equiv.map := Equiv.inverse e; Equiv.inverse := Equiv.map e; Equiv.unit := λ y ↦ (Equiv.counit e y)⁻¹%_eq;
     Equiv.counit := λ x ↦ (Equiv.unit e x)⁻¹%_eq;
     Equiv.right_coherence := λ y ↦ (ap_inv (Equiv.inverse e) (Equiv.counit e y) ·
                       ap Eq.inv (equiv_left_coherence e y))%_eq |}.

Definition equiv_injective {A B : Type} (e : A ≃ B) {x y : A} (p : e x = e y) : x = y :=
  (Equiv.unit e x · ap (Equiv.inverse e) p · (Equiv.unit e y)⁻¹)%_eq.

Declare Scope equiv_scope.
Delimit Scope equiv_scope with equiv.
Bind Scope equiv_scope with Equiv.
Notation "E '⁻¹'" := (equiv_inverse E%_equiv) : equiv_scope.
Notation "g '∘' f" := (equiv_compose f%_equiv g%_equiv) : equiv_scope.

(* The explicit map computes as ap, including on open equivalences. *)
Definition equiv_ap_equiv@{i j k | i <= k, j <= k} {A : Type@{i}} {B : Type@{j}} (e : Equiv@{i j k} A B) (x y : A) : Equiv@{i j k} (x = y) (e x = e y).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := ap (Equiv.map e); QuasiInvertibleMap.inverse := equiv_injective e; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intro p.
    elim p using eq_rect. clear p x. intro x.
    unfold equiv_injective.
    exact ((Eq.rinv _)⁻¹ · rwhisker (Eq.counit _) _)%_eq.
  - intro p. unfold equiv_injective.
    pose (u := Equiv.unit e x). pose (v := Equiv.unit e y).
    pose (a := Equiv.counit e (e x)). pose (b := Equiv.counit e (e y)).
    pose (f := Equiv.map e). pose (g := Equiv.inverse e).
    pose (n := naturality (f := f ∘ g) (g := id B) (Equiv.counit e) p).
    pose (m := (n · lwhisker a (ap_id p))%_eq).
    refine '((ap_concat f _ _ · horizontal_eq_composition (ap_concat f _ _) (ap_inv f v) ·
           horizontal_eq_composition (horizontal_eq_composition (Equiv.right_coherence e x) (ap_compose g f p)⁻¹%_eq)
                     (ap Eq.inv (Equiv.right_coherence e y) · Eq.invol b)%_eq ·
           (Eq.assoc _ _ _)⁻¹ · lwhisker a⁻¹%_eq m · _)%_eq).
    simplify_concat. exact (refl _).
Defined.

Definition equiv_ap@{i j k u | i <= k, j <= k, k < u}
  {A : Type@{i}} {B : Type@{j}} (e : A ≃ B) (x y : A) :
  (x = y) = (e x = e y) :> Type@{k} :=
  ua@{k k u} (equiv_ap_equiv@{i j k} e x y).

Definition eq_translation {A : Type} {a b c d : A} (l : a = b) (r : c = d) :
  (a = c) = (b = d).
Proof.
  elim l. intro x.
  elim r. intro y.
  refl (x = y).
Defined.

(* Changing endpoints within a fiber of equivalences keeps the construction in
   the carrier universe. Cubical eliminators use it at this smaller level. *)
Definition eq_translation_equiv@{u |} {A : Type@{u}} {a b c d : A}
  (l : a = b) (r : c = d) : (a = c) ≃ (b = d) :=
  transport (λ b ↦ (a = c) ≃ (b = d)) l
    (transport (λ d ↦ (a = c) ≃ (a = d)) r (id_equiv (a = c))).

Definition eq_inversion_equiv {A} (a b : A) : (a=b) ≃ (b=a) :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := Eq.inv; QuasiInvertibleMap.inverse := Eq.inv;
                      QuasiInvertibleMap.unit := λ p ↦ (Eq.invol p)⁻¹%_eq; QuasiInvertibleMap.counit := Eq.invol |}.

Definition eq_inversion {A : Type} (a b : A) : (a = b) = (b = a) :=
  ua (eq_inversion_equiv a b).

(* Equivalences of lifts adapted from Coq-HoTT, theories/Cubical/DPath.v
   (Copyright (c) 2012, the HoTT development team, BSD-2-Clause). *)
Definition lift_const_equiv {A B : Type} {a b : A} {p : a = b} {x y : B} :
  (x = y) ≃ Sig.lift (λ _ ↦ B) p x y.
Proof.
  refine '{| Equiv.map := Sig.lift_const; Equiv.inverse := Sig.lift_const_inv;
             Equiv.unit := _; Equiv.counit := _; Equiv.right_coherence := _ |}.
  - elim p. intros z r. refl r.
  - elim p. intros z r. refl r.
  - elim p. intros z r. refl (refl r).
Defined.

Definition lift_eq_left_equiv {A : Type} {x1 x2 y : A} (p : x1 = x2) (q : x1 = y) r
  : (p⁻¹ · q)%_eq = r ≃ Sig.lift (fun x => x = y) p q r.
Proof.
  revert q r.
  elim p using eq_rect. intros x q r.
  exact (eq_translation_equiv (Eq.unit q) (refl _)).
Defined.

Definition lift_eq_right_equiv {A : Type} {x y1 y2 : A} (p : y1 = y2) (q : x = y1) r
  : (q · p)%_eq = r ≃ Sig.lift (fun y => x = y) p q r.
Proof.
  revert q r.
  elim p using eq_rect. intros x0 q r.
  exact (eq_translation_equiv ((Eq.counit q)⁻¹%_eq) (refl _)).
Defined.

Definition lift_loop_equiv {A : Type} {x1 x2 : A} (p : x1 = x2) (q : x1 = x1) r
  : ((p⁻¹ · q) · p)%_eq = r ≃ Sig.lift (fun x : A => x = x) p q r.
Proof.
  revert q r.
  elim p using eq_rect. intros x q r.
  exact (eq_translation_equiv ((Eq.counit _)⁻¹ · Eq.unit _)%_eq (refl _)).
Defined.

Definition lift_eq_map_left_equiv {A B} {f : A → B} {x1 x2 : A} {y : B} (p : x1 = x2)
  (q : f x1 = y) r : ((ap f p)⁻¹ · q)%_eq = r ≃ Sig.lift (fun x => f x = y) p q r.
Proof.
  revert q r.
  elim p using eq_rect. intros x q r.
  exact (eq_translation_equiv (Eq.unit q) (refl _)).
Defined.

Definition lift_eq_map_right_equiv {A B} {g : A → B} {y1 y2 : A} {x : B} (p : y1 = y2)
  (q : x = g y1) r : (q · ap g p)%_eq = r ≃ Sig.lift (fun y : A => x = g y) p q r.
Proof.
  revert q r.
  elim p using eq_rect. intros x0 q r.
  exact (eq_translation_equiv ((Eq.counit q)⁻¹%_eq) (refl _)).
Defined.

Definition lift_eq_composite_id_equiv {A B} {f : A → B} {g : B → A} {x1 x2 : A}
  (p : x1 = x2) (q : g (f x1) = x1) r
  : (((ap g (ap f p))⁻¹ · q) · p)%_eq = r ≃ Sig.lift (fun x : A => g (f x) = x) p q r.
Proof.
  revert q r.
  elim p using eq_rect. intros x q r.
  exact (eq_translation_equiv ((Eq.counit _)⁻¹ · Eq.unit _)%_eq (refl _)).
Defined.

Definition lift_eq_maps_equiv {A B} {f g : A → B} {x1 x2 : A} (p : x1 = x2)
  (q : f x1 = g x1) r
  : (((ap f p)⁻¹ · q) · ap g p)%_eq = r ≃ Sig.lift (fun x : A => f x = g x) p q r.
Proof.
  revert q r.
  elim p using eq_rect. intros x q r.
  exact (eq_translation_equiv ((Eq.counit _)⁻¹ · Eq.unit _)%_eq (refl _)).
Defined.

Definition lift_eq_id_composite_equiv {A B} {f : A → B} {g : B → A} {x1 x2 : A}
  (p : x1 = x2) (q : x1 = g (f x1)) r
  : ((p⁻¹ · q) · ap g (ap f p))%_eq = r ≃ Sig.lift (fun x : A => x = g (f x)) p q r.
Proof.
  revert q r.
  elim p using eq_rect. intros x q r.
  exact (eq_translation_equiv ((Eq.counit _)⁻¹ · Eq.unit _)%_eq (refl _)).
Defined.

Definition lift_eq_sections_equiv {A B} (f g : forall a : A, B a)
  {x1 x2 : A} (p : x1 = x2) (q : f x1 = g x1) (r : f x2 = g x2)
  : (((apd f p)⁻¹ · ap (transport B p) q) · apd g p)%_eq = r
    ≃ Sig.lift (fun x : A => f x = g x) p q r.
Proof.
  revert q r.
  elim p using eq_rect. intros x q r.
  exact (eq_translation_equiv ((Eq.counit _)⁻¹ · Eq.unit _ · ap_id q)%_eq (refl _)).
Defined.

Definition lift_reindex_eq_equiv {A B} (f : A → B) (P : B → Type) {x y : A}
  {p : x = y} {q : f x = f y} (r : ap f p = q) {u : P (f x)} {v : P (f y)}
  : Sig.lift (fun x => P (f x)) p u v ≃ Sig.lift P q u v.
Proof.
  revert q r.
  apply (eq_dom_rect (ap f p)).
  revert u v.
  elim p using eq_rect. clear p x. intros x u v.
  exact (id_equiv _).
Defined.

Definition lift_reindex_equiv {A B} (f : A → B) (P : B → Type) {x y : A}
  (p : x = y) {u : P (f x)} {v : P (f y)}
  : Sig.lift (fun x => P (f x)) p u v ≃ Sig.lift P (ap f p) u v
  := lift_reindex_eq_equiv f P (refl (ap f p)).

Definition apd_reindex_eq {A B : Type} (f : A → B) (P : B → Type)
  {x y : A} {p : x = y} {q : f x = f y} (r : ap f p = q) (g : forall b:B, P b)
  : apd (fun x => g (f x)) p = Equiv.inverse (lift_reindex_eq_equiv f P r) (apd g q).
Proof.
  revert q r.
  apply (eq_dom_rect (ap f p)).
  elim p using eq_rect. clear p x. intro x.
  exact (refl _).
Defined.

Definition apd_reindex {A B : Type} (f : A → B) (P : B → Type)
  {x y : A} (p : x = y) (g : forall b:B, P b)
  : apd (fun x => g (f x)) p = Equiv.inverse (lift_reindex_equiv f P p) (apd g (ap f p))
  := apd_reindex_eq f P (refl (ap f p)) g.

Definition apd_reindex_eq_inv {A B : Type} (f : A → B) (P : B → Type)
  {x y : A} {p : x = y} {q : f x = f y} (r : ap f p = q) (g : forall b:B, P b)
  : apd g q = (lift_reindex_eq_equiv f P r) (apd (fun x => g (f x)) p).
Proof.
  revert q r.
  apply (eq_dom_rect (ap f p)).
  elim p using eq_rect. clear p x. intro x.
  exact (refl _).
Defined.

Definition apd_reindex_inv {A B : Type} (f : A → B) (P : B → Type)
  {x y : A} {p : x = y} (g : forall b:B, P b)
  : apd g (ap f p) = (lift_reindex_equiv f P p) (apd (fun x => g (f x)) p)
  := apd_reindex_eq_inv f P (refl (ap f p)) g.

Definition equiv_eliminate@{s ; i j k m | i <= k, j <= k}
  {A : Type@{i}} {B : Type@{j}} (e : Equiv@{i j k} A B)
  (P : B → Type@{s ; m}) (d : ∏ a, P (e a)) (b : B) : P b :=
  match Equiv.counit e b in eq x y return P x → P y with
  | refl x => λ v ↦ v
  end (d (Equiv.inverse e b)).

Definition equiv_rect@{i j k m | i <= k, j <= k} := @equiv_eliminate@{Type ; i j k m}.
Arguments equiv_rect {A B} e P d b.

Definition equiv_rect_beta {A B : Type} (e : A ≃ B) (P : B → Type)
  (d : ∏ a, P (e a)) (x : A) : equiv_rect e P d (e x) = d x.
Proof.
  pose (p := (Equiv.unit e x)⁻¹%_eq).
  assert (c : ap (Equiv.map e) p = Equiv.counit e (e x)).
  { exact (ap_inv (Equiv.map e) (Equiv.unit e x) · ap Eq.inv (Equiv.right_coherence e x) · Eq.invol _)%_eq. }
  exact (ap (λ r ↦ transport P r (d (Equiv.inverse e (e x)))) c⁻¹%_eq ·
    (transport_compose P (Equiv.map e) p _)⁻¹ · apd d p)%_eq.
Defined.

Definition equiv_based_rect {A : Type} (a : A) {X : A → Type}
  (e : ∏ b : A, (a = b) ≃ X b) (P : ∏ b, X b → Type) (d : P a (e a (refl a))) :
  ∏ b x, P b x := λ b ↦ equiv_rect (e b) (P b) (eq_dom_rect a (λ b p ↦ P b (e b p)) d b).

Theorem equiv_postcompose {A B:Type} (X:Type) (e:A≃B):
  (X → A) ≃ (X → B).
Proof.
  equiv_from_qinv.
  refine '(quasi_invertible_map_of_quasi_inverse (λ f ↦ e ∘ f) _).
  pathelim e. intros p. elim p. intros A0.
  exact {| QuasiInverse.inverse := id (X→A0);
           QuasiInverse.unit := (λ f ↦ refl f);
           QuasiInverse.counit := (λ f ↦ refl f) |}.
Defined.

(********************)
(* SIGMA Identities equivalence *)
(********************)

(* An equivalence in each fiber induces an equivalence of total spaces. *)
Definition sigma_fiber_equiv {A : Type} {P Q : A → Type} (e : ∏ x, P x ≃ Q x) :
  (∑ x : A, P x) ≃ (∑ x : A, Q x).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ s ↦ (s.1, Equiv.map (e s.1) s.2);
             QuasiInvertibleMap.inverse := λ s ↦ (s.1, Equiv.inverse (e s.1) s.2);
             QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intro s. elim s using Sig.Sig_rect. intros x u. exact (ap (Sig.pair x) (Equiv.unit (e x) u)).
  - intro s. elim s using Sig.Sig_rect. intros x v. exact (ap (Sig.pair x) (Equiv.counit (e x) v)).
Defined.

Section SigmaIdentity.

  Context {A:Type} {B:A→Type}.

  Theorem sigma_eta (s: ∑(x:A),B x): s = ((s.1), (s.2)).
    (* Direct Sigma elimination has its own computation on an open s.
       On a pair, both this rule and Sig.base_change at reflexivity reduce to refl. *)
    elim s. intros a u.
    refl (a,u).
  Defined.

  Theorem sigma_eq_equiv (w w' : ∑ x : A, B x) :
    (w = w') ≃ (∑ p : w.1 = w'.1, Sig.lift B p w.2 w'.2).
  Proof.
    exact (equiv_compose (quasi_invertible_map_to_equiv (Lift.decomposition (equality_functor (@Sig.pr1 A B)) w w'))
      (sigma_fiber_equiv (λ p ↦ quasi_invertible_map_to_equiv (ProjectionLift.compare B w w' p)))).
  Defined.

  Definition sigma_eq_type (w w' : ∑ x : A, B x) :
    (w = w') = (∑ p : w.1 = w'.1, Sig.lift B p w.2 w'.2) :=
    ua (sigma_eq_equiv w w').

End SigmaIdentity.

Definition lift_sigma_equiv {A : Type} {B : A → Type}
  {C : Sig.Sig _ B → Type} {x1 x2 : A} {p : x1 = x2}
  (y1 : ∑ y : B x1, C (x1, y)) (y2 : ∑ y : B x2, C (x2, y))
  : (∑ n : Sig.lift B p y1.1 y2.1, Sig.lift C (Sig.eq_of_lift p n) y1.2 y2.2)
     ≃ Sig.lift (λ x ↦ ∑ y : B x, C (x, y)) p y1 y2.
Proof.
  revert y1 y2.
  elim p using eq_rect. intros x y1 y2.
  elim y1 using Sig.Sig_rect. clear y1. intros y1 c1.
  elim y2 using Sig.Sig_rect. clear y2. intros y2 c2.
  refine '(equiv_compose (sigma_fiber_equiv _) (equiv_inverse (sigma_eq_equiv _ _))).
  cbn.
  intro q.
  revert c1 c2.
  elim q using eq_rect. intros x0 c1 c2.
  exact (id_equiv _).
Defined.

Module Fiber.
  Export BaseChange.Fiber.

  Definition eq_equiv {A B : Type} {f : A → B} {y : B} (u v : Fiber f y) :
    (u = v) ≃ (∑ q : point u = point v, (ap f q · eq v)%_eq = eq u) :=
    quasi_invertible_map_to_equiv (FiberSquare.fixed f y u v).
End Fiber.

Theorem equiv_sigma_contractible {A:Type} {B:A→ContractibleType}:
  (∑ (x:A), B x) ≃ A.
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := Sig.pr1; QuasiInvertibleMap.inverse := λ x ↦ (x, ContractibleType.center (B x));
             QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros s. elim s. intros x y.
    exact (ap (λ z ↦ (x, z)) ((ContractibleType.contraction (B x) y)⁻¹%_eq)).
  - intros x. exact (refl x).
Defined.

Theorem equiv_contr_fib_section_endo {A:Type} {B:A→ContractibleType}:
  (A → (∑ (x:A), B x)) ≃ (A→ A).
Proof.
  exact (equiv_postcompose A (@equiv_sigma_contractible A B)).
Defined.

Section ContractibleFibers.
Local Open Scope eq_scope.

Definition transport_image_refl {X Y : Type} (f : X → Y) {x y : X} (p : x=y) :
  transport (λ z ↦ f x = f z) p (refl (f x)) = ap f p.
Proof. destruct p. exact (refl _). Defined.

Definition contractible_equiv_fiber@{u +} {A B:Type@{u}} (e:A≃B) (y:B):
  is_contractible (∑ (x:A), y = e x).
Proof.
  refine '(Sig.pair (Equiv.inverse e y,(Equiv.counit e y)⁻¹) _).
  intros [x p]. elim p using eq_cod_rect.
  refine '(Eq.inv (Sig.eq_of_lift (Equiv.unit e x) _)).
  exact (transport_image_refl (Equiv.map e) (Equiv.unit e x) · Equiv.right_coherence e x).
Defined.

Definition contractible_fiber {A B : Type} (e : A ≃ B) (y : B) : is_contractible (∑ x : A, e x = y).
Proof.
  refine '(Sig.pair (Equiv.inverse e y,Equiv.counit e y) _).
  intros [x p]. elim p using eq_dom_rect.
  refine '(Eq.inv (Sig.eq_of_lift (Equiv.unit e x) _)).
  (* Changing the source of an equality acts by inverse composition. *)
  pose (move := λ (a b : A) (q : a=b) ↦
    (match q in eq a b return transport (λ z ↦ e z = e a) q (refl (e a)) = (ap (Equiv.map e) q)⁻¹
      with refl z => refl _ end)).
  exact (move _ _ (Equiv.unit e x) · ap Eq.inv (Equiv.right_coherence e x) · Eq.invol (Equiv.counit e (e x))).
Defined.

End ContractibleFibers.


Theorem funext_weak@{i j k c +} {A:Type@{i}} {B:A→ContractibleType@{j}}:
  is_contractible@{k} (∏ (x:A), B x).
Proof.
  (* Sections are a retract of the fiber of postcomposition over id. *)
  pose (C := (∑ (s:A → (∑ (x:A), B x)), id A = (λ x ↦ (s x).1)) : Type@{c}).
  pose (H := contractible_equiv_fiber (@equiv_contr_fib_section_endo A B) (id A)
    : is_contractible@{c} C).
  pose (pack := (λ (f:∏ (x:A), B x) ↦
    ((λ x ↦ (x, f x)), refl (id A))) : (∏ (x:A), B x) → C).
  pose (unpack := (λ (s:C) x ↦
    @transport A (λ x ↦ B x) (s.1 x).1 x ((happly s.2 x)⁻¹%_eq) (s.1 x).2)
    : C → (∏ (x:A), B x)).
  refine '(unpack H.1, _).
  intros f.
  (* Only the path between the sections is opaque here. Expanding that
     contraction in extensionality registration normalizes the half-adjoint
     data for postcomposition. The centre and the general fibre computation
     remain transparent. *)
  refine '(eq_rect@{c k} C (λ s t _ ↦ @eq@{k} _ (unpack s) (unpack t))
           (λ s ↦ refl (unpack s)) H.1 (pack f) _).
  abstract (exact (H.2 (pack f))).
Defined.

Local Definition based_equalities_are_contractible {A:Type} (x:A) : ContractibleType.
Proof.
  refine '{| ContractibleType.carrier := ∑ (y:A), x = y; ContractibleType.center := (x, refl x); ContractibleType.contraction := _ |}.
  intros s. elim s. intros y p.
  revert y p. apply (eq_dom_rect x). exact (refl _).
Defined.

Local Theorem eq_of_homotopy {A:Type} {B:A→Type} {f g: ∏ (x:A), B x}: (f ∼ g) → (f = g).
Proof.
  intros h.
  pose (H := @funext_weak A (λ x ↦ based_equalities_are_contractible (f x))).
  exact (ap (λ (s:∏ (x:A), ∑ (y:B x), f x = y) x ↦ (s x).1)
    ((H.2 (λ x ↦ (f x, refl (f x))))⁻¹ · H.2 (λ x ↦ (g x, h x)))%_eq).
Defined.

Section FunctionExtensionality.
  Context {A : Type} {B : A → Type} (f : ∏ x : A, B x).

  Local Definition based_section := ∏ x : A, ∑ (y : B x), f x = y.
  Local Definition reflexive_section : based_section := λ x ↦ (f x, refl (f x)).
  Local Definition project_section (s : based_section) : ∏ x : A, B x :=
    λ x ↦ (s x).1.

  Local Lemma happly_project_section (s : based_section)
    (p : reflexive_section = s) :
    happly (ap project_section p) = (λ x ↦ (s x).2).
  Proof.
    revert s p. apply (eq_dom_rect reflexive_section).
    exact (refl _).
  Defined.

  Local Theorem happly_path_from_homotopy {g : ∏ x : A, B x} (h : f ∼ g) :
    happly (eq_of_homotopy h) = h.
  Proof.
    pose (H := @funext_weak A (λ x ↦ based_equalities_are_contractible (f x))).
    pose (s := (λ x ↦ (g x, h x)) : based_section).
    exact (happly_project_section s ((H.2 reflexive_section)⁻¹ · H.2 s)%_eq).
  Defined.

  Local Theorem path_from_happly {g : ∏ x : A, B x} (p : f = g) :
    eq_of_homotopy (happly p) = p.
  Proof.
    revert g p. apply (eq_dom_rect f).
    pose (H := @funext_weak A (λ x ↦ based_equalities_are_contractible (f x))).
    exact (ap (ap project_section) (Eq.linv (H.2 reflexive_section))).
  Defined.
End FunctionExtensionality.

(* Keep the original adjoint equivalence in the direction of evaluation.
   Inverting it once preserves the chosen unit, counit and coherence. *)
Local Definition happly_equivalence {A : Type} {B : A → Type} (f g : ∏ x, B x) : (f = g) ≃ (f ∼ g) :=
  quasi_invertible_map_to_equiv
    {| QuasiInvertibleMap.map := happly; QuasiInvertibleMap.inverse := eq_of_homotopy;
       QuasiInvertibleMap.unit := λ p ↦ (path_from_happly f p)⁻¹%_eq; QuasiInvertibleMap.counit := happly_path_from_homotopy f |}.

Definition funext_equiv@{i j k h | i <= k, j <= k, k < h}
  {A : Type@{i}} {B : A → Type@{j}} (f g : ∏ x, B x) : (f ∼ g) ≃ (@eq@{k} _ f g) :=
  equiv_inverse@{k k k} (happly_equivalence@{i j k h} f g).

Definition funext@{i j k h | i <= k, j <= k, k < h}
  {A : Type@{i}} {B : A → Type@{j}} (f g : ∏ x, B x) : (f ∼ g) = (@eq@{k} _ f g) :> Type@{k} :=
  ua@{k k h} (funext_equiv@{i j k h} f g).

Section FunctionExtensionalityLaws.
  Context {A : Type} {B : A → Type} (f : ∏ x : A, B x) {g : ∏ x : A, B x}.

  Definition happly_funext (h : f ∼ g) : happly (funext_equiv f g h) = h :=
    happly_path_from_homotopy f h.

  Definition funext_happly (p : f = g) : funext_equiv f g (happly p) = p :=
    path_from_happly f p.
End FunctionExtensionalityLaws.

Definition lift_forall_equiv {A : Type} {B : A → Type} {C : Sig.Sig _ B → Type}
  {a1 a2 : A} {p : a1 = a2} {f : forall x, C (a1, x)} {g : forall x, C (a2, x)}
  : (forall (x : B a1) (y : B a2) (q : Sig.lift B p x y),
    Sig.lift C (Sig.eq_of_lift p q) (f x) (g y))
     ≃ Sig.lift (fun a => forall x, C (a, x)) p f g.
Proof.
  revert f g.
  elim p using eq_rect. intros a f g.
  apply equiv_inverse.
  apply (equiv_compose (happly_equivalence f g)).
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := _; QuasiInvertibleMap.inverse := _; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros h x y q. change (x = y) in q.
    elim q using eq_dom_rect. exact (h x).
  - exact (λ k x ↦ k x x (refl x)).
  - intro h. exact (refl _).
  - intro k. refine '(funext_equiv _ _ _). intro x.
    refine '(funext_equiv _ _ _). intro y.
    refine '(funext_equiv _ _ _). intro q. change (x = y) in q.
    elim q using eq_dom_rect. refl (k x x (refl x)).
Defined.

(* In the next two equivalences the path between functions may live above
   the level used for pointwise paths. Invert evaluation at those levels. *)
Definition lift_arrow_equiv {A : Type} {B C : A → Type}
  {a1 a2 : A} {p : a1 = a2} {f : B a1 → C a1} {g : B a2 → C a2}
  : (forall x, Sig.lift C p (f x) (g (transport B p x)))
     ≃ Sig.lift (fun x => B x → C x) p f g.
Proof.
  revert f g.
  elim p using eq_rect. intros x f g.
  exact (equiv_inverse (happly_equivalence _ _)).
Defined.

Definition lift_forall_domain_equiv {D : Type} {A : Type} {B : D → A → Type}
  {t1 t2 : D} {d : t1 = t2} {f : forall x, B t1 x} {g : forall x, B t2 x}
  : (forall x, Sig.lift (fun t => B t x) d (f x) (g x))
    ≃ Sig.lift (fun t => forall x, B t x) d f g.
Proof.
  revert f g.
  elim d using eq_rect. intros x f g.
  exact (equiv_inverse (happly_equivalence _ _)).
Defined.

(* The chosen contraction is itself the center of the space of contractions.
   The construction of propositional truncation uses this before bundled logic. *)
Definition contractible_contractions {A : Type} (c : is_contractible A) : ContractibleType.
Proof.
  refine '{| ContractibleType.carrier := is_contractible A; ContractibleType.center := c; ContractibleType.contraction := _ |}.
  intro d. apply (Equiv.inverse (sigma_eq_equiv c d)). refine '(c.2 d.1, _).
  refine '(funext_equiv _ _ _). intro y.
  pose (k := @equality_in_contractible_type (Build_ContractibleType A c.1 c.2) d.1 y).
  exact ((ContractibleType.contraction k _)⁻¹ · ContractibleType.contraction k _)%_eq.
Defined.

Section SplitDuality.
  Context {A B : Type}.

  Lemma split_mono_roundtrip (m : SplitMono A B) :
    split_epi_to_mono (split_mono_to_epi m) = m.
  Proof.
    elim m using SplitMono.SplitMono_rect. intros f g eta.
    exact (ap (Build_SplitMono A B f g) (funext_equiv _ _ (λ a ↦ Eq.invol (eta a)))).
  Defined.

  Lemma split_epi_roundtrip (e : SplitEpi B A) :
    split_mono_to_epi (split_epi_to_mono e) = e.
  Proof.
    elim e using SplitEpi.SplitEpi_rect. intros g f eps.
    exact (ap (Build_SplitEpi B A g f) (funext_equiv _ _ (λ a ↦ Eq.invol (eps a)))).
  Defined.

  Definition split_mono_epi_equiv : SplitMono A B ≃ SplitEpi B A :=
    quasi_invertible_map_to_equiv
      {| QuasiInvertibleMap.map := split_mono_to_epi; QuasiInvertibleMap.inverse := split_epi_to_mono;
         QuasiInvertibleMap.unit := λ m ↦ (split_mono_roundtrip m)⁻¹%_eq;
         QuasiInvertibleMap.counit := split_epi_roundtrip |}.
End SplitDuality.

Definition sigma_fiber_eq@{a p q t s h | a <= t, p <= t, q <= t, t < s, s < h}
  {A : Type@{a}} {P : A → Type@{p}} {Q : A → Type@{q}} (e : ∏ x, Equiv@{p q t} (P x) (Q x)) :
  @eq@{s} Type@{t} (Sig.Sig@{t} A P) (Sig.Sig@{t} A Q) :=
  @ap@{s} (A → Type@{t}) Type@{t} (Sig.Sig@{t} A) P Q
    (@funext_equiv@{a s s h} A (λ _ ↦ Type@{t}) P Q (λ x ↦ ua@{t q s} (e x))).

Definition prod_eq@{a b c d t s | a <= t, b <= t, c <= t, d <= t, t < s}
  {A : Type@{a}} {B : Type@{b}} {C : Type@{c}} {D : Type@{d}}
  (e : Equiv@{a c t} A C) (d : Equiv@{b d t} B D) :
  @eq@{s} Type@{t} (Sig.Sig@{t} A (λ _ ↦ B)) (Sig.Sig@{t} C (λ _ ↦ D)) :=
  (ap@{s} (λ X : Type@{t} ↦ Sig.Sig@{t} X (λ _ ↦ B)) (ua@{t c s} e) ·
   ap@{s} (λ Y : Type@{t} ↦ Sig.Sig@{t} C (λ _ ↦ Y)) (ua@{t d s} d))%_eq.

Local Open Scope eq_scope.
Module QuiverPresentation.

Definition same_endpoints {A B C : Type} (e : B ≃ C) (d c : B → A) (d' c' : C → A)
  (left : ∏ t, d t = d' (e t)) (right : ∏ t, c t = c' (e t)) :
  Quiver.make A B d c = Quiver.make A C d' c'.
Proof.
  revert d c d' c' left right. pathelim e. intros p. elim p using eq_rect.
  intros X d c d' c' l r.
  exact (ap (λ v ↦ Quiver.make A X v c) (funext_equiv d d' l) ·
         ap (Quiver.make A X d') (funext_equiv c c' r)).
Defined.


Section Presentations.
  Universes o h. Constraint o <= h.
  Definition equivalence : IndexedQuiver@{o h} ≃ Quiver@{o h}.
  Proof.
    equiv_from_qinv. refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
      total_quiver@{o h h} index_quiver@{o h h} _ _).
    - intros [A R]. refine '(ap (@IndexedQuiver.Build_IndexedQuiver@{o h} A) _).
      apply (funext_equiv _ _). intro a.
      apply (funext_equiv _ _). intro b.
      exact (ua (quasi_invertible_map_to_equiv (index_total_hom (@IndexedQuiver.Build_IndexedQuiver A R) a b))).
    - intros [A E d c]. exact (same_endpoints
        (quasi_invertible_map_to_equiv (total_index_arrow (@Quiver.make A E d c))) d c _ _ (λ t ↦ refl (d t)) (λ t ↦ refl (c t)))⁻¹.
  Defined.
End Presentations.

End QuiverPresentation.

Definition transport_undo {A : Type} (P : A → Type) {x y : A} (p : x=y) (v : P y) :
  transport P p (transport P p⁻¹ v) = v.
Proof. revert v. destruct p as [x]. intro v. exact (refl v). Defined.

Definition reindex_total {X Y : Type} (e : X ≃ Y) (P : Y → Type) :
  (∑ x : X, P (e x)) ≃ (∑ y : Y, P y).
Proof.
  equiv_from_qinv. refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
    (λ s : ∑ x : X, P (e x) ↦ (e s.1,s.2))
    (λ t : ∑ y : Y, P y ↦ (Equiv.inverse e t.1, transport P (Equiv.counit e t.1)⁻¹ t.2)) _ _).
  - intros [x s]. refine '(Sig.eq_of_lift (Equiv.unit e x) _).
    exact (transport_compose P (Equiv.map e) (Equiv.unit e x) s ·
           ap (λ p ↦ transport P p s) (Equiv.right_coherence e x)).
  - intros [y t]. exact (Sig.eq_of_lift (Equiv.counit e y) (transport_undo P (Equiv.counit e y) t)).
Defined.

Definition functor_laws {C D : Category} (m : QuiverMorphism C D) :=
  (∏ x : C, QuiverMorphism.hom m (Category.identity C x) = Category.identity D (QuiverMorphism.obj m x)) ×
  (∏ (x y z : C) (g : IndexedQuiver.hom C y z) (f : IndexedQuiver.hom C x y),
    QuiverMorphism.hom m (Category.compose C g f) = Category.compose D (QuiverMorphism.hom m g) (QuiverMorphism.hom m f)).
Definition functor_data (C D : Category) : Functor C D ≃ (∑ m : QuiverMorphism C D, functor_laws m).
Proof.
  equiv_from_qinv. refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
    (λ f : Functor C D ↦ (Functor.quiver_morphism f,(Functor.identity f,@Functor.compose C D f)))
    (λ q : ∑ m : QuiverMorphism C D, functor_laws m ↦ @Functor.Build_Functor C D q.1 q.2.1 q.2.2) _ _).
  - intros [m i c]. exact (refl _).
  - intros [m [i c]]. exact (refl _).
Defined.
