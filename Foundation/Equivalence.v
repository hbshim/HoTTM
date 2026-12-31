From HoTTM.Foundation Require Export DependentEquality.

Notation is_equiv := HalfAdjointEquivalence.
(* Notation "f ':' A '≃' B" := (@is_equiv A B f) (at level 70, no associativity). *)

Module Equiv.
  Structure Equiv (A B : Type) :=
    map :> A → B;
    inverse : B → A;
    unit : (id A) ∼ (inverse ∘ map);
    counit : (map ∘ inverse) ∼ (id B);
    right_coherence : ∏ (x:A), ap map (unit x) = (counit (map x))⁻¹%_eq.
End Equiv.
Export Equiv (Equiv(..), Equiv_rect, Equiv_rec, Equiv_ind, Equiv_sind).
Export (coercions) Equiv.

Notation "A '≃' B" := (Equiv A B): type_scope.

Definition equiv_left_coherence
  {A : Type} {B : Type} (e : Equiv A B)
  : ∏ (y:B), ap (Equiv.inverse e) (Equiv.counit e y) = (Equiv.unit e (Equiv.inverse e y))⁻¹%_eq :=
  (coherence_reciprocity (Equiv.unit e) (Equiv.counit e)).2 (Equiv.right_coherence e).

(** @math [1.1.70] An equality of types acts as an equivalence. *)
Definition idtoequiv {A B: Type} : (A = B) → (A ≃ B).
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

(** @math [1.1.80] Univalence goes back. Keep the equivalence for calculation. *)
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

(** In a categorically univalent category the canonical map bundles
    with its half-adjoint equivalence data. *)
Definition object_eq_equiv_iso {C : Category} (u : categorically_univalent C) (x y : C) :
  (x = y) ≃ Isomorphism C x y := equiv_sigma_isequiv _ _ (@eq_to_iso C x y, u x y).

Definition quasi_invertible_map_to_equiv {A B : Type} (m : QuasiInvertibleMap A B) : A ≃ B :=
  equiv_sigma_isequiv A B (QuasiInvertibleMap.map m, quasi_inverse_to_half_adjoint (QuasiInvertibleMap.map m) (quasi_invertible_map_quasi_inverse m)).

Ltac2 Notation "equiv_from_qinv" := apply quasi_invertible_map_to_equiv.

Definition equiv_to_quasi_invertible_map {A B : Type} (e : A ≃ B) : QuasiInvertibleMap A B :=
  QuasiInvertibleMap.literal {| map := Equiv.map e; inverse := Equiv.inverse e;
     unit := Equiv.unit e; counit := Equiv.counit e |}.

(* Separate a quasi-invertible map into its function and inverse data. *)
Definition sigma_quasi_inverse_iff_equiv {A B : Type} : (∑ f : A → B, QuasiInverse f) ↔ (A ≃ B) :=
  (λ s ↦ quasi_invertible_map_to_equiv (sigma_to_quasi_invertible_map s),
   λ e ↦ quasi_invertible_map_to_sigma (equiv_to_quasi_invertible_map e)).

Definition equiv_compose {A : Type} {B : Type} {C : Type}
  (e : Equiv A B) (d : Equiv B C) : Equiv A C.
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

Definition equiv_inverse
  {A : Type} {B : Type} (e : Equiv A B) : Equiv B A :=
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
Definition equiv_ap_equiv {A : Type} {B : Type} (e : Equiv A B) (x y : A) : Equiv (x = y) (e x = e y).
Proof.
  equiv_from_qinv.
  refine 'QuasiInvertibleMap.literal {| map := ap (Equiv.map e); inverse := equiv_injective e; unit := _; counit := _ |}.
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

Definition equiv_ap
  {A : Type} {B : Type} (e : A ≃ B) (x y : A) :
  (x = y) = (e x = e y) :> Type :=
  ua (equiv_ap_equiv e x y).

Definition eq_translation {A : Type} {a b c d : A} (l : a = b) (r : c = d) :
  (a = c) = (b = d).
Proof.
  elim l. intro x.
  elim r. intro y.
  refl (x = y).
Defined.

(* Changing endpoints within a fiber of equivalences keeps the construction in
   the carrier universe. Cubical eliminators use it at this smaller level. *)
Definition eq_translation_equiv {A : Type} {a b c d : A}
  (l : a = b) (r : c = d) : (a = c) ≃ (b = d) :=
  transport (λ b ↦ (a = c) ≃ (b = d)) l
    (transport (λ d ↦ (a = c) ≃ (a = d)) r (id_equiv (a = c))).

Definition eq_inversion_equiv {A} (a b : A) : (a=b) ≃ (b=a) :=
  quasi_invertible_map_to_equiv QuasiInvertibleMap.literal {| map := Eq.inv; inverse := Eq.inv;
                      unit := λ p ↦ (Eq.invol p)⁻¹%_eq; counit := Eq.invol |}.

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
  refine 'QuasiInvertibleMap.literal {| map := λ s ↦ (s.1, Equiv.map (e s.1) s.2);
             inverse := λ s ↦ (s.1, Equiv.inverse (e s.1) s.2);
             unit := _; counit := _ |}.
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

  (** @math [1.1.40] Equality of pairs. A path downstairs and equality upstairs after transport. *)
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
  {C : Sig _ B → Type} {x1 x2 : A} {p : x1 = x2}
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
  Export PointwiseEquality.Fiber.

  Definition eq_equiv {A B : Type} {f : A → B} {y : B} (u v : Fiber f y) :
    (u = v) ≃ (∑ q : point u = point v, (ap f q · eq v)%_eq = eq u) :=
    quasi_invertible_map_to_equiv (FiberSquare.fixed f y u v).
End Fiber.

Definition fiber_as_sum {X Y : Type} (f : X → Y) (a : Y) :
  Fiber.Fiber f a ≃ (∑ x, f x = a).
Proof.
  equiv_from_qinv. refine '(@QuasiInvertibleMap.literal _ _
    {| map := (λ v ↦ (Fiber.point v,Fiber.eq v));
       inverse := (λ s ↦ @Fiber.literal _ _ f a {| point := s.1; eq := s.2 |});
       unit := _;
       counit := _ |}).
  - intros [x p]. exact (refl _).
  - intros [x p]. exact (refl _).
Defined.

Definition fiber_square_at_reflexivity {E A : Type} (f : E → A) {x y : E} (p : f x = f y) :
  FiberSquare.condition f p
    (@Fiber.literal E A f _ {| point := x; eq := refl _ |})
    (@Fiber.literal E A f _ {| point := y; eq := refl _ |})
  ≃ @lifted_equality E A f x y p :=
  equiv_compose (sigma_fiber_equiv (λ q ↦ eq_translation_equiv (Eq.counit (ap f q))⁻¹%_eq (Eq.unit p)))
    (equiv_inverse (fiber_as_sum (ap f) p)).

(** Coordinates of lifted diagrams. The displayed cube and its fibre
    are defined over the same six faces in EqualityAlgebra. *)

Module DisplayedCell.
  Export EqualityAlgebra.DisplayedCell.
  Section Cells.
    Context {C : Category} {I : Type} {V : I → C} (D : DisplayedComposition C V).
    Local Notation Hom := (QuiverH.Hom C).

    Section Cube.
      Context {a b c d e f g h : I}
        {i00 : Hom (V a) (V b)} {i10 : Hom (V c) (V d)} {i01 : Hom (V e) (V f)} {i11 : Hom (V g) (V h)}
        {j00 : Hom (V a) (V c)} {j10 : Hom (V b) (V d)} {j01 : Hom (V e) (V g)} {j11 : Hom (V f) (V h)}
        {k00 : Hom (V a) (V e)} {k10 : Hom (V b) (V f)} {k01 : Hom (V c) (V g)} {k11 : Hom (V d) (V h)}
        {ij0 : Cell.square C i00 j00 j10 i10} {ij1 : Cell.square C i01 j01 j11 i11}
        {ik0 : Cell.square C i00 k00 k10 i01} {ik1 : Cell.square C i10 k01 k11 i11}
        {jk0 : Cell.square C j00 k00 k01 j01} {jk1 : Cell.square C j10 k10 k11 j11}
        {I00 : @DisplayedComposition.hom _ _ _ D a b i00} {I10 : @DisplayedComposition.hom _ _ _ D c d i10}
        {I01 : @DisplayedComposition.hom _ _ _ D e f i01} {I11 : @DisplayedComposition.hom _ _ _ D g h i11}
        {J00 : @DisplayedComposition.hom _ _ _ D a c j00} {J10 : @DisplayedComposition.hom _ _ _ D b d j10}
        {J01 : @DisplayedComposition.hom _ _ _ D e g j01} {J11 : @DisplayedComposition.hom _ _ _ D f h j11}
        {K00 : @DisplayedComposition.hom _ _ _ D a e k00} {K10 : @DisplayedComposition.hom _ _ _ D b f k10}
        {K01 : @DisplayedComposition.hom _ _ _ D c g k01} {K11 : @DisplayedComposition.hom _ _ _ D d h k11}
        (IJ0 : square D ij0 I00 J00 J10 I10) (IJ1 : square D ij1 I01 J01 J11 I11)
        (IK0 : square D ik0 I00 K00 K10 I01) (IK1 : square D ik1 I10 K01 K11 I11)
        (JK0 : square D jk0 J00 K00 K01 J01) (JK1 : square D jk1 J10 K10 K11 J11).

      Definition cube_coordinate (base : Cell.cube C ij0 ij1 ik0 ik1 jk0 jk1) :
        cube_fiber D IJ0 IJ1 IK0 IK1 JK0 JK1 base ≃ cube D IJ0 IJ1 IK0 IK1 JK0 JK1 base :=
        quasi_invertible_map_to_equiv (ProjectionLift.compare _ _ _ _).
    End Cube.
  End Cells.
End DisplayedCell.

Module DiagramLift.
  Local Open Scope eq_scope.

  Definition boundary {X Y : Type} (f : X → Y) {x y : X} {a b : Y}
    (u : f x = a) (v : f y = b) (e : x = y) : a = b := eq_translation_equiv u v (ap f e).

  Definition action_fiber {X Y : Type} (f : X → Y) {x y : X} {a b : Y}
    (u : f x = a) (v : f y = b) (p : a = b) :
    Sig.lift (Fiber.Fiber f) p
      (@Fiber.literal _ _ f a {| point := x; eq := u |})
      (@Fiber.literal _ _ f b {| point := y; eq := v |})
    ≃ Fiber.Fiber (boundary f u v) p.
  Proof.
    revert b v p. elim u using eq_dom_rect. intros b v. elim v using eq_dom_rect. intro p.
    refine '(equiv_compose (quasi_invertible_map_to_equiv (FiberSquare.over f p _ _)) _).
    refine '(equiv_compose (sigma_fiber_equiv (λ q : x=y ↦ eq_translation_equiv
      (Eq.counit (ap f q))⁻¹ (Eq.unit p))) _).
    equiv_from_qinv. refine '(@QuasiInvertibleMap.literal _ _
      {| map := (λ s ↦ @Fiber.literal _ _ (boundary f (refl _) (refl _)) p
                   {| point := s.1; eq := s.2 |});
         inverse := (λ s ↦ (Fiber.point s,Fiber.eq s));
         unit := _;
         counit := _ |}).
    - intros [q e]. exact (refl _).
    - intros [q e]. exact (refl _).
  Defined.

  Definition square {E G : Category} (F : Functor E G) {a b c d : E}
    {p : QuiverH.Hom G (QuiverMorphism.map0 F a) (QuiverMorphism.map0 F b)}
    {r : QuiverH.Hom G (QuiverMorphism.map0 F a) (QuiverMorphism.map0 F c)}
    {s : QuiverH.Hom G (QuiverMorphism.map0 F b) (QuiverMorphism.map0 F d)}
    {t : QuiverH.Hom G (QuiverMorphism.map0 F c) (QuiverMorphism.map0 F d)}
    (base : Cell.square G p r s t)
    (P : @Lift.arrow E G F a b p) (R : @Lift.arrow E G F a c r)
    (S : @Lift.arrow E G F b d s) (T : @Lift.arrow E G F c d t) :=
    Fiber.Fiber (boundary (@QuiverMorphism.map1 E G F a d) (Fiber.eq (Lift.compose F S P))
      (Fiber.eq (Lift.compose F T R))) base.

  Definition square_coordinate {E G : Category} (F : Functor E G) {a b c d : E}
    {p : QuiverH.Hom G (QuiverMorphism.map0 F a) (QuiverMorphism.map0 F b)}
    {r : QuiverH.Hom G (QuiverMorphism.map0 F a) (QuiverMorphism.map0 F c)}
    {s : QuiverH.Hom G (QuiverMorphism.map0 F b) (QuiverMorphism.map0 F d)}
    {t : QuiverH.Hom G (QuiverMorphism.map0 F c) (QuiverMorphism.map0 F d)}
    (base : Cell.square G p r s t)
    (P : @Lift.arrow E G F a b p) (R : @Lift.arrow E G F a c r)
    (S : @Lift.arrow E G F b d s) (T : @Lift.arrow E G F c d t) :
    Sig.lift (@Lift.arrow E G F a d) base (Lift.compose F S P) (Lift.compose F T R)
      ≃ square F base P R S T :=
    action_fiber (@QuiverMorphism.map1 E G F a d) (Fiber.eq (Lift.compose F S P))
      (Fiber.eq (Lift.compose F T R)) base.

  (** Compare the routes of the six specified square lifts in their transport coordinates. *)
  Section Cube.
    Context {E G : Category} (F : Functor E G) (coh : FunctorCoherence F).
    Local Notation V := (QuiverMorphism.map0 F).
    Local Notation Hom := (QuiverH.Hom G).
    Context {a b c d e f g h : E}
        {i00 : Hom (V a) (V b)} {i10 : Hom (V c) (V d)} {i01 : Hom (V e) (V f)} {i11 : Hom (V g) (V h)}
        {j00 : Hom (V a) (V c)} {j10 : Hom (V b) (V d)} {j01 : Hom (V e) (V g)} {j11 : Hom (V f) (V h)}
        {k00 : Hom (V a) (V e)} {k10 : Hom (V b) (V f)} {k01 : Hom (V c) (V g)} {k11 : Hom (V d) (V h)}
        {ij0 : Cell.square G i00 j00 j10 i10} {ij1 : Cell.square G i01 j01 j11 i11}
        {ik0 : Cell.square G i00 k00 k10 i01} {ik1 : Cell.square G i10 k01 k11 i11}
        {jk0 : Cell.square G j00 k00 k01 j01} {jk1 : Cell.square G j10 k10 k11 j11}
        {I00 : @Lift.arrow E G F a b i00} {I10 : @Lift.arrow E G F c d i10}
        {I01 : @Lift.arrow E G F e f i01} {I11 : @Lift.arrow E G F g h i11}
        {J00 : @Lift.arrow E G F a c j00} {J10 : @Lift.arrow E G F b d j10}
        {J01 : @Lift.arrow E G F e g j01} {J11 : @Lift.arrow E G F f h j11}
        {K00 : @Lift.arrow E G F a e k00} {K10 : @Lift.arrow E G F b f k10}
        {K01 : @Lift.arrow E G F c g k01} {K11 : @Lift.arrow E G F d h k11}
        (IJ0 : square F ij0 I00 J00 J10 I10) (IJ1 : square F ij1 I01 J01 J11 I11)
        (IK0 : square F ik0 I00 K00 K10 I01) (IK1 : square F ik1 I10 K01 K11 I11)
        (JK0 : square F jk0 J00 K00 K01 J01) (JK1 : square F jk1 J10 K10 K11 J11).

    Definition cube (base : Cell.cube G ij0 ij1 ik0 ik1 jk0 jk1) :=
      DisplayedCell.cube_fiber (lift_composition F coh)
        (Equiv.inverse (square_coordinate F ij0 I00 J00 J10 I10) IJ0)
        (Equiv.inverse (square_coordinate F ij1 I01 J01 J11 I11) IJ1)
        (Equiv.inverse (square_coordinate F ik0 I00 K00 K10 I01) IK0)
        (Equiv.inverse (square_coordinate F ik1 I10 K01 K11 I11) IK1)
        (Equiv.inverse (square_coordinate F jk0 J00 K00 K01 J01) JK0)
        (Equiv.inverse (square_coordinate F jk1 J10 K10 K11 J11) JK1) base.
  End Cube.
End DiagramLift.

Definition coordinate_equiv {A : Type} {P Q : A → Type} (e : ∏ a, P a ≃ Q a)
  {a b : A} (p : a=b) (x : P a) (y : P b) :
  Sig.lift P p x y ≃ Sig.lift Q p (e a x) (e b y).
Proof. revert x y. destruct p as [a]. intros x y. exact (equiv_ap_equiv (e a) x y). Defined.

Theorem equiv_sigma_contractible {A:Type} {B:A→ContractibleType}:
  (∑ (x:A), B x) ≃ A.
Proof.
  equiv_from_qinv.
  refine 'QuasiInvertibleMap.literal {| map := Sig.pr1; inverse := λ x ↦ (x, ContractibleType.center (B x));
             unit := _; counit := _ |}.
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

Definition contractible_equiv_fiber {A B:Type} (e:A≃B) (y:B):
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


Theorem funext_weak {A:Type} {B:A→ContractibleType}:
  is_contractible (∏ (x:A), B x).
Proof.
  (* Sections are a retract of the fiber of postcomposition over id. *)
  pose (C := (∑ (s:A → (∑ (x:A), B x)), id A = (λ x ↦ (s x).1)) : Type).
  pose (H := contractible_equiv_fiber (@equiv_contr_fib_section_endo A B) (id A)
    : is_contractible C).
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
  refine '(eq_rect C (λ s t _ ↦ @eq _ (unpack s) (unpack t))
           (λ s ↦ refl (unpack s)) H.1 (pack f) _).
  abstract (exact (H.2 (pack f))).
Defined.

Local Definition based_equalities_are_contractible {A:Type} (x:A) : ContractibleType.
Proof.
  refine 'ContractibleType.literal {| carrier := ∑ (y:A), x = y; center := (x, refl x); contraction := _ |}.
  intros s. elim s. intros y p.
  revert y p. apply (eq_dom_rect x). exact (refl _).
Defined.

Local Theorem eq_of_pt_eq {A:Type} {B:A→Type} {f g: ∏ (x:A), B x}: (f ∼ g) → (f = g).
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

  Local Theorem happly_eq_of_pt_eq {g : ∏ x : A, B x} (h : f ∼ g) :
    happly (eq_of_pt_eq h) = h.
  Proof.
    pose (H := @funext_weak A (λ x ↦ based_equalities_are_contractible (f x))).
    pose (s := (λ x ↦ (g x, h x)) : based_section).
    exact (happly_project_section s ((H.2 reflexive_section)⁻¹ · H.2 s)%_eq).
  Defined.

  Local Theorem path_from_happly {g : ∏ x : A, B x} (p : f = g) :
    eq_of_pt_eq (happly p) = p.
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
    QuasiInvertibleMap.literal {| map := happly; inverse := eq_of_pt_eq;
       unit := λ p ↦ (path_from_happly f p)⁻¹%_eq; counit := happly_eq_of_pt_eq f |}.

Definition funext_equiv
  {A : Type} {B : A → Type} (f g : ∏ x, B x) : (f ∼ g) ≃ (@eq _ f g) :=
  equiv_inverse (happly_equivalence f g).

(** @math [1.1.60] Go back from pointwise paths to equality. *)
Definition funext
  {A : Type} {B : A → Type} (f g : ∏ x, B x) : (f ∼ g) = (@eq _ f g) :> Type :=
  ua (funext_equiv f g).

Section FunctionExtensionalityLaws.
  Context {A : Type} {B : A → Type} (f : ∏ x : A, B x) {g : ∏ x : A, B x}.

  Definition happly_funext (h : f ∼ g) : happly (funext_equiv f g h) = h :=
    happly_eq_of_pt_eq f h.

  Definition funext_happly (p : f = g) : funext_equiv f g (happly p) = p :=
    path_from_happly f p.
End FunctionExtensionalityLaws.

(** Maps to the total space of a binary relation correspond to a pair
    of maps and a pointwise witness. Pullback cones are the equality case. *)
Definition maps_to_total_relation {T A B : Type} (R : Relation A B) :
  (T → ∑ a : A, ∑ b : B, R a b) ≃ (∑ g : T → A, ∑ h : T → B, ∏ t, R (g t) (h t)).
Proof.
  equiv_from_qinv. refine '(@QuasiInvertibleMap.literal _ _
    {| map := (λ m : T → ∑ a : A, ∑ b : B, R a b ↦ (λ t ↦ (m t).1,(λ t ↦ (m t).2.1,λ t ↦ (m t).2.2)));
       inverse := (λ c : ∑ g : T → A, ∑ h : T → B, ∏ t, R (g t) (h t) ↦ λ t ↦ (c.1 t,(c.2.1 t,c.2.2 t)));
       unit := _;
       counit := _ |}).
  - intro m. apply (funext_equiv _ _). intro t.
    change (m t = ((m t).1,((m t).2.1,(m t).2.2))).
    generalize (m t). intros [a [b r]]. exact (refl _).
  - intros [g [h r]]. exact (refl _).
Defined.

Definition pullback_universal {T X Y Z : Type} (f : X → Z) (u : Y → Z) :
  (T → Pullback.object f u) ≃ @Pullback.cone T X Y Z f u :=
  maps_to_total_relation (λ y x ↦ u y = f x).

Definition equality_pullback_hom {E H G : Type} (f : E → G) (u : H → G) (x y : Pullback.object f u) :
  (x = y) ≃ @IsoComma.hom (EqualityGroupoid E) (EqualityGroupoid H) (EqualityGroupoid G)
             (equality_functor f) (equality_functor u) x y.
Proof.
  destruct x as [a [b s]]. destruct y as [c [d t]].
  refine '(equiv_compose (sigma_eq_equiv (a,(b,s)) (c,(d,t))) (sigma_fiber_equiv _)).
  intro v. cbn in v. revert b d s t. destruct v as [a]. intros b d s t.
  refine '(equiv_compose (sigma_eq_equiv (b,s) (d,t)) (sigma_fiber_equiv _)).
  intro q. cbn in q. revert s t. destruct q as [b]. intros s t.
  exact (eq_translation_equiv (Eq.counit s) (Eq.unit t)⁻¹%_eq).
Defined.

Definition equality_pullback_quiver {E H G : Type} (f : E → G) (u : H → G) :
  EqualityQuiver (Pullback.object f u) = @IsoComma.quiver (EqualityGroupoid E) (EqualityGroupoid H) (EqualityGroupoid G)
       (equality_functor f) (equality_functor u).
Proof.
  refine '(ap (λ new_Hom ↦ QuiverH.literal {| Obj := (Pullback.object f u); Hom := new_Hom |}) _).
  apply (funext_equiv _ _). intro a. apply (funext_equiv _ _). intro b.
  exact (ua (equality_pullback_hom f u a b)).
Defined.

Definition lift_forall_equiv {A : Type} {B : A → Type} {C : Sig _ B → Type}
  {a1 a2 : A} {p : a1 = a2} {f : forall x, C (a1, x)} {g : forall x, C (a2, x)}
  : (forall (x : B a1) (y : B a2) (q : Sig.lift B p x y),
    Sig.lift C (Sig.eq_of_lift p q) (f x) (g y))
     ≃ Sig.lift (fun a => forall x, C (a, x)) p f g.
Proof.
  revert f g.
  elim p using eq_rect. intros a f g.
  apply equiv_inverse.
  apply (equiv_compose (happly_equivalence f g)).
  equiv_from_qinv. refine 'QuasiInvertibleMap.literal {| map := _; inverse := _; unit := _; counit := _ |}.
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
  refine 'ContractibleType.literal {| carrier := is_contractible A; center := c; contraction := _ |}.
  intro d. apply (Equiv.inverse (sigma_eq_equiv c d)). refine '(c.2 d.1, _).
  refine '(funext_equiv _ _ _). intro y.
  pose (k := @equality_in_contractible_type (ContractibleType.literal {| carrier := A; center := c.1; contraction := c.2 |}) d.1 y).
  exact ((ContractibleType.contraction k _)⁻¹ · ContractibleType.contraction k _)%_eq.
Defined.

Section SplitDuality.
  Context {A B : Type}.

  Lemma split_mono_roundtrip (m : SplitMono A B) :
    split_epi_to_mono (split_mono_to_epi m) = m.
  Proof.
    elim m using SplitMono_rect. intros f g eta.
    exact (ap (λ new_unit ↦ @SplitMono.literal A B {| map := f; inverse := g; unit := new_unit |}) (funext_equiv _ _ (λ a ↦ Eq.invol (eta a)))).
  Defined.

  Lemma split_epi_roundtrip (e : SplitEpi B A) :
    split_mono_to_epi (split_epi_to_mono e) = e.
  Proof.
    elim e using SplitEpi_rect. intros g f eps.
    exact (ap (λ new_counit ↦ @SplitEpi.literal B A {| map := g; inverse := f; counit := new_counit |}) (funext_equiv _ _ (λ a ↦ Eq.invol (eps a)))).
  Defined.

  Definition split_mono_epi_equiv : SplitMono A B ≃ SplitEpi B A :=
    quasi_invertible_map_to_equiv
      QuasiInvertibleMap.literal {| map := split_mono_to_epi; inverse := split_epi_to_mono;
         unit := λ m ↦ (split_mono_roundtrip m)⁻¹%_eq;
         counit := split_epi_roundtrip |}.
End SplitDuality.

Definition sigma_fiber_eq
  {A : Type} {P : A → Type} {Q : A → Type} (e : ∏ x, Equiv (P x) (Q x)) :
  @eq Type (Sig A P) (Sig A Q) :=
  @ap (A → Type) Type (Sig A) P Q
    (@funext_equiv A (λ _ ↦ Type) P Q (λ x ↦ ua (e x))).

Definition prod_eq
  {A : Type} {B : Type} {C : Type} {D : Type}
  (e : Equiv A C) (d : Equiv B D) :
  @eq Type (Sig A (λ _ ↦ B)) (Sig C (λ _ ↦ D)) :=
  (ap (λ X : Type ↦ Sig X (λ _ ↦ B)) (ua e) ·
   ap (λ Y : Type ↦ Sig C (λ _ ↦ Y)) (ua d))%_eq.

Local Open Scope eq_scope.
Module QuiverPresentation.

Definition same_endpoints {A B C : Type} (e : B ≃ C) (d c : B → A) (d' c' : C → A)
  (left : ∏ t, d t = d' (e t)) (right : ∏ t, c t = c' (e t)) :
  QuiverM.literal {| Obj := A; Mor := B; dom := d; cod := c |} = QuiverM.literal {| Obj := A; Mor := C; dom := d'; cod := c' |}.
Proof.
  revert d c d' c' left right. pathelim e. intros p. elim p using eq_rect.
  intros X d c d' c' l r.
  exact (ap (λ v ↦ QuiverM.literal {| Obj := A; Mor := X; dom := v; cod := c |}) (funext_equiv d d' l) ·
         ap (λ new_cod ↦ QuiverM.literal {| Obj := A; Mor := X; dom := d'; cod := new_cod |}) (funext_equiv c c' r)).
Defined.


Section Presentations.
  Universes o h. Constraint o <= h.
  Definition equivalence : QuiverH@{o h} ≃ QuiverM@{o h}.
  Proof.
    equiv_from_qinv. refine '(@QuasiInvertibleMap.literal _ _
      {| map := unindex_quiver@{o h h h};
         inverse := index_quiver@{o h h};
         unit := _;
         counit := _ |}).
    - intros [A R]. refine '(ap (λ new_Hom ↦ QuiverH.literal {| Obj := A; Hom := new_Hom |}) _).
      apply (funext_equiv _ _). intro a.
      apply (funext_equiv _ _). intro b.
      exact (ua (quasi_invertible_map_to_equiv (index_unindex_hom (QuiverH.literal {| Obj := A; Hom := R |}) a b))).
    - intros [A E d c]. exact (same_endpoints
        (quasi_invertible_map_to_equiv (unindex_index_arrow (QuiverM.literal {| Obj := A; Mor := E; dom := d; cod := c |}))) d c _ _ (λ t ↦ refl (d t)) (λ t ↦ refl (c t)))⁻¹.
  Defined.
End Presentations.

End QuiverPresentation.

Definition transport_undo {A : Type} (P : A → Type) {x y : A} (p : x=y) (v : P y) :
  transport P p (transport P p⁻¹ v) = v.
Proof. revert v. destruct p as [x]. intro v. exact (refl v). Defined.

Definition reindex_total {X Y : Type} (e : X ≃ Y) (P : Y → Type) :
  (∑ x : X, P (e x)) ≃ (∑ y : Y, P y).
Proof.
  equiv_from_qinv. refine '(@QuasiInvertibleMap.literal _ _
    {| map := (λ s : ∑ x : X, P (e x) ↦ (e s.1,s.2));
       inverse := (λ t : ∑ y : Y, P y ↦ (Equiv.inverse e t.1, transport P (Equiv.counit e t.1)⁻¹ t.2));
       unit := _;
       counit := _ |}).
  - intros [x s]. refine '(Sig.eq_of_lift (Equiv.unit e x) _).
    exact (transport_compose P (Equiv.map e) (Equiv.unit e x) s ·
           ap (λ p ↦ transport P p s) (Equiv.right_coherence e x)).
  - intros [y t]. exact (Sig.eq_of_lift (Equiv.counit e y) (transport_undo P (Equiv.counit e y) t)).
Defined.

Definition functor_laws {C D : Category} (m : QuiverMorphism C D) :=
  Functor.map1_pred C D (QuiverMorphism.map0 m) (@QuiverMorphism.map1 C D m).

Definition functor_data (C D : Category) : Functor C D ≃ (∑ m : QuiverMorphism C D, functor_laws m).
Proof.
  equiv_from_qinv. refine 'QuasiInvertibleMap.literal
    {| map := λ f : Functor C D ↦
         (Functor.quiver_morphism f, (Functor.preserves_identity f, @Functor.preserves_composition C D f));
       inverse := λ q : ∑ m : QuiverMorphism C D, functor_laws m ↦
         @Functor.literal C D
           {| map0 := QuiverMorphism.map0 q.1;
              map1 := @QuiverMorphism.map1 C D q.1;
              preserves_identity := q.2.1;
              preserves_composition := q.2.2 |} |}.
  - intros [m0 m1 i c]. exact (refl _).
  - intros [[m0 m1] [i c]]. exact (refl _).
Defined.

(** Universal properties of iso-comma cones. The functor cone uses
    the laws on a quiver morphism in the decomposition above. *)

Module IsoCommaCone.
  Export HoTTM.Foundation.Groupoid.IsoCommaCone.

  (** Separate the object map first. The arrows then have fixed endpoints.
      Keeping these two steps general avoids reducing a whole diagram at
      every application of function extensionality. *)
  Local Definition separate_objects {T A B : Type} (R : Relation A B)
    (P : (T → ∑ a : A, ∑ b : B, R a b) → Type)
    (d : ∏ (h : T → A) (e : T → B) (θ : ∏ t, R (h t) (e t)),
       P (λ t ↦ (h t,(e t,θ t)))) : ∏ f, P f.
  Proof.
    apply (equiv_rect (equiv_inverse (@maps_to_total_relation T A B R)) P).
    intros [h [e θ]]. exact (d h e θ).
  Defined.

  Local Definition separate_arrow {A B : Type} {R : Relation A B}
    (v : ∑ a : A, ∑ b : B, R a b) : v = (v.1,(v.2.1,v.2.2)).
  Proof. destruct v as [a [b t]]. exact (refl _). Defined.

  Section Cones.
    Context {E H G : Groupoid} (F : Functor E G) (U : Functor H G) (K : QuiverH).
    Local Notation obj := QuiverMorphism.map0.

    Definition universal : QuiverMorphism K (IsoComma.quiver F U) ≃ cone F U K.
    Proof.
      equiv_from_qinv. refine '(@QuasiInvertibleMap.literal _ _
        {| map := (evaluate F U K);
           inverse := (assemble F U K);
           unit := _;
           counit := _ |}).
      - intros [o k]. revert k. revert o.
        refine '(@separate_objects K H E (λ h e ↦ QuiverH.Hom G (obj U h) (obj F e)) _ _).
        intros h e θ k.
        refine '(ap (λ m ↦ @QuiverMorphism.literal K (IsoComma.quiver F U)
          {| map0 := (λ a ↦ (h a,(e a,θ a)));
             map1 := m |}) _).
        exact (funext_equiv _ _ (λ a ↦ funext_equiv _ _ (λ b ↦
          funext_equiv _ _ (λ z ↦ separate_arrow (k a b z))))).
      - intros [[h hm] [[e em] [θ n]]]. exact (refl _).
    Defined.
  End Cones.
End IsoCommaCone.

Module IsoCommaFunctor.
  Export HoTTM.Foundation.Groupoid.IsoCommaFunctor.
  Section Cones.
    Context {E H G : Groupoid} (F : Functor E G) (U : Functor H G) (laws : IsoComma.UnitAndAssociativityLaws.UnitAndAssociativityLaws F U).
    Local Notation L := (@IsoComma.category_from_cells E H G F U laws).

    (** Preservation of identity and composition concerns arrows of the
        iso-comma category, including their naturality squares. *)
    Definition cone (K : Category) := ∑ c : IsoCommaCone.cone F U K,
      @functor_laws K L (IsoCommaCone.assemble F U K c).
    Definition universal (K : Category) : Functor K L ≃ cone K :=
      equiv_compose (functor_data K L)
        (equiv_inverse (reindex_total (equiv_inverse (IsoCommaCone.universal F U K)) (@functor_laws K L))).
  End Cones.
End IsoCommaFunctor.
