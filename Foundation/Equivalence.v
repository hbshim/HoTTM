From HoTTM.Foundation Require Export Homotopy.

Notation isequiv := HalfAdjointEquivalence.
(* Notation "f ':' A '≃' B" := (@isequiv A B f) (at level 70, no associativity). *)

Inductive Equiv (A B:Type) := {
          eqv:> A → B;
       eqvInv:  B → A;
      eqvUnit: (id A) ∼ (eqvInv ∘ eqv);
    eqvCounit: (eqv ∘ eqvInv) ∼ (id B);
      eqvRCoh: ∏ (x:A), ap eqv (eqvUnit x) = (eqvCounit (eqv x))⁻¹%_eq
  }.

Arguments eqv       {A B} _.
Arguments eqvInv    {A B} _.
Arguments eqvUnit   {A B} _.
Arguments eqvCounit {A B} _.
Arguments eqvRCoh   {A B} _.

Notation "A '≃' B" := (Equiv A B): type_scope.

Definition equiv_left_coherence@{i j k | i <= k, j <= k}
  {A : Type@{i}} {B : Type@{j}} (e : Equiv@{i j k} A B)
  : ∏ (y:B), ap (eqvInv e) (eqvCounit e y) = (eqvUnit e (eqvInv e y))⁻¹%_eq :=
  (cohRecpr (eqvUnit e) (eqvCounit e)).2 (eqvRCoh e).

Definition idtoequiv@{u +} {A B: Type@{u}} : (A = B) → (A ≃ B).
Proof.
  intros p. elim p. intro A0.
  refine '{|
             eqv := id A0;
             eqvInv := id A0;
             eqvUnit := (λ x ↦ (refl x));
             eqvCounit := (λ x ↦ (refl x));
             eqvRCoh := _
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
    eqv       := @idtoequiv A B;
    eqvInv    := @ua      A B;
    eqvUnit   := @ua_unit  A B;
    eqvCounit := @ua_counit  A B;
    eqvRCoh   := @ua_right_coherence  A B
  |}.

Definition equiv_path_ind (A B:Type) (C:(A≃B)→Type) :=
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
  (∑ (f:A→B), isequiv f) ≃ (Equiv A B).
Proof.
  construct.
  - intros H. elim H. intros f h.
    pose (ϵ := ishae_rinv f h).
    pose (c := ishae_rcoh f h).
    exact {| eqv := f; eqvInv := haeinv f h; eqvUnit := rcoh ϵ c;
             eqvCounit := ϵ; eqvRCoh := isrcoh ϵ c |}.
  - intros e. elim e. intros f g η ϵ c.
    exact (f, {| haeinv := g; ishae_rinv := ϵ;
                 ishae_rcoh := {| rcoh := η; isrcoh := c |} |}).
  - intros H. elim H. intros f h. elim h. intros g ϵ c.
    elim c. intros η coherence. exact (refl _).
  - intros e. elim e. intros f g η ϵ c. exact (refl _).
  - intros H. elim H. intros f h. elim h. intros g ϵ c.
    elim c. intros η coherence. exact (refl _).
Defined.

Definition qinvmap_to_equiv {A B : Type} (m : QuasiInvertibleMap A B) : A ≃ B :=
  equiv_sigma_isequiv A B (QuasiInvertibleMap.map m, qinv_to_hae (QuasiInvertibleMap.map m) (qinvmap_quasi_inverse m)).

Ltac2 Notation "equiv_from_qinv" := apply qinvmap_to_equiv.

Definition equiv_to_qinvmap {A B : Type} (e : A ≃ B) : QuasiInvertibleMap A B :=
  {| QuasiInvertibleMap.map := eqv e; QuasiInvertibleMap.inv := eqvInv e;
     QuasiInvertibleMap.unit := eqvUnit e; QuasiInvertibleMap.counit := eqvCounit e |}.

(* The vendored Trocq interface takes the original dependent pair. *)
Definition iff_sigma_qinv_equiv {A B : Type} : (∑ f : A → B, QuasiInverse f) ↔ (A ≃ B) :=
  (λ s ↦ qinvmap_to_equiv (sigma_to_qinvmap s),
   λ e ↦ qinvmap_to_sigma (equiv_to_qinvmap e)).

Definition equiv_compose@{i j k h | i <= h, j <= h, k <= h} {A : Type@{i}} {B : Type@{j}} {C : Type@{k}}
  (e : Equiv@{i j h} A B) (d : Equiv@{j k h} B C) : Equiv@{i k h} A C.
Proof.
  refine '{| eqv := eqv d ∘ eqv e; eqvInv := eqvInv e ∘ eqvInv d;
    eqvUnit := λ x ↦ (eqvUnit e x · ap (eqvInv e) (eqvUnit d (e x)))%_eq;
    eqvCounit := λ z ↦ (ap (eqv d) (eqvCounit e (eqvInv d z)) · eqvCounit d z)%_eq;
    eqvRCoh := _ |}.
  intro x. pose (u := eqvUnit d (e x)).
  pose (v := eqvCounit e (eqvInv d (d (e x)))).
  pose (n := naturality (f := id B) (g := eqv e ∘ eqvInv e)
    (λ y ↦ (eqvCounit e y)⁻¹%_eq) u).
  assert (h : ap (eqv e) (eqvUnit e x · ap (eqvInv e) u)%_eq = (u · v⁻¹)%_eq).
  { exact (ap_concat (eqv e) _ _ ·
           hz2concat (eqvRCoh e x) (ap_compose (eqvInv e) (eqv e) u)⁻¹%_eq ·
           n⁻¹ · rwhisker (ap_id u) v⁻¹%_eq)%_eq. }
  exact (ap_compose (eqv e) (eqv d) _ · ap (ap (eqv d)) h · ap_concat (eqv d) u v⁻¹%_eq ·
    hz2concat (eqvRCoh d (e x)) (ap_inv (eqv d) v) ·
    (invconcat_to_concatinv (ap (eqv d) v) (eqvCounit d (d (e x))))⁻¹)%_eq.
Defined.

Definition equiv_inverse@{i j k | i <= k, j <= k}
  {A : Type@{i}} {B : Type@{j}} (e : Equiv@{i j k} A B) : Equiv@{j i k} B A :=
  {| eqv := eqvInv e; eqvInv := eqv e; eqvUnit := λ y ↦ (eqvCounit e y)⁻¹%_eq;
     eqvCounit := λ x ↦ (eqvUnit e x)⁻¹%_eq;
     eqvRCoh := λ y ↦ (ap_inv (eqvInv e) (eqvCounit e y) ·
                       ap Eq.inv (equiv_left_coherence e y))%_eq |}.

Definition equiv_injective {A B : Type} (e : A ≃ B) {x y : A} (p : e x = e y) : x = y :=
  (eqvUnit e x · ap (eqvInv e) p · (eqvUnit e y)⁻¹)%_eq.

Declare Scope equiv_scope.
Delimit Scope equiv_scope with equiv.
Bind Scope equiv_scope with Equiv.
Notation "E '⁻¹'" := (equiv_inverse E%_equiv) : equiv_scope.
Notation "g '∘' f" := (equiv_compose f%_equiv g%_equiv) : equiv_scope.

(* The explicit map computes as ap, including on open equivalences. *)
Definition equiv_ap_equiv@{i j k | i <= k, j <= k} {A : Type@{i}} {B : Type@{j}} (e : Equiv@{i j k} A B) (x y : A) : Equiv@{i j k} (x = y) (e x = e y).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := ap (eqv e); QuasiInvertibleMap.inv := equiv_injective e; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intro p.
    elim p using eq_rect. clear p x. intro x.
    unfold equiv_injective.
    exact ((Eq.rinv _)⁻¹ · rwhisker (Eq.counit _) _)%_eq.
  - intro p. unfold equiv_injective.
    pose (u := eqvUnit e x). pose (v := eqvUnit e y).
    pose (a := eqvCounit e (e x)). pose (b := eqvCounit e (e y)).
    pose (f := eqv e). pose (g := eqvInv e).
    pose (n := naturality (f := f ∘ g) (g := id B) (eqvCounit e) p).
    pose (m := (n · lwhisker a (ap_id p))%_eq).
    refine '((ap_concat f _ _ · hz2concat (ap_concat f _ _) (ap_inv f v) ·
           hz2concat (hz2concat (eqvRCoh e x) (ap_compose g f p)⁻¹%_eq)
                     (ap Eq.inv (eqvRCoh e y) · Eq.invol b)%_eq ·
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
  qinvmap_to_equiv {| QuasiInvertibleMap.map := Eq.inv; QuasiInvertibleMap.inv := Eq.inv;
                      QuasiInvertibleMap.unit := λ p ↦ (Eq.invol p)⁻¹%_eq; QuasiInvertibleMap.counit := Eq.invol |}.

Definition eq_inversion {A : Type} (a b : A) : (a = b) = (b = a) :=
  ua (eq_inversion_equiv a b).

(* Equivalences of lifts adapted from Coq-HoTT, theories/Cubical/DPath.v
   (Copyright (c) 2012, the HoTT development team, BSD-2-Clause). *)
Definition lift_const_equiv {A B : Type} {a b : A} {p : a = b} {x y : B} :
  (x = y) ≃ Sig.lift (λ _ ↦ B) p x y.
Proof.
  refine '{| eqv := Sig.lift_const; eqvInv := Sig.lift_const_inv;
             eqvUnit := _; eqvCounit := _; eqvRCoh := _ |}.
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
  : apd (fun x => g (f x)) p = eqvInv (lift_reindex_eq_equiv f P r) (apd g q).
Proof.
  revert q r.
  apply (eq_dom_rect (ap f p)).
  elim p using eq_rect. clear p x. intro x.
  exact (refl _).
Defined.

Definition apd_reindex {A B : Type} (f : A → B) (P : B → Type)
  {x y : A} (p : x = y) (g : forall b:B, P b)
  : apd (fun x => g (f x)) p = eqvInv (lift_reindex_equiv f P p) (apd g (ap f p))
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

Definition equiv_rect {A B : Type} (e : A ≃ B) (P : B → Type) (d : ∏ a, P (e a))
  (b : B) : P b := transport P (eqvCounit e b) (d (eqvInv e b)).

Definition equiv_rect_beta {A B : Type} (e : A ≃ B) (P : B → Type)
  (d : ∏ a, P (e a)) (x : A) : equiv_rect e P d (e x) = d x.
Proof.
  pose (p := (eqvUnit e x)⁻¹%_eq).
  assert (c : ap (eqv e) p = eqvCounit e (e x)).
  { exact (ap_inv (eqv e) (eqvUnit e x) · ap Eq.inv (eqvRCoh e x) · Eq.invol _)%_eq. }
  exact (ap (λ r ↦ transport P r (d (eqvInv e (e x)))) c⁻¹%_eq ·
    (transport_compose P (eqv e) p _)⁻¹ · apd d p)%_eq.
Defined.

Definition equiv_based_rect {A : Type} (a : A) {X : A → Type}
  (e : ∏ b : A, (a = b) ≃ X b) (P : ∏ b, X b → Type) (d : P a (e a (refl a))) :
  ∏ b x, P b x := λ b ↦ equiv_rect (e b) (P b) (eq_dom_rect a (λ b p ↦ P b (e b p)) d b).

Theorem equiv_postcompose {A B:Type} (X:Type) (e:A≃B):
  (X → A) ≃ (X → B).
Proof.
  equiv_from_qinv.
  refine '(qinvmap_of_quasi_inverse (λ f ↦ e ∘ f) _).
  pathelim e. intros p. elim p. intros A0.
  exact {| qinv := id (X→A0);
           islqinv := (λ f ↦ refl f);
           isrqinv := (λ f ↦ refl f) |}.
Defined.

(********************)
(* SIGMA Identities equivalence *)
(********************)

Section SigmaIdentity.

  Context {A:Type} {B:A→Type}.

  Theorem sigma_eta (s: ∑(x:A),B x): s = ((s.1), (s.2)).
    (* Direct Sigma elimination has its own computation on an open s.
       On a pair, both this rule and Sig.base_change at reflexivity reduce to refl. *)
    elim s. intros a u.
    refl (a,u).
  Defined.

  Theorem equiv_sig_eq (w w' : ∑ x : A, B x) :
    (w = w') ≃ (∑ p : w.1 = w'.1, Sig.lift B p w.2 w'.2).
  Proof.
    equiv_from_qinv. construct.
    - intro p. elim p. intro s. exact (refl s.1, refl s.2).
    - elim w using Sig.Sig_rect. intros x b.
      elim w' using Sig.Sig_rect. intros y c [p q].
      exact (Sig.path p q).
    - intro p; elim p. intro s.
      elim s using Sig.Sig_rect. intros x b. refl (refl (x,b)).
    - elim w using Sig.Sig_rect. intros x b.
      elim w' using Sig.Sig_rect. intros y c [p q].
      cbn in p, q. revert b c q. elim p. intros a b c q.
      change (b = c) in q. elim q. intro d.
      refl (refl a, refl d).
  Defined.

  Definition sig_eq (w w' : ∑ x : A, B x) :
    (w = w') = (∑ p : w.1 = w'.1, Sig.lift B p w.2 w'.2) :=
    ua (equiv_sig_eq w w').

End SigmaIdentity.

(* An equivalence in each fiber induces an equivalence of total spaces. *)
Definition sigma_fiber_equiv {A : Type} {P Q : A → Type} (e : ∏ x, P x ≃ Q x) :
  (∑ x : A, P x) ≃ (∑ x : A, Q x).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ s ↦ (s.1, eqv (e s.1) s.2);
             QuasiInvertibleMap.inv := λ s ↦ (s.1, eqvInv (e s.1) s.2);
             QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intro s. elim s using Sig.Sig_rect. intros x u. exact (ap (Sig.pair x) (eqvUnit (e x) u)).
  - intro s. elim s using Sig.Sig_rect. intros x v. exact (ap (Sig.pair x) (eqvCounit (e x) v)).
Defined.

Definition lift_sigma_equiv {A : Type} {B : A → Type}
  {C : Sig.Sig _ B → Type} {x1 x2 : A} {p : x1 = x2}
  (y1 : ∑ y : B x1, C (x1, y)) (y2 : ∑ y : B x2, C (x2, y))
  : (∑ n : Sig.lift B p y1.1 y2.1, Sig.lift C (Sig.path p n) y1.2 y2.2)
     ≃ Sig.lift (λ x ↦ ∑ y : B x, C (x, y)) p y1 y2.
Proof.
  revert y1 y2.
  elim p using eq_rect. intros x y1 y2.
  elim y1 using Sig.Sig_rect. clear y1. intros y1 c1.
  elim y2 using Sig.Sig_rect. clear y2. intros y2 c2.
  refine '(equiv_compose (sigma_fiber_equiv _) (equiv_inverse (equiv_sig_eq _ _))).
  cbn.
  intro q.
  revert c1 c2.
  elim q using eq_rect. intros x0 c1 c2.
  exact (id_equiv _).
Defined.

Module Fiber.
  Inductive Fiber {A B:Type} (f:A→B) (y:B) :=
    { pt: A;
      eq: (f pt) = y
    }.
  Arguments pt {A B f y} _.
  Arguments eq {A B f y} _.

  Local Definition encode {A B:Type} {f:A→B} {y:B} (u0 u1:Fiber f y)
    : (u0 = u1) → (∑ (γ:pt u0 = pt u1), (ap f γ · eq u1)%_eq = eq u0).
  Proof.
    intros p. elim p. intros u.
    exact (refl (pt u), Eq.unit (eq u)).
  Defined.

  Local Definition decode {A B:Type} {f:A→B} {y:B} (u0 u1:Fiber f y)
    : (∑ (γ:pt u0 = pt u1), (ap f γ · eq u1)%_eq = eq u0) → (u0 = u1).
  Proof.
    elim u0. intros x0 e0. elim u1. intros x1 e1.
    intros data. elim data. clear data. simpl. intros γ.
    revert e0 e1. elim γ. intros x e0 e1 compatibility.
    exact (ap (λ e ↦ {| pt := x; eq := e |})
              ((Eq.unit e1)⁻¹ · compatibility)⁻¹%_eq).
  Defined.

  Theorem equiv_path {A B:Type} {f:A→B} {y:B} (u0 u1:Fiber f y):
    (u0 = u1) ≃ (∑ (γ:pt u0 = pt u1), (ap f γ · eq u1)%_eq = eq u0).
  Proof.
    equiv_from_qinv.
    refine '{| QuasiInvertibleMap.map := encode u0 u1; QuasiInvertibleMap.inv := decode u0 u1;
               QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
    - intros p. elim p. intros u. elim u. intros x e.
      revert e. generalize y. intros z e.
      elim e using eq_dom_rect. refl (refl _).
    - elim u0. intros x0 e0. elim u1. intros x1 e1.
      intros data. elim data. clear data. simpl. intros γ.
      revert e0 e1. elim γ. intros x e0 e1 compatibility.
      elim compatibility using eq_dom_rect. clear compatibility e0.
      revert e1. generalize y. intros z e.
      elim e using eq_dom_rect. refl _.
  Defined.
End Fiber.

Theorem equiv_sigma_contractible {A:Type} {B:A→Contr}:
  (∑ (x:A), B x) ≃ A.
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := Sig.pr1; QuasiInvertibleMap.inv := λ x ↦ (x, contr_base (B x));
             QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros s. elim s. intros x y.
    exact (ap (λ z ↦ (x, z)) ((iscontr (B x) y)⁻¹%_eq)).
  - intros x. exact (refl x).
Defined.

Theorem equiv_contr_fib_section_endo {A:Type} {B:A→Contr}:
  (A → (∑ (x:A), B x)) ≃ (A→ A).
Proof.
  exact (equiv_postcompose A (@equiv_sigma_contractible A B)).
Defined.

Local Definition contractible_equiv_fiber@{u +} {A B:Type@{u}} (e:A≃B) (y:B):
  contr_pred (∑ (x:A), y = e x).
Proof.
  revert y. pathelim e. intros p. elim p. intros X y.
  refine '((y, refl y), _).
  intro s. elim s. intros x q.
  change (y = x) in q.
  elim q using eq_dom_rect. refl (y, refl y).
Defined.

Theorem funext_weak@{i j k c +} {A:Type@{i}} {B:A→Contr@{j}}:
  contr_pred@{k} (∏ (x:A), B x).
Proof.
  (* Sections are a retract of the fiber of postcomposition over id. *)
  pose (C := (∑ (s:A → (∑ (x:A), B x)), id A = (λ x ↦ (s x).1)) : Type@{c}).
  pose (H := contractible_equiv_fiber (@equiv_contr_fib_section_endo A B) (id A)
    : contr_pred@{c} C).
  pose (pack := (λ (f:∏ (x:A), B x) ↦
    ((λ x ↦ (x, f x)), refl (id A))) : (∏ (x:A), B x) → C).
  pose (unpack := (λ (s:C) x ↦
    @transport A (λ x ↦ B x) (s.1 x).1 x ((happly s.2 x)⁻¹%_eq) (s.1 x).2)
    : C → (∏ (x:A), B x)).
  refine '(unpack H.1, _).
  intros f.
  (* Eliminate the path in C at the level of the section space. *)
  exact (eq_rect@{c k} C (λ s t _ ↦ @eq@{k} _ (unpack s) (unpack t))
           (λ s ↦ refl (unpack s)) H.1 (pack f) (H.2 (pack f))).
Defined.

Local Definition based_path_contr {A:Type} (x:A) : Contr.
Proof.
  refine '{| contr := ∑ (y:A), x = y; contr_base := (x, refl x); iscontr := _ |}.
  intros s. elim s. intros y p.
  revert y p. apply (eq_dom_rect x). exact (refl _).
Defined.

Local Theorem path_from_homotopy {A:Type} {B:A→Type} {f g: ∏ (x:A), B x}: (f ∼ g) → (f = g).
Proof.
  intros h.
  pose (H := @funext_weak A (λ x ↦ based_path_contr (f x))).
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
    happly (path_from_homotopy h) = h.
  Proof.
    pose (H := @funext_weak A (λ x ↦ based_path_contr (f x))).
    pose (s := (λ x ↦ (g x, h x)) : based_section).
    exact (happly_project_section s ((H.2 reflexive_section)⁻¹ · H.2 s)%_eq).
  Defined.

  Local Theorem path_from_happly {g : ∏ x : A, B x} (p : f = g) :
    path_from_homotopy (happly p) = p.
  Proof.
    revert g p. apply (eq_dom_rect f).
    pose (H := @funext_weak A (λ x ↦ based_path_contr (f x))).
    exact (ap (ap project_section) (Eq.linv (H.2 reflexive_section))).
  Defined.
End FunctionExtensionality.

(* Keep the original adjoint equivalence in the direction of evaluation.
   Inverting it once preserves the chosen unit, counit and coherence. *)
Local Definition happly_equivalence {A : Type} {B : A → Type} (f g : ∏ x, B x) : (f = g) ≃ (f ∼ g) :=
  qinvmap_to_equiv
    {| QuasiInvertibleMap.map := happly; QuasiInvertibleMap.inv := path_from_homotopy;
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
    Sig.lift C (Sig.path p q) (f x) (g y))
     ≃ Sig.lift (fun a => forall x, C (a, x)) p f g.
Proof.
  revert f g.
  elim p using eq_rect. intros a f g.
  apply equiv_inverse.
  apply (equiv_compose (happly_equivalence f g)).
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := _; QuasiInvertibleMap.inv := _; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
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
Definition contractible_contractions {A : Type} (c : contr_pred A) : Contr.
Proof.
  refine '{| contr := contr_pred A; contr_base := c; iscontr := _ |}.
  intro d. apply (eqvInv (equiv_sig_eq c d)). refine '(c.2 d.1, _).
  refine '(funext_equiv _ _ _). intro y.
  pose (k := @eq_in_contr (Build_Contr A c.1 c.2) d.1 y).
  exact ((iscontr k _)⁻¹ · iscontr k _)%_eq.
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
    qinvmap_to_equiv
      {| QuasiInvertibleMap.map := split_mono_to_epi; QuasiInvertibleMap.inv := split_epi_to_mono;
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
