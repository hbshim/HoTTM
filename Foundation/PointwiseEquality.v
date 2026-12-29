From HoTTM.Foundation Require Export Equality.

(** * Pointwise equality

    A homotopy in the HoTT sense between dependent functions [f] and [g]
    gives an equality [f x = g x] at each argument [x]. Evaluation [happly]
    takes a function equality to such a family. Function extensionality in
    [Equivalence] later proves that this map is an equivalence. *)

Module Export PointwiseEquality.

Declare Scope pointwise_equality_scope.
Delimit Scope pointwise_equality_scope with pteq.

Include HoTTM.Infra.Tactics.construct.

Definition pointwise_equality {A: Type} {B: A → Type} (f g : (∏ (x:A), B x))
  := ∏ (x:A), ((f x) = (g x) :> (B x)).

Bind Scope pointwise_equality_scope with pointwise_equality.

Arguments pointwise_equality {_ _} f g.

Notation "f '∼' g" := (pointwise_equality f g) : function_scope.

Theorem naturality  {A B:Type} {f g:A→B} (H:f∼g) {x y:A} (p:x=y)
  : ((ap f p) · (H y))%_eq = ((H x) · (ap g p))%_eq.
Proof.
  elim p. clear x y p. intros x.
  change (((refl (f x))· (H x))%_eq = ((H x)·(refl (g x)))%_eq).
  rhs (H x).
  exact (Eq.counit (H x)).
  exact (Eq.unit (H x)).
Defined.

Definition inv {A:Type} {B:A→Type} {f g:(∏ (x:A), B x)} :=
  (λ H x ↦ (H x)⁻¹%_eq) : (f∼g) → (g∼f).

Notation "H '⁻¹'" := (inv H%_pteq) : pointwise_equality_scope.

Definition unit {A B: Type} (f: A → B) (g: B → A) := ((id A) ∼ (g∘f)).
Definition counit {A B: Type} (f: A → B) (g: B → A) := ((f∘g) ∼ (id B)).

(* On a fixed map, keep f explicit and the inverse receiver implicit.
   The three original predicate APIs take A and B explicitly. Their
   final field names remain transparent aliases of the generated pred. *)
Module LeftInverse.
  Prod Inductive LeftInverse {A B : Type} (f : A → B) :=
    inverse :> B → A;
    unit : @PointwiseEquality.unit A B f inverse.
  Arguments Build_LeftInverse : clear implicits.
  Arguments inverse {A B} f {_}.
  Arguments unit {A B} f _.
  Arguments inverse_pred : clear implicits.
  Definition unit_pred := @pred.
End LeftInverse.
Export LeftInverse (LeftInverse(..), LeftInverse_rect, LeftInverse_rec, LeftInverse_ind, LeftInverse_sind).
Export (coercions) LeftInverse.

Module RightInverse.
  Prod Inductive RightInverse {A B : Type} (f : A → B) :=
    inverse :> B → A;
    counit : @PointwiseEquality.counit A B f inverse.
  Arguments Build_RightInverse : clear implicits.
  Arguments inverse {A B} f {_}.
  Arguments counit {A B} f _.
  Arguments inverse_pred : clear implicits.
  Definition counit_pred := @pred.
End RightInverse.
Export RightInverse (RightInverse(..), RightInverse_rect, RightInverse_rec, RightInverse_ind, RightInverse_sind).
Export (coercions) RightInverse.

Module QuasiInverse.
  Prod Inductive QuasiInverse {A B : Type} (f : A → B) :=
    inverse :> B → A;
    unit : @PointwiseEquality.unit A B f inverse;
    counit : @PointwiseEquality.counit A B f inverse.
  Arguments Build_QuasiInverse : clear implicits.
  Arguments inverse {A B} f {_}.
  Arguments unit {A B} f _.
  Arguments counit {A B} f _.
  Arguments inverse_pred : clear implicits.
  Arguments unit_pred : clear implicits.
  Definition counit_pred := @pred.
End QuasiInverse.
Export QuasiInverse (QuasiInverse(..), QuasiInverse_rect, QuasiInverse_rec, QuasiInverse_ind, QuasiInverse_sind).
Export (coercions) QuasiInverse.

Prod Inductive QuasiInvertibleMap (A B : Type) :=
  map : A → B;
  inverse : B → A;
  unit : PointwiseEquality.unit map inverse;
  counit : PointwiseEquality.counit map inverse.

Prod Inductive SplitMono (A B : Type) :=
  map : A → B;
  inverse : B → A;
  unit : PointwiseEquality.unit map inverse.
Export SplitMono (Build_SplitMono, SplitMono_rect, SplitMono_rec, SplitMono_ind, SplitMono_sind).

Prod Inductive SplitEpi (A B : Type) :=
  map : A → B;
  inverse : B → A;
  counit : PointwiseEquality.counit map inverse.
Export SplitEpi (Build_SplitEpi, SplitEpi_rect, SplitEpi_rec, SplitEpi_ind, SplitEpi_sind).

Section InverseBundles.
  Context {A B : Type}.

  Definition quasi_invertible_map_quasi_inverse (m : QuasiInvertibleMap A B) : QuasiInverse (QuasiInvertibleMap.map m) :=
    {| QuasiInverse.inverse := QuasiInvertibleMap.inverse m; QuasiInverse.unit := QuasiInvertibleMap.unit m; QuasiInverse.counit := QuasiInvertibleMap.counit m |}.

  Definition quasi_invertible_map_of_quasi_inverse (f : A → B) (q : QuasiInverse f) : QuasiInvertibleMap A B :=
    QuasiInvertibleMap.literal {| map := f; inverse := @QuasiInverse.inverse _ _ f q;
       unit := QuasiInverse.unit f q; counit := QuasiInverse.counit f q |}.

  Definition quasi_invertible_map_to_sigma (m : QuasiInvertibleMap A B) : ∑ f : A → B, QuasiInverse f :=
    (QuasiInvertibleMap.map m, quasi_invertible_map_quasi_inverse m).

  Definition sigma_to_quasi_invertible_map (s : ∑ f : A → B, QuasiInverse f) : QuasiInvertibleMap A B :=
    quasi_invertible_map_of_quasi_inverse s.1 s.2.

  Lemma quasi_invertible_map_sigma_roundtrip (m : QuasiInvertibleMap A B) :
    sigma_to_quasi_invertible_map (quasi_invertible_map_to_sigma m) = m.
  Proof. elim m using QuasiInvertibleMap.QuasiInvertibleMap_rect. intros f g eta eps. exact (refl _). Defined.

  Lemma sigma_quasi_invertible_map_roundtrip (s : ∑ f : A → B, QuasiInverse f) :
    quasi_invertible_map_to_sigma (sigma_to_quasi_invertible_map s) = s.
  Proof.
    elim s using Sig.Sig_rect. intros f q.
    elim q using QuasiInverse_rect. intros g eta eps. exact (refl _).
  Defined.

  Definition split_mono_left_inverse (m : SplitMono A B) : LeftInverse (SplitMono.map m) :=
    {| LeftInverse.inverse := SplitMono.inverse m; LeftInverse.unit := SplitMono.unit m |}.

  Definition split_mono_of_left_inverse (f : A → B) (l : LeftInverse f) : SplitMono A B :=
    SplitMono.literal {| map := f; inverse := @LeftInverse.inverse _ _ f l; unit := LeftInverse.unit f l |}.

  Definition split_epi_right_inverse (e : SplitEpi A B) : RightInverse (SplitEpi.map e) :=
    {| RightInverse.inverse := SplitEpi.inverse e; RightInverse.counit := SplitEpi.counit e |}.

  Definition split_epi_of_right_inverse (f : A → B) (r : RightInverse f) : SplitEpi A B :=
    SplitEpi.literal {| map := f; inverse := @RightInverse.inverse _ _ f r; counit := RightInverse.counit f r |}.

  Definition split_mono_to_epi (m : SplitMono A B) : SplitEpi B A :=
    SplitEpi.literal {| map := SplitMono.inverse m; inverse := SplitMono.map m;
       counit := λ a ↦ (SplitMono.unit m a)⁻¹%_eq |}.

  Definition split_epi_to_mono (e : SplitEpi B A) : SplitMono A B :=
    SplitMono.literal {| map := SplitEpi.inverse e; inverse := SplitEpi.map e;
       unit := λ a ↦ (SplitEpi.counit e a)⁻¹%_eq |}.
End InverseBundles.

(** Fibres and pullbacks of maps.

    These comparisons give both maps and inverse laws before the bundled
    equivalence type is introduced. *)

Module Fiber.
  Local Open Scope eq_scope.

  Prod Inductive Fiber {A B : Type} (f : A → B) (y : B) :=
    point : A;
    eq : f point = y.
  Arguments Build_Fiber : clear implicits.

  Definition decomposition {X Y : Type} (f : X → Y) : QuasiInvertibleMap X (∑ y, Fiber f y).
  Proof.
    refine 'QuasiInvertibleMap.literal {| map := λ x ↦ (f x,{| point := x; eq := refl (f x) |});
               inverse := λ s ↦ point s.2;
               unit := λ x ↦ refl x; counit := _ |}.
    intros [y [x e]]. elim e using eq_dom_rect. exact (refl _).
  Defined.

  Definition projection {A : Type} (P : A → Type) (a : A) :
    QuasiInvertibleMap (P a) (Fiber (@Sig.pr1 A P) a).
  Proof.
    refine 'QuasiInvertibleMap.literal {| map := λ s ↦
                 @Fiber.literal _ _ (@Sig.pr1 A P) a {| point := (a,s); eq := refl a |};
               inverse := λ v ↦ transport P (eq v) (point v).2;
               unit := λ s ↦ refl s; counit := _ |}.
    intros [[b s] e]. cbn in e. elim e using eq_dom_rect. exact (refl _).
  Defined.
  (** A lift through g ∘ f is a lift through g together with a lift
      through f to its chosen point. No existence condition is needed. *)
  Definition composite {X Y Z : Type} (f : X → Y) (g : Y → Z) (z : Z) :
    QuasiInvertibleMap (Fiber (g ∘ f)%_function z) (∑ t : Fiber g z, Fiber f (point t)).
  Proof.
    refine '(@QuasiInvertibleMap.literal _ _
      {| map := (λ s ↦ (@Fiber.literal _ _ g z {| point := f (point s); eq := eq s |},
                        @Fiber.literal _ _ f _ {| point := point s; eq := refl _ |}));
         inverse := _;
         unit := _;
         counit := _ |}).
    - intros [[y β] [x α]]. exact (@Fiber.literal _ _ (g ∘ f)%_function z
        {| point := x; eq := transport (λ t ↦ g t = z) α⁻¹ β |}).
    - intros [x p]. exact (refl _).
    - intros [[y β] [x α]]. cbn in α. revert β. elim α using eq_dom_rect. intro β. exact (refl _).
  Defined.
End Fiber.

Module Pullback.
  Local Open Scope eq_scope.

  Definition object {X Y Z : Type} (f : X → Z) (u : Y → Z) := ∑ y : Y, ∑ x : X, u y = f x.
  Definition cone {T X Y Z : Type} (f : X → Z) (u : Y → Z) :=
    ∑ g : T → Y, ∑ h : T → X, ∏ t, u (g t) = f (h t).

  Definition evaluate {T X Y Z : Type} {f : X → Z} {u : Y → Z} (m : T → object f u) : @cone T X Y Z f u :=
    (λ t ↦ (m t).1,(λ t ↦ (m t).2.1, λ t ↦ (m t).2.2)).
  Definition assemble {T X Y Z : Type} {f : X → Z} {u : Y → Z} (c : @cone T X Y Z f u) : T → object f u :=
    λ t ↦ (c.1 t,(c.2.1 t,c.2.2 t)).

  Definition reindex {T X Y Z : Type} (f : X → Z) (u : Y → Z) (v : T → Y) :
    object f (u ∘ v)%_function → object f u := λ s ↦ (v s.1,s.2).

  Definition reindex_identity {X Y Z : Type} (f : X → Z) (u : Y → Z) (s : object f u) :
    reindex f u (id Y) s = s.
  Proof. destruct s. exact (refl _). Defined.

  Definition reindex_compose {S T X Y Z : Type} (f : X → Z) (u : Y → Z) (v : T → Y) (w : S → T)
    (s : object f (u ∘ (v ∘ w))%_function) :
    reindex f u v (reindex f (u ∘ v)%_function w s) = reindex f u (v ∘ w)%_function s := refl _.

  Definition fiber {X Y Z : Type} (f : X → Z) (u : Y → Z) (y : Y) :
    QuasiInvertibleMap (Fiber.Fiber (@Sig.pr1 Y (λ b ↦ ∑ x, u b = f x)) y) (Fiber.Fiber f (u y)).
  Proof.
    pose (P := λ b : Y ↦ ∑ x : X, u b = f x).
    refine 'QuasiInvertibleMap.literal {| map := λ v ↦ let z := QuasiInvertibleMap.inverse (Fiber.projection P y) v in
                {| Fiber.point := z.1; Fiber.eq := (z.2)⁻¹ |};
               inverse := λ v ↦ QuasiInvertibleMap.map (Fiber.projection P y) (Fiber.point v,(Fiber.eq v)⁻¹);
               unit := _; counit := _ |}.
    - intros [[b [x p]] q]. cbn in q. elim q using eq_dom_rect.
      exact (ap (λ t ↦ QuasiInvertibleMap.map (Fiber.projection P b) (x,t)) (Eq.invol p)⁻¹).
    - intros [x p]. exact (ap (λ t ↦ {| Fiber.point := x; Fiber.eq := t |}) (Eq.invol p)).
  Defined.

  Definition paste {T X Y Z : Type} (f : X → Z) (u : Y → Z) (v : T → Y) :
    QuasiInvertibleMap (object (@Sig.pr1 Y (λ y ↦ ∑ x, u y = f x)) v) (object f (u ∘ v)%_function).
  Proof.
    refine 'QuasiInvertibleMap.literal {| map := λ s : object (@Sig.pr1 Y (λ y ↦ ∑ x, u y = f x)) v ↦
      (s.1,(s.2.1.2.1, transport (λ y ↦ u y = f s.2.1.2.1) (s.2.2)⁻¹ s.2.1.2.2));
      inverse := λ s : object f (u ∘ v)%_function ↦
        ((s.1,((v s.1,s.2),refl (v s.1))) : object (@Sig.pr1 Y (λ y ↦ ∑ x, u y = f x)) v);
      unit := _; counit := _ |}.
    - intros [t [[y [x p]] q]]. cbn in q. revert p. elim q using eq_dom_rect. intro p. exact (refl _).
    - intros [t [x p]]. exact (refl _).
  Defined.

  Definition point {X Y : Type} (f : X → Y) (a : Y) :
    QuasiInvertibleMap (Fiber.Fiber f a) (Pullback.object f (λ _ : One ↦ a)).
  Proof.
    refine '(@QuasiInvertibleMap.literal _ _
      {| map := (λ v : Fiber.Fiber f a ↦ (One.pt,(Fiber.point v,(Fiber.eq v)⁻¹)));
         inverse := (λ t : Pullback.object f (λ _ : One ↦ a) ↦
           @Fiber.literal _ _ f a {| point := t.2.1; eq := (t.2.2)⁻¹ |});
         unit := _;
         counit := _ |}).
    - intros [x e]. exact (ap (λ r ↦ @Fiber.literal _ _ f a {| point := x; eq := r |}) (Eq.invol e)⁻¹).
    - intros [[] [x e]]. exact (ap (λ r ↦ (One.pt,(x,r))) (Eq.invol e)).
  Defined.
End Pullback.

Definition quasi_inverse_to_left_inverse {A B: Type} (f: A → B) (g: QuasiInverse f):=
  {| LeftInverse.inverse := g; LeftInverse.unit := QuasiInverse.unit f g |} : (LeftInverse f).

Definition quasi_inverse_to_right_inverse {A B: Type} (f: A → B) (g: QuasiInverse f):=
  {| RightInverse.inverse := g; RightInverse.counit := QuasiInverse.counit f g |} : (RightInverse f).

Module BiInverse.
  Prod Inductive BiInverse {A B : Type} (f : A → B) :=
    left : LeftInverse f;
    right : RightInverse f.
  Arguments Build_BiInverse : clear implicits.
  Arguments left {A B} f _.
  Arguments right {A B} f _.
End BiInverse.
Export BiInverse (BiInverse(..), BiInverse_rect, BiInverse_rec, BiInverse_ind, BiInverse_sind).
Export (coercions) BiInverse.

(* Definition biinv {A B: Type} (f: A → B) := (LeftInverse.inverse f) × (RightInverse.inverse f). *)

Theorem quasi_inverse_iff_bi_inverse {A B:Type} (f:A→B):(QuasiInverse f)↔(BiInverse f).
Proof.
  refine '(_, _).
  - intros g.
    exact {| BiInverse.left := {| LeftInverse.inverse := g; LeftInverse.unit := QuasiInverse.unit f g |};
            BiInverse.right := {| RightInverse.inverse := g; RightInverse.counit := QuasiInverse.counit f g|} |}.
  - hnf. intros biinv.
    pose (g := (BiInverse.left f biinv)).
    pose (η := (LeftInverse.unit f (BiInverse.left f biinv))).
    pose (h := (BiInverse.right f biinv)).
    pose (ϵ := (RightInverse.counit f (BiInverse.right f biinv))).
    pose (γ := (λ (y:B) ↦ ((ap g (ϵ y)) ⁻¹·(η (h y))⁻¹)%_eq): g ∼ h).
    exact {| QuasiInverse.inverse := g;
            QuasiInverse.unit := η;
            QuasiInverse.counit := (λ y ↦ ((ap f (γ y)) · (ϵ y))%_eq) |}.
Defined.

Theorem pt_eq_naturality_at_identity {A:Type} (f: A → A) (H: f ∼ (id A)) (x: A):
  (ap f (H x)) =(H (f x)).
(* HoTTBook 2.4.4 *)
Proof.
  apply (Eq.rcancel (H x)).
  rhs (H (f x)·ap (id A) (H x))%_eq. cancel_concat. exact (ap_id (H x)).
  exact (naturality H (H x)).
Defined.

Module RightCoherence.
Section Law.
  Context {A B: Type} {f:A→B} {g:B→A}.
  Prod Inductive RightCoherence (ϵ : (f∘g) ∼ (id B)) :=
    (* mnemonic: involves the function f on the right of (g∘f) *)
    unit : (id A) ∼ (g∘f);
    witness : ∏ (x:A), ap f (unit x) = (ϵ (f x))⁻¹%_eq.
End Law.
Arguments unit {A B f g} ϵ _.
Arguments witness {A B f g} ϵ _.
End RightCoherence.
Export RightCoherence (RightCoherence(..), RightCoherence_rect, RightCoherence_rec, RightCoherence_ind, RightCoherence_sind).

Module LeftCoherence.
Section Law.
  Context {A B: Type} {f:A→B} {g:B→A}.
  Prod Inductive LeftCoherence (η : (id A) ∼ (g∘f)) :=
    (* mnemonic: involves the function g on the left of (g∘f) *)
    counit : (f∘g) ∼ (id B);
    witness : ∏ (y:B), ap g (counit y) = (η (g y))⁻¹%_eq.
End Law.
Arguments counit {A B f g} η _.
Arguments witness {A B f g} η _.
End LeftCoherence.
Export LeftCoherence (LeftCoherence(..), LeftCoherence_rect, LeftCoherence_rec, LeftCoherence_ind, LeftCoherence_sind).

Section PointwiseEqualityCoherence.
  Context {A B: Type} {f:A→B} {g:B→A}.

  Theorem left_coherence_implies_right_coherence (η: (id A)∼(g∘f)) (ϵ: (f∘g)∼(id B)):
    (∏ (y:B), ap g (ϵ y) = (η (g y))⁻¹%_eq)→(∏ (x:A), ap f (η x) = (ϵ (f x))⁻¹%_eq).
  (* HoTT Book, Lemma 4.2.2, on the two triangle identities. *)
  Proof.
    intros υ x.

    (* naturality of η, followed by cancellation. *)
    assert (ηnat: ((η x)·(η ((g∘f) x)))%_eq = ((η x)·(ap (g∘f) (η x)))%_eq).
    {
      lhs (ap (id A) (η x) · η ((g∘f) x))%_eq.
      - inverse. exact (ap (λ q ↦ (q · η ((g∘f) x))%_eq) (ap_id (η x))).
      - exact (naturality η (η x)).
    }
    assert (ηself: (ap (g∘f) (η x)) = (η ((g∘f) x))).
    {
      inverse. exact (Eq.lcancel (η x) ηnat).
    }

    (* Express η at g(f x) using the given left coherence. *)
    assert (ηcoh: (η ((g∘f) x)) = (ap g (ϵ (f x)))⁻¹%_eq).
    {
      inverse. lhs (((η ((g∘f) x))⁻¹)⁻¹)%_eq.
      - exact (ap (λ q ↦ Eq.inv q) (υ (f x))).
      - exact (Eq.invol (η ((g∘f) x))).
    }

    (* Apply f and use the self-naturality of ϵ. *)
    assert (triangle: (ap (f∘g) (ap f (η x))) = ((ϵ ((f∘g) (f x)))⁻¹%_eq)).
    {
      exact (
          (ap_compose f (f∘g) (η x))⁻¹
            · ap_compose (g∘f) f (η x)
            · ap (ap f) ηself
            · ap (ap f) ηcoh
            · ap_inv f (ap g (ϵ (f x)))
            · ap (λ q ↦ Eq.inv q) ((ap_compose g f (ϵ (f x)))⁻¹%_eq)
            · ap (λ q ↦ Eq.inv q) (pt_eq_naturality_at_identity (f∘g) ϵ (f x)))%_eq.
    }

    (* Naturality of ϵ turns this into an inverse equation. *)
    assert (invEq: ((ϵ (f x))·(ap f (η x)))%_eq = (refl ((f∘g) (f x)))).
    {
      exact (
          ap (λ q ↦ (ϵ (f x) · q)%_eq) ((ap_id (ap f (η x)))⁻¹%_eq)
            · (naturality ϵ (ap f (η x)))⁻¹
            · ap (λ q ↦ (q · (ϵ ((f∘g) (f x))))%_eq) triangle
            · Eq.linv (ϵ ((f∘g) (f x))))%_eq.
    }

    exact (Eq.lcancel (ϵ (f x)) (invEq·(Eq.rinv (ϵ (f x)))⁻¹)%_eq).
  Defined.
End PointwiseEqualityCoherence.

Theorem coherence_reciprocity {A B: Type} {f:A→B} {g:B→A}
  (η : (id A) ∼ (g∘f)) (ϵ : (f∘g) ∼ (id B)):
  (∏ (y:B), (ap g (ϵ y))=(η (g y))⁻¹%_eq) ↔ (∏ (x:A), (ap f (η x))=(ϵ (f x))⁻¹%_eq).
Proof.
  refine '(_, _).
  - exact (left_coherence_implies_right_coherence η ϵ).
  - intro ρ.

    assert (υ: ∏ (x:A), (ap f ((η x)⁻¹%_eq)) = ((ϵ (f x))⁻¹)⁻¹%_eq).
    {
      exact (λ x ↦ (ap_inv f (η x) · ap (λ q ↦ Eq.inv q) (ρ x))%_eq).
    }

    pose (σ := @left_coherence_implies_right_coherence B A g f (inv ϵ) (inv η) υ).

    intro y. apply inveqinv_to_eq.
    exact (((ap_inv g (ϵ y))⁻¹) · (σ y))%_eq.
Defined.

Definition left_to_right_coherence {A B:Type} {f:A→B} {g:B→A}
  {η : (id A) ∼ (g∘f)} (c : LeftCoherence η)
  : (RightCoherence (LeftCoherence.counit η c)) :=
  {| RightCoherence.unit := η; RightCoherence.witness := (left_coherence_implies_right_coherence η (LeftCoherence.counit η c) (LeftCoherence.witness η c)) |}.

Definition right_to_left_coherence {A B:Type} {f:A→B} {g:B→A}
  {ϵ : (f∘g) ∼ (id B)} (c : RightCoherence ϵ)
  : (LeftCoherence (RightCoherence.unit ϵ c)) :=
  {| LeftCoherence.counit := ϵ; LeftCoherence.witness := (coherence_reciprocity (RightCoherence.unit ϵ c) ϵ).2 (RightCoherence.witness ϵ c) |}.


(* Definition ishae  := *)
  (*   ∑ (g: B → A) (η:(id A)∼(g∘f)) (ϵ: (f∘g)∼(id B)), *)
  (*     (RightCoherence.witness η ϵ). *)

Module HalfAdjointEquivalence.
  Prod Inductive HalfAdjointEquivalence {A B : Type} (f : A → B) :=
    inverse :> B → A;
    counit : (f∘inverse) ∼ (id B);
    right_coherence : RightCoherence counit.
  Arguments Build_HalfAdjointEquivalence : clear implicits.
  Arguments inverse {A B} f _.
  Arguments counit {A B} f _.
  Arguments right_coherence {A B} f _.
End HalfAdjointEquivalence.
Export HalfAdjointEquivalence (HalfAdjointEquivalence(..), HalfAdjointEquivalence_rect, HalfAdjointEquivalence_rec, HalfAdjointEquivalence_ind, HalfAdjointEquivalence_sind).
Export (coercions) HalfAdjointEquivalence.

(* qinv_to_ishae *)
Definition quasi_inverse_to_half_adjoint {A B:Type} (f:A→B):
  (QuasiInverse f) → (HalfAdjointEquivalence f).
Proof.
  intros H. elim H. intros g η ϵ.

  pose (ϵ' :=
    (λ (y:B) ↦
      ((ϵ ((f∘g) y))⁻¹
      · ap f ((η (g y))⁻¹%_eq)
      · ϵ y)%_eq)).

  refine '{|
    HalfAdjointEquivalence.inverse := g;
    HalfAdjointEquivalence.counit := ϵ';
    HalfAdjointEquivalence.right_coherence := {|
      RightCoherence.unit := η;
      RightCoherence.witness := _
    |}
  |}.
  intro x.

  pose (a := ap f ((η x)⁻¹%_eq)).
  pose (b := ϵ (f x)).
  pose (c := ϵ ((f∘g) (f x))).
  pose (d := ap f ((η ((g∘f) x))⁻¹%_eq)).

  (* Self-naturality of the pointwise inverse of η. *)
  assert (Hself : ap (f∘g) a = d).
  {
    exact (
      (ap_compose f (f∘g) ((η x)⁻¹%_eq))⁻¹
      · ap_compose (g∘f) f ((η x)⁻¹%_eq)
      · ap (ap f)
          (pt_eq_naturality_at_identity (g∘f) (λ z ↦ (η z)⁻¹%_eq) x))%_eq.
  }

  (* Naturality of ϵ along the inverse unit. *)
  assert (Hnat : (d · b)%_eq = (c · a)%_eq).
  {
    exact (
      ap (λ q ↦ (q · b)%_eq) (Hself⁻¹%_eq)
      · naturality ϵ a
      · ap (λ q ↦ (c · q)%_eq) (ap_id a))%_eq.
  }

  (* (ϵ' (f x)) = ((c⁻¹ · d) · b) = (c⁻¹ · (c · a)) = a. *)
  assert (Hcorrected : ϵ' (f x) = a).
  {
    exact (
      (Eq.assoc (c⁻¹%_eq) d b)⁻¹
      · ap (λ q ↦ ((c⁻¹) · q)%_eq) Hnat
      · Eq.assoc (c⁻¹%_eq) c a
      · ap (λ q ↦ (q · a)%_eq) (Eq.linv c)
      · Eq.unit a)%_eq.
  }

  (* ap f (η x) = (ϵ' (f x))⁻¹. *)
  apply inveq_to_eqinv.
  exact ((ap_inv f (η x))⁻¹ · Hcorrected⁻¹)%_eq.
Defined.

(** @math [1.1.50] A path between functions gives pointwise paths. *)
Definition happly {A:Type} {B:A→Type} {f g:(∏ (x:A), B x)} : (f=g) → (f∼g).
  intro p; elim p. intro section.
  intro x. refl (section x).
Defined.

(* Axiom funext : ∏ {A : Type} {B : A → Type} {f g : ∏ x : A, B x}, (f ∼ g) → (f = g). *)

Prod Inductive ContractibleType :=
  carrier: Type;
  center: carrier;
  contraction: ∏ (x : carrier), center = x.
Export ContractibleType (ContractibleType(..)).
Notation is_contractible := ContractibleType.carrier_pred.
(* `ContractibleType.carrier:>Type` does not automatically coerce `ContractibleType >-> Sortclass` *)
Coercion ContractibleType.carrier: ContractibleType >-> Sortclass.

Definition equality_in_contractible_type {A : ContractibleType} (x y : A) : ContractibleType.
Proof.
  refine 'ContractibleType.literal {| carrier := x = y :> A; center := ((ContractibleType.contraction A x)⁻¹ · ContractibleType.contraction A y)%_eq;
             contraction := _ |}.
  intro p; elim p. intro a.
  exact (Eq.linv (ContractibleType.contraction A a)).
Defined.

Definition retract_contr {A : ContractibleType} (r : ∑ B : Type, SplitEpi A B) : ContractibleType :=
  ContractibleType.literal {| carrier := r.1;
     center := SplitEpi.map r.2 (ContractibleType.center A);
     contraction := λ y ↦ (ap (SplitEpi.map r.2) (ContractibleType.contraction A (SplitEpi.inverse r.2 y)) · SplitEpi.counit r.2 y)%_eq |}.

(****************)
(* 2-equalities *)
(****************)

Definition lwhisker {A:Type} {x y z:A} (p:x=y) {r s:y=z} (β:r=s): (p·r)%_eq = (p·s)%_eq
  (* Alternatively, double induction on p and β gives a propositionally
     equal construction, but computes only when both are reflexivity:
     ```intro p; elim p; intros x0. intros r0 s0.
        intro β0; elim β0; intro t0. exact (refl (refl x0 · t0)%_eq).```
     Using ap preserves arbitrary p and computes whenever β is reflexivity
     and whiskering is more transparently described as the action of
     concatenation with a fixed 1-path on a 2-path.
   *)
  := (ap (fun r0 => (p · r0)%_eq) β).

Notation "p '·ₗ' β" := (lwhisker p β) : eq_scope.

Theorem lwhisker_to_concat : ∏ (A:Type) (y z:A) (r s : y = z) (β : r = s),
    ((refl y) ·ₗ β)%_eq = ((Eq.unit r) · β · (Eq.unit s) ⁻¹)%_eq.
  intros A y z r s.
  intro β; elim β; intro r0.
  elim r0. intro y0.
  refl (refl (refl y0)).
Defined.

Definition rwhisker {A:Type} {x y z:A} {p q:x=y} (α:p=q) (r:y=z): (p·r)%_eq = (q·r)%_eq
  := (ap (fun p0 => (p0 · r)%_eq) α).

Notation "α '·ᵣ' r" := (rwhisker α r) : eq_scope.

Definition horizontal_eq_composition : ∏ {A:Type} {x y z:A} {p q:x=y} {r s: y = z},
    (p = q) → (r = s) → (p · r)%_eq = (q · s)%_eq.
  intros A x y z p q r s.
  intros α. elim α. intros p0.
  intros β.
  exact (ap (fun t => (p0 · t)%_eq) β).
Defined.

Notation "α '·₂' β" := (horizontal_eq_composition α β) : eq_scope.

Theorem horizontal_composition_by_whiskering
  : ∏ {A:Type} {x y z:A} {p q:x=y} {r s: y = z}
      (α : p = q) (β : r = s), (α ·₂ β)%_eq = ((α ·ᵣ r) · (q ·ₗ β))%_eq.
  intros A x y z p q r s.
  intro α; elim α. intro p0.
  intro β; elim β. intro r0.
  refl (refl (p0 · r0)%_eq).
Defined.

(***********************)
(* (*****************) *)
(* (* FIX for LTAC2 *) *)
(* (*****************) *)
(***********************)

(* Goal ∏ (A:Type) (x:A) (α β: (refl x) = (refl x)), α ·₂ β = (α · β)%_eq. *)
(* Proof. *)
(*   intros. *)
(*   assert (T0 : α ·₂ β = ((α ·ᵣ (refl x)) · ((refl x) ·ₗ β))%_eq). *)
(*   exact (horizontal_composition_by_whiskering α β). *)
(*   assert (T1 : (α ·ᵣ refl x · refl x ·ₗ β)%_eq = (α · β)%_eq). shelve. *)
(*   exact (T0 · T1)%_eq. *)
(*   Unshelve. *)
(*   set (t0 := (α ·ᵣ refl x)). *)
(*   set (t1 := (refl x ·ₗ β)). *)
(*   set (u0 := ((eqru (refl x))⁻¹ · α · (eqru (refl x)))%_eq). *)
(*   set (u1 := ((eqlu(refl x))⁻¹ · β · (eqlu(refl x)))%_eq). *)
(*   assert (L01 : t0 = u0). shelve. *)
(*   assert (L02 : t1 = u1). shelve. *)
(*   assert (L03 : (t0 · t1)%_eq = (u0 · u1)%_eq). *)
(*   exact (L01 ·₂ L02). *)
(*   shelve. *)

(*   Unshelve. *)

(*   unfold t0; unfold u0. *)
(*   elim α. intro r0. elim r0. *)
(*   intro x0. cbv. exact (refl (refl (refl x0))). *)

(*   unfold t1; unfold u1. *)
(*   elim β. intro s0. elim s0. *)
(*   intro x1. cbv. exact (refl (refl (refl x1))). *)

(*   assert (L04 : (u0 · u1)%_eq = (α · β)%_eq). shelve. *)
(*   exact (L03 · L04)%_eq. Unshelve. *)
(*   clear T0 t0 t1 L01 L02 L03. *)

(*   assert (L0 : u0 = α). *)
(*   unfold u0. unfold ru. cbv. elim α. intro p1. exact (refl (refl p1)). *)

(*   assert (L1 : u1 = β). *)
(*   unfold u1. unfold eqlu. cbv. elim β. intro p2. exact (refl (refl p2)). *)

(*   exact (L0 ·₂ L1). *)
(* Defined. *)

(* Axiom FunctionExtensionality : ∏ {A:Type} {B: A → Type} (f g: ∏ (x:A), B x), *)
(*     HomotopyInversePair (@happly A B f g) (@funext A B f g). *)

(**************)
(* Truncation *)
(**************)

Inductive trunc_index : Type :=
| minus_two : trunc_index
| trunc_index_S : trunc_index → trunc_index.

(* Inductive isTrunc (A: Type) : trunc_index → Type := *)
(* | base_trunc : (isContr A) → (isTrunc A minus_two) *)
(* | trunc_S : ∏ (n: trunc_index), (∏ (x y:A), isTrunc (x = y) n) *)
(*                                  → isTrunc A (trunc_index_S n). *)

Derive Branches trunc_index.
End PointwiseEquality.
Module PtEq := PointwiseEquality.
Notation pt_eq := pointwise_equality (only parsing).
