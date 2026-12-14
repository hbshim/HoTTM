From HoTTM.Foundation Require Import Quotient.

(* Frozen transparent definitions from before the interface change. Comparing
   open proof terms with refl makes changes to the chosen contractions and
   higher coherence observable, even when both maps still have the same type. *)
Module Previous.
Local Definition eq_dom_rect@{i m h | m < h} :=
  typefamily_on_eqs_unbased_to_based@{i m} eq_rect@{i m}.
Local Arguments eq_dom_rect [A] a Q _ b q.

Local Definition based_equalities_are_contractible {A:Type} (x:A) : ContractibleType.
Proof.
  refine '{| ContractibleType.carrier := ∑ (y:A), x = y; ContractibleType.center := (x, refl x); ContractibleType.contraction := _ |}.
  intros s. elim s. intros y p.
  revert y p. apply (eq_dom_rect x). exact (refl _).
Defined.

Theorem funext {A:Type} {B:A→Type} {f g: ∏ (x:A), B x}: (f ∼ g) → (f = g).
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

  Theorem happly_funext {g : ∏ x : A, B x} (h : f ∼ g) :
    happly (funext h) = h.
  Proof.
    pose (H := @funext_weak A (λ x ↦ based_equalities_are_contractible (f x))).
    pose (s := (λ x ↦ (g x, h x)) : based_section).
    exact (happly_project_section s ((H.2 reflexive_section)⁻¹ · H.2 s)%_eq).
  Defined.

  Theorem funext_happly {g : ∏ x : A, B x} (p : f = g) :
    funext (happly p) = p.
  Proof.
    revert g p. apply (eq_dom_rect f).
    pose (H := @funext_weak A (λ x ↦ based_equalities_are_contractible (f x))).
    exact (ap (ap project_section) (Eq.linv (H.2 reflexive_section))).
  Defined.
End FunctionExtensionality.

Definition equiv_funext {A : Type} {B : A → Type} (f g : ∏ x, B x) : (f = g) ≃ (f ∼ g) :=
  quasi_invertible_map_to_equiv {| QuasiInvertibleMap.map := happly; QuasiInvertibleMap.inverse := funext;
                      QuasiInvertibleMap.unit := λ p ↦ (funext_happly f p)⁻¹%_eq; QuasiInvertibleMap.counit := happly_funext f |}.

Definition funext_eq@{i j k h | i <= k, j <= k, k < h}
  {A : Type@{i}} {B : A → Type@{j}} (f g : ∏ x, B x) : (f ∼ g) = (@eq@{k} _ f g) :> Type@{k} :=
  ua@{k k h} (equiv_inverse@{k k k} (equiv_funext@{i j k h h} f g)).

Definition sigma_fiber_eq@{a p q t s h | a <= t, p <= t, q <= t, t < s, s < h}
  {A : Type@{a}} {P : A → Type@{p}} {Q : A → Type@{q}} (e : ∏ x, Equiv@{p q t} (P x) (Q x)) :
  @eq@{s} Type@{t} (Sig.Sig@{t} A P) (Sig.Sig@{t} A Q) :=
  @ap@{s} (A → Type@{t}) Type@{t} (Sig.Sig@{t} A) P Q
    (@funext@{a s s h h} A (λ _ ↦ Type@{t}) P Q (λ x ↦ ua@{t q s} (e x))).

(* The two operations in the original sethood proof are checked against
   their frozen definitions in Conversion below. *)
Definition forall_is_set {A : Type} {B : A → Type} (h : ∏ x, is_set (B x)) : is_set (∏ x, B x).
Proof.
  intros f g p q. apply (equiv_injective (Equivalence.happly_equivalence f g)).
  apply Equivalence.eq_of_homotopy. intro x. apply h.
Defined.

End Previous.

Section Conversion.
  Universes i j k h.
  Constraint i <= k, j <= k, k < h.
  Context {A : Type@{i}} {B : A → Type@{j}} (f g : ∏ x : A, B x).
  Local Notation witness := (funext_equiv@{i j k h} f g).

  Example forward_function : Equiv.map witness = @Previous.funext@{i j k h h} A B f g := refl _.
  Example forward_open (v : f ∼ g) : witness v = Previous.funext@{i j k h h} v := refl _.
  Example inverse_function : Equiv.inverse witness = @happly@{i j k} A B f g := refl _.
  Example inverse_open (p : f = g) : Equiv.inverse witness p = happly@{i j k} p := refl _.

  Example evaluation_proof : @happly_funext@{i j k h} A B f g =
    @Previous.happly_funext@{i j k h h} A B f g := refl _.
  Example extension_proof : @funext_happly@{i j k h} A B f g =
    @Previous.funext_happly@{i j k h h} A B f g := refl _.
  Example evaluation_open (v : f ∼ g) : happly_funext f v = Previous.happly_funext f v := refl _.
  Example extension_open (p : f = g) : funext_happly f p = Previous.funext_happly f p := refl _.

  Local Notation evaluation := (Equivalence.happly_equivalence@{i j k h} f g).
  Example evaluation_equivalence : evaluation =
    Previous.equiv_funext@{i j k h h} f g := refl _.
  Example full_equivalence : witness =
    equiv_inverse@{k k k} (Previous.equiv_funext@{i j k h h} f g) :=
    refl (equiv_inverse@{k k k} evaluation).
  Example identification : funext@{i j h k k h} f g = Previous.funext_eq@{i j k h} f g :=
    refl (ua@{k k h} (equiv_inverse@{k k k} evaluation)).
  Example supplied_witness : funext@{i j h k k h} f g = ua@{k k h} witness := refl _.
  Example univalence_comparison : idtoequiv (funext f g) = witness := ua_counit witness.
  Fail Definition recovered_map (v : f ∼ g) : idtoequiv (funext f g) v = witness v := refl _.
  Fail Definition transport_computes (v : f ∼ g) :
    transport (λ T : Type ↦ T) (funext f g) v = witness v := refl _.
End Conversion.

Example sigma_families@{a p q t s h | a <= t, p <= t, q <= t, t < s, s < h} :
  @eq@{s} _ (@sigma_fiber_eq@{a p q s t t t s h t}) (@Previous.sigma_fiber_eq@{a p q t s h}) :=
  @refl@{s} _ _.

(* The proof at k inhabits sethood at every s above k, even when its
   extensionality witness lies below s. At matching levels the proofs compute
   alike. Uniqueness of sethood compares independently instantiated proofs. *)
Definition function_sethood_at_outer@{i j s k u | i <= k, j <= k, k <= s, k < u}
  {A : Type@{i}} {B : A → Type@{j}} (h : ∏ x, is_set@{j} (B x)) : is_set@{s} (∏ x, B x) :=
  @forall_is_set@{i j k k u u} A B h.

Example function_sethood@{i j s w | i <= s, j <= s, s < w}
  {A : Type@{i}} {B : A → Type@{j}} (h : ∏ x, is_set@{j} (B x)) :
  @forall_is_set@{i j s s w w} A B h = @Previous.forall_is_set@{i j s s w w} A B h := refl _.

Example function_sethood_independent@{i j s k u w | i <= k, j <= k, k <= s, k < u, s < w}
  {A : Type@{i}} {B : A → Type@{j}} (h : ∏ x, is_set@{j} (B x)) :
  @forall_is_set@{i j s s w w} A B h = @Previous.forall_is_set@{i j s k u w} A B h.
Proof.
  apply (prop_valued_pi_is_prop (λ f ↦ prop_valued_pi_is_prop
    (λ g ↦ HProp.witness (propositionality_prop (f = g))))).
Defined.

(* The outer path level s may exceed both the pointwise level k and the
   upper level u of the extensionality witness. *)
Definition dependent_arrow_levels@{a b c s k u | a <= s, b <= k, c <= k, k <= s, k < u} :=
  @Equivalence.lift_arrow_equiv@{a b c s s s s k u}.
Definition dependent_product_levels@{a b c s k u | a <= s, b <= k, c <= k, k <= s, k < u} :=
  @Equivalence.lift_forall_domain_equiv@{a b c s s s k u}.
