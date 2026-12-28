From HoTTM.Foundation Require Import Equality.

Section BasicInterfaces.
  Universes u v.
  Context (A : Type@{u}) (P : A → Type@{u}) (Q : ∏ x, P x → Type@{u}).
  Definition nested_witness : (∃ (x : A) (b : P x), Q x b) →
    (∑ (x : A) (b : P x), Q x b) := id _.
  Example witnesses_compute (x : A) (b : P x) (c : Q x b) :
    (nested_witness (exists _ x (exists _ b c))).2.2 = c := refl c.
  Example sigma_literal (x : A) (b : P x) :
    Sig.literal@{u} {| pr1 := x; pr2 := b |} = Sig.pair x b := refl _.
  Example sigma_exists (x : A) (b : P x) :
    @Sig.exists@{u} A P x b = (x,b) := refl _.
  Example sigma_condition (x : A) : Sig.pr1_pred A P x = P x := refl _.
  Example sigma_elimination (R : Sig@{u} A P → Type@{v}) (d : ∏ x b, R (x,b))
    (x : A) (b : P x) : @Sig.Sig_rect@{u v} A P R d (x,b) = d x b := refl _.
  Definition sigma_eliminator := @Sig.Sig_rect@{u v}.
  Definition sum_eliminator := @Sum.Sum_rect@{u v}.
  Definition unbased_eliminator := @eq_unbased_rect@{u v}.
  Example domain_at_refl (x : A) (R : ∏ y, x = y → Type@{v}) (d : R x (refl x)) :
    eq_dom_rect x R d x (refl x) = d := refl d.
  Example codomain_at_refl (x : A) (R : ∏ y, y = x → Type@{v}) (d : R x (refl x)) :
    eq_cod_based_rect x R d x (refl x) = d := refl d.
End BasicInterfaces.

Module PatternConditionals.
  Import IfNotations.
  Section Core.
    Context (A : Type) (x y : A) (i : Two).
    Example if_zero : (if Two.zero is Two.zero then x else y) = x := refl _.
    Local Close Scope core_scope.
    Fail Check (if i is Two.zero then x else y).
    Check (if i is Two.zero then x else y)%_core.
  End Core.
End PatternConditionals.

Section AbstractEliminator.
  Universes i m.
  Context (J : ∏ (A : Type@{i}) (P : ∏ x y : A, x = y → Type@{m}),
    (∏ x, P x x (refl x)) → ∏ x y (p : x = y), P x y p).
  Context (A : Type@{i}) (x : A) (Q : ∏ y, x = y → Type@{m}) (b : Q x (refl x)).
  Local Definition at_refl := typefamily_on_eqs_unbased_to_based@{i m} J A x Q b x (refl x).
  Example uses_supplied_rule : at_refl =
    J A (λ _ _ _ ↦ Q x (refl x)) (λ _ ↦ b) x x (refl x) := refl _.
  Fail Definition abstract_beta : at_refl = b := refl b.
End AbstractEliminator.

Section Reflexivity.
  Context {A B : Type} (a b : A) (f : A → B).

  Example inferred_point : a = a.
  Proof. refl. Defined.
  Example supplied_point : a = a.
  Proof. refl a. Defined.
  Example compound_point : id B (f a) = f a.
  Proof. refl (f a). Defined.
  Example inferred_parameter : id A = id A.
  Proof. refl (id _). Defined.
  Example nested_point : refl a = refl a.
  Proof. refl (refl _). Defined.
  Example wrong_point : a = a.
  Proof. Fail refl b. exact (refl a). Defined.
  Example nested_constructor : refl a = refl a := refl (refl a).
  Local Open Scope eq_scope.
  Fail Check (1 : a = a).
  Fail Check (1%eq : a = a).
  Fail Check (1%_eq : a = a).

  Local Definition hidden_goal (x y : A) := x = y.
  Example explicit_convertible : hidden_goal (id A a) a.
  Proof. Fail refl. refl a. Defined.

  Definition from_pattern {x y : A} (p : x = y) : A :=
    match p with refl z => z end.
  Example pattern_computes : from_pattern (refl a) = a := refl a.
End Reflexivity.

From HoTTM.Foundation Require Import DependentEquality.

Section ConstantTransport.
  Context {A B : Type} (x : A) (f : A → B) {b c : B} (q : b = c).
  Fail Example open_left_unit : (transportconst (refl x) b · q)%_eq = q := refl q.
  Example open_left_unit_path : (transportconst (refl x) b · q)%_eq = q := Eq.unit q.
  Example closed_left_unit : (transportconst (refl x) b · refl b)%_eq = refl b := refl _.
  Example dependent_action : lower_beta f (refl x) = refl (refl (f x)) := refl _.
End ConstantTransport.

(* Freeze the former reconstruction term, including its match on an open pair. *)
Local Definition previous_reconstruction {A : Type} {P : A → Type}
  (w : ∑ x, P x) {y : A} : ∏ p : w.1 = y, w = (y, transport P p w.2).
Proof.
  elim w using Sig.Sig_rect. cbv beta iota delta [Sig.pr1 Sig.pr2]. intros x u p.
  revert u. elim p using eq_rect. intros z v. exact (refl (z,v)).
Defined.

Section Reconstruction.
  Context {A : Type} {P : A → Type} (a : A) (u : P a).
  Local Notation w := (@Sig.pair A P a u).
  Example base_change_refl : Sig.base_change w (refl a) = refl w := refl _.
  Example project_base_change_refl : Sig.ap_pr1_base_change w (refl a) = refl (refl a) := refl _.
  Example project_base_change (v : ∑ x, P x) {y} (p : v.1 = y) :
    ap (@Sig.pr1 A P) (Sig.base_change v p) = p := Sig.ap_pr1_base_change v p.
  Fail Definition reconstruction_open_by_conversion (v : ∑ x, P x) {y} (p : v.1 = y) :
    Sig.base_change v p = previous_reconstruction v p := refl _.
  Example reconstruction_open (v : ∑ x, P x) {y} (p : v.1 = y) :
    Sig.base_change v p = previous_reconstruction v p.
  Proof.
    revert y p. elim v using Sig.Sig_rect. intros x b y p. change (x = y) in p.
    revert b. elim p using eq_rect. intros z b. exact (refl (refl (z,b))).
  Defined.
End Reconstruction.

Definition base_change_level@{u |} := @Sig.base_change@{u u u}.
Definition project_base_change_level@{u |} := @Sig.ap_pr1_base_change@{u u u}.
Definition lower_beta_level@{u |} := @lower_beta@{u}.
Definition lift_level@{u |} := @Sig.lift@{u u u u}.
Definition lift_rect_level@{u |} := @Sig.lift_rect@{u u u u u}.
Definition lift_concat_level@{u |} := @Sig.lift_concat@{u u}.
Definition lift_assoc_level@{u |} := @Sig.lift_assoc@{u u u u u}.
Definition apd_level@{u |} := @apd@{u u u}.

Section DependentLifting.
  Universes i j.
  Context {A : Type@{i}} (P : A → Type@{j}) {x y : A} (p : x = y)
    (u : P x) (v : P y) (f : ∏ a, P a).
  Example open_lift : Sig.lift P p u v = (transport P p u = v) := refl _.
  Example reflexive_base (w : P x) : Sig.lift P (refl x) u w = (u = w) := refl _.
  Example apd_refl : apd f (refl x) = refl (f x) := refl _.
  Example apd_open : apd f p =
    eq_rect A (λ a b q ↦ transport P q (f a) = f b) (λ a ↦ refl (f a)) x y p := refl _.
  Example concat_in_fiber {w z : P x} (d : u = w) (e : w = z) :
    Sig.lift_concat (B:=P) (base_eq:=refl x) (base_eq0:=refl x) d e = (d · e)%_eq := refl _.
  Fail Definition open_fiber_left_unit {w : P x} (d : u = w) :
    Sig.lift_concat (B:=P) (base_eq:=refl x) (base_eq0:=refl x) (refl u) d = d := refl d.
  Fail Definition open_fiber_right_unit {w : P x} (d : u = w) :
    Sig.lift_concat (B:=P) (base_eq:=refl x) (base_eq0:=refl x) d (refl w) = d := refl d.
  Example associativity_in_fiber {b c z : P x} (d : u=b) (e : b=c) (g : c=z) :
    Sig.lift_assoc (B:=P) (p:=refl x) (p0:=refl x) (p1:=refl x) (q:=d) e g =
    Eq.assoc d e g := refl _.
  Example constant_composite {B : Type@{j}} {a b c : B} (d : a=b) (e : b=c) :
    Sig.lift_const_preserves_concat (p:=refl x) (p0:=refl x) d e = refl (d · e)%_eq := refl _.
  Example inverse_in_fiber {w : P x} (d : u = w) :
    Sig.lift_inv (B:=P) (p:=refl x) d = d⁻¹%_eq := refl _.
  Example path_in_fiber {w : P x} (d : u = w) :
    Sig.eq_of_lift (P:=P) (refl x) d = ap (Sig.pair x) d := refl _.
  Example const_in_fiber {B : Type@{j}} {a b : B} (q : a = b) :
    Sig.lift_const (p:=refl x) q = q := refl _.
  Example const_inverse_in_fiber {B : Type@{j}} {a b : B} (q : a = b) :
    Sig.lift_const_inv (p:=refl x) q = q := refl _.
  Example constant_composite_open {z : A} (r : y = z) {B : Type@{j}}
    {d e f' : B} (v : d = e) (w : e = f') :
    Sig.lift_concat (Sig.lift_const (p:=p) v) (Sig.lift_const (p:=r) w) =
    Sig.lift_const (p:=(p · r)%_eq) (v · w)%_eq :=
    Sig.lift_const_preserves_concat v w.
End DependentLifting.

Module PathSyntax.
  Declare Scope alternative_scope.
  Delimit Scope alternative_scope with alt.
  Definition keep {T : Type} (x : T) := x.

  Section CompetingOperations.
    Context {A : Type} (x : A) (p q r : x = x)
      (inverse : (x = x) → (x = x)) (product : (x = x) → (x = x) → (x = x)).
    Fail Check p⁻¹.
    Fail Check (p · q).
    Local Notation "a '⁻¹'" := (inverse a) : alternative_scope.
    Local Notation "a '·' b" := (product a b) : alternative_scope.
    Local Open Scope alternative_scope.
    Example other_inverse : p⁻¹ = inverse p := refl _.
    Example other_product : p · q = product p q := refl _.
    Example path_inverse : p⁻¹%_eq = Eq.inv p := refl _.
    Example parentheses : (p⁻¹)%_eq = Eq.inv p := refl _.
    Example path_concat : (p · q)%_eq = Eq.concat p q := refl _.
    Example inverse_left : (p⁻¹ · q)%_eq = Eq.concat (Eq.inv p) q := refl _.
    Example inverse_right : (p · q⁻¹)%_eq = Eq.concat p (Eq.inv q) := refl _.
    Example left_associative : (p · q · r)%_eq = Eq.concat (Eq.concat p q) r := refl _.
    Example right_grouping : (p · (q · r))%_eq = Eq.concat p (Eq.concat q r) := refl _.
    Example inverse_of_product : (p · q)⁻¹%_eq = Eq.inv (Eq.concat p q) := refl _.
    Example nested_inverse : (p⁻¹)⁻¹%_eq = Eq.inv (Eq.inv p) := refl _.
    Example other_inside : ((p · q)%_alt · r⁻¹)%_eq = Eq.concat (product p q) (Eq.inv r) := refl _.
    Example other_outside : (p · q⁻¹)%_eq · r = product (Eq.concat p (Eq.inv q)) r := refl _.
    Example head_only : (p · keep (q⁻¹))%_eq = Eq.concat p (keep (inverse q)) := refl _.
    Example whole_scope : (p · keep (q⁻¹))%eq = Eq.concat p (keep (Eq.inv q)) := refl _.
  End CompetingOperations.
End PathSyntax.

From HoTTM.Foundation Require Import PointwiseEquality.
Section PointwiseEqualityScope.
  Context {A B : Type} (f g : A → B) (H : f ∼ g) (a : A).
  Fail Check H⁻¹.
  Example long_name : pointwise_equality f g = (f ∼ g) := refl _.
  Example short_name : pt_eq f g = (f ∼ g) := refl _.
  Example pointwise_unit (k : B → A) : PtEq.unit f k = (id A ∼ k ∘ f) := refl _.
  Example pointwise_counit (k : B → A) : PtEq.counit f k = (f ∘ k ∼ id B) := refl _.
  Example inverse_pointwise : H⁻¹%_pteq a = (H a)⁻¹%_eq := refl _.
  Example both_scopes : (H a · H⁻¹%_pteq a)%_eq = Eq.concat (H a) (PointwiseEquality.inv H a) := refl _.
  Local Close Scope type_scope.
  Fail Check (f = g).
  Fail Check (f = g :> (A → B)).
  Check (f = g)%_type.
  Check (f = g :> (A → B))%_type.
  Local Close Scope function_scope.
  Fail Check (f ∼ g).
  Check (f ∼ g)%_function.
End PointwiseEqualityScope.

Example fiber_levels@{i j |} (A : Type@{i}) (B : Type@{j}) (f : A → B) (x : A) :
  Fiber.point (@Fiber.literal@{i j} A B f (f x) {| point := x; eq := refl _ |}) = x := refl _.

Section DependentFunctions.
  Context {A : Type} {B : A → Type} (f g : ∏ x, B x) (H : pt_eq f g).
  Example component (x : A) : H⁻¹%_pteq x = Eq.inv (H x) := refl _.
  Example alias : PtEq.inv H = PointwiseEquality.inv H := refl _.
  Example pointwise_beta : @happly A B f f (refl f) = (λ x ↦ refl (f x)) := refl _.
End DependentFunctions.

From HoTTM.Foundation Require Import Equivalence.

Example equiv_levels@{i j k | i <= k, j <= k}
  (A : Type@{i}) (B : Type@{j}) (f : A → B) (g : B → A)
  (eps : (f ∘ g) ∼ id B) (r : @RightCoherence@{i j k} A B f g eps) (x : A) :
  (@Equiv.literal@{i j k} A B
    {| map := f; inverse := g; unit := RightCoherence.unit eps r; counit := eps;
       right_coherence := RightCoherence.witness eps r |}) x = f x := refl _.

Section EquivalenceScope.
  Context {A B C : Type} (e : A ≃ B) (d : B ≃ C) (a : A) (b : B).
  Local Open Scope equiv_scope.
  Example nested_functions (f : A → B) (g : B → C) (h : C → A) :
    (h ∘ g ∘ f)%_function a = h (g (f a)) := refl _.
  Example compose_maps : (d ∘ e)%_equiv a = d (e a) := refl _.
  Example inverse_map : e⁻¹%_equiv b = Equiv.inverse e b := refl _.
  Example compose_functions : (Equiv.map d ∘ Equiv.map e)%_function a = d (e a) := refl _.
End EquivalenceScope.

Section SigmaReconstruction.
  Context {A : Type} {P : A → Type}.
  Example eta_pair (a : A) (u : P a) :
    sigma_eta (B:=P) (a,u) = Sig.base_change (B:=P) (a,u) (refl a) := refl _.
  Fail Definition eta_open (w : ∑ x, P x) :
    sigma_eta w = Sig.base_change w (refl w.1) := refl _.
  Example eta_agrees (w : ∑ x, P x) : sigma_eta w = Sig.base_change w (refl w.1).
  Proof. elim w using Sig.Sig_rect. intros a u. exact (refl _). Defined.
  Example total_space_inverse {a b : A} {u : P a} {v : P b} (p : a = b) (d : Sig.lift P p u v) :
    Equiv.inverse (sigma_eq_equiv (a,u) (b,v)) (p,d) = Sig.eq_of_lift p d := refl _.
End SigmaReconstruction.

From HoTTM.Foundation Require Import NaturalNumber.
Section Numerals.
  Example empty_type : 0%type = Zero := refl _.
  Example unit_point : 1%type := One.pt.
  Example bit_pair : 2%type × 2%type := (0_2, 1_2).
  Example natural_two : 2%nat = Nat.succ (Nat.succ Nat.zero) := refl _.
  Example binary_zero : 0%binNat = binZero := refl _.
  Example binary_decimal_hex : 0xFFFFFFFFFFFFFFFF%binNat = 18446744073709551615%binNat := refl _.
  Example binary_roundtrip : RocqNumberBridge.BinaryDigits.read (RocqNumberBridge.BinaryDigits.write 65537%binNat) = 65537%binNat := refl _.
  Fail Definition negative_binary : BinNat := (-1)%binNat.
  Example finite_two : Fin 2%nat := Nat.next Nat.first.
  Example natural_sum : (1 + 1)%nat = 2%nat := refl _.
  Example type_sum : (1 + 1)%type := Sum.inl One.pt.
  Example natural_le (n m : ℕ) : (n ≤ m)%nat = nat_le n m := refl _.
  Example comparison_le (n m : ℕ) : (n ≤ m)%nat_compare = (nat_lt n m + (n = m))%type := refl _.
End Numerals.
