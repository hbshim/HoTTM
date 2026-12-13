From Trocq Require Import Trocq.
From HoTTM.Foundation Require Import Equivalence.
From HoTTM.Infra Require Import TrocqBridge.
From HoTTM.Tests.Trocq Require Import EqualityAudit.
From HoTTM.Tests.Trocq.Frozen Require DeMorgan LowBit.

Example split_is_ua (A B : Type) :
  DeMorgan.split_refutation A B = ua (DeMorgan.split_refutation_equiv A B) := refl _.

Definition automatic_split (A B : Type) (h : (A + B) → 0) : (A → 0) × (B → 0).
Proof. trocq_path (DeMorgan.split_refutation A B) in h as parts. exact parts. Defined.

Example automatic_split_computes (A B : Type) (h : (A + B) → 0) :
  automatic_split A B h = (fun a => h (Sum.inl a), fun b => h (Sum.inr b)) := refl _.

Definition automatic_encode (n : Nat.Nat) : LowBit.Number.
Proof. trocq_path LowBit.representation in n as bits. exact bits. Defined.

Definition automatic_decode (bits : LowBit.Number) : Nat.Nat.
Proof. trocq_path LowBit.representation in bits as n. exact n. Defined.

Definition inverse_decode (bits : LowBit.Number) : Nat.Nat.
Proof. trocq_path (LowBit.representation⁻¹%_eq) in bits as n. exact n. Defined.

Definition inverse_encode (n : Nat.Nat) : LowBit.Number.
Proof. trocq_path (LowBit.representation⁻¹%_eq) in n as bits. exact bits. Defined.

Example encode_is_map : automatic_encode = LowBit.encode := refl _.
Example decode_is_inverse : automatic_decode = LowBit.decode := refl _.
Example inverse_is_decode : inverse_decode = LowBit.decode := refl _.
Example inverse_from_unary : inverse_encode = LowBit.encode := refl _.
Example checked_inverse : eq_relation (LowBit.representation⁻¹%_eq) =
    Param44_sym _ _ (equiv_to_param LowBit.representation_equiv) :=
  equiv_to_param_inverse_graph LowBit.representation_equiv.
Fail Check LowBit.representation_equiv_inv.

Definition argument_conversion (C : Type) (f : Nat.Nat → C) : LowBit.Number → C.
Proof. trocq_path LowBit.representation in f as g. exact g. Defined.

Example argument_computes (C : Type) (f : Nat.Nat → C) :
  argument_conversion C f = (fun b => f (LowBit.decode b)) := refl _.

Definition reverse_argument (C : Type) (f : LowBit.Number → C) : Nat.Nat → C.
Proof. trocq_path (LowBit.representation⁻¹%_eq) in f as g. exact g. Defined.
Example reverse_argument_computes (C : Type) (f : LowBit.Number → C) :
  reverse_argument C f = (fun n => f (LowBit.encode n)) := refl _.

Module First.
  Section Parameters.
    Context {A B : Type} (e : A ≃ B).
    Univalence Theorem named : A = B.
    Proof. ua. exact e. Defined.
  End Parameters.
End First.

Module Second.
  (* An ordinary proof can explicitly request generation after Defined. *)
  Definition named {A B : Type} (e : A ≃ B) : B = A.
  Proof. ua. exact (relation_equivalence (Param44_sym A B (equiv_to_param e))). Defined.
  Trocq Derive Equiv named.
End Second.

Module SectionArguments.
  Section Parameters.
    Context (C : Type) (extra : C) {A B : Type} (e : A ≃ B).
    Univalence Definition retained : A = B.
    Proof using C extra A B e. ua. exact e. Defined.
  End Parameters.
  Example retains_parameters (C : Type) (x : C) (A B : Type) (e : A ≃ B) :
    retained C x e = ua (retained_equiv C x e) := refl _.
End SectionArguments.

Module Type Endpoints.
  Parameter A B : Type.
  Parameter e : A ≃ B.
End Endpoints.
Module Paths (S : Endpoints).
  Univalence Definition named : S.A = S.B.
  Proof. ua. exact S.e. Defined.
End Paths.
Module UsePaths (S : Endpoints).
  Module Instantiated := Paths S.
  Definition moved (x : S.A) : S.B.
  Proof. trocq_path Instantiated.named in x as y. exact y. Defined.
  Example substituted_companion (x : S.A) : moved x = Equiv.map S.e x := refl _.
End UsePaths.

Section Direction.
  Context (A B : Type) (e : A ≃ B).
  Example first_keeps_witness : First.named_equiv e = e := refl _.
  Example first_unfolds : First.named e = ua (First.named_equiv e) := refl _.
  Example second_unfolds : Second.named e = ua (Second.named_equiv e) := refl _.

  Definition left_goal (b : B) : A.
  Proof. trocq_path (First.named e). exact b. Defined.
  Definition right_goal (a : A) : B.
  Proof. trocq_path (First.named e). exact a. Defined.
  Definition inverse_goal (a : A) : B.
  Proof. trocq_path ((First.named e)⁻¹%_eq). exact a. Defined.
  Definition inverse_left_goal (b : B) : A.
  Proof. trocq_path ((First.named e)⁻¹%_eq). exact b. Defined.
  Example left_is_inverse (b : B) : left_goal b = Equiv.inverse e b := refl _.
  Example right_is_forward (a : A) : right_goal a = Equiv.map e a := refl _.
  Example inverse_goal_computes (a : A) : inverse_goal a = Equiv.map e a := refl _.
  Example inverse_left_computes (b : B) : inverse_left_goal b = Equiv.inverse e b := refl _.
  Definition arrow_goal (g : B → B) : A → A.
  Proof. trocq_path (First.named e). exact g. Defined.
  Example arrow_goal_computes (g : B → B) :
    arrow_goal g = (fun a => Equiv.inverse e (g (Equiv.map e a))) := refl _.

  Definition qualified_map (b : B) : A.
  Proof. trocq_path (Second.named e) in b as a. exact a. Defined.
  Example qualified_computes (b : B) : qualified_map b = Equiv.inverse e b := refl _.

  Definition explicit_override (other : A ≃ B) (k : First.named e = ua other) (a : A) : B.
  Proof. trocq_path (First.named e) using other by k in a as b. exact b. Defined.
  Example override_computes (other : A ≃ B) (k : First.named e = ua other) (a : A) :
    explicit_override other k a = Equiv.map other a := refl _.

  Definition mixed_endpoints (f : A → B) : B → B.
  Proof.
    Fail trocq_path (First.named e) in f as g.
    trocq_path (First.named e) using e in f as g. exact g.
  Defined.
  Example override_mixed_computes (f : A → B) :
    mixed_endpoints f = (fun b => f (Equiv.inverse e b)) := refl _.
End Direction.

Section Endomorphism.
  Context (A : Type) (e : A ≃ A).
  Definition choose_inverse (a : A) : A.
  Proof.
    Fail trocq_path (First.named e).
    Fail trocq_path (First.named e) in a as b.
    trocq_path (First.named e) using e. exact a.
  Defined.
  Example choose_inverse_computes (a : A) : choose_inverse a = Equiv.inverse e a := refl _.
  Definition choose_forward (a : A) : A.
  Proof. trocq_path ((First.named e)⁻¹%_eq) using e. exact a. Defined.
  Example choose_forward_computes (a : A) : choose_forward a = Equiv.map e a := refl _.
End Endomorphism.

Module Lifecycle.
  Univalence Theorem cancelled (A B : Type) : A = B.
  Proof. ua.
    Fail Defined.
    Fail Admitted.
    Fail Check cancelled_equiv.
  Abort.
  Fail Check cancelled.
  Fail Check cancelled_equiv.
  Univalence Theorem cancelled (A B : Type) (e : A ≃ B) : A = B.
  Proof. ua. exact e. Fail Qed. Defined.
  Check cancelled_equiv.

  Definition taken_equiv (A B : Type) (e : A ≃ B) : A ≃ B := e.
  Fail Univalence Definition taken (A B : Type) (e : A ≃ B) : A = B.
  Definition taken (A B : Type) (e : A ≃ B) := ua e.
  Fail Trocq Derive Equiv taken.
  Check taken_equiv.

  Theorem opaque_path (A B : Type) (e : A ≃ B) : A = B.
  Proof. ua. exact e. Qed.
  Fail Trocq Derive Equiv opaque_path.
  Fail Check opaque_path_equiv.

  Definition plain {A B : Type} (p : A = B) := p.
  Fail Trocq Derive Equiv plain.
  Definition plain_equiv {A B : Type} (_ : A = B) (e : A ≃ B) := e.
  Definition plain_transfer (A B : Type) (p : A = B) (a : A) : B.
  Proof. trocq_path (plain p) in a as b. exact b. Defined.
  Example plain_uses_path (A B : Type) (p : A = B) (a : A) :
    plain_transfer A B p a = map (id_to_param p) a := refl _.

  Definition unregistered {A B : Type} (e other : A ≃ B) := ua e.
  Definition unregistered_equiv {A B : Type} (e other : A ≃ B) := other.
  Definition unregistered_transfer {A B : Type} (e other : A ≃ B) (x : A) : B.
  Proof. trocq_path (unregistered e other) in x as y. exact y. Defined.
  Example unrelated_name_ignored {A B : Type} (e other : A ≃ B) (x : A) :
    unregistered_transfer e other x = map (id_to_param (ua e)) x := refl _.
End Lifecycle.

Section High.
  Universe i j.
  Constraint Corelib.Init.Logic.Logic_lemmas.equality.u0 < i, i < j.
  Univalence Definition high_named (A : Type@{i}) (B : Type@{j}) (e : A ≃ B) :
    @Equality.eq Type@{j} A B.
  Proof. ua. exact e. Defined.
  Definition high_auto (A : Type@{i}) (B : Type@{j}) (e : A ≃ B) (a : A) : B.
  Proof. trocq_path (high_named A B e) in a as b. exact b. Defined.
  Example high_auto_computes (A : Type@{i}) (B : Type@{j}) (e : A ≃ B) (a : A) :
    high_auto A B e a = Equiv.map e a := refl _.
End High.

Univalence Definition choose_at@{i k + | i < k +}
    (A B : Type) (choose : Type@{k} → A ≃ B) : A = B.
Proof. ua. exact (choose Type@{i}). Defined.
Section Instances.
  Universe i j k a b u.
  Constraint i < j, j < k, b <= a, a < u.
  Context (A : Type@{a}) (B : Type@{b}) (choose : Type@{k} → A ≃ B).
  Definition instance_pair (x : A) : B × B.
  Proof.
    trocq_path (choose_at@{i k a b u} A B choose) in x as low.
    trocq_path (choose_at@{j k a b u} A B choose) in x as high.
    Fail assert (same : low = Equiv.map (choose Type@{j}) x) by exact (refl _).
    exact (low, high).
  Defined.
  Example instance_pair_computes (x : A) :
    instance_pair x = (Equiv.map (choose Type@{i}) x, Equiv.map (choose Type@{j}) x) := refl _.
End Instances.

Elpi audit_paths "automatic_split" "equiv_to_param" "DeMorgan.split_refutation_equiv" "map".
Elpi audit_paths "automatic_encode" "equiv_to_param" "LowBit.representation_equiv" "map".
Elpi audit_paths "inverse_decode" "equiv_to_param" "Param44_sym" "LowBit.representation_equiv".
Elpi audit_paths "argument_conversion" "equiv_to_param" "Param10_arrow".
Elpi audit_paths "left_goal" "comap" "First.named_equiv".
Elpi audit_paths "inverse_goal" "comap" "Param44_sym" "First.named_equiv".
Elpi audit_paths "qualified_map" "Second.named_equiv".
Elpi audit_paths "Lifecycle.plain_transfer" "id_to_param".
Elpi audit_paths "Lifecycle.unregistered_transfer" "id_to_param".
Elpi audit_paths "instance_pair" "equiv_to_param" "choose_at_equiv".
Elpi audit_paths "equiv_to_param_inverse_graph" "path_relation_inverse" "equiv_to_param_graph".

Section FunctionExtensionality.
  Context {A : Type} {B : A → Type} (f g : ∏ x, B x).

  Definition extend_homotopy (h : f ∼ g) : f = g.
  Proof. trocq_path (funext f g) in h as p. exact p. Defined.
  Example extend_homotopy_computes (h : f ∼ g) :
    extend_homotopy h = funext_equiv f g h := refl _.

  Definition equal_sections (h : f ∼ g) : f = g.
  Proof. trocq_path (funext _ _). exact h. Defined.
  Example equal_sections_computes (h : f ∼ g) :
    equal_sections h = funext_equiv f g h := refl _.

  Local Definition tagged_funext (_ : One) := funext f g.
  Goal (f ∼ g) → f = g.
    intro h.
    Fail trocq_path (@refl Type _).
    Fail trocq_path (tagged_funext _).
    trocq_path (funext _ _). exact h.
  Qed.

  Definition evaluate_path (p : f = g) : f ∼ g.
  Proof. trocq_path (funext f g) in p as h. exact h. Defined.
  Example evaluate_path_computes (p : f = g) :
    evaluate_path p = happly p := refl _.
End FunctionExtensionality.

Elpi audit_paths "extend_homotopy" "HoTTM.Foundation.Equivalence.funext_equiv" "equiv_to_param".
Elpi audit_paths "evaluate_path" "HoTTM.Foundation.Equivalence.funext_equiv" "Param44_sym".
