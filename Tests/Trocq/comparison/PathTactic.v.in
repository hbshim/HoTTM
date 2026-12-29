From Trocq Require Import Trocq.
From HoTTM.Foundation Require Import Equivalence.
From HoTTM.Infra Require Import TrocqBridge.
From HoTTM.Tests.Trocq Require Import EqualityAudit.
From HoTTM.Tests.Trocq.Frozen Require Import DeMorgan.

Definition along_path : ∏ (A B : Type), @Equality.eq Type A B → B → A.
Proof.
  intros A B p b.
  trocq_path p.
  exact b.
Defined.

Example along_path_uses_comap (A B : Type) (p : A = B) (b : B) :
  along_path A B p b = comap (id_to_param p) b := refl _.

Example along_univalence (A B : Type) (e : A ≃ B) (b : B) : A.
Proof. trocq_path (ua e). exact b. Defined.

Example transfer_refutation (P : Type) (h : (P + (P → 0)) → 0) :
    (P → 0) × ((P → 0) → 0).
Proof. trocq_path ((split_refutation_path P (P → 0))⁻¹%_eq). exact h. Defined.

Example inverse_path (A B : Type) (p : A = B) (a : A) : B.
Proof.
  Fail trocq_path p.
  trocq_path (p⁻¹%_eq).
  exact a.
Defined.

Example unrelated_goal (A B C : Type) (p : A = B) (c : C) : C.
Proof. Fail trocq_path p. exact c. Defined.

Example non_type_path (A : Type) (x y : A) (p : x = y) : A.
Proof. Fail trocq_path p. exact x. Defined.

(* Both the universe of the endpoints and the goal can be local definitions. *)
Example local_definitions : ∏ (A B : Type) (p : A = B), B → A.
Proof.
  intros A B p b.
  pose (u := Type).
  pose (source := (A : u)).
  change source.
  trocq_path (p : source = B).
  exact b.
Defined.

Example composite_endpoints (A B C : Type) (p : (A × B → C) = (A → B → C))
    (f : A → B → C) : A × B → C.
Proof. trocq_path p. exact f. Defined.

Section SigmaPaths.
  Context {A : Type} {B : A → Type}.
  Context (w v : ∑ x : A, B x).
  Let components := ∑ p : w.1 = v.1, transport B p w.2 = v.2.

  Example sig_eq_has_equiv : idtoequiv (sigma_eq_type w v) = sigma_eq_equiv w v :=
    ua_counit (sigma_eq_equiv w v).

  Example sig_eq_forward_computes :
    Equiv.map (sigma_eq_equiv w w) (refl w) = (refl w.1, refl w.2) := refl _.

  Example sig_eq_inverse_computes (x : A) (b c : B x) (q : b = c) :
    Equiv.inverse (sigma_eq_equiv (B := B) (x, b) (x, c)) (refl x, q) =
    ap (Sig.pair x) q := refl _.

  Definition sig_eq_trocq_goal (s : components) : w = v.
  Proof. trocq_path (sigma_eq_type w v) using (sigma_eq_equiv w v). exact s. Defined.

  Example sig_eq_trocq_goal_computes (s : components) :
    sig_eq_trocq_goal s = Equiv.inverse (sigma_eq_equiv w v) s := refl _.
End SigmaPaths.

Example sig_eq_dependent_goal (w v : ∑ X : Type, X)
    (s : ∑ p : w.1 = v.1, transport (λ X : Type ↦ X) p w.2 = v.2) : w = v.
Proof. sig_eq_elim. exact s. Defined.

Example sig_eq_product_goal (A B : Type) (w v : A × B)
    (s : ∑ p : w.1 = v.1, transport (λ _ : A ↦ B) p w.2 = v.2) : w = v.
Proof. sig_eq_elim. exact s. Defined.

Example sig_eq_non_sigma (A : Type) (x y : A) (p : x = y) : x = y.
Proof. Fail sig_eq_elim. exact p. Defined.

Example consecutive_paths (A B C : Type) (p : A = B) (q : B = C) (c : C) : A.
Proof. trocq_path p. trocq_path q. exact c. Defined.

(* Trocq's Pi, arrow and native path rules share the local variable's relation. *)
Example structured_path (A B : Type) (p : A = B)
    (f : ∏ (x y : B), x = y → x = y) : ∏ (x y : A), x = y → x = y.
Proof. trocq_path p. exact f. Defined.

Section ExistingRegistration.
  Context (A B C : Type) (back : C → A).
  Local Definition via_C := mkParam01 back.
  Trocq Use via_C.

  Example local_choice (p : A = B) (b : B) : A.
  Proof. trocq_path p. exact b. Defined.

  Example original_choice (c : C) : A.
  Proof.
    Fail trocq to B.
    trocq.
    exact c.
  Defined.

  Example original_choice_computes (c : C) : original_choice c = back c := refl _.

  Example combined_rules (p : B = C) (f : C → C) : B → A.
  Proof. trocq_path p. exact f. Defined.
End ExistingRegistration.

Definition hypothesis_pair (A B : Type) (p : A = B) (H : A) : A × B.
Proof.
  trocq_path p in H as H'.
  exact (H, H').
Defined.

Example hypothesis_pair_computes (A B : Type) (p : A = B) (H : A) :
  hypothesis_pair A B p H = (H, map (id_to_param p) H) := refl _.

Example hypothesis_inverse (A B : Type) (p : A = B) (H : B) : A.
Proof.
  Fail trocq_path p in H as H'.
  trocq_path (p⁻¹%_eq) in H as H'.
  exact H'.
Defined.

Example hypothesis_local_definitions (A B : Type) (p : A = B) (a : A) : A.
Proof.
  pose (source := A).
  pose (H := (a : source)).
  pose (path_type := A = B).
  trocq_path (p : path_type) in H as moved.
  Fail trocq to B.
  exact (transport (fun T : Type => T) (p⁻¹%_eq) moved).
Defined.

Example hypothesis_refutation (P : Type) (H : (P + (P → 0)) → 0) : 0.
Proof.
  trocq_path (split_refutation_path P (P → 0)) using (split_refutation_equiv P (P → 0))
    in H as H'.
  exact (H'.2 H'.1).
Defined.

Section Universes.
  Universe i j.
  Constraint Corelib.Init.Logic.Logic_lemmas.equality.u0 < i, i < j.
  Context (A : Type@{i}) (B : Type@{j}) (p : @Equality.eq Type@{j} A B).
  Example high_universe_path (b : B) : A.
  Proof. trocq_path p. exact b. Defined.

  Example high_universe_hypothesis (a : A) : B.
  Proof. trocq_path p in a as b. exact b. Defined.
End Universes.

Elpi audit_paths "along_path" "comap" "id_to_param".
Elpi audit_paths "sigma_eq_type" "ua" "sigma_eq_equiv".
Elpi audit_paths "sig_eq_dependent_goal" "Equality.transport" "Eq.inv" "sigma_eq_type".
Elpi audit_paths "sig_eq_trocq_goal" "comap" "equiv_to_param" "sigma_eq_equiv".
Elpi audit_paths "transfer_refutation" "comap" "id_to_param" "split_refutation_path".
Elpi audit_paths "structured_path" "Param01_forall" "Param01_arrow" "Param10_paths" "Param01_paths".
Elpi audit_paths "hypothesis_pair" "map" "id_to_param".
Elpi audit_paths "hypothesis_refutation" "map" "equiv_to_param" "split_refutation_equiv".
