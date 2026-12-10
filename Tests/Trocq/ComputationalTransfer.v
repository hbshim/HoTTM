From Trocq Require Import Trocq.
From HoTTM.Foundation Require Import Equivalence.
From HoTTM.Infra.Trocq Require Import Bridge.
From HoTTM.Tests.Trocq Require Import EqualityAudit PathTactic.
From HoTTM.Tests.Trocq.Frozen Require Import DeMorgan LowBit.
From Corelib.Init Require Datatypes.

Section ExplicitGraph.
  Context (A B : Type) (e : A ≃ B).

  Definition forward_pair (a : A) : A × B.
  Proof.
    trocq_path (ua e) using e in a as b.
    exact (a, b).
  Defined.

  Example forward_pair_computes (a : A) : forward_pair a = (a, eqv e a) := refl _.

  Definition inverse_map (b : B) : A.
  Proof. trocq_path ((ua e)⁻¹%_eq) using e in b as a. exact a. Defined.

  Example inverse_map_computes (b : B) : inverse_map b = eqvInv e b := refl _.

  Definition certified_map (p : A = B) (k : p = ua e) (a : A) : B.
  Proof.
    Fail trocq_path p using e in a as b.
    trocq_path p using e by k in a as b.
    exact b.
  Defined.

  Example certified_map_computes (p : A = B) (k : p = ua e) (a : A) :
    certified_map p k a = eqv e a := refl _.

  Example certified_inverse (p : B = A) (k : p = (ua e)⁻¹%_eq) (b : B) : A.
  Proof. ltac1:(trocq_path p using e by k in b as a). exact a. Defined.

  Example certified_inverse_computes (p : B = A) (k : p = (ua e)⁻¹%_eq) (b : B) :
    certified_inverse p k b = eqvInv e b := refl _.

  Goal ∏ (other : A ≃ B) (a : A), A.
  Proof.
    intros other a.
    Fail trocq_path (ua other) using e in a as b.
    Fail trocq_path (ua other) using e by (refl (ua other)) in a as b.
    Fail trocq_path (ua other) using e by (_ : ua other = ua e) in a as b.
    Fail ltac1:(let hole := open_constr:(_ : ua other = ua e) in
                trocq_path (ua other) using e by hole in a as b).
    exact a.
  Defined.

  Goal A → A.
  Proof.
    intro a.
    trocq_path (ua e) using e in a as b.
    Fail ltac1:(trocq to B).
    exact a.
  Defined.

  (* The path-only implementation agrees propositionally with the graph. *)
  Fail Definition path_computes_as_graph (a : A) :
    (hypothesis_pair A B (ua e) a).2 = eqv e a := refl _.
  Example path_agrees_with_graph (a : A) : (hypothesis_pair A B (ua e) a).2 = eqv e a :=
    ap (fun r : Param44.Rel A B => map r a) (equiv_to_param_graph e).
End ExplicitGraph.

Definition split_hypothesis (A B : Type) (H : (A + B) → 0) : (A → 0) × (B → 0).
Proof.
  trocq_path (split_refutation_path A B) using (split_refutation_equiv A B) in H as parts.
  exact parts.
Defined.

Example split_hypothesis_computes (A B : Type) (H : (A + B) → 0) :
  split_hypothesis A B H = (fun a => H (Sum.inl a), fun b => H (Sum.inr b)) := refl _.

Definition encode_hypothesis (n : Nat.Nat) : LowBit.Number.
Proof.
  trocq_path (ua LowBit.encoding) using LowBit.encoding in n as digits.
  exact digits.
Defined.
Definition decode_hypothesis (digits : LowBit.Number) : Nat.Nat.
Proof.
  trocq_path ((ua LowBit.encoding)⁻¹%_eq) using LowBit.encoding in digits as n.
  exact n.
Defined.

Example encode_computes : encode_hypothesis = LowBit.encode := refl _.
Example decode_computes : decode_hypothesis = LowBit.decode := refl _.
Example carry_into_quotient :
  encode_hypothesis (Nat.succ (Nat.succ Nat.zero)) = LowBit.even (Nat.succ Nat.zero) := refl _.
Example read_low_bit :
  decode_hypothesis (LowBit.odd (Nat.succ Nat.zero)) = Nat.succ (Nat.succ (Nat.succ Nat.zero))
  := refl _.

(* Direction at each occurrence is selected by the existing arrow rules. *)
Definition nested_map (A B C : Type) (e : A ≃ B) (f : A → C → A) : B → C → B.
Proof. trocq_path (ua e) using e in f as g. exact g. Defined.

Example nested_map_computes (A B C : Type) (e : A ≃ B) (f : A → C → A) :
  nested_map A B C e f = (fun b c => eqv e (f (eqvInv e b) c)) := refl _.

Definition pull_argument (A B C : Type) (p : A = B) (f : A → C) : B → C.
Proof. trocq_path p in f as g. exact g. Defined.

Example pull_argument_computes (A B C : Type) (p : A = B) (f : A → C) :
  pull_argument A B C p f = (fun b => f (comap (id_to_param p) b)) := refl _.

Definition relation_map (A B : Type) (r : Param44.Rel A B) (a : A) : B.
Proof. trocq_relation r in a as b. exact b. Defined.

Example relation_map_computes (A B : Type) (r : Param44.Rel A B) (a : A) :
  relation_map A B r a = map r a := refl _.

Definition weak_map (A B C : Type) (r : Param10.Rel A B) (f : C → A) : C → B.
Proof. ltac1:(trocq_relation r in f as g). exact g. Defined.

Example weak_map_computes (A B C : Type) (r : Param10.Rel A B) (f : C → A) :
  weak_map A B C r f = (fun c => map r (f c)) := refl _.

Definition weak_domain (A B C : Type) (r : Param01.Rel A B) (f : A → C) : B → C.
Proof. trocq_relation r in f as g. exact g. Defined.

Example weak_domain_computes (A B C : Type) (r : Param01.Rel A B) (f : A → C) :
  weak_domain A B C r f = (fun b => f (comap r b)) := refl _.

Goal ∏ (A B C : Type) (r : Param10.Rel A B) (H : A → C), A → C.
Proof.
  intros A B C r H.
  Fail trocq_relation r in H as moved.
  exact H.
Defined.

Definition dependent_map (A B : Type) (r : Param44.Rel A B)
    (H : ∏ (x y : A), x = y → x = y) : ∏ (x y : B), x = y → x = y.
Proof. trocq_relation r in H as moved. exact moved. Defined.

Definition fixed_fibers (A B C : Type) (D : C → Type) (e : A ≃ B)
    (f : ∏ c, D c → A) : ∏ c, D c → B.
Proof. trocq_path (ua e) using e in f as g. exact g. Defined.

Example fixed_fibers_compute (A B C : Type) (D : C → Type) (e : A ≃ B) (f : ∏ c, D c → A) :
  fixed_fibers A B C D e f = (fun c d => eqv e (f c d)) := refl _.

Section RegisteredFibers.
  Context (A B : Type) (r : Param44.Rel A B) (F : A → Type) (G : B → Type).
  Context (move : ∏ (a : A) (b : B), r a b → F a → G b).
  Local Definition fiber_rule a b (h : r a b) := mkParam10 (move a b h).
  Trocq Use fiber_rule.

  Definition forward_section (f : ∏ a, F a) : ∏ b, G b.
  Proof. trocq_relation r in f as g. exact g. Defined.

  Example forward_section_computes (f : ∏ a, F a) (b : B) :
    forward_section f b = move (comap r b) b (comap_in_R r b _ (refl _)) (f (comap r b))
    := refl _.
End RegisteredFibers.

Section RegisteredDatatypes.
  Trocq Use prod_rel10 sum_rel10.

  Definition map_choices (A B C : Type) (r : Param10.Rel A B)
      (H : Datatypes.prod A (Datatypes.sum C A)) : Datatypes.prod B (Datatypes.sum C B).
  Proof. trocq_relation r in H as moved. exact moved. Defined.

  Example map_right (A B C : Type) (r : Param10.Rel A B) (a : A) :
    map_choices A B C r (Datatypes.pair a (Datatypes.inr a)) =
      Datatypes.pair (map r a) (Datatypes.inr (map r a)) := refl _.
  Example keep_left (A B C : Type) (r : Param10.Rel A B) (a : A) (c : C) :
    map_choices A B C r (Datatypes.pair a (Datatypes.inl c)) =
      Datatypes.pair (map r a) (Datatypes.inl c) := refl _.
End RegisteredDatatypes.

Section RegisteredFamily.
  Context (F G : Type → Type)
          (lift : ∏ (X Y : Type), Param10.Rel X Y → F X → G Y).
  Local Definition family_rule X Y (r : Param10.Rel X Y) := mkParam10 (lift X Y r).
  Trocq Use family_rule.

  Definition map_family (A B : Type) (r : Param10.Rel A B) (H : F A) : G B.
  Proof. trocq_relation r in H as moved. exact moved. Defined.

  Example map_family_computes (A B : Type) (r : Param10.Rel A B) (H : F A) :
    map_family A B r H = lift A B r H := refl _.
End RegisteredFamily.

Section ExplicitUniverses.
  Universe i j.
  Constraint Corelib.Init.Logic.Logic_lemmas.equality.u0 < i, i < j.
  Context (A : Type@{i}) (B : Type@{j}) (e : A ≃ B).
  Definition high_computational_map (a : A) : B.
  Proof. trocq_path (ua e) using e in a as b. exact b. Defined.

  Example high_computational_map_computes (a : A) :
    high_computational_map a = eqv e a := refl _.
End ExplicitUniverses.

Section WitnessUniverses.
  Universe i j k.
  Constraint i < j, j < k.
  Context (A B : Type) (f : Type@{k} → A → B).
  Definition map_at_two_levels (a : A) : B × B.
  Proof.
    trocq_relation (mkParam10 (f Type@{i})) in a as low.
    trocq_relation (mkParam10 (f Type@{j})) in a as high.
    Fail assert (same : low = f Type@{j} a) by exact (refl _).
    exact (low, high).
  Defined.

  Example both_levels_compute (a : A) :
    map_at_two_levels a = (f Type@{i} a, f Type@{j} a) := refl _.
End WitnessUniverses.

Elpi audit_paths "forward_pair" "map" "equiv_to_param".
Elpi audit_paths "inverse_map" "map" "Param44_sym" "equiv_to_param".
Elpi audit_paths "certified_map" "map" "equiv_to_param".
Elpi audit_paths "split_hypothesis" "map" "equiv_to_param" "split_refutation_equiv".
Elpi audit_paths "nested_map" "map" "Param10_arrow" "equiv_to_param".
Elpi audit_paths "weak_map" "map" "Param10_arrow".
Elpi audit_paths "dependent_map" "Param10_forall" "Param10_arrow" "Param10_paths" "Param01_paths".
Elpi audit_paths "fixed_fibers" "Param10_forall" "equiv_to_param" "path_relation" "ap".
Elpi audit_paths "forward_section" "Param10_forall" "fiber_rule".
Elpi audit_paths "map_choices" "prod_rel10" "sum_rel10".
Elpi audit_paths "map_family" "family_rule" "map".
Elpi audit_paths "high_computational_map" "map" "equiv_to_param".
