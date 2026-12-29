Monomorphic Universe UniverseTest_lower_bound.
Monomorphic Definition native_ceiling (X : Type@{UniverseTest_lower_bound}) := X.
Fail Require Corelib.Init.Logic.
From Trocq Require Import Trocq TypeWitness RelPaths.
Require Import HoTTM.Foundation.Equivalence.

(* No bridge has been imported. The weak sort rule works without a
   registration. A request for a strong rule must report the missing witness. *)
Section BeforeRegistration.
  Universe i j.
  Constraint i < j.
  Context (P Q : Type@{j} → Type).
  Context (weak : ∏ X Y : Type@{j}, Param2a2a.Rel X Y → Q Y → P X).
  Local Definition observe_weak X Y (r : Param2a2a.Rel X Y) :=
    mkParam01 (weak X Y r).
  Trocq Use observe_weak.
  Universe h.
  Constraint h < i.
  Goal P Type@{i}.
    Fail trocq to (Q Type@{h}).
  Abort.
  Definition weak_universe (target : Q Type@{i}) : P Type@{i}.
  Proof. trocq to (Q Type@{i}). exact target. Defined.
End BeforeRegistration.

Section MissingProof.
  Universe i j.
  Constraint i < j.
  Context (P Q : Type@{j} → Type).
  Context (strong : ∏ X Y, Param40.Rel X Y → Q Y → P X).
  Local Definition observe_strong X Y (r : Param40.Rel X Y) :=
    mkParam01 (strong X Y r).
  Trocq Use observe_strong.
  Goal P Type@{i}.
    Fail trocq to (Q Type@{i}).
  Abort.
End MissingProof.

Fail Trocq Register RelationPaths relation_path relation_path_section.
Require Import HoTTM.Infra.TrocqBridge.

(* Both projections compute to the specified native maps. *)
Section NativeInterface.
  Context (A B : Type) (r : Param44.Rel A B) (p : @Equality.eq Type A B).
  Example encode_computes : Equiv.map (relation_path_equiv A B) r = relation_path r := refl _.
  Example decode_computes : Equiv.inverse (relation_path_equiv A B) p = eq_relation p := refl _.
End NativeInterface.

(* Consume both Map4 section laws as HoTTM paths. *)
Section Coherence.
  Context (P Q : Type → Type).
  Context (consume : ∏ X Y (R : Param44.Rel X Y),
    (∏ x y (r : R x y), map_in_R R x y (R_in_map R x y r) = r) →
    (∏ x y (r : R x y), comap_in_R R y x (R_in_comap R y x r) = r) →
    Q Y → P X).
  Local Definition observe_coherence X Y (R : Param44.Rel X Y) :=
    mkParam01 (consume X Y R (fun x y r => R_in_mapK R x y r)
                             (fun x y r => R_in_comapK R y x r)).
  Trocq Use observe_coherence.
  Definition universe_coherence (target : Q Type) : P Type.
  Proof. trocq to (Q Type). exact target. Defined.
End Coherence.

Section Nested.
  Universe i j k.
  Constraint i < j, j < k.
  Context (P Q : ∏ T : Type@{k}, T → Type).
  Context (consume : ∏ (X Y : Type@{k}) (R : Param44.Rel@{k} X Y)
                     (x : X) (y : Y) (r : R x y), Q Y y → P X x).
  Local Definition observe_element X Y (R : Param44.Rel@{k} X Y)
      x y (r : R x y) := mkParam01 (consume X Y R x y r).
  Trocq Use observe_element.
  Definition nested_universes (target : Q Type@{j} Type@{i}) : P Type@{j} Type@{i}.
  Proof. trocq to (Q Type@{j} Type@{i}). exact target. Defined.
End Nested.

Section DependentSections.
  Universe i j k.
  Constraint i < j, j < k.
  Context (F G : ∏ X : Type@{i}, X → Type@{j}).
  Context (fibers : ∏ (X Y : Type@{i}) (R : Param44.Rel@{i} X Y)
                 (x : X) (y : Y) (r : R x y), Param44.Rel@{j} (F X x) (G Y y)).
  Trocq Use fibers.
  Context (P Q : Type@{k} → Type).
  Context (consume : ∏ (X Y : Type@{k}) (R : Param40.Rel@{k} X Y), Q Y → P X).
  Local Definition observe_sections X Y (R : Param40.Rel@{k} X Y) :=
    mkParam01 (consume X Y R).
  Trocq Use observe_sections.
  Definition transfer_sections (target : Q (∏ (Y : Type@{i}) (y : Y), G Y y)) :
      P (∏ (X : Type@{i}) (x : X), F X x).
  Proof.
    trocq to (Q (forall (Y : Type@{i}) (y : Y), G Y y)).
    exact target.
  Defined.
End DependentSections.

(* Compile a completed strong transfer strictly above the old global bound.
   The negative control checks that the historical ceiling is in scope. *)
Section AboveCoreEquality.
  Universe i j.
  Constraint UniverseTest_lower_bound < i, i < j.
  Fail Check (native_ceiling Type@{i}).
  Context (P Q : Type@{j} → Type).
  Context (consume : ∏ X Y, Param44.Rel@{j} X Y → Q Y → P X).
  Local Definition observe_above X Y (r : Param44.Rel@{j} X Y) :=
    mkParam01 (consume X Y r).
  Trocq Use observe_above.
  Definition above_core_equality (target : Q Type@{i}) : P Type@{i}.
  Proof. trocq to (Q Type@{i}). exact target. Defined.
End AboveCoreEquality.

Print Assumptions equiv_to_param.
Print Assumptions equiv_to_param_path.
Print Assumptions eq_relation.
Print Assumptions relation_path.
Print Assumptions path_relation_section.
Print Assumptions relation_path_section.
Print Assumptions relation_path_equiv.
Print Assumptions weak_universe.
Print Assumptions universe_coherence.
Print Assumptions nested_universes.
Print Assumptions transfer_sections.
