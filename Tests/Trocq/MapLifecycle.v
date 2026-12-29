From HoTTM.Infra Require Import TrocqBridge.
Trocq Map Definition forget (C : Category) : QuiverH := Category.quiver C.
Trocq Map Definition interactive : Category → QuiverH.
Proof. exact Category.quiver. Defined.
Trocq Map Category.quiver as cat_graph.
Trocq Print Graph Category.quiver.
Definition lookup (C : Category) : QuiverH.
Proof. let r := trocq_graph constr:(interactive) in trocq_relation $r in C as Q. exact Q. Defined.
Example lookup_computes : lookup = Category.quiver := refl _.
Trocq Map Definition stopped : Category → QuiverH.
Abort.
Fail Check stopped.
Fail Check stopped_graph.
Fail Trocq Map Definition dep (X : Type) (x : X) := x.
Fail Check dep.
Fail Check dep_graph.
Section Fixed.
  Context (X : Type) (A B : X → Type) (f : ∏ x, A x → B x).
  Trocq Map after 1 Definition along (x : X) : A x → B x := f x.
End Fixed.
Definition fiber (X : Type) (A B : X → Type) (f : ∏ x, A x → B x) (x : X) : A x → B x.
Proof. let r := trocq_graph constr:(along X A B f x) in exact (Param40.map _ _ $r). Defined.
Example fixed_computes (X : Type) (A B : X → Type) (f : ∏ x, A x → B x) (x : X) :
  fiber X A B f x = f x := refl _.
Module More.
  Trocq Map Category.quiver as other.
End More.
Trocq Print Graph Category.quiver.
Import More.
Fail Trocq Print Graph Category.quiver.
Example choose_graph : map cat_graph = Category.quiver := refl _.

Module Collision.
  Definition taken_graph := One.pt.
  Fail Trocq Map Definition taken : Category → QuiverH := Category.quiver.
  Fail Check taken.
  Definition plain : Category → QuiverH := Category.quiver.
  Fail Trocq Print Graph plain.
End Collision.

Module Locality.
  Local Trocq Map Collision.plain as local_projection.
  Trocq Print Graph Collision.plain.
End Locality.
Import Locality.
Fail Trocq Print Graph Collision.plain.

Module Type HasMap.
  Parameter f@{i j} : Category@{i j} → QuiverH@{i j}.
End HasMap.
Module Graphs (S : HasMap).
  Trocq Map S.f as named.
End Graphs.
Module Actual.
  Definition f@{i j} : Category@{i j} → QuiverH@{i j} := Category.quiver.
End Actual.
Module Applied := Graphs Actual.
Import Applied.
Trocq Print Graph Actual.f.

(* The graph weakens to exactly the domain strength of dependent pullback. *)
Definition pull (P : QuiverH → Type) (h : ∏ Q, P Q) : ∏ C, P (Category.quiver C).
Proof.
  let r := trocq_graph constr:(forget) in
  let b := constr:(λ C ↦ P (Category.quiver C)) in
  let fiber := constr:(λ C Q (p : Category.quiver C = Q) ↦ mkParam01 (transport P p⁻¹%_eq)) in
  let action := trocq_function_rule true @Param01 r b constr:(P) fiber in
  exact (comap $action h).
Defined.
Example pull_computes (P : QuiverH → Type) (h : ∏ Q, P Q) (C : Category) :
  pull P h C = h (Category.quiver C) := refl _.

Section IndependentInstances.
  Universes i j. Constraint i < j.
  Definition low : Category@{i j} → QuiverH@{i j}.
  Proof. let r := trocq_graph constr:(Actual.f@{i j}) in exact (Param40.map _ _ $r). Defined.
  Definition high : Category@{j i} → QuiverH@{j i}.
  Proof. let r := trocq_graph constr:(Actual.f@{j i}) in exact (Param40.map _ _ $r). Defined.
  Example low_computes : low = Actual.f@{i j} := refl _.
  Example high_computes : high = Actual.f@{j i} := refl _.
  Goal One.
    Fail let _ := trocq_graph constr:(along) in ().
    exact One.pt.
  Defined.
End IndependentInstances.

Module Sections.
  Trocq Map Definition erase (_ : Two) : One := One.pt.
  Definition choose (v : Two) : RightInverse erase.
  Proof.
    refine '({| RightInverse.inverse := λ _ ↦ v; RightInverse.counit := _ |}).
    intro b. destruct b. exact (refl One.pt).
  Defined.
  Definition take_zero := SplitSurj.toParam (choose Two.zero).
  Definition take_one := SplitSurj.toParam (choose Two.one).
  Trocq RelatedWith take_zero take_zero.
  Trocq RelatedWith take_one take_one.
  Definition zero_answer (b : One) : Two.
  Proof. trocq to One with take_zero. exact b. Defined.
  Definition one_answer (b : One) : Two.
  Proof. trocq to One with take_one. exact b. Defined.
  Example picks_zero : zero_answer One.pt = Two.zero := refl _.
  Example picks_one : one_answer One.pt = Two.one := refl _.
  Example same_graph : Param42a.R _ _ take_one = Param40.R _ _ erase_graph := refl _.
  Example no_reverse : One.
  Proof.
    Fail let r := trocq_graph constr:(erase) in
         let rev := trocq_converse r in let _ := trocq_weaken @Param10 rev in ().
    let r := trocq_graph constr:(erase) in
    let rev := trocq_converse r in
    let _ := trocq_weaken @Param04 rev in exact One.pt.
  Defined.
End Sections.
