(* Import the extracted guide in a fresh process. Nothing here depends on
   the local abbreviations or open scopes inside its modules. *)
From HoTTM.Foundation Require Import Groupoid.
From HoTTM.docs.examples Require Import ProdInductiveGuide.
Local Open Scope eq_scope.

Fail Check pack.
Fail Check QuiverWithLoop_rect.
Fail Check map1.
Fail Check Hom.compose.
Check QuiverWithLoop.QuiverWithLoop_rect.
Check Walks.Mark.Mark.

(* A fresh importer sees the recursive declarations, generated families
   and reconstructed parent with their original computation rules. *)
Example imported_child :
  Tree.children (@Tree.literal {| children := λ _ ↦ leaf; A := One |}) One.pt = leaf := refl _.
Example imported_copy (X : Type) (k : X → Tree) :
  copy_tree (Tree.node X k) = Tree.node X (λ i ↦ copy_tree (k i)) := refl _.
Example imported_branch (X : Type) : Tree.pred X = (X → Tree) := refl _.
Example imported_completion (X : Type) (k : X → Tree) :
  children_completion X k = One@{Set} := refl _.
Example imported_list : branches fork = Rose.forest fork := refl _.
Example imported_slot (s : Wrapped) : Slot.slot s = Wrapped.slot s := refl _.
Fail Check Wrapped.literal {| slot := None; tag := One.pt; base := Wrapped.base bottom |}.
Print Assumptions imported_copy.
Print Assumptions imported_slot.
Print Assumptions empty_chain.

Example loop_fields (l : QuiverWithLoop) :
  QuiverWithLoop.Hom l = QuiverH.Hom l := refl _.
Example loop_arrow (l : QuiverWithLoop) :
  LoopIn.arrow (underlying_loop l) = QuiverWithLoop.arrow l := refl _.

Example from_client (G : QuiverH) (x : G) (f : QuiverH.Hom G x x) :
  LoopIn.arrow (LoopIn.literal {| base := x; arrow := f; |} : LoopIn G) =
  ArrowAt.endo (@ArrowAt.literal G x {| endo := f |}) := refl _.

Example manual_client (G : QuiverH) (x : G) (f : QuiverH.Hom G x x) :
  ManualLoop.arrow (ManualLoop.literal {| base := x; arrow := f |}) = f := refl _.

Example inherited_homs (P : PointedQuiver) :
  QuiverH.Hom P = PointedQuiver.Hom P := refl _.

Example imported_parent (p : PointedQuiver) :
  PointedQuiver.graph p = QuiverH.literal {| Obj := (PointedQuiver.Obj p); Hom := (PointedQuiver.Hom p) |} := refl _.
Example imported_data (P : QuiverH → Type) (s : WithData P) : P s := WithData.extra s.
Example imported_literal (A : Type) (H : EndoRelation A) (x : A) :
  @PointedQuiver.literal {| Hom := H; point := x; Obj := A |} = by_label A H x := refl _.
Fail Check (λ p : PointedQuiver ↦ p.(PointedQuiver.graph)).
Fail Check @PointedQuiver.literal {| graph := One.pt |}.
Fail Check PointedQuiver.literal {| point := One.pt; graph := One.pt |}.
Example stored_parent (G : QuiverH) (x : G) :
  PointedQuiverUnflattened.graph
    (@PointedQuiverUnflattened.literal {| point := x; graph := G |}) = G := refl _.
Print Assumptions imported_parent.
Print Assumptions imported_data.

Example exported_coercion (P : ManualPoint) :
  (P : QuiverH) = ManualPoint.graph P := refl _.

Section TwoCategories.
  Local Open Scope loop_scope.
  Context (C D : Category) {x y z : C} (g : Category.Hom C y z) (f : Category.Hom C x y).
  Context {a b c : D} (v : Category.Hom D b c) (u : Category.Hom D a b).
  Example first : g ∘ f = Category.compose C g f := refl _.
  Example second : (v ∘ u)%loop = (v ∘ u)%cat := refl _.
End TwoCategories.

Example in_groupoid (G : Groupoid) {x y z : G}
    (g : Category.Hom G y z) (f : Category.Hom G x y) :
  (g ∘ f)%loop = Groupoid.compose G g f := refl _.

(* Check the imported flat and fixed-parent constructors on the same data. *)
Example repacked_loop (l : QuiverWithLoop) :
  with_loop l (underlying_loop l) = l.
Proof. destruct l. exact (refl _). Defined.

Definition mapped {G H : QuiverH} (m : QuiverMorphism G H)
    (l : LoopIn G) : LoopIn H :=
  @LoopIn.literal H
    {| arrow := QuiverMorphism.map1 m (LoopIn.arrow l);
       base := QuiverMorphism.map0 m (LoopIn.base l); |}.

Example mapped_id (G : QuiverH) (l : LoopIn G) :
  LoopIn.arrow (mapped (QuiverMorphism.identity G) l) =
  LoopIn.arrow l := refl _.

Definition category_on_quiver (C : Category) : CategoryStructure (Category.quiver C) :=
  @CategoryStructure.literal (Category.quiver C)
    {| identity := Category.identity C; compose := @Category.compose C;
       left_unit := @Category.left_unit C; right_unit := @Category.right_unit C;
       assoc := @Category.assoc C |}.
Example read_category_identity (C : Category) (x : C) :
    CategoryStructure.identity (category_on_quiver C) x = Category.identity C x :=
  refl _.

Section Image.
  Context (C D : Category) (F : Functor C D) (x : C).
  Example mapped_base :
    LoopIn.base (mapped F (identity_loop_in C x)) = Functor.map0 F x := refl _.
  Example mapped_unit :
    LoopIn.arrow (mapped F (identity_loop_in C x)) =
    LoopIn.arrow (identity_loop_in D (Functor.map0 F x)) := Functor.preserves_identity F x.
End Image.

(* Check the full predicate after inheritance and both conversions between
   the named structure and the data described by its generated predicate. *)
Example category_data (A : Type) (H : EndoRelation A) :
  Category.Hom_pred A H =
    (∑ (i : ∏ x : A, H x x)
       (m : ∏ x y z : A, H y z → H x y → H x z)
       (_ : ∏ (x y : A) (f : H x y), m x y y (i y) f = f)
       (_ : ∏ (x y : A) (f : H x y), m x x y f (i x) = f),
       ∏ (a b c d : A) (h : H c d) (g : H b c) (f : H a b),
         m a b d (m b c d h g) f = m a c d h (m a b c g f)) := refl _.

Definition loop_pair (G : QuiverH) (l : LoopIn G) :
    QuiverWithLoop.Hom_pred (QuiverH.Obj G) (QuiverH.Hom G) :=
  @Sig.pair G (λ x ↦ QuiverH.Hom G x x) (LoopIn.base l) (LoopIn.arrow l).
Definition pair_loop (G : QuiverH) (p : ∑ x : G, QuiverH.Hom G x x) : LoopIn G :=
  LoopIn.pack G p.1 p.2.
Example recover_loop (G : QuiverH) (l : LoopIn G) :
    pair_loop G (loop_pair G l) = l.
Proof. destruct l. exact (refl _). Defined.
Example recover_pair (G : QuiverH) (p : ∑ x : G, QuiverH.Hom G x x) :
    loop_pair G (pair_loop G p) = p.
Proof. destruct p. exact (refl _). Defined.

Definition loop_sigma_equiv (G : QuiverH) :
    QuasiInvertibleMap (LoopIn G) (∑ x : G, QuiverH.Hom G x x) :=
  @QuasiInvertibleMap.literal _ _
    {| map := (loop_pair G);
       inverse := (pair_loop G);
       unit := (λ l ↦ (recover_loop G l)⁻¹%_eq);
       counit := (recover_pair G) |}.

Definition quiver_with_loop_equiv :
    QuasiInvertibleMap QuiverWithLoop (∑ G : QuiverH, LoopIn G).
Proof.
  refine '(@QuasiInvertibleMap.literal _ _
    {| map := (λ l ↦ @Sig.pair QuiverH LoopIn (QuiverWithLoop.quiver l) (underlying_loop l));
       inverse := (λ p ↦ with_loop p.1 p.2);
       unit := (λ l ↦ (repacked_loop l)⁻¹%_eq);
       counit := _ |}).
  intros [G l]. destruct G. destruct l. exact (refl _).
Defined.

Print Assumptions mapped_unit.
Print Assumptions category_data.
Print Assumptions from_client.
Print Assumptions in_groupoid.

Check QuiverWithLoopStructure.pack.
Check LoopIn.base_pred.
Check LoopQuestions.remaining_loop.
Check read_identity_loop.
Check same_identity_arrow.
Fail Definition as_sigma (G : QuiverH) (l : LoopIn G) :
    (∑ x : G, QuiverH.Hom G x x) := l.
Fail Check QuiverWithLoopStructureStructure.
Fail Check LoopIn.quiver.
Example alias_type (G : QuiverH) : LoopIn G = QuiverWithLoopStructure G := refl _.
Example mapped_loop_base (G H : QuiverH) (m : QuiverMorphism G H) (l : LoopIn G) :
  LoopIn.base (mapped m l) = QuiverMorphism.map0 m (LoopIn.base l) := refl _.
Example read_repacked (G : QuiverH) (l : LoopIn G) :
  QuiverWithLoop.arrow (with_loop G l) = LoopIn.arrow l := refl _.
Print Assumptions repacked_loop.
Print Assumptions recover_pair.
Print Assumptions recover_loop.
Print Assumptions loop_sigma_equiv.
Print Assumptions quiver_with_loop_equiv.
Print Assumptions read_category_identity.

Module Steps := WalksByLength.Walk.step.
Example imported_walk n (w : WalksByLength.Walk.Walk n) :
  Steps.literal {| prefix := w; length := n |} = Steps.pack (Nat.succ n) (n,(w,refl _)) := refl _.
Example imported_origin v : WalksByLength.origin _ (WalksByLength.once v) = v := refl _.
Example imported_ticket : Tickets.Ticket.any.pred Two.one := refl _.
Import (coercions) Displays.
Example imported_display (d : Displays.Display.shown.Data) :
  Displays.Point.value d = Displays.Display.shown.value d := refl _.
Print Assumptions imported_walk.
Print Assumptions imported_origin.
