(* Import the extracted guide in a fresh process. Nothing here depends on
   the local abbreviations or open scopes inside its modules. *)
From HoTTM.Foundation Require Import Categories.
From HoTTM.docs.examples Require Import ProdInductiveGuide.
Local Open Scope eq_scope.

Fail Check pack.
Fail Check QuiverWithLoop_rect.
Fail Check map1.
Fail Check Hom.compose.
Check QuiverWithLoop.QuiverWithLoop_rect.
Check Walks.Mark.Mark.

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
