(* Import the extracted guide in a fresh process. Nothing here depends on
   the local abbreviations or open scopes inside its modules. *)
From HoTTM.Foundation Require Import Categories.
From HoTTM.docs.examples Require Import ProdInductiveGuide.
Local Open Scope eq_scope.

Fail Check pack.
Fail Check BasedLoop_rect.
Fail Check map1.
Fail Check Hom.compose.
Check BasedLoop.BasedLoop_rect.
Check Walks.Mark.Mark.

Example loop_fields (l : BasedLoop) :
  BasedLoop.Hom l = QuiverH.Hom l := refl _.
Example loop_arrow (l : BasedLoop) :
  LoopIn.arrow (in_quiver l) = BasedLoop.arrow l := refl _.

Example from_client (G : QuiverH) (x : G) (f : QuiverH.Hom G x x) :
  LoopIn.arrow (LoopIn.literal {| base := x; arrow := f; |} : LoopIn G) =
  ArrowAt.endo (@ArrowAt.literal G x {| endo := f |}) := refl _.

Example manual_client (G : QuiverH) (x : G) (f : QuiverH.Hom G x x) :
  ManualLoop.arrow (ManualLoop.literal {| base := x; arrow := f |}) = f := refl _.

Example inherited_homs (P : FlatPoint) :
  QuiverH.Hom P = FlatPoint.Hom P := refl _.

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
