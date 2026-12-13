From HoTTM.Infra Require Import TrocqHITTranslation.

Section Incidence.
  Universes o a h m.
  Constraint o <= h, a <= h.
  Context (D : Graph@{o a}).
  Local Notation G := (FreeEqGrpd@{o a h} D).
  Local Notation i := (@FreeEqGrpd.obj@{o a h} D).

  Definition object_of_graph (x : D) : Graph.obj D := x.
  Example domain_inferred (a : Graph.arrow D) : Graph.dom a = @Graph.dom D a := refl _.
  Example codomain_inferred (a : Graph.arrow D) : Graph.cod a = @Graph.cod D a := refl _.
  Example coerced_morphism (a : Graph.arrow D) : Graph.dom a = Graph.cod a :> G := FreeEqGrpd.mor a.
  Definition object_coercion (x : Graph.obj D) : G := x.
  Example coercion_computes x : object_coercion x = i x := refl _.
  Definition realized_arrow (a : Graph.arrow D) : i (Graph.dom a) = i (Graph.cod a) :=
    @FreeEqGrpd.mor D a.
  Context (P : G → Type@{m}) (on_obj : ∏ x, P (i x))
    (on_mor : ∏ a, transport P (realized_arrow a) (on_obj (Graph.dom a)) =
      on_obj (Graph.cod a)).
  Example computes_obj x : FreeEqGrpd_rect P on_obj on_mor (i x) = on_obj x := refl _.
  Example computes_mor a :
    apd (FreeEqGrpd_rect P on_obj on_mor) (realized_arrow a) = on_mor a :=
    FreeEqGrpd_compt1 P on_obj on_mor a.
End Incidence.

Definition interval_graph : Graph@{Set Set} :=
  Graph.make Two.Two One.One (λ _ ↦ Two.zero) (λ _ ↦ Two.one).
Example interval_dom : @Graph.dom interval_graph One.pt = Two.zero := refl _.
Example interval_cod : @Graph.cod interval_graph One.pt = Two.one := refl _.

Higher Inductive WitnessPaths (A : Type) (R : A → A → Type) := {
  { obj : A → WitnessPaths A R };
  mor : ∀ r : rel_hom R, obj (RelationPair.dom r) = obj (RelationPair.cod r) :> WitnessPaths A R;
}.

Section CheckGeneratedGraph.
  Context (A : Type) (R : A → A → Type) (B : Type) (f : A → B) (d : ∏ r : rel_hom R, f (RelationPair.dom r) = f (RelationPair.cod r)).
  Definition point_computes x : @WitnessPaths_rec A R B f d (obj x) = f x := refl _.
  Definition mor_computes := @WitnessPaths_rec_beta_mor A R B f d.
End CheckGeneratedGraph.

Section GeneratedIncidence.
  Import WitnessPaths_HIT.
  Context (A : Type) (R : A → A → Type) (x y : A) (r : R x y).
  Local Notation a := (@hit__arrow_mor A R (RelationPair.make A A R x y r)).
  Example generated_dom : hit__dom a = @hit__obj_obj A R x := refl _.
  Example generated_cod : hit__cod a = @hit__obj_obj A R y := refl _.
End GeneratedIncidence.
