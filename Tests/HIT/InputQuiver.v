From HoTTM.Infra Require Import TrocqHITTranslation.

Section Incidence.
  Universes o a h m.
  Constraint o <= h, a <= h.
  Context (D : QuiverM@{o a}).
  Local Notation G := (FreeEqualityGroupoid@{o a h} D).
  Local Notation i := (@FreeEqualityGroupoid.obj@{o a h} D).

  Example short_carrier : FrEqGrpd@{o a h} D = G := refl _.
  Example short_obj : @FrEqGrpd.obj@{o a h} D = i := refl _.
  Example short_mor :
    @FrEqGrpd.mor@{o a h} D = @FreeEqualityGroupoid.mor@{o a h} D := refl _.

  Definition object_of_quiver (x : D) : QuiverM.Obj D := x.
  Example domain_inferred (a : QuiverM.Mor D) : QuiverM.dom a = @QuiverM.dom D a := refl _.
  Example codomain_inferred (a : QuiverM.Mor D) : QuiverM.cod a = @QuiverM.cod D a := refl _.
  Example coerced_morphism (a : QuiverM.Mor D) : QuiverM.dom a = QuiverM.cod a :> G := FreeEqualityGroupoid.mor a.
  Definition object_coercion (x : QuiverM.Obj D) : FrEqGrpd@{o a h} D := x.
  Example coercion_computes x : object_coercion x = i x := refl _.
  Definition realized_arrow (a : QuiverM.Mor D) : i (QuiverM.dom a) = i (QuiverM.cod a) :=
    @FreeEqualityGroupoid.mor D a.
  Context (P : G → Type@{m}) (on_obj : ∏ x, P (i x))
    (on_mor : ∏ a, transport P (realized_arrow a) (on_obj (QuiverM.dom a)) =
      on_obj (QuiverM.cod a)).
  Example computes_obj x : FreeEqualityGroupoid_rect P on_obj on_mor (i x) = on_obj x := refl _.
  Example computes_mor a :
    apd (FreeEqualityGroupoid_rect P on_obj on_mor) (realized_arrow a) = on_mor a :=
    FreeEqualityGroupoid_compt1 P on_obj on_mor a.
End Incidence.

Definition interval_quiver : QuiverM@{Set Set} :=
  QuiverM.make Two One (λ _ ↦ Two.zero) (λ _ ↦ Two.one).
Example interval_dom : @QuiverM.dom interval_quiver One.pt = Two.zero := refl _.
Example interval_cod : @QuiverM.cod interval_quiver One.pt = Two.one := refl _.

Higher Inductive WitnessPaths (A : Type) (R : EndoRelation A) :=
  obj : A → WitnessPaths A R;
  mor : ∀ r : EndoRelatedPair R, obj (EndoRelatedPair.dom r) = obj (EndoRelatedPair.cod r) :> WitnessPaths A R.

Section CheckGeneratedQuiver.
  Context (A : Type) (R : EndoRelation A) (B : Type) (f : A → B) (d : ∏ r : EndoRelatedPair R, f (EndoRelatedPair.dom r) = f (EndoRelatedPair.cod r)).
  Definition point_computes x : @WitnessPaths_rec A R B f d (obj x) = f x := refl _.
  Definition mor_computes := @WitnessPaths_rec_beta_mor A R B f d.
End CheckGeneratedQuiver.

Section GeneratedIncidence.
  Import WitnessPaths_HIT.
  Context (A : Type) (R : EndoRelation A) (x y : A) (r : R x y).
  Local Notation a := (@hit__arrow_mor A R (EndoRelatedPair.make R x y r)).
  Example generated_dom : hit__dom a = @hit__obj_obj A R x := refl _.
  Example generated_cod : hit__cod a = @hit__obj_obj A R y := refl _.
End GeneratedIncidence.
