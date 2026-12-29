From HoTTM.Foundation Require Export Relation.

Module FreeEqualityGroupoid.
  (* This module provides a primitive HIT freely realizing a quiver
     as a higher groupoid with identity paths as morphisms.
     The `Higher Inductive` vernacular will use this to construct
     other HITs and derive their elimination and computation rules.
     See HoTTB §6.2, Induction principles and dependent paths. *)

  (* `FreeEqualityGroupoid` will be constructed from `QuiverM` *)
  Local Notation Obj := QuiverM.Obj.
  Local Notation Arrow := QuiverM.Mor.
  Local Notation dom := QuiverM.dom.
  Local Notation cod := QuiverM.cod.

  (* The eliminator must account for external `mor` not just internal `obj`. *)
  Local Unset Elimination Schemes.

  (* Ordinary case analysis would allow a retraction of `obj`.
     Applying this retraction to `mor` would imply `dom a = cod a`
     in `QuiverM.Obj`, rather than in `FreeEqualityGroupoid`. *)
  Local Unset Case Analysis Schemes.

  (* TODO: Investigate universe variance in the presence of `mor`
           and its computation rule before enabling cumulativity. *)
  Local Unset Polymorphic Inductive Cumulativity.

  (* `FreeEqualityGroupoid` is defined using only the "naked" implementation of
     `Higher Inductive`—the vernacular itself depends on `FreeEqualityGroupoid`. *)
  #[private(matching)]
    Inductive FreeEqualityGroupoid@{o a h | o <= h, a <= h}
    (* The point constructor implies o <= h. The explicit a <= h
       prevents resizing of the generating arrows. *)
    (𝒢: QuiverM@{o a}): Type@{h} :=
    | obj :> (Obj 𝒢) → (FreeEqualityGroupoid 𝒢).
  Axiom mor@{o a h | o <= h, a <= h}:
    ∏ (𝒢: QuiverM@{o a}) (a:Arrow 𝒢),
      (dom a) = (cod a) :> (FreeEqualityGroupoid@{o a h} 𝒢).
  Arguments obj {_} _.
  Arguments mor {_} _.

  Section Elimination.

    Universes o a h m.
    Constraint o <= h, a <= h.
    Context {𝒢: QuiverM@{o a}}.
    Local Notation G := (FreeEqualityGroupoid@{o a h} 𝒢).
    Context (P: G → Type@{m}) (pf_obj: ∏ (x:(Obj 𝒢)), (P x)).

    Local Notation lift_pf_mor :=
      (∏ (a:Arrow 𝒢),
        Sig.lift P (mor a) (pf_obj (dom a)) (pf_obj (cod a))).

    Definition FreeEqualityGroupoid_rect: lift_pf_mor → (∏ (x:G), (P x)) :=
      λ pf_mor x ↦ (match x as y return lift_pf_mor → P y with
             | obj o => λ _ ↦ pf_obj o
             end) pf_mor.

    Definition FreeEqualityGroupoid_compt0 (pf_mor:lift_pf_mor) (x:Obj 𝒢):
        FreeEqualityGroupoid_rect pf_mor (obj x) = pf_obj x :> P (obj x) :=
      refl (pf_obj x).

    (* Compare the dependent path at a level containing both carrier and motive. *)
    Universe k. Constraint h <= k, m <= k.
    Axiom FreeEqualityGroupoid_compt1: ∏ (pf_mor:lift_pf_mor) (a:Arrow 𝒢),
        (apd@{k k k} (FreeEqualityGroupoid_rect pf_mor) (mor a)) = (pf_mor a)
        :> (Sig.lift P (mor a) (pf_obj (dom a)) (pf_obj (cod a))).
  End Elimination.

  Section Recursion.
    Universes o a h m.
    Constraint o <= h, a <= h.
    Context {𝒢: QuiverM@{o a}}.
    Local Notation G := (FreeEqualityGroupoid@{o a h} 𝒢).
    Context (B:Type@{m}) (f:Obj 𝒢 → B)
      (d: ∏ (a:Arrow 𝒢), f (dom a) = f (cod a)).

    Definition FreeEqualityGroupoid_rec : G → B :=
      FreeEqualityGroupoid_rect (λ _ ↦ B) f
        (λ a ↦ (transportconst (mor a) (f (dom a)) · d a)%_eq).

    Definition FreeEqualityGroupoid_comp0 (x:Obj 𝒢) :
      FreeEqualityGroupoid_rec (obj x) = f x := refl (f x).

    Universe k. Constraint h <= k, m <= k.
    Definition FreeEqualityGroupoid_comp1 (a:Arrow 𝒢) :
      ap FreeEqualityGroupoid_rec (mor a) = d a.
    Proof.
      apply (Eq.lcancel (transportconst (mor a) (f (dom a)))).
      lhs (apd@{k k k} FreeEqualityGroupoid_rec (mor a)).
      - inverse. exact (lower_beta FreeEqualityGroupoid_rec (mor a)).
      - exact (FreeEqualityGroupoid_compt1 (λ _ ↦ B) f _ a).
    Defined.
  End Recursion.

  Derive Branches FreeEqualityGroupoid.
End FreeEqualityGroupoid.

Export FreeEqualityGroupoid (FreeEqualityGroupoid,
  FreeEqualityGroupoid_rect, FreeEqualityGroupoid_compt0, FreeEqualityGroupoid_compt1,
  FreeEqualityGroupoid_rec, FreeEqualityGroupoid_comp0, FreeEqualityGroupoid_comp1).
Export (coercions) FreeEqualityGroupoid.

Module FrEqGrpd := FreeEqualityGroupoid.
Notation FrEqGrpd := FreeEqualityGroupoid (only parsing).
Notation FrEqGrpd_rect := FreeEqualityGroupoid_rect (only parsing).
Notation FrEqGrpd_compt0 := FreeEqualityGroupoid_compt0 (only parsing).
Notation FrEqGrpd_compt1 := FreeEqualityGroupoid_compt1 (only parsing).
Notation FrEqGrpd_rec := FreeEqualityGroupoid_rec (only parsing).
Notation FrEqGrpd_comp0 := FreeEqualityGroupoid_comp0 (only parsing).
Notation FrEqGrpd_comp1 := FreeEqualityGroupoid_comp1 (only parsing).

Module FreeEqualityGroupoidRel.

Section Relation.
  Universes h o a.
  Constraint o <= h, a <= h.

  (* The endpoints and their witnesses both fit in h, with independent levels o and a. *)
  Context (Obj : Type@{o}) (R : EndoRelation@{o a} Obj).
  Local Notation Mor := (EndoRelatedPair@{h h} R).

  Local Notation dom := EndoRelatedPair.dom.
  Local Notation cod := EndoRelatedPair.cod.

  Local Notation 𝒢 := (QuiverM.literal@{o h}
    {| Obj := Obj; Mor := Mor; dom := dom; cod := cod |}).

  Definition FreeEqualityGroupoidRel : Type@{h} := (FreeEqualityGroupoid@{o h h} 𝒢).

  Definition obj : Obj → FreeEqualityGroupoidRel := @FreeEqualityGroupoid.obj 𝒢.
  Coercion obj: Obj >-> FreeEqualityGroupoidRel.

  Definition mor (r:Mor): ((dom r) = (cod r) :> FreeEqualityGroupoidRel) :=
    (@FreeEqualityGroupoid.mor 𝒢 r).

  Section Elimination.

    Universe m.
    Context (P : FreeEqualityGroupoidRel → Type@{m}).
    Context (pf_obj : ∏ (x:Obj), P x).
    Context (pf_mor : ∏ (r:Mor),
                Sig.lift P (mor r) (pf_obj (dom r)) (pf_obj (cod r))).

    Definition FreeEqualityGroupoidRel_rect :=
      FreeEqualityGroupoid_rect P pf_obj pf_mor.

    Definition FreeEqualityGroupoidRel_compt0 (x:Obj):
      FreeEqualityGroupoidRel_rect (obj x) = pf_obj x :> P (obj x) := refl (pf_obj x).

    Definition FreeEqualityGroupoidRel_compt1 (r:Mor):
      apd FreeEqualityGroupoidRel_rect (mor r) = pf_mor r :=
      FreeEqualityGroupoid_compt1 P pf_obj pf_mor r.
  End Elimination.

  Section Recursion.
    Universe m.
    Context (B:Type@{m}) (f:Obj → B)
      (d: ∏ (r:Mor), f (dom r) = f (cod r)).

    Definition FreeEqualityGroupoidRel_rec : FreeEqualityGroupoidRel → B :=
      FreeEqualityGroupoid_rec (𝒢:=𝒢) B f d.
    Definition FreeEqualityGroupoidRel_comp0 (x:Obj) :
      FreeEqualityGroupoidRel_rec (obj x) = f x := FreeEqualityGroupoid_comp0 (𝒢:=𝒢) B f d x.
    Definition FreeEqualityGroupoidRel_comp1 (r:Mor) :
      ap FreeEqualityGroupoidRel_rec (mor r) = d r := FreeEqualityGroupoid_comp1 (𝒢:=𝒢) B f d r.
  End Recursion.
End Relation.

Arguments obj {Obj R} r : rename.
Arguments mor {Obj R} r : rename.
Arguments FreeEqualityGroupoidRel_rect {Obj R} P f d z : rename.
Arguments FreeEqualityGroupoidRel_compt0 {Obj R} P f d x : rename.
Arguments FreeEqualityGroupoidRel_compt1 {Obj R} P f d r : rename.
Arguments FreeEqualityGroupoidRel_rec {Obj R} B f d z : rename.
Arguments FreeEqualityGroupoidRel_comp0 {Obj R} B f d x : rename.
Arguments FreeEqualityGroupoidRel_comp1 {Obj R} B f d r : rename.

End FreeEqualityGroupoidRel.

Export FreeEqualityGroupoidRel (FreeEqualityGroupoidRel,
  FreeEqualityGroupoidRel_rect, FreeEqualityGroupoidRel_compt0, FreeEqualityGroupoidRel_compt1,
  FreeEqualityGroupoidRel_rec, FreeEqualityGroupoidRel_comp0, FreeEqualityGroupoidRel_comp1).
Export (coercions) FreeEqualityGroupoidRel.

Module FrEqGrpdRel := FreeEqualityGroupoidRel.
Notation FrEqGrpdRel := FreeEqualityGroupoidRel (only parsing).
Notation FrEqGrpdRel_rect := FreeEqualityGroupoidRel_rect (only parsing).
Notation FrEqGrpdRel_compt0 := FreeEqualityGroupoidRel_compt0 (only parsing).
Notation FrEqGrpdRel_compt1 := FreeEqualityGroupoidRel_compt1 (only parsing).
Notation FrEqGrpdRel_rec := FreeEqualityGroupoidRel_rec (only parsing).
Notation FrEqGrpdRel_comp0 := FreeEqualityGroupoidRel_comp0 (only parsing).
Notation FrEqGrpdRel_comp1 := FreeEqualityGroupoidRel_comp1 (only parsing).

From HoTTM.Infra.Tactics Require Export elim.
