From HoTTM.Foundation Require Export Relation.

Module FreeEqGrpd.
  (* This module provides a primitive HIT freely realizing a quiver
     as a higher groupoid with identity paths as morphisms.
     The `Higher Inductive` vernacular will use this to construct
     other HITs and derive their elimination and computation rules.
     See HoTTB §6.2, Induction principles and dependent paths. *)

  (* `FreeEqGrpd` will be constructed from `QuiverM` *)
  Local Notation Obj := QuiverM.Obj.
  Local Notation Arrow := QuiverM.Mor.
  Local Notation dom := QuiverM.dom.
  Local Notation cod := QuiverM.cod.

  (* The eliminator must account for external `mor` not just internal `obj`. *)
  Local Unset Elimination Schemes.

  (* Ordinary case analysis would allow a retraction of `obj`.
     Applying this retraction to `mor` would imply `dom a = cod a`
     in `QuiverM.Obj`, rather than in `FreeEqGrpd`. *)
  Local Unset Case Analysis Schemes.

  (* TODO: Investigate universe variance in the presence of `mor`
           and its computation rule before enabling cumulativity. *)
  Local Unset Polymorphic Inductive Cumulativity.

  (* `FreeEqGrpd` is defined using only the "naked" implementation of
     `Higher Inductive`—the vernacular itself depends on `FreeEqGrpd`. *)
  #[private(matching)]
    Inductive FreeEqGrpd@{o a h | o <= h, a <= h}
    (* The point constructor implies o <= h. The explicit a <= h
       prevents resizing of the generating arrows. *)
    (𝒢: QuiverM@{o a}): Type@{h} :=
    | obj :> (Obj 𝒢) → (FreeEqGrpd 𝒢).
  Axiom mor@{o a h | o <= h, a <= h}:
    ∏ (𝒢: QuiverM@{o a}) (a:Arrow 𝒢),
      (dom a) = (cod a) :> (FreeEqGrpd@{o a h} 𝒢).
  Arguments obj {_} _.
  Arguments mor {_} _.

  Section Elimination.

    Universes o a h m.
    Constraint o <= h, a <= h.
    Context {𝒢: QuiverM@{o a}}.
    Local Notation G := (FreeEqGrpd@{o a h} 𝒢).
    Context (P: G → Type@{m}) (pf_obj: ∏ (x:(Obj 𝒢)), (P x)).

    Local Notation lift_pf_mor :=
      (∏ (a:Arrow 𝒢),
        Sig.lift P (mor a) (pf_obj (dom a)) (pf_obj (cod a))).

    Definition FreeEqGrpd_rect: lift_pf_mor → (∏ (x:G), (P x)) :=
      λ pf_mor x ↦ (match x as y return lift_pf_mor → P y with
             | obj o => λ _ ↦ pf_obj o
             end) pf_mor.

    Definition FreeEqGrpd_compt0 (pf_mor:lift_pf_mor) (x:Obj 𝒢):
        FreeEqGrpd_rect pf_mor (obj x) = pf_obj x :> P (obj x) :=
      refl (pf_obj x).

    (* Compare the dependent path at a level containing both carrier and motive. *)
    Universe k. Constraint h <= k, m <= k.
    Axiom FreeEqGrpd_compt1: ∏ (pf_mor:lift_pf_mor) (a:Arrow 𝒢),
        (apd@{k k k} (FreeEqGrpd_rect pf_mor) (mor a)) = (pf_mor a)
        :> (Sig.lift P (mor a) (pf_obj (dom a)) (pf_obj (cod a))).
  End Elimination.

  Section Recursion.
    Universes o a h m.
    Constraint o <= h, a <= h.
    Context {𝒢: QuiverM@{o a}}.
    Local Notation G := (FreeEqGrpd@{o a h} 𝒢).
    Context (B:Type@{m}) (f:Obj 𝒢 → B)
      (d: ∏ (a:Arrow 𝒢), f (dom a) = f (cod a)).

    Definition FreeEqGrpd_rec : G → B :=
      FreeEqGrpd_rect (λ _ ↦ B) f
        (λ a ↦ (transportconst (mor a) (f (dom a)) · d a)%_eq).

    Definition FreeEqGrpd_comp0 (x:Obj 𝒢) :
      FreeEqGrpd_rec (obj x) = f x := refl (f x).

    Universe k. Constraint h <= k, m <= k.
    Definition FreeEqGrpd_comp1 (a:Arrow 𝒢) :
      ap FreeEqGrpd_rec (mor a) = d a.
    Proof.
      apply (Eq.lcancel (transportconst (mor a) (f (dom a)))).
      lhs (apd@{k k k} FreeEqGrpd_rec (mor a)).
      - inverse. exact (lower_beta FreeEqGrpd_rec (mor a)).
      - exact (FreeEqGrpd_compt1 (λ _ ↦ B) f _ a).
    Defined.
  End Recursion.

End FreeEqGrpd.

Export FreeEqGrpd (FreeEqGrpd, FreeEqGrpd_rect, FreeEqGrpd_compt0, FreeEqGrpd_compt1,
                   FreeEqGrpd_rec, FreeEqGrpd_comp0, FreeEqGrpd_comp1).
Export (coercions) FreeEqGrpd.

Module FreeEqGrpdRel.

Section Relation.
  Universes h o a.
  Constraint o <= h, a <= h.

  (* The endpoints and their witnesses both fit in h, with independent levels o and a. *)
  Context (Obj : Type@{o}) (R : EndoRelation@{o a} Obj).
  Local Notation Mor := (EndoRelatedPair@{h h} R).

  Local Notation dom := EndoRelatedPair.dom.
  Local Notation cod := EndoRelatedPair.cod.

  Local Notation 𝒢 := (QuiverM.make@{o h} Obj Mor dom cod).

  Definition FreeEqGrpdRel : Type@{h} := (FreeEqGrpd@{o h h} 𝒢).

  Definition obj : Obj → FreeEqGrpdRel := @FreeEqGrpd.obj 𝒢.
  Coercion obj: Obj >-> FreeEqGrpdRel.

  Definition mor (r:Mor): ((dom r) = (cod r) :> FreeEqGrpdRel) :=
    (@FreeEqGrpd.mor 𝒢 r).

  Section Elimination.

    Universe m.
    Context (P : FreeEqGrpdRel → Type@{m}).
    Context (pf_obj : ∏ (x:Obj), P x).
    Context (pf_mor : ∏ (r:Mor),
                Sig.lift P (mor r) (pf_obj (dom r)) (pf_obj (cod r))).

    Definition FreeEqGrpdRel_rect :=
      FreeEqGrpd_rect P pf_obj pf_mor.

    Definition FreeEqGrpdRel_compt0 (x:Obj):
      FreeEqGrpdRel_rect (obj x) = pf_obj x :> P (obj x) := refl (pf_obj x).

    Definition FreeEqGrpdRel_compt1 (r:Mor):
      apd FreeEqGrpdRel_rect (mor r) = pf_mor r :=
      FreeEqGrpd_compt1 P pf_obj pf_mor r.
  End Elimination.

  Section Recursion.
    Universe m.
    Context (B:Type@{m}) (f:Obj → B)
      (d: ∏ (r:Mor), f (dom r) = f (cod r)).

    Definition FreeEqGrpdRel_rec : FreeEqGrpdRel → B := FreeEqGrpd_rec (𝒢:=𝒢) B f d.
    Definition FreeEqGrpdRel_comp0 (x:Obj) :
      FreeEqGrpdRel_rec (obj x) = f x := FreeEqGrpd_comp0 (𝒢:=𝒢) B f d x.
    Definition FreeEqGrpdRel_comp1 (r:Mor) :
      ap FreeEqGrpdRel_rec (mor r) = d r := FreeEqGrpd_comp1 (𝒢:=𝒢) B f d r.
  End Recursion.
End Relation.

Arguments obj {Obj R} r : rename.
Arguments mor {Obj R} r : rename.
Arguments FreeEqGrpdRel_rect {Obj R} P f d z : rename.
Arguments FreeEqGrpdRel_compt0 {Obj R} P f d x : rename.
Arguments FreeEqGrpdRel_compt1 {Obj R} P f d r : rename.
Arguments FreeEqGrpdRel_rec {Obj R} B f d z : rename.
Arguments FreeEqGrpdRel_comp0 {Obj R} B f d x : rename.
Arguments FreeEqGrpdRel_comp1 {Obj R} B f d r : rename.

End FreeEqGrpdRel.

Export FreeEqGrpdRel (FreeEqGrpdRel, FreeEqGrpdRel_rect, FreeEqGrpdRel_compt0, FreeEqGrpdRel_compt1,
                      FreeEqGrpdRel_rec, FreeEqGrpdRel_comp0, FreeEqGrpdRel_comp1).
Export (coercions) FreeEqGrpdRel.

From HoTTM.Infra.Tactics Require Export elim.
