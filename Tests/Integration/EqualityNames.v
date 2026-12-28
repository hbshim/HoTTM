(** Public spellings, using only the cumulative import. *)
From HoTTM Require Import Foundation.

Example quiver_name@{i v | i < v} :
  eq@{v} EqQvr@{i} EqualityQuiver@{i} := refl _.
Example category_name@{i v | i < v} :
  eq@{v} EqCat@{i} EqualityCategory@{i} := refl _.
Example groupoid_name@{i v | i < v} :
  eq@{v} EqGrpd@{i} EqualityGroupoid@{i} := refl _.

(* Check the actual constructor instances after unfolding each client.
   Conversion alone can identify different instances of a cumulative type. *)
Section PinnedConstructors.
  Universes i j k. Constraint i <= k, j <= k.
  Context (A : Type@{i}) (B : A → Type@{j}) (R : EndoRelation@{i j} A).
  Ltac2 Eval
    let d := eval hnf in (@projection_composition@{i j k} A B) in
    let (head, _) := Constr.decompose_app_list d in
    Control.assert_true (Constr.equal head '(@DisplayedComposition.Build_DisplayedComposition@{k k k j k})).
  Ltac2 Eval
    let g := eval hnf in (FreeEqualityGroupoidRel@{k i j} A R) in
    let (_, args) := Constr.decompose_app_list g in
    let (head, _) := Constr.decompose_app_list (List.last args) in
    Control.assert_true (Constr.equal head '(@QuiverM.make@{i k})).
End PinnedConstructors.

Section QuiverPresentation.
  Universes o a h m k.
  Constraint o <= h, a <= h, h <= k, m <= k.
  Context (G : QuiverM@{o a}).

  Example quiver_carrier : FrEqGrpd@{o a h} G = FreeEqualityGroupoid@{o a h} G := refl _.
  Example quiver_object (x : G) :
    (x : FrEqGrpd@{o a h} G) = FreeEqualityGroupoid.obj@{o a h} x := refl _.
  Example quiver_arrow (e : QuiverM.Mor G) :
    FrEqGrpd.mor@{o a h} e = FreeEqualityGroupoid.mor@{o a h} e := refl _.

  Context (P : FrEqGrpd@{o a h} G → Type@{m}) (s : ∏ x : G, P (FrEqGrpd.obj@{o a h} x))
    (d : ∏ e : QuiverM.Mor G,
      Sig.lift P (FrEqGrpd.mor e) (s (QuiverM.dom e)) (s (QuiverM.cod e))).

  Example quiver_elimination (z : FrEqGrpd@{o a h} G) : P z.
  Proof. Fail destruct z. elim z. exact s. exact d. Defined.
  Example quiver_rule : quiver_elimination = FrEqGrpd_rect@{o a h m k} P s d := refl _.
  Example quiver_point (x : G) : FrEqGrpd_compt0 P s d x = refl (s x) := refl _.
  Example quiver_edge (e : QuiverM.Mor G) :
    apd (FrEqGrpd_rect P s d) (FrEqGrpd.mor e) = d e := FrEqGrpd_compt1 P s d e.

  Context (B : Type@{m}) (f : G → B)
    (c : ∏ e : QuiverM.Mor G, f (QuiverM.dom e) = f (QuiverM.cod e)).
  Example quiver_rec_point (x : G) : @FrEqGrpd_comp0 G B f c x = refl (f x) := refl _.
  Example quiver_rec_edge (e : QuiverM.Mor G) :
    ap (@FrEqGrpd_rec@{o a h m k} G B f c) (FrEqGrpd.mor e) = c e :=
    @FrEqGrpd_comp1 G B f c e.
End QuiverPresentation.

Section RelationPresentation.
  (* The relation presentation takes the realization level first. Its object
     map on a variable type A must be supplied explicitly outside the owner. *)
  Universes h o a m k.
  Constraint o <= h, a <= h, h <= k, m <= k.
  Context (A : Type@{o}) (R : EndoRelation@{o a} A).

  Example relation_carrier :
    FrEqGrpdRel@{h o a} A R = FreeEqualityGroupoidRel@{h o a} A R := refl _.
  Example relation_as_quiver :
    FrEqGrpdRel@{h o a} A R =
    FrEqGrpd@{o h h} (QuiverM.make@{o h} A (EndoRelatedPair@{h h} R)
      EndoRelatedPair.dom EndoRelatedPair.cod) := refl _.
  Example relation_object (x : A) :
    @FrEqGrpdRel.obj@{h o a} A R x = @FreeEqualityGroupoidRel.obj@{h o a} A R x := refl _.
  Example relation_arrow (r : EndoRelatedPair@{h h} R) :
    @FrEqGrpdRel.mor@{h o a} A R r = @FreeEqualityGroupoidRel.mor@{h o a} A R r := refl _.

  Context (P : FrEqGrpdRel@{h o a} A R → Type@{m})
    (s : ∏ x : A, P (@FrEqGrpdRel.obj A R x))
    (d : ∏ r : EndoRelatedPair@{h h} R,
      Sig.lift P (FrEqGrpdRel.mor r) (s (EndoRelatedPair.dom r)) (s (EndoRelatedPair.cod r))).

  Example relation_elimination (z : FrEqGrpdRel@{h o a} A R) : P z.
  Proof. Fail destruct z. elim z. exact s. exact d. Defined.
  Example relation_rule :
    relation_elimination = FrEqGrpdRel_rect@{h o a m k} P s d := refl _.
  Example relation_point (x : A) : FrEqGrpdRel_compt0 P s d x = refl (s x) := refl _.
  Example relation_edge (r : EndoRelatedPair@{h h} R) :
    apd (FrEqGrpdRel_rect P s d) (FrEqGrpdRel.mor r) = d r := FrEqGrpdRel_compt1 P s d r.

  Context (B : Type@{m}) (f : A → B)
    (c : ∏ r : EndoRelatedPair@{h h} R, f (EndoRelatedPair.dom r) = f (EndoRelatedPair.cod r)).
  Example relation_rec_point (x : A) :
    @FrEqGrpdRel_comp0 A R B f c x = refl (f x) := refl _.
  Example relation_rec_edge (r : EndoRelatedPair@{h h} R) :
    ap (@FrEqGrpdRel_rec@{h o a m k} A R B f c) (FrEqGrpdRel.mor r) = c r :=
    @FrEqGrpdRel_comp1 A R B f c r.
End RelationPresentation.
