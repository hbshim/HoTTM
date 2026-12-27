From HoTTM.Foundation Require Import FreeEqualityGroupoid.

(* Both module names keep the constructors qualified. *)
Fail Check obj.
Fail Check mor.

Section Incidence.
  Universes o a h m.
  Constraint o <= h, a <= h.
  Context (D : QuiverM@{o a}).
  Local Notation G := (FreeEqualityGroupoid@{o a h} D).
  Local Notation i := (@FreeEqualityGroupoid.obj@{o a h} D).
  Fail Definition strict_motive (S : G → SProp) := @FreeEqualityGroupoid_rect D S.
  Context (P : G → Type@{m}) (f : ∏ x, P (i x))
    (d : ∏ a, transport P (FreeEqualityGroupoid.mor a) (f (QuiverM.dom a)) = f (QuiverM.cod a)).

  Definition quiver_elim (g : FrEqGrpd@{o a h} D) : P g.
  Proof. elim g. exact f. exact d. Defined.
  Definition quiver_using (g : G) : P g.
  Proof. elim g using FreeEqualityGroupoid_rect. exact f. exact d. Defined.
  Example quiver_methods : quiver_elim = FreeEqualityGroupoid_rect P f d := refl _.
  Example quiver_explicit : quiver_using = quiver_elim := refl _.
  Example quiver_point x : quiver_elim (i x) = f x := refl _.
  Example quiver_point_rule x : FreeEqualityGroupoid_compt0 P f d x = refl (f x) := refl _.
  Example quiver_path a : apd quiver_elim (FreeEqualityGroupoid.mor a) = d a := FreeEqualityGroupoid_compt1 P f d a.
  Fail Definition quiver_path_by_conversion a : apd quiver_elim (FreeEqualityGroupoid.mor a) = d a := refl _.

  Context (B : Type@{m}) (k : D → B) (w : ∏ a, k (QuiverM.dom a) = k (QuiverM.cod a)).
  Local Notation extend := (FreeEqualityGroupoid_rec (𝒢:=D) B k w).
  Example quiver_rec_point x : extend (i x) = k x := refl _.
  Example quiver_rec_point_rule x : FreeEqualityGroupoid_comp0 (𝒢:=D) B k w x = refl (k x) := refl _.
  Example quiver_rec_path a : ap extend (FreeEqualityGroupoid.mor a) = w a := FreeEqualityGroupoid_comp1 (𝒢:=D) B k w a.
  Fail Definition quiver_rec_path_by_conversion a : ap extend (FreeEqualityGroupoid.mor a) = w a := refl _.

  Goal ∏ g : G, P g.
  Proof.
    intro g. Fail destruct g.
    Fail Std.elim false (constr:(g), Std.NoBindings) None.
    elim g using (FreeEqualityGroupoid_rect P f). exact d.
  Defined.
End Incidence.

Section Witnesses.
  Universes h o a m.
  Constraint o <= h, a <= h.
  Context (A : Type@{o}) (R : EndoRelation@{o a} A).
  Local Notation W := (EndoRelatedPair@{h h} R).
  Local Notation G := (FreeEqualityGroupoidRel@{h o a} A R).
  Local Notation i := (@FreeEqualityGroupoidRel.obj@{h o a} A R).
  Local Notation line := (@FreeEqualityGroupoidRel.mor@{h o a} A R).
  (* The object coercion over the variable A is local to its defining section. *)
  Fail Definition coerce_arbitrary (x : A) : G := x.
  Definition inferred (w : W) : i (EndoRelatedPair.dom w) = i (EndoRelatedPair.cod w) :> G := FreeEqualityGroupoidRel.mor w.
  Context (P : G → Type@{m}) (f : ∏ x, P (i x))
    (d : ∏ w : W, transport P (line w) (f (EndoRelatedPair.dom w)) = f (EndoRelatedPair.cod w)).

  Definition relation_elim (g : G) : P g.
  Proof. elim g. exact f. exact d. Defined.
  Definition relation_using (g : G) : P g.
  Proof. elim g using FreeEqualityGroupoidRel_rect. exact f. exact d. Defined.
  Let LocalCarrier := G.
  Definition relation_local (g : LocalCarrier) : P g.
  Proof. elim g. exact f. exact d. Defined.
  Definition TransparentCarrier := G.
  Definition relation_abbreviation (g : TransparentCarrier) : P g.
  Proof. elim g using FreeEqualityGroupoidRel_rect. exact f. exact d. Defined.
  Example relation_methods : relation_elim = FreeEqualityGroupoidRel_rect P f d := refl _.
  Example relation_explicit : relation_using = relation_elim := refl _.
  Example relation_point x : relation_elim (i x) = f x := refl _.
  Example relation_point_rule x : FreeEqualityGroupoidRel_compt0 P f d x = refl (f x) := refl _.
  Example relation_path w : apd relation_elim (line w) = d w := FreeEqualityGroupoidRel_compt1 P f d w.
  Fail Definition relation_path_by_conversion w : apd relation_elim (line w) = d w := refl _.

  Context (B : Type@{m}) (k : A → B) (c : ∏ w : W, k (EndoRelatedPair.dom w) = k (EndoRelatedPair.cod w)).
  Local Notation extend := (@FreeEqualityGroupoidRel_rec A R B k c).
  Example relation_rec_point x : extend (i x) = k x := refl _.
  Example relation_rec_point_rule x : @FreeEqualityGroupoidRel_comp0 A R B k c x = refl (k x) := refl _.
  Example relation_rec_path w : ap extend (line w) = c w := FreeEqualityGroupoidRel_comp1 B k c w.
  Fail Definition relation_rec_path_by_conversion w : ap extend (line w) = c w := refl _.
  Fail Definition match_on_relation (g : G) : A := match g with FreeEqualityGroupoid.obj x => x end.

  Context (Q : G → Set) (q : ∏ x, Q (i x))
    (u : ∏ w : W, transport Q (line w) (q (EndoRelatedPair.dom w)) = q (EndoRelatedPair.cod w)).
  Definition set_motive (g : G) : Q g.
  Proof. elim g. exact q. exact u. Defined.

  Context (S : G → Prop) (s : ∏ x, S (i x))
    (v : ∏ w : W, transport S (line w) (s (EndoRelatedPair.dom w)) = s (EndoRelatedPair.cod w)).
  Definition prop_motive (g : G) : S g.
  Proof. elim g. exact s. exact v. Defined.
End Witnesses.

(* The usual Rocq eliminator still handles equality, including an explicit scheme. *)
Section OrdinaryElimination.
  Context {A : Type} {x y : A} (p : x = y).
  Goal y = x. Proof. elim p. intro z. exact (refl z). Defined.
  Goal y = x. Proof. elim p using @eq_rect. intro z. exact (refl z). Defined.
End OrdinaryElimination.
