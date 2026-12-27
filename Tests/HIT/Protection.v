From HoTTM.Foundation Require Import BasicHigherInductiveTypes.

Fail Print Module HoTTM.Foundation.FreeEqualityGroupoid.ConstantFamily.
Fail Check FreeEqualityGroupoid.FreeEqualityGroupoid_ind.
Fail Check FreeEqualityGroupoidRel.FreeEqualityGroupoidRel_ind.

(* Both the primitive and its transparent derived carriers deny direct
   matching. The proposed branches have valid types inside the owner. *)
Fail Definition raw {D : QuiverM} (x : FreeEqualityGroupoid D) : QuiverM.Obj D :=
  match x with FreeEqualityGroupoid.obj v => v end.
Fail Definition raw_short {D : QuiverM} (x : FrEqGrpd D) : QuiverM.Obj D :=
  match x with FrEqGrpd.obj v => v end.
Fail Definition raw_relation {A : Type} (R : EndoRelation A) (x : FrEqGrpdRel A R) : A :=
  match x with FrEqGrpd.obj v => v end.
Fail Definition discriminate_interval (x : Interval) : Two :=
  match x with FreeEqualityGroupoid.obj v =>
    match v with
    | Interval_HIT.hit__obj_i0 => Two.zero
    | Interval_HIT.hit__obj_i1 => Two.one
    end
  end.
Fail Scheme unguarded := Induction for FreeEqualityGroupoid Sort Type.
Fail Check FreeEqualityGroupoid.FreeEqualityGroupoid_case.
Fail Check FreeEqualityGroupoid.FreeEqualityGroupoid_sind.
Fail Definition point_only {D : QuiverM} (g : FreeEqualityGroupoid D) : QuiverM.Obj D :=
  @FreeEqualityGroupoid_rect D (λ _ ↦ QuiverM.Obj D) (λ x ↦ x) g.

Section Interval1758.
  Context (P : Interval → Type) (a : P i0) (b : P i1)
    (s t : transport P seg a = b).
  Fail Definition equal_eliminators : Interval_rect P a b s = Interval_rect P a b t := refl _.
  Fail Definition equal_on_neutral (x : Interval) :
    Interval_rect P a b s x = Interval_rect P a b t x := refl _.
  Definition agree_on_point : Interval_rect P a b s i0 = Interval_rect P a b t i0 := refl _.
End Interval1758.

(* The unit quiver with one generating arrow has the shape of a circle. The two recursors
   have exactly the same data at every object. *)
Module UnitQuiver1758.
  Definition R (_ _ : One) := One.
  Local Notation Q := (FreeEqualityGroupoidRel One R).
  Local Notation i := (@FreeEqualityGroupoidRel.obj One R).
  Definition identity_like : Q → Q :=
    FreeEqualityGroupoidRel_rec Q i (@FreeEqualityGroupoidRel.mor One R).
  Definition constant_mor (r : EndoRelatedPair R) : i (EndoRelatedPair.dom r) = i (EndoRelatedPair.cod r).
  Proof.
    elim r using EndoRelatedPair.EndoRelatedPair_rect. intros x y w.
    (* Generalizing the incident witness in One_rect adds a universe. *)
    destruct x. destruct y. exact (refl _).
  Defined.
  Definition constant_like : Q → Q :=
    FreeEqualityGroupoidRel_rec Q i constant_mor.
  Fail Definition collapsed : identity_like = constant_like := refl _.
  Definition same_on_objects (v : One) : identity_like (i v) = constant_like (i v) := refl _.
End UnitQuiver1758.

Higher Inductive Bouquet :=
  star : Bouquet;
  alpha : star = star :> Bouquet;
  omega : star = star :> Bouquet.
Section BothMethods.
  Context (C : Type) (c : C) (a b a' b' : c = c) (x : Bouquet).
  Fail Definition first_erased : Bouquet_rec C c a b x = Bouquet_rec C c a' b x := refl _.
  Fail Definition last_erased : Bouquet_rec C c a b x = Bouquet_rec C c a b' x := refl _.
  Context (P : Bouquet → Type) (p : P star)
    (da da' : transport P alpha p = p)
    (db db' : transport P omega p = p).
  Fail Definition first_displayed_erased : Bouquet_rect P p da db = Bouquet_rect P p da' db := refl _.
  Fail Definition last_displayed_erased : Bouquet_rect P p da db = Bouquet_rect P p da db' := refl _.
End BothMethods.

(* The dependent object labels and reindexed endpoints reproduce the Wtil
   regression from Coq-HoTT test/bugs/github1758.v. *)
Higher Inductive Wtil (A B : Type) (f g : B → A) (C : A → Type)
  (D : ∀ b : B, C (f b) → C (g b)) :=
  cct : ∀ a : A, C a → Wtil A B f g C D;
  ppt : ∀ b : B, ∀ y : C (f b), cct (f b) y = cct (g b) (D b y) :> Wtil A B f g C D.
Section Wtil1758.
  Context {A B} {f g : B → A} {C : A → Type} {D : ∏ b, C (f b) → C (g b)}
    (Q : Wtil A B f g C D → Type) (c : ∏ a x, Q (cct a x))
    (s t : ∏ b y, transport Q (ppt b y) (c (f b) y) = c (g b) (D b y)).
  Fail Definition erased_reindexed_method : Wtil_rect Q c s = Wtil_rect Q c t := refl _.
  Definition reindexed_point_computes a x : Wtil_rect Q c s (cct a x) = c a x := refl _.
End Wtil1758.
