From HoTTM Require Import Foundation.

(* The one-step witnesses stay in the carrier universe of the approximation. *)
Definition prop_truncation_levels@{u i | u < i} := @prop_trunc_is_prop@{u u u u u i}.

(* A small carrier can be reflected in a strictly larger universe. *)
Definition prop_rec_above@{a b t | a < t, b <= t}
  {A : Type@{a}} {B : Type@{b}} (p : is_prop B) (f : A → B) :
  PropTrunc@{t t t t t t} A → B := PropTrunc_rec p f.
Definition merely_above@{i j k | i < j, j < k} (A : Type@{i}) : HProp@{j} := merely@{i j j k} A.
Definition merely_below@{i j k | i < j, j < k} (A : Type@{i}) : HProp@{j} :=
  merely@{i i j k} A.
Fail Definition collapse_truncation@{i h + | 0 < i, i < h +}
  (A : Type@{0}) (P : A → Type@{0}) :
  exists_merely@{0 0 0 i h} P = exists_merely@{0 0 i i h} P := refl _.
Definition set_rec_above@{a b t i j | a < t, b <= t, t < i, i < j}
  {A : Type@{a}} {B : Type@{b}} (s : is_set B) (f : A → B) :
  SetTrunc@{t t t t i j} A → B :=
  (* The type determines the truncation itself. Supply the internal upper
     bounds so the closed client accepts no hidden resizing hypothesis. *)
  SetTrunc_rec@{_ _ _ _ _ _  t t t t t t t t t t t t  i i i i} s f.
Definition truncation_ump_above@{a b t h | a < t, b <= t, t < h} :=
  @PropTrunc_ump@{a b t t t t t t t t h}.

Section Squares.
  Context {A : Type} (B : A → Type) (f : ∏ a, B a) {a a0 : A} (p : a = a0).
  Definition section_lift : Sig.lift B p (f a) (f a0) := apd f p.
  Definition section_square := DependentEqualitySquare.horizontal_id section_lift.
  Definition reflexive_cube := EqualityCube.left_right_id (EqualitySquare.horizontal_id p).
  Definition box_can_be_filled := EqualityCube.fill_left (@refl_sq A a) refl_sq refl_sq refl_sq refl_sq.
End Squares.

Section Relations.
  Context {A B C : Type} (R : PropRelation A B) (S : PropRelation B C).
  Definition composite_is_prop a c : is_prop (rel_comp R S a c) := HProp.witness _.
  Definition compose_at {a b c} (r : R a b) (s : S b c) : rel_comp R S a c :=
    rel_comp_intro r s.
  Definition compose_into_prop a c (P : HProp) (f : ∏ b, R a b → S b c → P) :
    rel_comp R S a c → P := rel_comp_rec P f.
End Relations.

Section Density.
  Context {A : Type} (R : EndoRelation A).

  Example mere_density_condition :
    MerelyDenseRelation.pred R = (∏ x z, R x z → PropTrunc (∑ y, R x y × R y z)) := refl _.
  Example chosen_midpoint_computes (d : DenseRelation.pred R) x z (r : R x z) :
    density_implies_mere_density R d x z r = ptr (d x z r) := refl _.
  Example midpoint_choices_agree (d e : DenseRelation.pred R) :
    density_implies_mere_density R d = density_implies_mere_density R e :=
    mere_density_is_prop R _ _.
End Density.

Section QuotientProjection.
  Context (A B : Type) (setA : is_set A).
  Definition same_first (x y : A × B) := x.1 = y.1.
  Local Notation Q := (SetQuotient same_first).
  Definition project : Q → A := Quotient.rec same_first A setA Sig.pr1 (λ _ _ p ↦ p).
  Example project_point (p : A × B) : project (quot p) = p.1 := refl _.
  Example project_path (p q : A × B) (r : same_first p q) : ap project (Quotient.cocone r) = r :=
    Quotient.rec_beta_cocone same_first A setA Sig.pr1 (λ _ _ t ↦ t) p q r.
  Context (op : A → A → A).
  Definition descend : Q → Q → A := quotient_descend2 setA (λ p q ↦ op p.1 q.1)
    (λ p p' e q ↦ ap (λ a ↦ op a q.1) e) (λ p q q' e ↦ ap (op p.1) e).
  Example descend_points (p q : A × B) : descend (quot p) (quot q) = op p.1 q.1 := refl _.
  Definition every_class_has_a_representative : surjective (@quot _ same_first) := quotient_surjective _.
End QuotientProjection.

Inductive ParallelArcs (A : Type) :=
  | start : ParallelArcs A
  | finish : ParallelArcs A;
  arc : A → start = finish :> ParallelArcs A.
Section Curves.
  Context (A B : Type) (b c : B) (d : A → b=c).
  Definition curve : ParallelArcs A → B := ParallelArcs_rec B b c d.
  Example start_computes : curve start = b := refl _.
  Example curve_on_arc (a : A) : ap curve (arc a) = d a := ParallelArcs_rec_beta_arc _ _ _ d a.
End Curves.

Definition small_prop_trunc@{u |} (A : Type@{u}) : Type@{u} := PropTrunc@{u u u u u u} A.
Definition small_set_trunc@{u i j | u < i, i < j} (A : Type@{u}) : Type@{u} := SetTrunc@{u u u u i j} A.
Definition small_quotient@{u i j | u < i, i < j} {A : Type@{u}} (R : EndoRelation@{u u} A) : Type@{u} :=
  SetQuotient@{u u u u u i j u} R.
Example prop_trunc_rect_beta {A} (P : PropTrunc A → Type)
  (h : ∏ z, is_prop (P z)) (f : ∏ a, P (ptr a)) (a : A) :
  PropTrunc_rect P h f (ptr a) = f a := refl _.
Definition prop_trunc_judgmental {A B} (h : is_prop B) (f : A → B) (x : A) :
  PropTrunc_rec h f (ptr x) = f x := refl _.
Definition set_trunc_judgmental {A B} (h : is_set B) (f : A → B) (x : A) :
  SetTrunc_rec h f (str x) = f x := refl _.
Example set_trunc_path_at_reflexivity (A : Type) (a : A) :
  mere_eq_of_set_trunc_eq A a a (refl (str a)) = ptr (refl a) := refl _.

Section QuotientEffectiveness.
  Context {A : Type} (R : PropRelation A A)
    (e : EquivalenceRelation.relation_pred (λ x y ↦ HProp.carrier (R x y))).
  Example effective_at_reflexivity (a : A) :
    (quotient_effective R e a a).1 (refl (quot a)) =
    e.1 a := refl _.
  Example effective_on_relation (a b : A) (r : R a b) :
    (quotient_effective R e a b).2 r = Quotient.cocone r := refl _.
End QuotientEffectiveness.

Section DependentQuotientOperation.
  Context {A : Type} {R : EndoRelation A} (T : SetQuotient R → SetQuotient R → Type)
    (h : ∏ x y, is_set (T x y)) (f : ∏ a b, T (quot a) (quot b))
    (l : ∏ a c b (r : R a c), Sig.lift (λ x ↦ T x (quot b)) (Quotient.cocone r) (f a b) (f c b))
    (k : ∏ a b c (r : R b c), Sig.lift (T (quot a)) (Quotient.cocone r) (f a b) (f a c)).
  Example dependent_descent_computes a b : Quotient.rect2 R T h f l k (quot a) (quot b) = f a b := refl _.
End DependentQuotientOperation.

Section KernelImage.
  Context {A B : Type} (h : is_set B) (f : A → B).
  Local Definition kernel (x y : A) := f x=f y.
  Example projected_kernel_class (a : A) :
    quotient_factor_map h f kernel (λ x y ↦ id (f x=f y)) (quot a) = f a := refl _.
  Example kernel_projection_embeds (b : B) :
    is_prop (Fiber.Fiber (quotient_factor_map h f kernel (λ x y ↦ id (f x=f y))) b) :=
    quotient_factor_embedding h f kernel (λ x y ↦ id (f x=f y)) (λ x y ↦ id (f x=f y)) b.
End KernelImage.
