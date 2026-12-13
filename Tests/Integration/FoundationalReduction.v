From HoTTM.Foundation Require Import Equivalence.

(* Compare syntax. A conversion check would also accept the unreduced input. *)
Local Ltac2 expect_unchanged t :=
  Control.assert_true (Constr.equal t (eval simpl in $t));
  Control.assert_true (Constr.equal t (eval cbn in $t)).

Local Definition named_map {A B : Type} (f : A → B) (x : A) := f x.
Local Definition named_refl {A : Type} (x : A) := refl x.

Section Computation.
  Context {A B C : Type} (a b : A) (p : a = b) (f : A → B) (g : B → C).
  Context (P : A → Type) (u : P a) (s : ∑ x, P x) (e : A ≃ B).

  (* Each Succeed tries a tactic on the original goal. The argument-free refl
     tactic checks that the endpoints are syntactically equal. *)
  Example applied_identity : id A a = a.
  Proof.
    Succeed exact (refl a).
    Succeed simpl; refl.
    Succeed cbv beta; refl.
    cbn. refl.
  Qed.

  Example action_on_reflexivity : ap f (refl a) = refl (f a).
  Proof. Succeed simpl; refl. cbn. refl. Qed.

  Example identity_action_on_reflexivity : ap (id A) (refl a) = refl a.
  Proof.
    Succeed exact (refl (refl a)).
    Succeed simpl; refl.
    Succeed cbv; refl.
    Succeed cbn [ap eq_rect]; refl.
    Succeed cbv [ap eq_rect]; refl.
    cbn. refl.
  Qed.

  Example restricted_action : ap (id A) (refl a) = refl a.
  Proof.
    cbn [ap].
    lazy_match! goal with [ |- ap (id _) (refl _) = _ ] => () end.
    cbv [ap].
    lazy_match! goal with [ |- eq_rect _ _ _ _ _ (refl _) = _ ] => () end.
    cbv [eq_rect]. refl.
  Qed.

  Example identity_syntax_in_action : ap (id A) (refl a) = refl a.
  Proof.
    lazy_match! goal with [ |- ap (fun x => x) (refl _) = _ ] => () end.
    cbn. refl.
  Qed.

  Example applied_composition : (g ∘ f) a = g (f a).
  Proof. Succeed simpl; refl. cbn. refl. Qed.
  Example transport_at_reflexivity : transport P (refl a) u = u.
  Proof. Succeed simpl; refl. cbn. refl. Qed.
  Example inverse_at_reflexivity : (refl a)⁻¹%_eq = refl a.
  Proof. Succeed simpl; refl. cbn. refl. Qed.
  Example concat_at_reflexivity : (refl a · refl a)%_eq = refl a.
  Proof. Succeed simpl; refl. cbn. refl. Qed.
  Example concat_at_named_paths : (named_refl a · named_refl a)%_eq = refl a.
  Proof. Succeed simpl; refl. cbn. refl. Qed.
  Example first_projection : (@Sig.pair A P a u).1 = a.
  Proof. Succeed simpl; refl. cbn. refl. Qed.
  Example second_projection : (@Sig.pair A P a u).2 = u.
  Proof. Succeed simpl; refl. cbn. refl. Qed.
  Example identity_equivalence_at_point : (id_equiv A) a = a.
  Proof. Succeed simpl; refl. cbn. refl. Qed.

  Goal a = a.
    expect_unchanged constr:(id A).
    expect_unchanged constr:(g ∘ f).
    expect_unchanged constr:(ap (id A) p).
    expect_unchanged constr:(transport P p u).
    expect_unchanged constr:(p⁻¹%_eq).
    expect_unchanged constr:(@Eq.concat A a a b (refl a)).
    expect_unchanged constr:((refl a · p)%_eq).
    expect_unchanged constr:((p · refl b)%_eq).
    expect_unchanged constr:(s.1).
    expect_unchanged constr:(s.2).
    expect_unchanged constr:(refl (named_map f a)).
    expect_unchanged constr:(id_equiv A).
    expect_unchanged constr:(Equiv.map e a).
    expect_unchanged constr:(transport (fun X : Type => X) (ua e) a).
    refl.
  Qed.

  Fail Definition left_unit_by_conversion : (refl a · p)%_eq = p := refl p.
  Fail Definition right_unit_by_conversion : (p · refl b)%_eq = p := refl p.
  Fail Definition open_action_by_conversion : ap (id A) p = p := refl p.
  Fail Definition univalence_by_conversion :
    transport (fun X : Type => X) (ua e) a = e a := refl (e a).
End Computation.

Section LiftReduction.
  Context {A : Type} {P : A → Type} {x y : A} (p : x = y) (u v : P x) (d : u = v).
  Local Notation compose := (Sig.lift_concat (B:=P) (base_eq:=refl x) (base_eq0:=refl x)).
  Example closed_lifts : compose (refl u) (refl u) = refl u.
  Proof. Succeed simpl; refl. cbn. refl. Qed.

  Goal u = u.
    expect_unchanged constr:(compose (refl u) d).
    expect_unchanged constr:(compose d (refl v)).
    expect_unchanged constr:(Sig.lift_concat (B:=P) (base_eq:=p) (base_eq0:=refl y)
      (refl (transport P p u)) (refl (transport P p u))).
    exact (refl u).
  Qed.
End LiftReduction.

Definition identity_level@{i |} (A : Type@{i}) := id A.
Definition composition_levels@{i j k |} {A : Type@{i}} {B : Type@{j}} {C : Type@{k}}
  (f : A → B) (g : B → C) := g ∘ f.
Definition action_level@{i |} := @ap@{i}.
Definition concat_level@{i |} := @Eq.concat@{i}.
