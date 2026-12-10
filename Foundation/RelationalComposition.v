From HoTTM.Foundation Require Export Quotient.

Definition PropRelation (A B : Type) := A → B → hProp.
Definition exists_merely {A : Type} (P : A → Type) : hProp := merely (∑ a, P a).
Definition rel_comp {A B C : Type} (R : PropRelation A B) (S : PropRelation B C) : PropRelation A C :=
  λ a c ↦ exists_merely (λ b ↦ R a b × S b c).
Definition rel_comp_intro {A B C : Type} {R : PropRelation A B} {S : PropRelation B C}
  {a b c} (r : R a b) (s : S b c) : rel_comp R S a c :=
  ptr (@Sig.pair _ (λ b ↦ R a b × S b c) b (r,s)).
Definition rel_comp_rec {A B C : Type} {R : PropRelation A B} {S : PropRelation B C} {a c}
  (P : hProp) (f : ∏ b, R a b → S b c → P) : rel_comp R S a c → P :=
  PropTrunc_rec (isprop P) (λ x ↦ f x.1 x.2.1 x.2.2).
Definition rel_comp_assoc {A B C D} (R : PropRelation A B) (S : PropRelation B C)
  (T : PropRelation C D) a d : rel_comp (rel_comp R S) T a d ↔ rel_comp R (rel_comp S T) a d.
Proof.
  refine '(_, _).
  - apply rel_comp_rec. intros c rs t.
    refine '(rel_comp_rec _ _ rs).
    intros b r s. exact (rel_comp_intro r (rel_comp_intro s t)).
  - change (rel_comp R (rel_comp S T) a d → rel_comp (rel_comp R S) T a d).
    apply rel_comp_rec. intros b r st.
    refine '(rel_comp_rec _ _ st).
    intros c s t. exact (rel_comp_intro (rel_comp_intro r s) t).
Defined.

Definition image_pred {A B : Type} (f : A → B) (b : B) : hProp := merely (Fiber.Fiber f b).
Definition image {A B : Type} (f : A → B) := ∑ b : B, image_pred f b.
Definition corestrict_image {A B : Type} (f : A → B) (a : A) : image f :=
  (f a,ptr {| Fiber.pt := a; Fiber.eq := refl _ |}).
Definition surjective {A B : Type} (f : A → B) := ∏ b, image_pred f b.
Definition image_factor {A B : Type} (f : A → B) (a : A) : (corestrict_image f a).1 = f a := refl _.
Definition corestrict_surjective {A B : Type} (f : A → B) : surjective (corestrict_image f).
Proof.
  intros [b e]. refine '(PropTrunc_rec PropTrunc_isprop _ e).
  intro witness. elim witness. intros a p.
  apply ptr. refine '{| Fiber.pt := a; Fiber.eq := _ |}.
  apply (eqvInv (equiv_sig_eq _ _)).
  exact (@Sig.pair _ _ p (PropTrunc_isprop _ _)).
Defined.

Definition quotient_surjective {A} (R : A → A → Type) : surjective (@quot A R) :=
  quotient_ind_prop (image_pred (@quot A R))
    (λ a ↦ ptr {| Fiber.pt := a; Fiber.eq := refl _ |}).

Definition quotient_effective {A : Type} (R : PropRelation A A)
  (e : Equivalence (λ x y ↦ hprop (R x y))) (a b : A) :
  (@quot A (λ x y ↦ hprop (R x y)) a = quot b) ↔ R a b.
Proof.
  pose (r := reflexivity (eqv_refl e)).
  pose (s := symmetricity (eqv_sym e)).
  pose (t := transitivity (eqv_trans e)).
  pose (lift := @FreeEqGrpdRel_rec A (λ x y ↦ hprop (R x y)) hProp (R a)
    (λ w ↦ let x := rel.dom w in let y := rel.cod w in let l := rel.witness w in
      hprop_ext (R a x) (R a y) (λ m ↦ t a x y m l, λ m ↦ t a y x m (s x y l)))).
  refine '(_, λ l ↦ quotient_eq_cocone l).
  intro p. refine '(PropTrunc_rec (isprop (R a b)) _ (SetTrunc_path _ _ _ p)).
  intro q. exact (transport (λ z ↦ hprop (lift z)) q (r a)).
Defined.

Definition quotient_binary_operation {A : Type} {R : A → A → Type} (f : A → A → A)
  (l : ∏ a a', R a a' → ∏ b, R (f a b) (f a' b))
  (r : ∏ a b b', R b b' → R (f a b) (f a b')) : SetQuotient R → SetQuotient R → SetQuotient R :=
  quotient_descend2 (quotient_isSet R) (λ a b ↦ quot (f a b))
    (λ a a' p b ↦ quotient_eq_cocone (l a a' p b)) (λ a b b' p ↦ quotient_eq_cocone (r a b b' p)).

Definition quotient_path_equiv {A : Type} (R : PropRelation A A)
  (e : Equivalence (λ x y ↦ hprop (R x y))) (a b : A) :
  hprop (R a b) ≃ (@quot A (λ x y ↦ hprop (R x y)) a = quot b) :=
  equiv_inverse (iff_hprop_eq_equiv (Build_hProp _ (quotient_isSet _ _ _)) (R a b) (quotient_effective R e a b)).

Section QuotientKernel.
  Context {A B : Type} (hB : isSet B) (f : A → B) (R : A → A → Type)
    (sound : ∏ a b, R a b → f a = f b)
    (complete : ∏ a b, f a = f b → R a b).

  Definition quotient_factor_map : SetQuotient R → B := SetQuotient_rec R B hB f sound.
  Definition quotient_factor_point (a : A) : quotient_factor_map (quot a) = f a := refl _.

  Definition quotient_factor_injective : ∏ x y, quotient_factor_map x = quotient_factor_map y → x = y.
  Proof.
    refine '(quotient_ind_prop2 (λ x y ↦ Build_hProp (quotient_factor_map x = quotient_factor_map y → x=y)
      (λ k l ↦ funext_equiv _ _ (λ p ↦ quotient_isSet R x y (k p) (l p)))) _).
    exact (λ a b p ↦ quotient_eq_cocone (complete a b p)).
  Defined.

  Definition quotient_factor_embedding (b : B) (s t : Fiber.Fiber quotient_factor_map b) : s=t.
  Proof.
    apply (eqvInv (Fiber.equiv_path s t)).
    refine '(@Sig.pair _ _ (quotient_factor_injective (Fiber.pt s) (Fiber.pt t) (Fiber.eq s · (Fiber.eq t)⁻¹)%_eq) _).
    apply hB.
  Defined.
End QuotientKernel.
