From HoTTM.Foundation Require Export Truncation.

Section Quotient.
  Universes u v h.
  Constraint u <= h, v <= h.
  Context {A : Type@{u}} (R : A → A → Type@{v}).
  Local Notation G := (FreeEqGrpdRel@{h u v} A R).
  Definition SetQuotient : Type@{h} := SetTrunc@{h _ _} G.
  Definition quot (a : A) : SetQuotient := str (@FreeEqGrpdRel.obj A R a).
  (* The set reflection takes each generating relation witness to the
     compatibility equality of the quotient map. Its targets are sets. *)
  Definition quotient_eq_cocone {a b : A} (r : R a b) : quot a = quot b :=
    ap (@str G) (FreeEqGrpdRel.mor (rel.make A R a b r)).
  Definition quotient_isSet : isSet SetQuotient := SetTrunc_isSet.

  Section Elimination.
    Context (P : SetQuotient → Type) (hP : ∏ z, isSet (P z))
      (f : ∏ a, P (quot a))
      (respect : ∏ a b (r : R a b), Sig.lift P (quotient_eq_cocone r) (f a) (f b)).
    Definition SetQuotient_rect : ∏ z, P z.
    Proof.
      refine '(SetTrunc_rect P hP (@FreeEqGrpdRel_rect A R (λ x ↦ P (str x)) f _)).
      intro edge. elim edge. intros a b r.
      pose (p := FreeEqGrpdRel.mor (rel.make A R a b r)).
      exact (eqvInv (lift_reindex_equiv (@str G) P p) (respect a b r)).
    Defined.
    Definition SetQuotient_rect_beta a : SetQuotient_rect (quot a) = f a := refl _.
    Definition SetQuotient_rect_beta_eq_cocone a b (r : R a b) :
      apd SetQuotient_rect (quotient_eq_cocone r) = respect a b r := hP _ _ _ _ _.
  End Elimination.
  Definition SetQuotient_rec (B : Type) (hB : isSet B) (f : A → B)
    (respect : ∏ a b, R a b → f a = f b) : SetQuotient → B :=
    SetQuotient_rect (λ _ ↦ B) (λ _ ↦ hB) f
      (λ a b r ↦ (transportconst (quotient_eq_cocone r) (f a) · respect a b r)%_eq).
  Definition SetQuotient_rec_beta_eq_cocone (B : Type) (hB : isSet B) (f : A → B)
    (respect : ∏ a b, R a b → f a = f b) a b (r : R a b) :
    ap (SetQuotient_rec B hB f respect) (quotient_eq_cocone r) = respect a b r := hB _ _ _ _.
End Quotient.
Arguments quot {A R} a.
Arguments quotient_eq_cocone {A R a b} r.

Definition prop_is_set {A : Type} (h : hprop_pred A) : isSet A :=
  λ x y ↦ isprop (contr_is_hprop (@eq_in_contr (Build_Contr A x (h x)) x y)).

Definition forall_is_set {A : Type} {B : A → Type} (h : ∏ x, isSet (B x)) : isSet (∏ x, B x).
Proof.
  intros f g p q. apply (equiv_injective (Equivalence.happly_equivalence f g)).
  apply (eqv (funext_equiv _ _)). intro x. apply h.
Defined.

Definition quotient_ind_prop {A} {R : A → A → Type} (P : SetQuotient R → hProp)
  (k : ∏ a, P (quot a)) : ∏ z, P z :=
  SetQuotient_rect R (λ z ↦ P z) (λ z ↦ prop_is_set (isprop (P z))) k (λ a b r ↦ isprop (P _) _ _).

(* A binary map respecting the relation in each argument descends to the
   quotient. Its value on two representatives computes judgmentally. *)
Definition quotient_descend2 {A B : Type} {R : A → A → Type} (hB : isSet B) (f : A → A → B)
  (left : ∏ a a', R a a' → ∏ b, f a b = f a' b)
  (right : ∏ a b b', R b b' → f a b = f a b') : SetQuotient R → SetQuotient R → B.
Proof.
  pose (row := λ a ↦ SetQuotient_rec R B hB (f a) (right a)).
  refine '(SetQuotient_rec R _ (forall_is_set (λ _ ↦ hB)) row _).
  intros a b r. apply (eqv (funext_equiv _ _)). intro z.
  refine '(quotient_ind_prop (λ t ↦ Build_hProp (row a t = row b t) (hB _ _)) _ z).
  exact (left a b r).
Defined.

Definition quotient_ump {A B : Type} {R : A → A → Type} (h : isSet B) :
  (SetQuotient R → B) ≃ (∑ f : A → B, ∏ a b, R a b → f a = f b).
Proof.
  apply qinvmap_to_equiv.
  refine '{| qim_map := λ g ↦ @Sig.pair _ (λ f : A → B ↦ ∏ a b, R a b → f a=f b)
      (λ a ↦ g (quot a)) (λ a b r ↦ ap g (quotient_eq_cocone r));
    qim_inv := λ s ↦ SetQuotient_rec R B h s.1 s.2;
    qim_unit := _; qim_counit := _ |}.
  - intro g. apply (eqv (funext_equiv _ _)). intro z.
    refine '(quotient_ind_prop (λ t ↦ Build_hProp (g t = SetQuotient_rec R B h
      (λ a ↦ g (quot a)) (λ a b r ↦ ap g (quotient_eq_cocone r)) t) (h _ _)) (λ _ ↦ refl _) z).
  - intros [f d]. apply (eqvInv (equiv_sig_eq _ _)).
    refine '(@Sig.pair _ _ (refl _) _).
    apply (eqv (funext_equiv _ _)). intro a.
    apply (eqv (funext_equiv _ _)). intro b.
    apply (eqv (funext_equiv _ _)). intro r.
    exact (h (f a) (f b) _ (d a b r)).
Defined.

Definition quotient_ind_prop2 {A : Type} {R : A → A → Type}
  (P : SetQuotient R → SetQuotient R → hProp) (d : ∏ a b, P (quot a) (quot b)) :
  ∏ x y, P x y :=
  λ x y ↦ quotient_ind_prop (P x) (λ b ↦ quotient_ind_prop (λ z ↦ P z (quot b)) (λ a ↦ d a b) x) y.
Definition quotient_ind_prop3 {A : Type} {R : A → A → Type}
  (P : SetQuotient R → SetQuotient R → SetQuotient R → hProp)
  (d : ∏ a b c, P (quot a) (quot b) (quot c)) : ∏ x y z, P x y z :=
  λ x y z ↦ quotient_ind_prop (P x y)
    (λ c ↦ quotient_ind_prop2 (λ u v ↦ P u v (quot c)) (λ a b ↦ d a b c) x y) z.
Definition SetQuotient_rect2 {A : Type} (R : A → A → Type)
  (P : SetQuotient R → SetQuotient R → Type) (h : ∏ x y, isSet (P x y))
  (d : ∏ a b, P (quot a) (quot b))
  (l : ∏ a a' b (r : R a a'), Sig.lift (λ x ↦ P x (quot b)) (quotient_eq_cocone r) (d a b) (d a' b))
  (k : ∏ a b b' (r : R b b'), Sig.lift (P (quot a)) (quotient_eq_cocone r) (d a b) (d a b')) :
  ∏ x y, P x y.
Proof.
  pose (row := λ b ↦ SetQuotient_rect R (λ x ↦ P x (quot b)) (λ x ↦ h x _) (λ a ↦ d a b)
    (λ a a' r ↦ l a a' b r)).
  intro x. refine '(SetQuotient_rect R (P x) (h x) (λ b ↦ row b x) _).
  intros b c r. revert x. refine '(quotient_ind_prop
    (λ z ↦ Build_hProp (Sig.lift (P z) (quotient_eq_cocone r) (row b z) (row c z)) (h z _ _ _)) _).
  exact (λ a ↦ k a b c r).
Defined.
Definition quotient_map {A B : Type} (R : A → A → Type) (S : B → B → Type)
  (f : A → B) (h : ∏ a b, R a b → S (f a) (f b)) : SetQuotient R → SetQuotient S :=
  SetQuotient_rec R _ (quotient_isSet S) (λ x ↦ quot (f x)) (λ a b r ↦ quotient_eq_cocone (h a b r)).
Definition quotient_map_id {A : Type} (R : A → A → Type) :
  quotient_map R R (id A) (λ a b ↦ id (R a b)) ∼ id (SetQuotient R) :=
  quotient_ind_prop (λ z ↦ Build_hProp (_ = z) (quotient_isSet R _ _)) (λ _ ↦ refl _).
Definition quotient_map_compose {A B C} (R : A → A → Type) (S : B → B → Type) (T : C → C → Type)
  (f : A → B) (d : ∏ x y, R x y → S (f x) (f y))
  (g : B → C) (e : ∏ x y, S x y → T (g x) (g y)) :
  quotient_map R T (g ∘ f) (λ x y ↦ e _ _ ∘ d x y) ∼ quotient_map S T g e ∘ quotient_map R S f d.
Proof. refine '(quotient_ind_prop (λ z ↦ Build_hProp (_ = _) (quotient_isSet T _ _)) (λ _ ↦ refl _)). Defined.

Definition quotient_equiv {A B} (R : A → A → Type) (S : B → B → Type) (e : A ≃ B)
  (d : ∏ a b, R a b ↔ S (e a) (e b)) : SetQuotient R ≃ SetQuotient S.
Proof.
  assert (back : ∏ x y : B, S x y → R (eqvInv e x) (eqvInv e y)).
  { intros x y r.
    pose (at_source := transport (λ u ↦ S u y) (eqvCounit e x)⁻¹%_eq r).
    pose (at_target := transport (λ v ↦ S (e (eqvInv e x)) v) (eqvCounit e y)⁻¹%_eq at_source).
    exact ((d (eqvInv e x) (eqvInv e y)).2 at_target). }
  apply qinvmap_to_equiv. refine '{| qim_map := quotient_map R S (eqv e) (λ a b ↦ (d a b).1);
    qim_inv := quotient_map S R (eqvInv e) back; qim_unit := _; qim_counit := _ |}.
  - refine '(quotient_ind_prop (λ z ↦ Build_hProp (_=_) (quotient_isSet R _ _)) _).
    exact (λ a ↦ ap (@quot A R) (eqvUnit e a)).
  - refine '(quotient_ind_prop (λ z ↦ Build_hProp (_=_) (quotient_isSet S _ _)) _).
    exact (λ b ↦ ap (@quot B S) (eqvCounit e b)).
Defined.
