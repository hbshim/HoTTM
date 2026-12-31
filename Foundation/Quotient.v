From HoTTM.Foundation Require Export Truncation.

Section Quotient.
  Context {A : Type} (R : EndoRelation A).
  Local Notation G := (FreeEqualityGroupoidRel A R).
  Definition SetQuotient : Type := SetTrunc G.
  Definition quot (a : A) : SetQuotient := str (@FreeEqualityGroupoidRel.obj A R a).
  (* The leg quot and its compatibility on each relation witness form
     the canonical cocone for maps into sets. *)
  Definition cocone {a b : A} (r : EndoRelatedPair.pred R a b) : quot a = quot b :=
    ap (@str G) (FreeEqualityGroupoidRel.mor (@EndoRelatedPair.literal _ R {| dom := a; cod := b; witness := r |})).
  Definition quotient_is_set : is_set SetQuotient := set_trunc_is_set.

  Section Elimination.
    Context (P : SetQuotient → Type) (hP : ∏ z, is_set (P z))
      (f : ∏ a, P (quot a))
      (respect : ∏ a b (r : R a b), Sig.lift P (cocone r) (f a) (f b)).
    (* The candidate and its representatives may be formed in one common
       upper universe j, with h strictly above it. The motive, quotient
       and existing strict tower are inferred independently. *)
    Definition rect@{j h +} : ∏ z, P z.
    Proof.
      refine '(SetTrunc_rect@{_ _ _ _ _ _
        j j j j j j j j j j j j _ h h h} P hP (@FreeEqualityGroupoidRel_rect A R (λ x ↦ P (str x)) f _)).
      intro edge. elim edge. intros a b r.
      pose (p := FreeEqualityGroupoidRel.mor (@EndoRelatedPair.literal _ R {| dom := a; cod := b; witness := r |})).
      exact (Equiv.inverse (lift_reindex_equiv (@str G) P p) (respect a b r)).
    Defined.
    Definition rect_beta_quot a : rect (quot a) = f a := refl _.
    Definition rect_beta_cocone a b (r : R a b) :
      apd rect (cocone r) = respect a b r := hP _ _ _ _ _.
  End Elimination.
  Definition rec (B : Type) (hB : is_set B) (f : A → B)
    (respect : ∏ a b, R a b → f a = f b) : SetQuotient → B :=
    rect (λ _ ↦ B) (λ _ ↦ hB) f
      (λ a b r ↦ (transportconst (cocone r) (f a) · respect a b r)%_eq).
  Definition rec_beta_cocone (B : Type) (hB : is_set B) (f : A → B)
    (respect : ∏ a b, R a b → f a = f b) a b (r : R a b) :
    ap (rec B hB f respect) (cocone r) = respect a b r := hB _ _ _ _.
End Quotient.
Arguments quot {A R} a.
Arguments cocone {A R a b} r.

Definition prop_is_set {A : Type} (h : is_prop A) : is_set A :=
  λ x y ↦ HProp.witness (contractible_type_prop (@equality_in_contractible_type (ContractibleType.literal {| carrier := A; center := x; contraction := (h x) |}) x y)).

Definition forall_is_set {A : Type} {B : A → Type}
  (h : ∏ x, is_set (B x)) : is_set (∏ x, B x).
Proof.
  intros f g p q. apply (equiv_injective (Equivalence.happly_equivalence f g)).
  rewrite <- (funext (happly p) (happly q)). intro x. apply h.
Defined.

Definition quotient_ind_prop {A} {R : EndoRelation A} (P : SetQuotient R → HProp)
  (k : ∏ a, P (quot a)) : ∏ z, P z :=
  rect R (λ z ↦ P z) (λ z ↦ prop_is_set (HProp.witness (P z))) k (λ a b r ↦ HProp.witness (P _) _ _).

(* A binary map respecting the relation in each argument descends to the
   quotient. Its value on two representatives computes judgmentally. *)
Definition quotient_descend2 {A B : Type} {R : EndoRelation A} (hB : is_set B) (f : A → A → B)
  (left : ∏ a a', R a a' → ∏ b, f a b = f a' b)
  (right : ∏ a b b', R b b' → f a b = f a b') : SetQuotient R → SetQuotient R → B.
Proof.
  pose (row := λ a ↦ rec R B hB (f a) (right a)).
  refine '(rec R _ (forall_is_set (λ _ ↦ hB)) row _).
  intros a b r. refine '(funext_equiv _ _ _). intro z.
  refine '(quotient_ind_prop (λ t ↦ HProp.literal {| carrier := row a t = row b t; witness := hB _ _ |}) _ z).
  exact (left a b r).
Defined.

(** @math [1.2.40] Maps out of a set quotient into a set. Respect the generating relation. *)
Definition maps_equiv {A B : Type} {R : EndoRelation A} (h : is_set B) :
  (SetQuotient R → B) ≃ (∑ f : A → B, ∏ a b, R a b → f a = f b).
Proof.
  equiv_from_qinv.
  refine 'QuasiInvertibleMap.literal {| map := λ g ↦ @Sig.pair _ (λ f : A → B ↦ ∏ a b, R a b → f a=f b)
      (λ a ↦ g (quot a)) (λ a b r ↦ ap g (cocone r));
    inverse := λ s ↦ rec R B h s.1 s.2;
    unit := _; counit := _ |}.
  - intro g. refine '(funext_equiv _ _ _). intro z.
    refine '(quotient_ind_prop (λ t ↦ HProp.literal {| carrier := g t = rec R B h
      (λ a ↦ g (quot a)) (λ a b r ↦ ap g (cocone r)) t; witness := h _ _ |}) (λ _ ↦ refl _) z).
  - intros [f d]. apply (Equiv.inverse (sigma_eq_equiv _ _)).
    refine '(@Sig.pair _ _ (refl _) _).
    refine '(funext_equiv _ _ _). intro a.
    refine '(funext_equiv _ _ _). intro b.
    refine '(funext_equiv _ _ _). intro r.
    exact (h (f a) (f b) _ (d a b r)).
Defined.

Definition quotient_ind_prop2 {A : Type} {R : EndoRelation A}
  (P : SetQuotient R → SetQuotient R → HProp) (d : ∏ a b, P (quot a) (quot b)) :
  ∏ x y, P x y :=
  λ x y ↦ quotient_ind_prop (P x) (λ b ↦ quotient_ind_prop (λ z ↦ P z (quot b)) (λ a ↦ d a b) x) y.
Definition quotient_ind_prop3 {A : Type} {R : EndoRelation A}
  (P : SetQuotient R → SetQuotient R → SetQuotient R → HProp)
  (d : ∏ a b c, P (quot a) (quot b) (quot c)) : ∏ x y z, P x y z :=
  λ x y z ↦ quotient_ind_prop (P x y)
    (λ c ↦ quotient_ind_prop2 (λ u v ↦ P u v (quot c)) (λ a b ↦ d a b c) x y) z.
Definition rect2 {A : Type} (R : EndoRelation A)
  (P : SetQuotient R → SetQuotient R → Type) (h : ∏ x y, is_set (P x y))
  (d : ∏ a b, P (quot a) (quot b))
  (l : ∏ a a' b (r : R a a'), Sig.lift (λ x ↦ P x (quot b)) (cocone r) (d a b) (d a' b))
  (k : ∏ a b b' (r : R b b'), Sig.lift (P (quot a)) (cocone r) (d a b) (d a b')) :
  ∏ x y, P x y.
Proof.
  pose (row := λ b ↦ rect R (λ x ↦ P x (quot b)) (λ x ↦ h x _) (λ a ↦ d a b)
    (λ a a' r ↦ l a a' b r)).
  intro x. refine '(rect R (P x) (h x) (λ b ↦ row b x) _).
  intros b c r. revert x. refine '(quotient_ind_prop
    (λ z ↦ HProp.literal {| carrier := Sig.lift (P z) (cocone r) (row b z) (row c z); witness := h z _ _ _ |}) _).
  exact (λ a ↦ k a b c r).
Defined.
Definition quotient_map {A B : Type} (R : EndoRelation A) (S : EndoRelation B)
  (f : A → B) (h : ∏ a b, R a b → S (f a) (f b)) : SetQuotient R → SetQuotient S :=
  rec R _ (quotient_is_set S) (λ x ↦ quot (f x)) (λ a b r ↦ cocone (h a b r)).
Definition quotient_map_id {A : Type} (R : EndoRelation A) :
  quotient_map R R (id A) (λ a b ↦ id (R a b)) ∼ id (SetQuotient R) :=
  quotient_ind_prop (λ z ↦ HProp.literal {| carrier := _ = z; witness := quotient_is_set R _ _ |}) (λ _ ↦ refl _).
Definition quotient_map_compose {A B C} (R : EndoRelation A) (S : EndoRelation B) (T : EndoRelation C)
  (f : A → B) (d : ∏ x y, R x y → S (f x) (f y))
  (g : B → C) (e : ∏ x y, S x y → T (g x) (g y)) :
  quotient_map R T (g ∘ f) (λ x y ↦ e _ _ ∘ d x y) ∼ quotient_map S T g e ∘ quotient_map R S f d.
Proof. refine '(quotient_ind_prop (λ z ↦ HProp.literal {| carrier := _ = _; witness := quotient_is_set T _ _ |}) (λ _ ↦ refl _)). Defined.

Definition quotient_equiv {A B} (R : EndoRelation A) (S : EndoRelation B) (e : A ≃ B)
  (d : ∏ a b, R a b ↔ S (e a) (e b)) : SetQuotient R ≃ SetQuotient S.
Proof.
  assert (back : ∏ x y : B, S x y → R (Equiv.inverse e x) (Equiv.inverse e y)).
  { intros x y r.
    pose (at_source := transport (λ u ↦ S u y) (Equiv.counit e x)⁻¹%_eq r).
    pose (at_target := transport (λ v ↦ S (e (Equiv.inverse e x)) v) (Equiv.counit e y)⁻¹%_eq at_source).
    exact ((d (Equiv.inverse e x) (Equiv.inverse e y)).2 at_target). }
  equiv_from_qinv. refine 'QuasiInvertibleMap.literal {| map := quotient_map R S (Equiv.map e) (λ a b ↦ (d a b).1);
    inverse := quotient_map S R (Equiv.inverse e) back; unit := _; counit := _ |}.
  - refine '(quotient_ind_prop (λ z ↦ HProp.literal {| carrier := _=_; witness := quotient_is_set R _ _ |}) _).
    exact (λ a ↦ ap (@quot A R) (Equiv.unit e a)).
  - refine '(quotient_ind_prop (λ z ↦ HProp.literal {| carrier := _=_; witness := quotient_is_set S _ _ |}) _).
    exact (λ b ↦ ap (@quot B S) (Equiv.counit e b)).
Defined.
