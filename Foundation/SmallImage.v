From HoTTM.Foundation Require Export PropositionalTruncation.
Local Notation N := Nat.
Local Notation S := Nat.succ.
Local Notation O := Nat.zero.

(* A locally small presentation is enough here. The carrier of the ambient
   family Y may lie above the universe of A. All labels in the successive
   quivers live in the universe of A. *)
Section SmallImage.
  Context {A : Type} {Y : Type} (f : A → Y)
    (code : Y → Y → Type) (realize : ∏ x y, code x y → x = y).
  Local Definition diagram_next (d : ∑ X : Type, X → Y) : ∑ X : Type, X → Y :=
    @Sig.pair _ (λ X : Type ↦ X → Y)
      (FreeEqualityGroupoidRel _ (λ x y : d.1 ↦ code (d.2 x) (d.2 y)))
      (FreeEqualityGroupoidRel_rec Y d.2 (λ r ↦ realize (d.2 (EndoRelatedPair.dom r)) (d.2 (EndoRelatedPair.cod r)) (EndoRelatedPair.witness r))).
  Local Fixpoint diagram (n : N) : ∑ X : Type, X → Y :=
    match n with Nat.zero => (A,f) | Nat.succ k => diagram_next (diagram k) end.
  Local Notation X := (λ n ↦ (diagram n).1).
  Local Notation F := (λ n ↦ (diagram n).2).
  Local Definition step n : X n → X (S n) :=
    @FreeEqualityGroupoidRel.obj _ (λ x y : X n ↦ code (F n x) (F n y)).
  Definition small_image : Type := TypeSequence.colimit X step.
  Definition image_point (a : A) : small_image := TypeSequence.incl O a.
  Definition classify : small_image → Y :=
    @TypeSequence.rec X step Y F (λ n x ↦ refl (F n x)).
  (* Realize a code between two representatives at the next stage, then
     use the cocone equalities to return to their original images. *)
  Definition image_eq_of_code {a b : A} (r : code (f a) (f b)) : image_point a = image_point b :=
    (TypeSequence.cocone O a · ap (@TypeSequence.incl X step (S O)) (FreeEqualityGroupoidRel.mor (@EndoRelatedPair.literal _ (λ x y ↦ code (f x) (f y))
      {| dom := a;
         cod := b;
         witness := r |})) · (TypeSequence.cocone O b)⁻¹)%_eq.

  Section PropElimination.
    Context (P : small_image → Type) (h : ∏ z (x y : P z), x = y)
      (k : ∏ a, P (image_point a)).
    Local Fixpoint extend n : ∏ x : X n, P (TypeSequence.incl n x) :=
      match n return ∏ x : X n, P (TypeSequence.incl n x) with
      | Nat.zero => k
      | Nat.succ m => FreeEqualityGroupoidRel_rect (λ z ↦ P (TypeSequence.incl (S m) z))
        (λ x ↦ transport P (TypeSequence.cocone m x) (extend m x)) (λ _ ↦ h _ _ _)
      end.
    Definition image_rect_prop : ∏ z, P z := TypeSequence.rect P extend (λ _ _ ↦ h _ _ _).
  End PropElimination.

  Context (crefl : ∏ y, code y y) (csym : ∏ x y, code x y → code y x)
    (ctrans : ∏ x y z, code x y → code y z → code x z)
    (cprop : ∏ x y (r s : code x y), r = s).

  Section Representative.
    Context (a : A).
    Let D (z : small_image) := code (f a) (classify z).
    Local Notation T := (∑ z, D z).
    Local Notation V := (TypeSequence.total_stage step D).
    Local Notation t := (TypeSequence.total_f step D).
    Local Notation i := (TypeSequence.total_incl step D).
    Local Notation g := (TypeSequence.total_cocone step D).
    Local Fixpoint center n : V n :=
      match n with Nat.zero => (a,crefl (f a)) | Nat.succ k => t k (center k) end.
    Local Definition null n (v : V n) : t n v = center (S n).
    Proof.
      apply (Equiv.inverse (sigma_eq_equiv _ _)).
      pose (to_center := ctrans _ _ _ (csym _ _ v.2) (center n).2).
      pose (edge := @EndoRelatedPair.literal _ (λ x y ↦ code (F n x) (F n y))
        {| dom := v.1;
           cod := (center n).1;
           witness := to_center |}).
      refine '(@Sig.pair _ _ (FreeEqualityGroupoidRel.mor edge) _).
      apply cprop.
    Defined.
    Definition code_total_contr : is_contractible T.
    Proof.
      refine '(@Sig.pair _ (λ c ↦ ∏ z, c = z) (i O (center O)) (λ z ↦
        (TypeSequence.total_rect step D (λ z ↦ z = i O (center O)) (TypeSequence.stage_contraction t i g center null) _ z)⁻¹%_eq)).
      exact (λ n v ↦ TypeSequence.lift_eq_to_center (g n v) (TypeSequence.stage_contraction_natural t i g center null n v)).
    Defined.
    Local Definition root : T := (image_point a,crefl (f a)).
    Local Definition decode {z} (d : D z) : image_point a = z :=
      ap (@Sig.pr1 _ D) ((code_total_contr.2 root)⁻¹ · code_total_contr.2 (z,d))%_eq.
    Local Definition decode_refl : decode (z:=image_point a) (crefl (f a)) = refl _ :=
      ap (ap (@Sig.pr1 _ D)) (Eq.linv (code_total_contr.2 root)).
    Local Definition decode_encode z (p : image_point a = z) :
      decode (transport D p (crefl (f a))) = p :=
      eq_dom_rect (image_point a) (λ z p ↦ decode (transport D p (crefl (f a))) = p)
        decode_refl z p.
    Definition equality_from_point_is_prop z (p q : image_point a = z) : p = q :=
      ((decode_encode z p)⁻¹ · ap decode (cprop _ _ _ _) · decode_encode z q)%_eq.
  End Representative.

  Definition image_is_set : ∏ x y : small_image, ∏ p q : x = y, p = q.
  Proof.
    apply (image_rect_prop (λ x ↦ ∏ y, ∏ p q : x = y, p = q)).
    - intros x h k.
      refine '(funext_equiv _ _ _). intro y.
      refine '(funext_equiv _ _ _). intro p.
      refine '(funext_equiv _ _ _). intro q.
      pose (d := @equality_in_contractible_type (ContractibleType.literal {| carrier := _; center := p; contraction := (h y p) |}) p q).
      exact ((ContractibleType.contraction d (h y p q))⁻¹ · ContractibleType.contraction d (k y p q))%_eq.
    - exact equality_from_point_is_prop.
  Defined.
End SmallImage.
