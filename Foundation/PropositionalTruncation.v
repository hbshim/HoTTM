From HoTTM.Foundation Require Export TypeSequence.
Local Notation N := Nat.
Local Notation S := Nat.succ.
Local Notation O := Nat.zero.

(* The one-step truncation freely connects every pair of old points. *)
Section Construction.

  Context (A : Type).

  Fixpoint approximation (n : N) : Type :=
    match n with
    | Nat.zero => A
    | Nat.succ k =>
        FreeEqualityGroupoidRel (approximation k) (λ _ _ ↦ One)
    end.

  Local Definition step n : approximation n → approximation (S n) :=
    @FreeEqualityGroupoidRel.obj _ _.

  (** @math [1.2.10] Remember that a witness exists. *)
  Definition PropTrunc : Type :=
    TypeSequence.colimit approximation step.

  Definition ptr (a : A) : PropTrunc :=
    TypeSequence.incl O a.

  Section Eliminate.

    Context (P : PropTrunc → Type).
    Context (h : ∏ (z:PropTrunc) (v w : P z), v = w).
    Context (f : ∏ (a:A), P (ptr a)).

    Local Fixpoint extend (n:N): ∏ (x: approximation n), P (TypeSequence.incl n x) :=
      match n return (∏ (x:approximation n), P (TypeSequence.incl n x)) with
      | Nat.zero => f
      | Nat.succ k =>
          FreeEqualityGroupoidRel_rect (λ y ↦ P (TypeSequence.incl (S k) y))
            (λ x ↦ transport P (TypeSequence.cocone k x) (extend k x))
            (λ _ ↦ h _ _ _)
      end.

    Definition PropTrunc_rect : ∏ z, P z := TypeSequence.rect P extend (λ n x ↦ h _ _ _).

  End Eliminate.

  Local Fixpoint lift_point (a:A) (n:N): approximation n :=
    match n with
    | Nat.zero => a
    | Nat.succ k => step k (lift_point a k)
    end.

  Local Definition from_witness (a:A) : (is_contractible PropTrunc) :=
    TypeSequence.contract_null_sequence step (lift_point a)
      (λ n x ↦ FreeEqualityGroupoidRel.mor (@EndoRelatedPair.literal _ _ {| dom := x; cod := (lift_point a n); witness := One.pt |})).

  Definition prop_trunc_is_prop (x y: PropTrunc): (x = y) :=
    let d := PropTrunc_rect (λ _ ↦ is_contractible PropTrunc)
               (λ _ c ↦ ContractibleType.contraction (contractible_contractions c))
               from_witness x
    in ((d.2 x)⁻¹ · d.2 y)%_eq.

End Construction.

Arguments ptr {A} a.
Arguments PropTrunc_rect {A} P h f z.
Arguments prop_trunc_is_prop {A} x y.

(** The truncation may be formed above the universe of its generators. *)
(** @math [1.2.20] Use that witness for a proposition. *)
Definition PropTrunc_rec {A: Type} {B: Type}
  (h: ∏ (x y: B), x = y) (f : A → B): (PropTrunc A → B) :=
    PropTrunc_rect (λ _ ↦ B) (λ _ ↦ h) f.

(** Specified representatives give mere essential surjectivity. *)

Definition essentially_surjective {C D : Category} (F : Functor C D) :=
  ∏ y : D, PropTrunc (∑ x : C, Isomorphism D (QuiverMorphism.map0 F x) y).

Definition equivalence_essentially_surjective {C D : Category} (e : CategoryEquivalence C D) :
  essentially_surjective (CategoryEquivalence.functor e) := λ y ↦ ptr (CategoryEquivalence.representative e y).

Prod Inductive MerelyDenseRelation {A : Type} :=
  relation : EndoRelation A;
  witness : density_with_midpoint_operator PropTrunc relation.

Lemma mere_density_is_prop {A : Type} (R : EndoRelation A) :
  is_prop (MerelyDenseRelation.pred R).
Proof. exact (density_with_midpoint_operator_is_prop PropTrunc (@prop_trunc_is_prop) R). Defined.

Theorem density_implies_mere_density {A : Type} (R : EndoRelation A) :
  DenseRelation.pred R → MerelyDenseRelation.pred R.
Proof. intros d x z r. exact (ptr (d x z r)). Defined.

Univalence Theorem density_eq_mere_density {A : Type} (R : EndoRelation A)
  (unique : ∏ (x z : A), R x z → is_prop (∑ y : A, R x y × R y z)) :
  DenseRelation.pred R = MerelyDenseRelation.pred R.
Proof.
  ua. equiv_from_qinv.
  refine 'QuasiInvertibleMap.literal {| map := density_implies_mere_density R;
             inverse := λ d x z r ↦ PropTrunc_rec (unique x z r) (id _) (d x z r);
             unit := λ d ↦ refl d;
             counit := λ d ↦ mere_density_is_prop R _ d |}.
Defined.

(* A refutation of a direct edge can be obtained by eliminating its mere
   factorization into the empty type. *)
Theorem merely_dense_antitransitive_iff_empty {A : Type} (R : EndoRelation A)
  (d : MerelyDenseRelation.pred R) :
  AntitransitiveRelation.pred R ↔ (∏ x z : A, ¬ (R x z)).
Proof.
  refine '(_, _).
  - intros a x z r.
    exact (PropTrunc_rec (HProp.witness empty_prop) (λ w ↦ a x z w r) (d x z r)).
  - intros empty x z w. exact (empty x z).
Defined.

Definition PropTrunc_ump {A: Type} {B: Type}
  (prop: ∏ (x y:B), x = y) : Equiv (PropTrunc A → B) (A → B) :=
  quasi_invertible_map_to_equiv QuasiInvertibleMap.literal {|
      map := λ k a ↦ k (ptr a);
      inverse := @PropTrunc_rec A B prop;
      unit := λ k ↦
                    funext_equiv _ _ (λ z ↦
                                        prop (k z)
                                        (@PropTrunc_rec A B prop
                                           (λ a ↦ k (ptr a)) z));
      counit := λ f ↦ refl f
    |}.
