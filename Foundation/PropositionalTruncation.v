From HoTTM.Foundation Require Export Sequential.
Local Set Universe Minimization ToSet.
Local Notation N := Nat.Nat@{Set}.
Local Notation S := Nat.succ.
Local Notation O := Nat.zero.

(* The one-step truncation freely connects every pair of old points. *)
Section Construction.
  Universe u.
  Context (A : Type@{u}).
  Fixpoint approximation (n : N) : Type@{u} :=
    match n with Nat.zero => A | Nat.succ k => FreeEqGrpdRel (approximation k) (λ _ _ ↦ One.One@{Set}) end.
  Local Definition step n : approximation n → approximation (S n) := @FreeEqGrpdRel.obj _ _.
  Definition PropTrunc : Type@{u} := colimit approximation step.
  Definition ptr (a : A) : PropTrunc := incl O a.
  Section Eliminate.
    Context (P : PropTrunc → Type) (h : ∏ z (v w : P z), v = w) (f : ∏ a, P (ptr a)).
    Local Fixpoint extend n : ∏ x : approximation n, P (incl n x) :=
      match n return ∏ x : approximation n, P (incl n x) with
      | Nat.zero => f
      | Nat.succ k => FreeEqGrpdRel_rect (λ y ↦ P (incl (S k) y))
        (λ x ↦ transport P (glue k x) (extend k x)) (λ _ ↦ h _ _ _)
      end.
    Definition PropTrunc_rect : ∏ z, P z := rect P extend (λ n x ↦ h _ _ _).
  End Eliminate.
  Local Fixpoint lift_point (a : A) (n : N) : approximation n :=
    match n with Nat.zero => a | Nat.succ k => step k (lift_point a k) end.
  Local Definition from_witness (a : A) : contr_pred PropTrunc :=
    contract_null_sequence step (lift_point a)
      (λ n x ↦ FreeEqGrpdRel.mor (rel.make@{u Set u} _ _ x (lift_point a n) One.pt)).
  Definition PropTrunc_isprop (x y : PropTrunc) : x = y :=
    let d := PropTrunc_rect (λ _ ↦ contr_pred PropTrunc)
      (λ _ c ↦ iscontr (contractible_contractions c)) from_witness x in ((d.2 x)⁻¹ · d.2 y)%_eq.
End Construction.
Arguments ptr {A} a.
Arguments PropTrunc_rect {A} P h f z.
Arguments PropTrunc_isprop {A} x y.

Definition PropTrunc_rec {A B : Type} (h : ∏ x y : B, x = y) (f : A → B) : PropTrunc A → B :=
  PropTrunc_rect (λ _ ↦ B) (λ _ ↦ h) f.

Definition PropTrunc_ump {A B : Type} (h : ∏ x y : B, x = y) :
  (PropTrunc A → B) ≃ (A → B) :=
  qinvmap_to_equiv
    {| qim_map := λ k a ↦ k (ptr a);
       qim_inv := PropTrunc_rec h;
       qim_unit := λ k ↦ funext_equiv _ _ (λ z ↦ h (k z) (PropTrunc_rec h (λ a ↦ k (ptr a)) z));
       qim_counit := λ f ↦ refl f |}.
