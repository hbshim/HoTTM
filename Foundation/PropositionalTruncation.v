From HoTTM.Foundation Require Export TypeSequence.
Local Notation N := Nat.Nat@{Set}.
Local Notation S := Nat.succ@{Set}.
Local Notation O := Nat.zero@{Set}.

(* The one-step truncation freely connects every pair of old points. *)
Section Construction.

  Universe u.

  Context (A : Type@{u}).

  Fixpoint approximation (n : N) : Type@{u} :=
    match n with
    | Nat.zero => A
    | Nat.succ k =>
        FreeEqGrpdRel@{u u Set} (approximation k) (λ _ _ ↦ One.One@{Set})
    end.

  Local Definition step n : approximation n → approximation (S n) :=
    @FreeEqGrpdRel.obj@{u u Set} _ _.

  Definition PropTrunc : Type@{u} :=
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
          FreeEqGrpdRel_rect (λ y ↦ P (TypeSequence.incl (S k) y))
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

  Local Definition from_witness (a:A) : (contr_pred PropTrunc) :=
    TypeSequence.contract_null_sequence step (lift_point a)
      (λ n x ↦ FreeEqGrpdRel.mor (rel_pair.make@{u u} _ _ _ x (lift_point a n) One.pt@{Set})).

  Definition PropTrunc_isprop (x y: PropTrunc): (x = y) :=
    let d := PropTrunc_rect (λ _ ↦ contr_pred PropTrunc)
               (λ _ c ↦ iscontr (contractible_contractions c))
               from_witness x
    in ((d.2 x)⁻¹ · d.2 y)%_eq.

End Construction.

Arguments ptr {A} a.
Arguments PropTrunc_rect {A} P h f z.
Arguments PropTrunc_isprop {A} x y.

(** The truncation may be formed above the universe of its generators. *)
Definition PropTrunc_rec@{a b t +} {A: Type@{a}} {B: Type@{b}}
  (h: ∏ (x y: B), x = y) (f : A → B): (PropTrunc@{t} A → B) :=
    PropTrunc_rect (λ _ ↦ B) (λ _ ↦ h) f.

Definition PropTrunc_ump@{a b l r h t +} {A: Type@{a}} {B: Type@{b}}
  (prop: ∏ (x y:B), x = y) : Equiv@{l r h} (PropTrunc@{t} A → B) (A → B) :=
  qinvmap_to_equiv {|
      qim_map := λ k a ↦ k (ptr a);
      qim_inv := @PropTrunc_rec@{a b t l} A B prop;
      qim_unit := λ k ↦
                    funext_equiv _ _ (λ z ↦
                                        prop (k z)
                                        (@PropTrunc_rec@{a b t l} A B prop
                                           (λ a ↦ k (ptr a)) z));
      qim_counit := λ f ↦ refl f
    |}.
