From HoTTM.Foundation Require Import PropositionalTruncation.

(* The displayed rule for two recursive arguments is equivalent in strength
   to requiring proposition-valued fibers. No computation of squash x x is used. *)
Definition squash {A : Type} (x y : PropTrunc A) : x = y := prop_trunc_is_prop x y.

Section Methods.
  Context {A : Type} (P : PropTrunc A → Type).
  Definition method := ∏ (x y : PropTrunc A) (u : P x) (v : P y),
    Sig.lift P (squash x y) u v.
  Definition to_method (h : ∏ x, is_prop (P x)) : method := λ x y u v ↦ h y _ v.
  Definition fibers (d : method) : ∏ x, is_prop (P x) :=
    λ x u v ↦ ((d x x u u)⁻¹ · d x x u v)%_eq.
  Definition unique_lift (d : method) (x y : PropTrunc A) (u : P x) (v : P y) :
    is_prop (Sig.lift P (squash x y) u v) :=
    HProp.witness (contractible_type_prop
      (@equality_in_contractible_type
        (ContractibleType.literal
          {| carrier := (P y);
             center := v;
             contraction := (fibers d y v) |}) (transport P (squash x y) u) v)).
  Context (f : ∏ a, P (ptr a)) (d : method).
  Definition induction : ∏ x, P x := PropTrunc_rect P (fibers d) f.
  Definition beta_ptr a : induction (ptr a) = f a := refl _.
  Definition beta_squash x y :
    apd induction (squash x y) = d x y (induction x) (induction y) :=
    unique_lift d x y _ _ _ _.
End Methods.

Section Recursion.
  Context {A B : Type} (f : A → B) (c : ∏ (x y : PropTrunc A) (u v : B), u = v).
  Definition run : PropTrunc A → B :=
    induction (λ _ ↦ B) f (λ x y u v ↦ (transportconst (squash x y) u · c x y u v)%_eq).
  Definition beta_run a : run (ptr a) = f a := refl _.
  Definition beta_run_squash x y : ap run (squash x y) = c x y (run x) (run y).
  Proof.
    apply (Eq.lcancel (transportconst (squash x y) (run x))).
    lhs (apd run (squash x y)).
    - inverse. exact (lower_beta run (squash x y)).
    - exact (beta_squash (λ _ ↦ B) f
        (λ a b u v ↦ (transportconst (squash a b) u · c a b u v)%_eq) x y).
  Defined.
End Recursion.
