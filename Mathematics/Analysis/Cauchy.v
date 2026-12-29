(** * Regular rational approximations

    A name supplies rational endpoints at every positive tolerance. Each
    lower endpoint is below every upper endpoint. Two names represent the
    same value exactly when they have the same strict rational lower bounds.
    Taking the image makes that quotient a set without selecting a name. *)
From HoTTM.Mathematics Require Export Analysis.Precision.
From HoTTM.Mathematics Require Import SetsAndEmbeddings.
Local Open Scope rational_scope.
Local Open Scope subset_scope.
Local Opaque RationalScale.line.

Module Cauchy.
  Import RationalScale.
  Local Open Scope enclosure_scope.
  Definition narrow (l u : Q) (e : E) := u < shift l e.
  (** @math [6.2.10] Rational bounds at every precision. *)
  Prod Inductive Approximation :=
    lower : E → Q;
    upper : E → Q;
    coherent : ∏ i j, lower i ≤ upper j;
    thin : ∏ e, narrow (lower e) (upper e) e.

  Monomorphic Definition bounds (a : Approximation) : Subset Q :=
    λ q ↦ exists_merely (λ e ↦ q < Approximation.lower a e).
  Monomorphic Definition realized (L : Subset Q) := exists_merely (λ a ↦ bounds a = L).
  Prod Inductive Real :=
    lower : Subset Q;
    witness : realized lower.

  (** @math [6.2.20] Forget the particular name and keep its real value. *)
  Definition limit (a : Approximation) : Real :=
    Real.literal {| lower := bounds a;
      witness := ptr (@Sig.pair _ (λ b ↦ bounds b = bounds a) a (refl _)) |}.
  Definition le (x y : Real) := Real.lower x ⊆ Real.lower y.
  Definition lt (x y : Real) :=
    exists_merely (λ q ↦ (Real.lower x q → Zero) × Real.lower y q).
  Definition ext (x y : Real) (e : Real.lower x = Real.lower y) : x = y.
  Proof.
    destruct x as [L a], y as [M b]. change (L = M) in e. revert b.
    elim e using eq_dom_rect. intro b. destruct (HProp.witness (realized L) a b). refl.
  Defined.
  Definition carrier_set : is_set Real :=
    set_of_reflexive_prop_relation (λ x y : Real ↦ le x y × le y x)
      (λ x ↦ (subset_refl _,subset_refl _))
      (λ x y ↦ HProp.witness (and (le x y) (le y x)))
      (λ x y p ↦ ext x y (subset_ext _ _ p.1 p.2)).

  Definition constant (q : Q) : Approximation :=
    Approximation.literal {| lower := λ _ ↦ q; upper := λ _ ↦ q;
      coherent := λ _ _ ↦ reflexive q; thin := advance q |}.
  Definition rational (q : Q) := limit (constant q).
  Definition lower_intro (a : Approximation) (e : E) (q : Q)
    (h : q < Approximation.lower a e) : bounds a q :=
    ptr (@Sig.pair _ (λ i ↦ HProp.carrier (q < Approximation.lower a i)) e h).
  Definition upper_excludes (a : Approximation) (j : E) :
    bounds a (Approximation.upper a j) → Zero.
  Proof.
    intro w. refine '(PropTrunc_rec (HProp.witness empty_prop) _ w). intros [i h].
    exact (Approximation.coherent a i j h).
  Defined.
  Definition lower_bound (a : Approximation) (e : E) :
    le (rational (Approximation.lower a e)) (limit a).
  Proof.
    intros q w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [i h].
    exact (lower_intro a e q h).
  Defined.
  Definition upper_bound (a : Approximation) (e : E) :
    le (limit a) (rational (Approximation.upper a e)).
  Proof.
    intros q w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [i h].
    exact (lower_intro (constant _) unit q (mixed_right h (Approximation.coherent a i e))).
  Defined.
End Cauchy.
