(** Examples for docs/primitive-elimination.md. *)
From HoTTM.Foundation Require Import FreeEqualityGroupoid.

Module PrimitiveElimination.

(* The product over R has sort max(i,m+1). *)
Definition named_dom@{i m h | i <= h, m < h} {A : Type@{i}} (a : A)
  (R : ∏ b, eq@{i} a b → Type@{m}) (d : R a (refl a)) (b : A) (p : a = b) : R b p.
Proof.
  revert R d. elim p using eq_rect@{i h}. intros x R d. exact d.
Defined.

Definition dom_levels@{i m |} := @eq_dom_rect@{i m}.
Definition cod_levels@{i m |} := @eq_cod_rect@{i m}.
Definition cod_spelling@{i m |} := @eq_cod_based_rect@{i m}.
Fail Definition named_at_carrier@{i m |} := @named_dom@{i m i}.
Fail Definition named_at_family@{i m |} := @named_dom@{i m m}.
Definition named_at_carrier_above@{i m | m < i} := @named_dom@{i m i}.

Example open_dom@{i m h v | i <= h, m < h, i < v, m < v} :
  eq@{v} (@eq_dom_rect@{i m}) (@named_dom@{i m h}) := refl _.
Example open_cod@{i m v | i < v, m < v} :
  eq@{v} (@eq_cod_rect@{i m}) (@eq_cod_based_rect@{i m}) := refl _.

Definition square_fiber_above@{i j | i < j} := @DependentEqualitySquare@{i j j}.
Definition square_base_above@{i j | j < i} := @DependentEqualitySquare@{i j i}.
Definition cube_fiber_above@{i j | i < j} := @DependentEqualityCube@{i j j}.
Definition cube_base_above@{i j | j < i} := @DependentEqualityCube@{i j i}.
Fail Definition square_without_lift_bound@{i j |} := @DependentEqualitySquare@{i j i}.

Definition inverse_case@{i |} {A : Type@{i}} {a b : A} (p : a = b) : b = a.
Proof. destruct p as [x]. exact (refl x). Defined.
Example open_inverse@{i v | i < v} : eq@{v} (@inverse_case@{i}) (@Eq.inv@{i}) := refl _.

Section ProductsAndSums.
  Context {A B : Type}.
  Definition on_pair (w : A × B) : A.
  Proof. destruct w as [a b]. exact a. Defined.
  Example open_pair (w : A × B) :
    on_pair w = @Sig.Sig_rect A (λ _ ↦ B) (λ _ ↦ A) (λ a _ ↦ a) w := refl _.
  Definition on_sum (f : A → B) (w : A + B) : B.
  Proof. destruct w as [a|b]. exact (f a). exact b. Defined.
  Example open_sum (f : A → B) (w : A + B) :
    on_sum f w = @Sum.Sum_rect A B (λ _ ↦ B) f (id B) w := refl _.
End ProductsAndSums.

Definition previous_case (n : ℕ) : ℕ.
Proof. destruct n as [|k]. exact Nat.zero. exact k. Defined.
Definition previous_ind (n : ℕ) : ℕ :=
  Nat.Nat_rect (λ _ ↦ ℕ) Nat.zero (λ k _ ↦ k) n.
Example previous_succ (k : ℕ) : previous_ind (Nat.succ k) = previous_case (Nat.succ k) := refl _.
Fail Definition previous_open (n : ℕ) : previous_ind n = previous_case n := refl _.
Example previous_agree (n : ℕ) : previous_ind n = previous_case n.
Proof. destruct n. exact (refl _). exact (refl _). Defined.

Definition copy_nat := Nat.Nat_rect (λ _ ↦ ℕ) Nat.zero (λ _ result ↦ Nat.succ result).
Example copy_nat_identity (n : ℕ) : copy_nat n = n.
Proof.
  elim n using Nat.Nat_rect.
  - exact (refl _).
  - intros k ih. exact (ap Nat.succ ih).
Defined.

Goal ∏ (D : QuiverM) (x : FreeEqualityGroupoid D), QuiverM.Obj D.
  intros D x. Fail destruct x.
Abort.

End PrimitiveElimination.
