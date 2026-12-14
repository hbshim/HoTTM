(** Exercises the public rewrite notation and the boundary between substitution
    and computational transport. *)
From HoTTM Require Import Foundation.

Section Ordinary.
  Context {A : Type} (P : A → Type) (a b c : A) (p : a = b) (q : b = c).
  Definition forward_hyp (v : P a) : P b.
  Proof. rewrite p in v. exact v. Defined.
  Definition composed_goal (v : P c) : P a.
  Proof. rewrite p, q. exact v. Defined.
  Example second_occurrence (v : a = a) : a = b.
  Proof. rewrite p in v at 2. exact v. Defined.
  Example first_occurrence (v : b = a) : a = a.
  Proof. rewrite p at 1. exact v. Defined.
  Example everywhere (v : P a) : P b.
  Proof. rewrite p in *. exact v. Defined.
  Example under_binder (v : ∏ _ : A, P b) : ∏ _ : A, P a.
  Proof. rewrite p. exact v. Defined.
  Example higher (r s : a = b) (h : r = s) (Q : (a = b) → Type) (v : Q s) : Q r.
  Proof. rewrite h. exact v. Defined.
  Example dependent_context (D : ∏ x, P x → Type) (x : P a) (d : D a x) : D a x.
  Proof. Fail rewrite p in x at 2. rewrite p in x. exact d. Defined.
  Example dependent_occurrence (R : EndoRelation A) (C : R a a → Type)
    (v : R a a) (d : C v) : C v.
  Proof. rewrite p in v at 1. pose (selected := (v : R b a)). exact d. Defined.
  Example dependent_selection (D : ∏ x, P x → Type) (x : P a) (d : D a x) : D a x.
  Proof. Fail rewrite p at 1. exact d. Defined.
  Example conditional (f g : A → A) (k : ∏ x, P x → f x = g x) (v : P a) : g a = f a.
  Proof. rewrite k by exact v. exact (refl _). Defined.
  Example bound_lemma (f g : A → A) (k : ∏ x, f x = g x) : ∏ x, f x = g x.
  Proof. rewrite k. intro x. exact (refl _). Defined.
End Ordinary.

Example forward_refl {A} (P : A → Type) a x : forward_hyp P a a (refl a) x = x := refl _.

Section Clauses.
  Context {A : Type} (f g : A → A) (v : ∏ x, f x = g x) (a b : A).
  Example named_argument : f a = g a.
  Proof. rewrite v with (x := a). exact (refl _). Defined.
  Example instance_at_two : (f a, f a) = (f a, g a) :> A × A.
  Proof. rewrite (v a) at 2. exact (refl _). Defined.
  Example two_hypotheses (P : A → Type) (p : a = b) (h k : P a) : P b × P b.
  Proof. rewrite p in h, k. exact (h,k). Defined.
  Example repeat (k : ∏ x, f x = x) : f (f a) = a.
  Proof. rewrite !k. exact (refl _). Defined.
  Example foreign_relation (P : A → Type) (p : Corelib.Init.Logic.eq a b) (h : P a) : P b.
  Proof. rewrite <- p. exact h. Defined.
End Clauses.

Section Univalence.
Context (A B C : Type) (e : A ≃ B).
Definition forward (a:A) : B. Proof. rewrite (ua e) in a. exact a. Defined.
Example forward_comp a : forward a = e a := refl _.
Definition backward (b:B) : A. Proof. rewrite <- (ua e) in b. exact b. Defined.
Example backward_comp b : backward b = Equiv.inverse e b := refl _.
Definition conjugate (f:A→A) : B→B. Proof. rewrite (ua e) in f. exact f. Defined.
Example conjugate_comp f : conjugate f = (λ b ↦ e (f (Equiv.inverse e b))) := refl _.
Definition pre (f:A→C) : B→C. Proof. rewrite (ua e) in f. exact f. Defined.
Example pre_comp f : pre f = (λ b ↦ f (Equiv.inverse e b)) := refl _.
Definition post (f:C→A) : C→B. Proof. rewrite (ua e) in f. exact f. Defined.
Example post_comp f : post f = (λ c ↦ e (f c)) := refl _.
Example conjugation_agrees (f : A → A) :
  eq_dom_rect A (λ X _ ↦ X → X) f B (ua e) = conjugate f :=
  substitution_realization (λ X ↦ X → X)
    (λ X Y d g y ↦ d (g (Equiv.inverse d y))) (λ X g ↦ refl _) e f.
Example dependent_fibre (P : A → Type) (Q : B → Type) (k : ∏ a, P a ≃ Q (e a)) a (x : P a) : Q (e a).
Proof. rewrite (ua (k a)) in x. exact x. Defined.
End Univalence.

(* The additions have the same kernel behavior at these instances. The two
   occurrences below deliberately have different printed universe slots. *)
Section MixedInstances.
  Universes i j t k m.
  Constraint Set < i, i < j, j < t, Set < k, Set < m.
  Context (a b c z : Nat.Nat@{t}) (P : Nat.Nat@{t} → Type@{m})
    (Q : Nat.Nat@{t} → Nat.Nat@{t} → Type@{m}).
  Local Notation uniform := (Nat.add@{k k} (Nat.add@{k k} a b) c).
  Local Notation mixed := (Nat.add@{i j} (Nat.add@{t t} a b) c).
  Context (p : uniform = z) (r : z = uniform).

  Example compatible_above : mixed = uniform := refl _.
  Example mixed_forward (v : P z) : P mixed.
  Proof. rewrite p. exact v. Defined.
  Example mixed_numbered (v : Q uniform z) : Q uniform mixed.
  Proof. Fail rewrite p at 3. rewrite p at 2. exact v. Defined.
  Example mixed_all (v : Q z z) : Q mixed uniform.
  Proof. rewrite p. exact v. Defined.
  Example mixed_reverse (v : P mixed) : P z.
  Proof. rewrite <- r in v. exact v. Defined.
  Example mixed_dependent (v : P mixed) (D : P mixed → Type) (w : D v) : D v.
  Proof. rewrite p in v. exact w. Defined.

  Local Set Universe Minimization ToSet.
  Example minimized_mixed_forward (v : P z) : P mixed.
  Proof. rewrite p. exact v. Defined.
  Example minimized_mixed_numbered (v : Q z uniform) : Q mixed uniform.
  Proof. rewrite <- r at 1. exact v. Defined.
End MixedInstances.

Section DistinctSorts.
  Universes i j k. Constraint Set < i, i < j, j < k.
  Context (T : Type@{k}) (p : Type@{i} = T) (P : Type@{k} → Type).
  Example distinct_sorts (v : P Type@{j}) : P Type@{j}.
  Proof. Fail rewrite p. exact v. Defined.
End DistinctSorts.

Section RaisedComputationalRewrite.
  Universes a b k. Constraint Set < a, a < b, b < k.
  Context (A : Type@{a}) (B : Type@{b}) (e : Equiv@{k k k} A B).
  Definition raised_conjugate (f : A → A) : B → B.
  Proof. rewrite (ua e) in f. exact f. Defined.
  Example raised_conjugate_computes f y :
    raised_conjugate f y = e (f (Equiv.inverse e y)) := refl _.
End RaisedComputationalRewrite.

Module NativeReflexivity.
  Example native_reflexivity (A : Type) (a : A) : @Corelib.Init.Logic.eq A a a.
  Proof. Fail refl. Fail refl a. reflexivity. Qed.
End NativeReflexivity.
