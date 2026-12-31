(** * Proposition-valued subsets *)
From HoTTM.Mathematics Require Export Propositions.
From HoTTM.Mathematics Require Import MapRelations SetsAndEmbeddings.

Definition Subset (X : Type) := X → HProp.

Definition subset_classifier_set : is_set HProp.
Proof.
  refine '(@set_of_reflexive_prop_relation HProp (λ P Q ↦ HProp.carrier P ↔ HProp.carrier Q)
    (λ P ↦ (id P,id P)) _ hprop_ext).
  intros P Q. exact (HProp.witness (and (forall_hprop (λ _ : P ↦ Q)) (forall_hprop (λ _ : Q ↦ P)))).
Defined.

Definition subset_points_set {X} (sx : is_set X) (A : Subset X) : is_set (∑ x, A x) :=
  sigma_is_set sx (λ x ↦ prop_is_set (HProp.witness (A x))).

(* Both products may inhabit the result universe. The carrier and
   the two membership predicates retain independent input levels. *)
Definition included@{x a b r h | x <= r, a <= r, b <= r, r < h}
  {X : Type@{x}} (A : Subset@{x a} X) (B : Subset@{x b} X) : HProp@{r} :=
  forall_hprop@{x r r h} (λ u ↦ forall_hprop@{a b r h} (λ _ : A u ↦ B u)).

Declare Scope subset_scope.
Delimit Scope subset_scope with subset.
Infix "⊆" := included (at level 70, no associativity) : subset_scope.
Local Open Scope subset_scope.

Definition subset_ext {X} (A B : Subset X) (f : A ⊆ B) (g : B ⊆ A) : A = B :=
  funext_equiv _ _ (λ x ↦ hprop_ext _ _ (pred_subset_antisymm
    (P := λ x ↦ HProp.carrier (A x)) (Q := λ x ↦ HProp.carrier (B x)) f g x)).

Definition empty {X : Type} : Subset X := λ _ ↦ empty_prop.
Definition full {X : Type} : Subset X := λ _ ↦ unit_prop.
Definition meet {X} (A B : Subset X) : Subset X := λ x ↦ and (A x) (B x).
Definition join {X} (A B : Subset X) : Subset X := λ x ↦ merely (A x + B x).
Definition complement {X} (A : Subset X) : Subset X := λ x ↦ ¬ (A x).
Definition indexed_union {X I} (F : I → Subset X) : Subset X :=
  λ x ↦ exists_merely (λ i ↦ F i x).
Definition indexed_intersection {X I} (F : I → Subset X) : Subset X :=
  λ x ↦ forall_hprop (λ i ↦ F i x).
Definition preimage {X Y} (f : X → Y) (B : Subset Y) : Subset X := B ∘ f.
Definition direct_image {X Y} (f : X → Y) (A : Subset X) : Subset Y :=
  image_pred (λ w : ∑ x, A x ↦ f w.1).

Infix "∩" := meet (at level 40, left associativity) : subset_scope.
Infix "∪" := join (at level 50, left associativity) : subset_scope.

Definition union_intro {X I} (F : I → Subset X) (i : I) : F i ⊆ indexed_union F :=
  λ x a ↦ ptr (@Sig.pair _ (λ j ↦ HProp.carrier (F j x)) i a).

Definition union_least {X I} (F : I → Subset X) (A : Subset X)
  (h : ∏ i, F i ⊆ A) : indexed_union F ⊆ A :=
  λ x ↦ PropTrunc_rec (HProp.witness (A x)) (λ w ↦ h w.1 x w.2).

Definition subset_refl {X} (A : Subset X) : A ⊆ A := λ _ a ↦ a.

Definition complement_involution {X} (A : Subset X) :
  complement (complement A) = A :=
  subset_ext _ _ (λ x ↦ dne (A x)) (λ x ↦ @double_negation_intro (A x)).

Definition complement_reverse {X} {A B : Subset X} (s : A ⊆ B) :
  complement B ⊆ complement A := λ x n a ↦ n (s x a).

Definition not_join {X} (A B : Subset X) : complement (A ∪ B) = complement A ∩ complement B.
Proof.
  apply subset_ext.
  - intros x n. exact (λ a ↦ n (ptr (Sum.inl a)), λ b ↦ n (ptr (Sum.inr b))).
  - intros x w j. refine '(PropTrunc_rec (HProp.witness empty_prop) _ j).
    intros [a|b]. exact (w.1 a). exact (w.2 b).
Defined.

Definition image_intro {X Y} (f : X → Y) (A : Subset X) (x : X) (a : A x) :
  direct_image f A (f x) := ptr {| Fiber.point := (x,a); Fiber.eq := refl _ |}.

Definition image_monotone {X Y} (f : X → Y) {A B : Subset X} (s : A ⊆ B) :
  direct_image f A ⊆ direct_image f B.
Proof.
  intros y w. refine '(PropTrunc_rec prop_trunc_is_prop _ w). intros [[x a] p].
  exact (ptr {| Fiber.point := (x,s x a); Fiber.eq := p |}).
Defined.

Definition image_preimage {X Y} (f : X → Y) (A : Subset X) (B : Subset Y) :
  (direct_image f A ⊆ B) ↔ (A ⊆ preimage f B).
Proof.
  refine '((λ h x a ↦ h (f x) (image_intro f A x a)), _).
  intros h y t. refine '(PropTrunc_rec (HProp.witness (B y)) _ t).
  intro w. exact (transport (λ z ↦ HProp.carrier (B z)) (Fiber.eq w)
    (h (Fiber.point w).1 (Fiber.point w).2)).
Defined.

