From HoTTM Require Export Foundation.

(* Equality in a small index type can be used at any carrier universe. *)
Definition map_small_eq {A : Type} {B : Type} (f : A → B) {x y : A}
  (p : eq x y) : eq (f x) (f y) := @eq_rect A (λ x y _ ↦ eq (f x) (f y)) (λ _ ↦ refl _) x y p.

Definition equivalence_from_inverses {A B : Type} (f : A → B) (g : B → A)
  (u : ∏ x, x=g (f x)) (v : ∏ y, f (g y)=y) : A ≃ B :=
  quasi_invertible_map_to_equiv QuasiInvertibleMap.literal {| map := f; inverse := g; unit := u; counit := v |}.

Definition subtype_eq {A} {P : A → Type} (h : ∏ a, is_prop (P a))
  {u v : ∑ a, P a} (p : u.1=v.1) : u=v :=
  Equiv.inverse (sigma_eq_equiv u v) (@Sig.pair _ _ p (h _ _ _)).

Definition subtype_is_set {A : Type} (s : is_set A) (P : A → HProp) : is_set (∑ x, P x).
Proof.
  intros x y p q. apply (equiv_injective (sigma_eq_equiv x y)).
  apply (subtype_eq (λ t ↦ prop_is_set (HProp.witness (P y.1)) _ _)). apply s.
Defined.

Definition forall_prop {A} {P : A → Type} (h : ∏ a, is_prop (P a)) :
  is_prop (∏ a, P a) := λ f g ↦ funext_equiv _ _ (λ a ↦ h a (f a) (g a)).

Definition disprove {A : Type} (z : Zero) : A := Zero_rect (λ _ ↦ A) z.
Definition unequal {A} (x y : A) := (x=y) → Zero.
Definition decidable (A : Type) := Sum A (A → Zero).
Definition equality_decision (A : Type) := ∏ x y : A, decidable (x=y).

Definition decide_along {A B} (f : A → B) (g : B → A) : decidable A → decidable B.
Proof. intros [a|na]. exact (Sum.inl (f a)). exact (Sum.inr (λ b ↦ na (g b))). Defined.

Definition selected_eq {A : Type} {x y : A} (d : decidable (x=y)) (p : x=y) : x=y.
Proof. elim d using Sum.Sum_rect. exact (λ q ↦ q). exact (λ n ↦ disprove (n p)). Defined.
Definition selected_eq_constant {A : Type} {x y : A} (d : decidable (x=y)) (p q : x=y) :
  selected_eq d p = selected_eq d q.
Proof. elim d using Sum.Sum_rect. intro a. exact (refl _). intro n. exact (disprove (n p)). Defined.
Definition selected_eq_normalizes {A} (d : equality_decision A) {x y : A} (p : x=y) :
  ((selected_eq (d x x) (refl x))⁻¹ · selected_eq (d x y) p)%_eq = p.
Proof. elim p using eq_rect. intro a. exact (Eq.linv _). Defined.
Definition decidable_equality_is_set {A} (d : equality_decision A) : is_set A :=
  λ x y p q ↦ ((selected_eq_normalizes d p)⁻¹ ·
    ap (λ r ↦ ((selected_eq (d x x) (refl x))⁻¹ · r)%_eq)
       (selected_eq_constant (d x y) p q) · selected_eq_normalizes d q)%_eq.

Definition choose_if {P A : Type} (d : decidable P) (yes no : A) : A :=
  Sum.Sum_rect _ _ (λ _ ↦ A) (λ _ ↦ yes) (λ _ ↦ no) d.
Definition choose_yes {P A} (d : decidable P) (p : P) (a b : A) : choose_if d a b = a.
Proof. elim d using Sum.Sum_rect. intro h. exact (refl _). intro h. exact (disprove (h p)). Defined.
Definition choose_no {P A} (d : decidable P) (p : P → Zero) (a b : A) : choose_if d a b = b.
Proof. elim d using Sum.Sum_rect. intro h. exact (disprove (p h)). intro h. exact (refl _). Defined.

Definition injective {A B} (f : A → B) := ∏ x y, f x=f y → x=y.
