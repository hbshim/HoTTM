From HoTTM.Mathematics Require Export Algebra.Divisibility Arithmetic.NaturalArithmetic.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.

(** Finite products and occurrence permutations. Removing a factor records
    the occurrence removed. Equal-valued entries still occupy distinct slots. *)

Inductive Factors (A : Type) : Type :=
| empty : Factors A
| cons : A → Factors A → Factors A.
Arguments empty {A}.
Arguments cons {A} _ _.

Definition all_factors {A : Type} (P : A → Type) : Factors A → Type :=
  Factors_rect A (λ _ ↦ Type) One (λ x _ tail ↦ P x × tail).
Definition factor_count {A : Type} : Factors A → N :=
  Factors_rect A (λ _ ↦ N) 0 (λ _ _ n ↦ Nat.succ n).
Definition product (R : CommutativeRing) : Factors (CommutativeRing.carrier R) → CommutativeRing.carrier R :=
  Factors_rect _ (λ _ ↦ CommutativeRing.carrier R) (CommutativeRing.one R)
    (λ x _ v ↦ CommutativeRing.mul R x v).
Definition append_factors {A} (xs ys : Factors A) : Factors A :=
  Factors_rect A (λ _ ↦ Factors A) ys (λ x _ zs ↦ cons x zs) xs.
Definition all_append {A} (P : A → Type) (xs ys : Factors A) :
  all_factors P xs → all_factors P ys → all_factors P (append_factors xs ys).
Proof.
  elim xs using (Factors_rect A).
  - exact (λ _ h ↦ h).
  - intros x zs ih h k. exact (h.1,ih h.2 k).
Defined.
Definition product_append (R : CommutativeRing) (xs ys : Factors (CommutativeRing.carrier R)) :
  product R (append_factors xs ys) = CommutativeRing.mul R (product R xs) (product R ys).
Proof.
  elim xs using (Factors_rect (CommutativeRing.carrier R)).
  - exact ((CommutativeRing.mul_comm R _ _ · CommutativeRing.mul_one R _)%_eq)⁻¹%_eq.
  - intros x zs ih. exact (ap (CommutativeRing.mul R x) ih · (CommutativeRing.mul_assoc R x _ _)⁻¹)%_eq.
Defined.

Inductive Removal {A : Type} (x : A) : Factors A → Factors A → Type :=
| remove_head : ∏ xs, Removal x (cons x xs) xs
| remove_later : ∏ y xs zs, Removal x xs zs → Removal x (cons y xs) (cons y zs).
Arguments remove_head {A x} xs.
Arguments remove_later {A x} y {xs zs} _.

Inductive Matching {A B : Type} (related : A → B → Type) : Factors A → Factors B → Type :=
| match_empty : Matching related empty empty
| match_cons : ∏ x y xs ys zs, related x y → Removal y ys zs →
                 Matching related xs zs → Matching related (cons x xs) ys.
Arguments match_empty {A B related}.
Arguments match_cons {A B related x y xs ys zs} _ _ _.

Definition removal_count {A} {x : A} {ys zs} (d : Removal x ys zs) :
  factor_count ys = Nat.succ (factor_count zs).
Proof. elim d using Removal_rect. intro ts. exact (refl _).
  intros y ts us _ h. exact (ap Nat.succ h). Defined.
Definition matching_count {A B} {r : A → B → Type} {xs ys} (m : Matching r xs ys) :
  factor_count xs = factor_count ys.
Proof.
  elim m using Matching_rect. exact (refl _).
  intros x y ts us vs _ d _ h. exact (ap Nat.succ h · (removal_count d)⁻¹)%_eq.
Defined.

Definition all_remove {A} (P : A → Type) {y ys zs} (d : Removal y ys zs) :
  all_factors P ys → all_factors P zs.
Proof. elim d using Removal_rect. intros ts h. exact h.2.
  intros x ts us _ ih h. exact (h.1,ih h.2). Defined.

Definition removal_product (R : CommutativeRing) {y ys zs} (d : Removal y ys zs) :
  product R ys = CommutativeRing.mul R y (product R zs).
Proof.
  elim d using Removal_rect. intro ts. exact (refl _).
  intros x ts us _ ih. refine '(ap (CommutativeRing.mul R x) ih · _)%_eq.
  exact ((CommutativeRing.mul_assoc R x y _)⁻¹ ·
    ap (λ t ↦ CommutativeRing.mul R t (product R us)) (CommutativeRing.mul_comm R x y) ·
    CommutativeRing.mul_assoc R y x _)%_eq.
Defined.

(** @math [3.3.40] A unit times a product of irreducibles. *)
Prod Inductive Factorization (R : CommutativeRing) (x : CommutativeRing.carrier R) :=
  coefficient : CommutativeRing.carrier R;
  invertible : Divisibility.unit R coefficient;
  factors : Factors (CommutativeRing.carrier R);
  irreducibles : all_factors (irreducible R) factors;
  evaluates : x = CommutativeRing.mul R coefficient (product R factors).

(** @math [3.3.50] Match the factors up to associates and order. *)
Prod Inductive UniqueFactorizationDomainStructure (R : CommutativeRing) :=
  domain : IntegralDomainStructure R;
  existence : ∏ x, ((x=CommutativeRing.zero R) → Zero) → PropTrunc (Factorization R x);
  uniqueness : ∏ x, ((x=CommutativeRing.zero R) → Zero) → ∏ f g : Factorization R x,
    PropTrunc (Matching (associated R) (Factorization.factors f) (Factorization.factors g)).

(** Reading a matching as a bijection of the existing finite index types. *)

Definition factor_at {A} (xs : Factors A) : Fin (factor_count xs) → A :=
  Factors_rect A (λ xs ↦ Fin (factor_count xs) → A) (λ i ↦ initial_to A (Nat.fin_empty i))
    (λ x _ tail ↦ fin_cases (λ _ ↦ A) x tail) xs.

Local Definition extend_indices {n m} (f : Fin n → Fin m) : Fin (Nat.succ n) → Fin (Nat.succ m) :=
  fin_cases (λ _ ↦ Fin (Nat.succ m)) Nat.first (λ i ↦ Nat.next (f i)).
Local Definition extend_bijection {n m} (e : Fin n ≃ Fin m) : Fin (Nat.succ n) ≃ Fin (Nat.succ m).
Proof.
  equiv_from_qinv. refine 'QuasiInvertibleMap.literal {| map := extend_indices (Equiv.map e);
    inverse := extend_indices (Equiv.inverse e); unit := _; counit := _ |}.
  - exact (fin_cases _ (refl _) (λ i ↦ ap Nat.next (Equiv.unit e i))).
  - exact (fin_cases _ (refl _) (λ i ↦ ap Nat.next (Equiv.counit e i))).
Defined.

Local Definition transpose_indices {n} : Fin (Nat.succ (Nat.succ n)) → Fin (Nat.succ (Nat.succ n)) :=
  fin_cases _ (Nat.next Nat.first) (fin_cases _ Nat.first (λ i ↦ Nat.next (Nat.next i))).
Local Definition transpose_twice {n} : ∏ i : Fin (Nat.succ (Nat.succ n)), transpose_indices (transpose_indices i) = i :=
  fin_cases _ (refl _) (fin_cases _ (refl _) (λ _ ↦ refl _)).
Local Definition transpose_bijection n : Fin (Nat.succ (Nat.succ n)) ≃ Fin (Nat.succ (Nat.succ n)) :=
  quasi_invertible_map_to_equiv QuasiInvertibleMap.literal {| map := transpose_indices; inverse := transpose_indices;
    unit := λ i ↦ (transpose_twice i)⁻¹%_eq; counit := transpose_twice |}.

Definition IndexMatching {A B} (r : A → B → Type) (xs : Factors A) (ys : Factors B) :=
  ∑ e : Fin (factor_count xs) ≃ Fin (factor_count ys),
    ∏ i, r (factor_at xs i) (factor_at ys (e i)).

Local Definition extend_matching {A B} {r : A → B → Type} {x y xs ys}
  (h : r x y) (m : IndexMatching r xs ys) : IndexMatching r (cons x xs) (cons y ys).
Proof. exists (extend_bijection m.1). exact (fin_cases _ h m.2). Defined.

Local Definition follow_matching {A B} {r : A → B → Type} {xs ys zs}
  (s : IndexMatching r xs ys) (t : IndexMatching (@eq B) ys zs) : IndexMatching r xs zs :=
  @Sig.pair _ _ (equiv_compose s.1 t.1)
    (λ i ↦ transport (r (factor_at xs i)) (t.2 (Equiv.map s.1 i)) (s.2 i)).

Local Definition removal_indices {A} {y : A} {ys zs} (d : Removal y ys zs) :
  IndexMatching (@eq A) (cons y zs) ys.
Proof.
  elim d using Removal_rect.
  - intro ts. exists (id_equiv _). exact (λ i ↦ refl _).
  - intros x ts us _ ih. apply (follow_matching (ys:=cons x (cons y us))).
    + exists (transpose_bijection (factor_count us)).
      exact (fin_cases _ (refl _) (fin_cases _ (refl _) (λ _ ↦ refl _))).
    + exact (extend_matching (refl x) ih).
Defined.

Definition matching_bijection {A B} {r : A → B → Type} {xs ys} (m : Matching r xs ys) :
  IndexMatching r xs ys.
Proof.
  elim m using Matching_rect.
  - exists (id_equiv _). intro i. exact (initial_to _ (Nat.fin_empty i)).
  - intros x y ts us vs h d _ ih. exact (follow_matching (extend_matching h ih) (removal_indices d)).
Defined.

Definition map_factors {A B} (f : A → B) : Factors A → Factors B :=
  Factors_rect A (λ _ ↦ Factors B) empty (λ a _ tail ↦ cons (f a) tail).
Definition all_map {A B} (f : A → B) (P : A → Type) (Q : B → Type) (h : ∏ a, P a → Q (f a))
  (xs : Factors A) : all_factors P xs → all_factors Q (map_factors f xs).
Proof. elim xs using (Factors_rect A). intros _. exact One.pt.
  intros a ts ih v. exact (h a v.1,ih v.2). Defined.
Definition natural_product : Factors N → N :=
  Factors_rect N (λ _ ↦ N) 1 (λ a _ tail ↦ a*tail).

Definition map_removal {A B} (f : A → B) {y ys zs} (d : Removal y ys zs) :
  Removal (f y) (map_factors f ys) (map_factors f zs).
Proof. elim d using Removal_rect. intro ts. exact (remove_head _).
  intros x ts us _ ih. exact (remove_later (f x) ih). Defined.
Definition map_matching {A B C D} (f : A → C) (g : B → D)
  {r : A → B → Type} {s : C → D → Type} (h : ∏ a b, r a b → s (f a) (g b))
  {xs ys} (m : Matching r xs ys) : Matching s (map_factors f xs) (map_factors g ys).
Proof.
  elim m using Matching_rect. exact match_empty.
  intros x y ts us vs v d _ ih. exact (match_cons (h x y v) (map_removal g d) ih).
Defined.

Derive Branches Factors.
Derive Branches Removal.
Derive Branches Matching.
