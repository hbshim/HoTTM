From HoTTM.Mathematics Require Export Arithmetic.NaturalArithmetic Algebra.Divisibility.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.

Import NaturalIdentities.

(** Formal differences *)

Definition Difference := (N × N)%type.
Definition balanced (a b : Difference) := a.1 + b.2 = b.1 + a.2.
Definition balance_relation (a b : Difference) : HProp :=
  HProp.literal {| carrier := balanced a b; witness := nat_is_set _ _ |}.

Definition balance_transitive (a b c : Difference) :
  balanced a b → balanced b c → balanced a c.
Proof.
  intros p q. unfold balanced in p, q |- *.
  apply (cancel_add b.2). lhs ((a.1+b.2)+c.2). polynomial.
  rewrite p. lhs ((b.1+c.2)+a.2). polynomial.
  rewrite q. polynomial.
Defined.

Definition balance_equivalence : EquivalenceRelation.relation_pred balanced :=
  ((λ a ↦ refl _), ((λ _ _ p ↦ p⁻¹%_eq), balance_transitive)).

Monomorphic Definition Integer : Type@{0} := SetQuotient balanced.
Definition difference (m n : N) : Integer := quot (m,n).
Definition of_nat (m : N) := difference m 0.
Definition integer_set : is_set Integer := quotient_is_set balanced.

Definition difference_effective (a b : Difference) :
  (@quot _ balanced a = quot b) ↔ balanced a b :=
  quotient_effective balance_relation balance_equivalence a b.

Definition of_nat_injective (a b : N) (p : of_nat a = of_nat b) : a=b :=
  ((add_zero a)⁻¹ · (difference_effective (a,0) (b,0)).1 p · add_zero b)%_eq.

Definition sum_pair (a b : Difference) : Difference := (a.1+b.1, a.2+b.2).
Definition neg_pair (a : Difference) : Difference := (a.2,a.1).
Definition product_pair (a b : Difference) : Difference :=
  (a.1*b.1 + a.2*b.2, a.1*b.2 + a.2*b.1).

Definition sum_respects (a b : Difference) (p : balanced a b) (c : Difference) :
  balanced (sum_pair a c) (sum_pair b c).
Proof.
  unfold balanced in p |- *. cbn [sum_pair Sig.pr1 Sig.pr2].
  lhs ((a.1+b.2)+(c.1+c.2)). polynomial. rewrite p. polynomial.
Defined.

Definition product_respects (a b : Difference) (p : balanced a b) (c : Difference) :
  balanced (product_pair a c) (product_pair b c).
Proof.
  unfold balanced in p |- *. cbn [product_pair Sig.pr1 Sig.pr2].
  lhs ((a.1+b.2)*c.1 + (b.1+a.2)*c.2). polynomial.
  refine '(ap (λ t ↦ t*c.1 + (b.1+a.2)*c.2) p ·
         ap (λ t ↦ (b.1+a.2)*c.1 + t*c.2) p⁻¹%_eq · _)%_eq.
  polynomial.
Defined.

Definition sum_commutes (a b : Difference) : balanced (sum_pair a b) (sum_pair b a).
Proof. unfold balanced. cbn [sum_pair Sig.pr1 Sig.pr2]. polynomial. Defined.
Definition product_commutes (a b : Difference) : balanced (product_pair a b) (product_pair b a).
Proof. unfold balanced. cbn [product_pair Sig.pr1 Sig.pr2]. polynomial. Defined.

(* The three descents act on the fixed integer quotient in Type@{0}. Leave
   its inherited levels inferred and take one fresh strict upper bound. *)
Definition integer_add@{h +} : Integer → Integer → Integer :=
  quotient_binary_operation@{0 0 0 0 0 _ _ 0 0 0 0 h _ 0 0 h _ h h _} sum_pair sum_respects
    (λ a b c p ↦ balance_transitive _ _ _ (sum_commutes a b)
      (balance_transitive _ _ _ (sum_respects b c p a) (sum_commutes c a))).
Definition integer_mul@{h +} : Integer → Integer → Integer :=
  quotient_binary_operation@{0 0 0 0 0 _ _ 0 0 0 0 h _ 0 0 h _ h h _} product_pair product_respects
    (λ a b c p ↦ balance_transitive _ _ _ (product_commutes a b)
      (balance_transitive _ _ _ (product_respects b c p a) (product_commutes c a))).
Definition integer_neg@{h +} : Integer → Integer :=
  quotient_map@{0 0 0 0 _ _ 0 0 0 _ _ 0 0 0 h _ 0 h _} balanced balanced neg_pair
    (λ a b p ↦ (add_comm a.2 b.1 · p⁻¹ · add_comm a.1 b.2)%_eq).

Declare Scope formal_difference_scope.
Delimit Scope formal_difference_scope with diff.
Bind Scope formal_difference_scope with Integer.
Infix "⊕" := integer_add (at level 50, left associativity) : formal_difference_scope.
Infix "⊗" := integer_mul (at level 40, left associativity) : formal_difference_scope.
Local Open Scope formal_difference_scope.

Local Definition integer_law1 (f g : Integer → Integer)
  (d : ∏ a, f (quot a) = g (quot a)) : ∏ x, f x = g x :=
  quotient_ind_prop (λ x ↦ HProp.literal {| carrier := _; witness := integer_set (f x) (g x) |}) d.
Local Definition integer_law2 (f g : Integer → Integer → Integer)
  (d : ∏ a b, f (quot a) (quot b) = g (quot a) (quot b)) : ∏ x y, f x y = g x y :=
  quotient_ind_prop2 (λ x y ↦ HProp.literal {| carrier := _; witness := integer_set (f x y) (g x y) |}) d.
Local Definition integer_law3 (f g : Integer → Integer → Integer → Integer)
  (d : ∏ a b c, f (quot a) (quot b) (quot c) = g (quot a) (quot b) (quot c)) :
  ∏ x y z, f x y z = g x y z :=
  quotient_ind_prop3 (λ x y z ↦ HProp.literal {| carrier := _; witness := integer_set (f x y z) (g x y z) |}) d.

Module Balance.
Ltac2 Notation "balance" :=
  apply (@Quotient.cocone Difference balanced); unfold EndoRelatedPair.pred, balanced;
  cbn [sum_pair product_pair neg_pair Sig.pr1 Sig.pr2]; polynomial.
End Balance.
Import Balance.

Definition integer_add_comm : ∏ x y, x ⊕ y = y ⊕ x.
Proof. apply integer_law2. intros a b. exact (Quotient.cocone (sum_commutes a b)). Defined.
Definition integer_add_assoc : ∏ x y z, (x ⊕ y) ⊕ z = x ⊕ (y ⊕ z).
Proof. apply integer_law3. intros a b c. balance. Defined.
Definition integer_add_zero : ∏ x, x ⊕ of_nat 0 = x.
Proof. apply integer_law1. intro a. balance. Defined.
Definition integer_add_neg : ∏ x, x ⊕ integer_neg x = (of_nat 0).
Proof. apply integer_law1. intro a. balance. Defined.
Definition integer_mul_comm : ∏ x y, x ⊗ y = y ⊗ x.
Proof. apply integer_law2. intros a b. exact (Quotient.cocone (product_commutes a b)). Defined.
Definition integer_mul_assoc : ∏ x y z, (x ⊗ y) ⊗ z = x ⊗ (y ⊗ z).
Proof. apply integer_law3. intros a b c. balance. Defined.
Definition integer_mul_one : ∏ x, x ⊗ of_nat 1 = x.
Proof. apply integer_law1. intro a. balance. Defined.
Definition integer_distrib : ∏ x y z, x ⊗ (y ⊕ z) = (x ⊗ y) ⊕ (x ⊗ z).
Proof. apply integer_law3. intros a b c. balance. Defined.
Definition integer_mul_zero : ∏ x, x ⊗ of_nat 0 = (of_nat 0).
Proof. apply integer_law1. intro a. balance. Defined.
Definition neg_mul : ∏ x y, integer_neg x ⊗ y = integer_neg (x ⊗ y).
Proof. apply integer_law2. intros a b. balance. Defined.
Definition neg_neg : ∏ x, integer_neg (integer_neg x) = x.
Proof. apply integer_law1. intro a. balance. Defined.

Definition of_nat_add (a b : N) : of_nat (a+b) = of_nat a ⊕ of_nat b := refl _.
Definition of_nat_mul (a b : N) : of_nat (a*b) = of_nat a ⊗ of_nat b :=
  (ap of_nat (add_zero (a*b))⁻¹%_eq ·
   ap (difference (a*b+0)) (add_zero (a*0) · mul_zero a)⁻¹%_eq)%_eq.

(* Readable proof (universe annotations omitted)
   Definition integer_ring : CommutativeRing :=
     CommutativeRing.literal
       {| carrier := Integer;
          carrier_set := integer_set;
          zero := (of_nat Nat.zero);
          one := (of_nat (Nat.succ Nat.zero));
          add := integer_add;
          neg := integer_neg;
          mul := integer_mul;
          add_comm := integer_add_comm;
          add_assoc := integer_add_assoc;
          add_zero := integer_add_zero;
          add_neg := integer_add_neg;
          mul_comm := integer_mul_comm;
          mul_assoc := integer_mul_assoc;
          mul_one := integer_mul_one;
          distrib := integer_distrib |}.
hottm-pg:207e7bbf91cac17e *)
(* Instantiate all laws at the same concrete operations. The ring has no
   free carrier or motive. Keep the strict upper bound polymorphic. *)
Definition integer_ring@{h | 0 < h} : CommutativeRing@{0} :=
  CommutativeRing.literal
    {| carrier := Integer;
       carrier_set := integer_set@{h};
       zero := (of_nat@{0 0} Nat.zero@{0});
       one := (of_nat@{0 0} (Nat.succ@{0} Nat.zero@{0}));
       add := integer_add@{h};
       neg := integer_neg@{h 0};
       mul := integer_mul@{h 0 0 0 0};
       add_comm := integer_add_comm@{0 h 0 h 0};
       add_assoc := integer_add_assoc@{0 h 0 h 0 0 0 0 0 0 0 0 0 0 0 0};
       add_zero := integer_add_zero@{0 h 0 0 0 h 0 0 0 0 0 0};
       add_neg := integer_add_neg@{0 h 0 0 0 0 h 0 0 0 0 0 0};
       mul_comm := integer_mul_comm@{0 h 0 0 0 0 0 0 0 0 0 h 0 0};
       mul_assoc := integer_mul_assoc@{0 h 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 h 0 0 0
          0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
          0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0
          0 0 0};
       mul_one := integer_mul_one@{0 h 0 0 0 0 0 0 0 h 0 0 0 0 0 0 0 0 0 0 0 0};
       distrib := integer_distrib@{0 h 0 0 0 0 0 0 0 0 0 0 0 0 0 h 0 0 0 0 0 0 0
          0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0} |}.

(** Each integer has exactly one signed representative. The fiber of the
    representation map is a proposition, so dependent quotient induction
    supplies its representative even in data-valued later arguments. *)

Inductive SignedMagnitude : Type@{0} :=
| nonnegative : N → SignedMagnitude
| negative : N → SignedMagnitude.

Definition signed_value : SignedMagnitude → Integer :=
  SignedMagnitude_rect@{0} (λ _ ↦ Integer) of_nat@{0 0}
    (λ n ↦ difference Nat.zero@{0} (Nat.succ@{0} n)).
Definition magnitude : SignedMagnitude → N :=
  SignedMagnitude_rect (λ _ ↦ N) (id N) Nat.succ.

(* Each balance test concerns the same small quotient. The equality
   levels u and v may occur in either order. The proof uses h above
   the target equality and leaves the quotient’s own levels inferred. *)
Definition signed_injective@{u v h +} : ∏ s t,
  @eq@{u} Integer (signed_value s) (signed_value t) → @eq@{v} SignedMagnitude s t.
Proof.
  pose (recover := λ a b c d : Nat@{0} ↦
    (difference_effective@{0 0 0 0 0 0 _ _ h 0 0 0 0 0 0 0 0 0} (a,b) (c,d)).1).
  intros [a|a] [b|b] p.
  - exact (ap nonnegative (of_nat_injective@{v u 0 0 h v v} a b p)).
  - pose (q := recover a 0 0 (Nat.succ b) p).
    exact (initial_to@{v 0 v h} _ (succ_ne_zero@{0 0 0 h 0 0} ((add_succ a b)⁻¹ · q)%_eq)).
  - pose (q := recover b 0 0 (Nat.succ a) p⁻¹%_eq).
    exact (initial_to@{v 0 v h} _ (succ_ne_zero@{0 0 0 h 0 0} ((add_succ b a)⁻¹ · q)%_eq)).
  - exact (ap negative (ap nat_pred (recover 0 (Nat.succ a) 0 (Nat.succ b) p)⁻¹%_eq)).
Defined.

Definition integer_normal_form@{h +} : ∏ z : Integer, ∑ s, signed_value s = z.
Proof.
  refine '(quotient_ind_prop (λ z ↦ HProp.literal {| carrier := ∑ s, signed_value s = z; witness := _ |}) _).
  - intros u v. apply (Equiv.inverse (sigma_eq_equiv u v)).
    refine '(@Sig.pair _ _ (signed_injective@{_ _ h 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0}
      u.1 v.1 (u.2 · v.2⁻¹)%_eq) _).
    apply integer_set.
  - intros [a b]. revert a. elim b using Nat.Nat_rect.
    + intro a. exact (nonnegative a,refl _).
    + intros k row [|a].
      * exact (negative k,refl _).
      * exists (row a).1. refine '((row a).2 · _)%_eq.
        apply (@Quotient.cocone Difference balanced). exact (add_succ a k).
Defined.

(* The signed representative is small. Keep the output of magnitude
   independent of the two strict steps for its construction. *)
Definition absolute@{h +} (z : Integer) :=
  magnitude (integer_normal_form@{h h 0 0 0 h 0} z).1.
Definition abs_signed@{h +} (s : SignedMagnitude) : absolute (signed_value s) = magnitude s :=
  ap magnitude (signed_injective@{_ _ h 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0}
    _ _ (integer_normal_form (signed_value s)).2).
Definition abs_nat (n : N) : absolute (of_nat n) = n := abs_signed (nonnegative n).
Definition abs_neg_nat (n : N) : absolute (integer_neg (of_nat n)) = n.
Proof.
  elim n using Nat.Nat_rect.
  - exact (abs_nat 0).
  - intros k _. exact (abs_signed (negative k)).
Defined.

Definition integer_sign_cases (P : Integer → Type)
  (pos : ∏ n, P (of_nat n)) (neg : ∏ n, P (integer_neg (of_nat n))) : ∏ z, P z :=
  λ z ↦ transport P (integer_normal_form z).2
    (SignedMagnitude_rect (λ s ↦ P (signed_value s)) pos (λ n ↦ neg (Nat.succ n))
      (integer_normal_form z).1).

Definition abs_neg : ∏ z, absolute (integer_neg z) = absolute z.
Proof.
  apply integer_sign_cases.
  - intro n. exact (abs_neg_nat n · (abs_nat n)⁻¹)%_eq.
  - intro n. exact (ap absolute (neg_neg (of_nat n)) · abs_nat n · (abs_neg_nat n)⁻¹)%_eq.
Defined.

Definition mul_neg (x y : Integer) : x ⊗ integer_neg y = integer_neg (x ⊗ y) :=
  (integer_mul_comm _ _ · neg_mul y x · ap integer_neg (integer_mul_comm y x))%_eq.

Local Definition abs_nat_product (a : N) : ∏ y, absolute (of_nat a ⊗ y) = a * absolute y.
Proof.
  refine '(integer_sign_cases (λ y ↦ absolute (of_nat a ⊗ y) = a * absolute y) _ _).
  - intro b. rewrite (abs_nat b). exact (ap absolute (of_nat_mul a b)⁻¹%_eq · abs_nat (a*b))%_eq.
  - intro b. rewrite (mul_neg (of_nat a) (of_nat b)). rewrite (abs_neg (of_nat a ⊗ of_nat b)).
    rewrite (abs_neg_nat b). exact (ap absolute (of_nat_mul a b)⁻¹%_eq · abs_nat (a*b))%_eq.
Defined.

Definition abs_mul@{h +} : ∏ x y, absolute (x ⊗ y) = absolute x * absolute y.
(* Readable proof (universe annotations omitted)
   Proof.
     (* Both signs reduce to the same calculation on natural multiples.
        Keep its input and output instances free. *)
     pose (natural_case := abs_nat_product).
     refine '(integer_sign_cases (λ x ↦ ∏ y, absolute (x ⊗ y) = absolute x * absolute y) _ _).
     - intros a y. rewrite (abs_nat a). exact (natural_case a y).
     - intros a y. rewrite (neg_mul (of_nat a) y). rewrite (abs_neg (of_nat a ⊗ y)).
       rewrite (abs_neg_nat a). exact (natural_case a y).
     Specialize Proof Universes 2000000.
   Defined.
hottm-pg:4817644290d097d4 *)
Proof.
  (* Both signs reduce to the same calculation on natural multiples.
     Keep its input and output instances free. *)
  pose (natural_case := abs_nat_product@{_ _ _ _ _ _ _ _ 0 h h 0 0 0 0 0 0 0 0 0
    0 0 0 0 0 0 0 0 0 0 0 h 0 0 0 0 0 0 0 h
    0 0 0 0 0 0 0 h 0 0 0 0 0 h h 0 0 0 0 0
    0 0 0 0 h 0 0 0 0 0 0 0 0 0 0 0 0}).
  refine '(integer_sign_cases (λ x ↦ ∏ y, absolute (x ⊗ y) = absolute x * absolute y) _ _).
  - intros a y. rewrite (abs_nat@{_ _ _ _ 0} a). exact (natural_case a y).
  - intros a y. rewrite (neg_mul (of_nat a) y). rewrite (abs_neg (of_nat a ⊗ y)).
    rewrite (abs_neg_nat@{_ _ _ 0 _ 0 0} a). exact (natural_case a y).
  Specialize Proof Universes 2000000.
Defined.

Definition abs_zero : ∏ z, absolute z = 0 → z = (of_nat 0).
Proof.
  refine '(integer_sign_cases (λ z ↦ absolute z = 0 → z=of_nat 0) _ _).
  - intros n p. exact (ap of_nat ((abs_nat n)⁻¹ · p)%_eq).
  - intros n p. exact (ap (λ k ↦ integer_neg (of_nat k)) ((abs_neg_nat n)⁻¹ · p)%_eq).
Defined.
Definition integer_nontrivial (p : of_nat 1=of_nat 0) : Zero := succ_ne_zero (of_nat_injective 1 0 p).

Definition integer_zero_product (x y : Integer) (p : x ⊗ y = (of_nat 0)) :
  Sum (x=of_nat 0) (y=of_nat 0).
Proof.
  elim (natural_zero_product _ _ ((abs_mul x y)⁻¹ · ap absolute p · abs_nat 0)%_eq) using Sum.Sum_rect.
  - intro h. exact (Sum.inl (abs_zero x h)).
  - intro h. exact (Sum.inr (abs_zero y h)).
Defined.

Definition difference_zero (x y : Integer) (p : x ⊕ integer_neg y = (of_nat 0)) : x=y.
Proof.
  refine '((integer_add_zero x)⁻¹ · ap (integer_add x) (integer_add_neg y)⁻¹%_eq · _)%_eq.
  rewrite (integer_add_comm y (integer_neg y)). rewrite <- (integer_add_assoc x (integer_neg y) y).
  rewrite p. exact (integer_add_comm (of_nat 0) y · integer_add_zero y)%_eq.
Defined.

Definition integer_cancel (a : Integer) (nz : (a=of_nat 0) → Zero) (x y : Integer)
  (p : a ⊗ x = a ⊗ y) : x=y.
Proof.
  pose (q := (integer_distrib a x (integer_neg y) · ap (integer_add (a ⊗ x)) (mul_neg a y) ·
    ap (λ t ↦ t ⊕ integer_neg (a ⊗ y)) p · integer_add_neg (a ⊗ y))%_eq).
  elim (integer_zero_product a (x ⊕ integer_neg y) q) using Sum.Sum_rect.
  - intro h. exact (initial_to _ (nz h)).
  - exact (difference_zero x y).
Defined.
Definition integer_domain : IntegralDomainStructure integer_ring :=
  @IntegralDomainStructure.literal integer_ring
    {| nontrivial := integer_nontrivial;
       cancel := integer_cancel |}.

Definition integer_unit_abs (x : Integer) (h : unit integer_ring x) : absolute x = 1 :=
  one_product _ _ ((abs_mul x h.1)⁻¹ · ap absolute h.2⁻¹%_eq · abs_nat 1)%_eq.

Definition integer_unit_sign : ∏ x, absolute x = 1 → Sum (x=of_nat 1) (x=integer_neg (of_nat 1)).
Proof.
  refine '(integer_sign_cases (λ x ↦ absolute x=1 → Sum (x=of_nat 1) (x=integer_neg (of_nat 1))) _ _).
  - intros n h. exact (Sum.inl (ap of_nat ((abs_nat n)⁻¹ · h)%_eq)).
  - intros n h. exact (Sum.inr (ap (λ k ↦ integer_neg (of_nat k)) ((abs_neg_nat n)⁻¹ · h)%_eq)).
Defined.
Definition neg_one_unit : unit integer_ring (integer_neg (of_nat 1)).
Proof. exists (integer_neg (of_nat 1)). balance. Defined.

Definition units_of_integers (x : Integer) : unit integer_ring x ↔ Sum (x=of_nat 1) (x=integer_neg (of_nat 1)).
Proof.
  apply Sig.pair.
  - intro h. exact (integer_unit_sign x (integer_unit_abs x h)).
  - intros [p|p].
    + exact (transport (unit integer_ring) p⁻¹%_eq (one_unit integer_ring)).
    + exact (transport (unit integer_ring) p⁻¹%_eq neg_one_unit).
Defined.

Definition unit_of_abs_one (x : Integer) (p : absolute x=1) : unit integer_ring x :=
  (units_of_integers x).2 (integer_unit_sign x p).

(** The order inherited from the nonnegative cone. An inequality records
    the natural distance from its left endpoint to its right endpoint. *)

Definition integer_le (x y : Integer) := ∑ d : N, y = x ⊕ of_nat d.
Definition integer_lt (x y : Integer) := ∑ d : N, y = x ⊕ of_nat (Nat.succ d).

Definition cancel_integer_add (x y z : Integer) (p : x ⊕ y = x ⊕ z) : y=z.
Proof.
  assert (undo : ∏ t, integer_neg x ⊕ (x ⊕ t) = t).
  { intro t. refine '((integer_add_assoc _ _ _)⁻¹ · _)%_eq.
    rewrite (integer_add_comm (integer_neg x) x). rewrite (integer_add_neg x).
    exact (integer_add_comm _ _ · integer_add_zero t)%_eq. }
  exact ((undo y)⁻¹ · ap (integer_add (integer_neg x)) p · undo z)%_eq.
Defined.

Definition integer_le_refl (x : Integer) : integer_le x x := (0,(integer_add_zero x)⁻¹%_eq).
Definition integer_le_trans (x y z : Integer) (h : integer_le x y) (k : integer_le y z) : integer_le x z :=
  (h.1+k.1,(k.2 · ap (λ t ↦ t ⊕ of_nat k.1) h.2 · integer_add_assoc x _ _ ·
    ap (integer_add x) (of_nat_add h.1 k.1)⁻¹%_eq)%_eq).
Definition integer_le_antisym (x y : Integer) (h : integer_le x y) (k : integer_le y x) : x=y.
Proof.
  pose (loop := integer_le_trans x y x h k).
  pose (sum_zero := of_nat_injective (h.1+k.1) 0
    (cancel_integer_add x _ _ (loop.2⁻¹ · (integer_add_zero x)⁻¹)%_eq)).
  assert (left_zero : ∏ a b : N, a+b=0 → a=0).
  { intros [|a] b p. exact (refl _). exact (initial_to _ (succ_ne_zero p)). }
  exact ((h.2 · ap (λ t ↦ x ⊕ of_nat t) (left_zero _ _ sum_zero) · integer_add_zero x)⁻¹%_eq).
Defined.

Definition of_nat_order (m n : N) : nat_le m n ↔ integer_le (of_nat m) (of_nat n).
Proof.
  apply Sig.pair.
  - intros [d p]. exact (d,(ap of_nat p⁻¹%_eq · of_nat_add m d)%_eq).
  - intros [d p]. exact (d,of_nat_injective _ _ (of_nat_add m d · p⁻¹)%_eq).
Defined.

Definition integer_add_swap x y z : x ⊕ (y ⊕ z) = y ⊕ (x ⊕ z) :=
  ((integer_add_assoc x y z)⁻¹ · ap (λ t ↦ t ⊕ z) (integer_add_comm x y) · integer_add_assoc y x z)%_eq.
Definition integer_mul_swap x y z : x ⊗ (y ⊗ z) = y ⊗ (x ⊗ z) :=
  ((integer_mul_assoc x y z)⁻¹ · ap (λ t ↦ t ⊗ z) (integer_mul_comm x y) · integer_mul_assoc y x z)%_eq.
Definition integer_distrib_right x y z : (x ⊕ y) ⊗ z = x ⊗ z ⊕ y ⊗ z.
Proof. rewrite (integer_mul_comm (x ⊕ y) z). rewrite (integer_distrib z x y).
  rewrite (integer_mul_comm z x). rewrite (integer_mul_comm z y). exact (refl _). Defined.
Definition zero_add x := (integer_add_comm (of_nat 0) x · integer_add_zero x)%_eq.
Definition zero_mul x := (integer_mul_comm (of_nat 0) x · integer_mul_zero x)%_eq.
Definition one_mul x := (integer_mul_comm (of_nat 1) x · integer_mul_one x)%_eq.

Definition cancel_natural_mul (a : N) (nz : (a=0) → Zero) (b c : N) (e : a*b=a*c) : b=c :=
  of_nat_injective b c (integer_cancel (of_nat a) (λ p ↦ nz (of_nat_injective a 0 p)) _ _
    ((of_nat_mul a b)⁻¹ · ap of_nat e · of_nat_mul a c)%_eq).

Derive Branches SignedMagnitude.
