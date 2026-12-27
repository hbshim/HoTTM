(* Unique factorization in the ring of formal differences of natural numbers. *)
From HoTTM Require Import Foundation.

Local Notation N := Nat.
Local Open Scope nat_scope.


(** Arithmetic of the natural numbers *)

Definition add_zero (a : N) : a + 0 = a.
Proof.
  elim a.
  - simpl. refl 0.
  - intros n H. lhs (Nat.succ (n + 0)). apply (ap Nat.succ). exact H.
Defined.

Definition add_succ (a b : N) : a + Nat.succ b = Nat.succ (a + b).
Proof.
  elim a.
  - lhs (Nat.succ (0 + b)). apply (ap Nat.succ). refl (0 + b).
  - clear a. intros a H.
    lhs (Nat.succ (a + Nat.succ b)).
    rhs (Nat.succ (Nat.succ (a+b))).
    apply (ap Nat.succ). exact H.
Defined.

Definition add_comm (a b : N) : a + b = b + a.
Proof.
  elim a.
  - exact (add_zero b)⁻¹%_eq.
  - intros n H. lhs (Nat.succ (n + b)).
    rhs (Nat.succ (b + n)). { exact (add_succ b n)⁻¹%_eq. }
    exact (ap Nat.succ H).
Defined.

Definition add_assoc (a b c : N) : (a + b) + c = a + (b + c).
Proof.
  elim a.
  - simpl. refl (b+c).
  - clear a; intros a H.
    lhs (Nat.succ (a+b+c)).
    rhs (Nat.succ (a+(b+c))).
    exact (ap Nat.succ H).
Defined.

Definition add_swap (a b c : N) : a + (b + c) = b + (a + c).
Proof.
  rewrite <- (add_assoc a b c).
  rewrite (add_comm a b).
  exact (add_assoc b a c).
  (* elim c. *)
  (* - lhs (a + b). { apply (ap (λ x ↦ a + x)). exact (add_zero b). } *)
  (*   rhs (b + a). { apply (ap (λ x ↦ b + x)). exact (add_zero a)⁻¹%_eq. } *)
  (*   exact (add_comm a b). *)
  (* - clear c; intros c H. *)
  (*   lhs (Nat.succ (a + (b + c))). *)
  (*   { lhs (a + Nat.succ (b + c)). *)
  (*     { apply (ap (λ x ↦ a + x)). exact (add_succ b c). } *)
  (*     lhs (Nat.succ (a + (b + c))). { exact (add_succ a (b + c)). } *)
  (*     apply (ap Nat.succ). refl (a + (b + c)). } *)
  (*   rhs (Nat.succ (b + (a + c))). *)
  (*   { rhs (b + Nat.succ (a + c)). *)
  (*     { apply (ap (λ x ↦ b + x)). exact (add_succ a c)⁻¹%_eq. } *)
  (*     rhs (Nat.succ (b + (a + c))). { exact (add_succ b (a + c))⁻¹%_eq. } *)
  (*     apply (ap Nat.succ). refl (b + (a + c)). } *)
  (*   exact (ap Nat.succ H). *)
Defined.

(* Definition nat_mul (a b : N) : N. *)
(*   Check (Nat.Nat_rect (λ _ ↦ N) 0). *)
(*   := Nat.Nat_rect (λ _ ↦ N) 0 (λ _ t ↦ b + t) a. *)
(* Local Infix "*" := nat_mul. *)

Fixpoint nat_mul (a b: N): N :=
  match a with
  | Nat.zero => 0
  | Nat.succ a0 => (b + (nat_mul a0 b))
  end.
Local Infix "*" := nat_mul : nat_scope.

Definition mul_zero (a : N): a * 0 = 0.
Proof.
  elim a. clear a.
  - simpl. refl 0.
  - intros a0 H. simpl. exact H.
Defined.

Definition mul_succ (a b : N) : a * Nat.succ b = a + a * b.
Proof.
  elim a using Nat.Nat_rect.
  - clear a. simpl. refl 0.
  - clear a; intros a H.
    lhs ((Nat.succ b) + a * Nat.succ b). lhs (Nat.succ (b + a * Nat.succ b)).
    rhs (Nat.succ a + (b + a * b)). rhs (Nat.succ (a + (b + a * b))).
    apply (ap Nat.succ).
    rhs (b + (a + a*b)). exact (add_swap b a (a*b)).
    exact (ap (λ x ↦ b + x) H).
Defined.

Definition mul_comm (a b : N) : a * b = b * a.
Proof.
  elim a using Nat.Nat_rect.
  - clear a. simpl. exact (mul_zero b)⁻¹%_eq.
  - clear a; intros a H.
    lhs (b + a*b).
    rhs (b + b*a). { exact (mul_succ b a)⁻¹%_eq. }
    exact (ap (λ x ↦ b + x) H).
Defined.

Goal ∏ (a:N), 1 * a = a.
Proof. intros a. simpl. exact (add_zero a).
Defined.

Definition mul_one (a : N) : a * 1 = a.
Proof.
  lhs (1 * a). { exact (mul_comm a 1). } simpl.
  exact (add_zero a).
Defined.

Definition mul_add (a b c : N) : (a + b) * c = a * c + b * c.
Proof.
  elim a using Nat.Nat_rect.
  - exact (refl _).
  - intros n h. exact (ap (nat_add c) h · (add_assoc c (n*c) (b*c))⁻¹)%_eq.
Defined.

Definition add_mul (a b c : N) : a * (b + c) = a*b + a*c.
Proof.
  rewrite (mul_comm a (b+c)). rewrite (mul_add b c a).
  rewrite (mul_comm b a). rewrite (mul_comm c a). exact (refl _).
Defined.

Definition mul_assoc (a b c : N) : (a*b)*c = a*(b*c).
Proof.
  elim a using Nat.Nat_rect.
  - exact (refl _).
  - intros n h. exact (mul_add b (n*b) c · ap (nat_add (b*c)) h)%_eq.
Defined.

Definition nat_pred : N → N := Nat.Nat_rect (λ _ ↦ N) 0 (λ n _ ↦ n).
Definition succ_ne_zero {n : N} (p : Nat.succ n = 0) : Zero :=
  transport (Nat.Nat_rect (λ _ ↦ Type) Zero (λ _ _ ↦ One)) p One.pt.

Definition cancel_add (a b c : N) : a+b = a+c → b=c :=
  Nat.Nat_rect (λ a ↦ a+b = a+c → b=c) (id (b=c))
    (λ _ h p ↦ h (ap nat_pred p)) a.

(* The diagonal code for natural numbers is a proposition. Decoding after
   encoding is the identity by path induction. *)
Definition nat_code : N → N → HProp :=
  Nat.Nat_rect (λ _ ↦ N → HProp)
    (Nat.Nat_rect (λ _ ↦ HProp) unit_prop (λ _ _ ↦ empty_prop))
    (λ _ row ↦ Nat.Nat_rect (λ _ ↦ HProp) empty_prop (λ n _ ↦ row n)).

Definition nat_code_refl : ∏ n, nat_code n n :=
  Nat.Nat_rect (λ n ↦ nat_code n n) One.pt (λ _ h ↦ h).

Definition nat_decode : ∏ n m, nat_code n m → n=m.
Proof.
  refine '(Nat.Nat_rect (λ n ↦ ∏ m, nat_code n m → n=m) _ _).
  - intros [|m]. exact (λ _ ↦ refl 0). exact (initial_to _).
  - intros n row [|m]. exact (initial_to _). exact (λ h ↦ ap Nat.succ (row m h)).
Defined.

Definition nat_decode_refl : ∏ n, nat_decode n n (nat_code_refl n) = refl n :=
  Nat.Nat_rect (λ n ↦ nat_decode n n (nat_code_refl n) = refl n)
    (refl _) (λ n h ↦ ap (ap Nat.succ) h).

Definition nat_decode_encode {n m : N} (p : n=m) :
  nat_decode n m (transport (λ k ↦ HProp.carrier (nat_code n k)) p (nat_code_refl n)) = p.
Proof. elim p using eq_rect. exact nat_decode_refl. Defined.

Definition nat_is_set : is_set N.
Proof.
  intros n m p q. refine '((nat_decode_encode p)⁻¹ · _ · nat_decode_encode q)%_eq. apply (ap (nat_decode n m)). apply (HProp.witness (nat_code n m)).
Defined.

(* Polynomial identities below only need distributivity and permutation of
   summands and factors. Each rearrangement builds a native equality path. *)
Definition mul_swap (a b c : N) : a*(b*c) = b*(a*c) :=
  ((mul_assoc a b c)⁻¹ · ap (λ t ↦ t*c) (mul_comm a b) · mul_assoc b a c)%_eq.

Local Ltac2 sum_view t :=
  lazy_match! t with | nat_add ?a ?b => Some (a,b) | _ => None end.
Local Ltac2 product_view t :=
  lazy_match! t with | nat_mul ?a ?b => Some (a,b) | _ => None end.
Local Ltac2 identical a b :=
  let () := unify $a $b in constr:(refl $a).

Local Ltac2 rec extract_term op view comm swap atom x t :=
  match view t with
  | None => (None, atom t x)
  | Some pair =>
    let (a,b) := pair in
    Control.plus (fun () =>
      let p := atom a x in (Some b, constr:(ap (λ z ↦ $op z $b) $p)))
    (fun _ =>
      let (rest,p) := extract_term op view comm swap atom x b in
      match rest with
      | None => (Some a, constr:((ap ($op $a) $p · $comm $a $x)%_eq))
      | Some r => (Some (constr:($op $a $r)),
                    constr:((ap ($op $a) $p · $swap $a $x $r)%_eq))
      end)
  end.

Local Ltac2 rec align_terms op view comm swap atom x y :=
  match view x with
  | None => atom x y
  | Some pair =>
    let (a,b) := pair in
    let (rest,p) := extract_term op view comm swap atom a y in
    match rest with
    | None => Control.zero (Tactic_failure None)
    | Some r => let q := align_terms op view comm swap atom b r in
                constr:((ap ($op $a) $q · (Eq.inv $p))%_eq)
    end
  end.

Local Ltac2 expand_polynomial () :=
  repeat (lazy_match! goal with
    | [ |- context [(?a + ?b) * ?c] ] => rewrite (mul_add $a $b $c)
    | [ |- context [?a * (?b + ?c)] ] => rewrite (add_mul $a $b $c)
    | [ |- context [(?a * ?b) * ?c] ] => rewrite (mul_assoc $a $b $c)
    | [ |- context [(?a + ?b) + ?c] ] => rewrite (add_assoc $a $b $c)
    | [ |- context [?a * 0] ] => rewrite (mul_zero $a)
    | [ |- context [0 * _] ] => cbn [nat_mul Nat.Nat_rect]
    | [ |- context [?a * 1] ] => rewrite (mul_one $a)
    | [ |- context [1 * ?a] ] => rewrite (add_zero $a : 1 * $a = $a)
    | [ |- context [?a + 0] ] => rewrite (add_zero $a)
    | [ |- context [0 + _] ] => cbn [nat_add]
    end; cbv beta).
Local Ltac2 Notation "polynomial" :=
  cbv beta; expand_polynomial ();
  lazy_match! Control.goal () with
  | @eq _ ?x ?y =>
    let monomial := align_terms constr:(nat_mul) product_view constr:(mul_comm)
                                constr:(mul_swap) identical in
    let path := align_terms constr:(nat_add) sum_view constr:(add_comm) constr:(add_swap) monomial x y in
    exact $path
  end.

(* Rigid instances reproduce the open sums inside the monomorphic integer quotient. *)
Section PolynomialUniverses.
  Universes i j t. Constraint Set < i, i < j, j < t.
  Context (a b c d : Nat@{t}).
  Goal Nat.add@{i j} ((a + b) + c) d = Nat.add@{i j} (a + (b + c)) d.
  Proof. polynomial. Defined.
  Goal (a + b) * c = c * a + c * b.
  Proof. polynomial. Defined.
End PolynomialUniverses.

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

Monomorphic Definition Integer : Set := SetQuotient balanced.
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

Definition integer_add : Integer → Integer → Integer :=
  quotient_binary_operation sum_pair sum_respects
    (λ a b c p ↦ balance_transitive _ _ _ (sum_commutes a b)
      (balance_transitive _ _ _ (sum_respects b c p a) (sum_commutes c a))).
Definition integer_mul : Integer → Integer → Integer :=
  quotient_binary_operation product_pair product_respects
    (λ a b c p ↦ balance_transitive _ _ _ (product_commutes a b)
      (balance_transitive _ _ _ (product_respects b c p a) (product_commutes c a))).
Definition integer_neg : Integer → Integer :=
  quotient_map balanced balanced neg_pair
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

Local Ltac2 Notation "balance" :=
  apply (@Quotient.cocone Difference balanced); unfold EndoRelatedPair.pred, balanced;
  cbn [sum_pair product_pair neg_pair Sig.pr1 Sig.pr2]; polynomial.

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

Prod Inductive CommutativeRing :=
  carrier :> Type;
  carrier_set : is_set carrier;
  zero : carrier;
  one : carrier;
  add : carrier → carrier → carrier;
  neg : carrier → carrier;
  mul : carrier → carrier → carrier;
  add_comm : ∏ x y, add x y = add y x;
  add_assoc : ∏ x y z, add (add x y) z = add x (add y z);
  add_zero : ∏ x, add x zero = x;
  add_neg : ∏ x, add x (neg x) = zero;
  mul_comm : ∏ x y, mul x y = mul y x;
  mul_assoc : ∏ x y z, mul (mul x y) z = mul x (mul y z);
  mul_one : ∏ x, mul x one = x;
  distrib : ∏ x y z, mul x (add y z) = add (mul x y) (mul x z).
Definition integer_ring : CommutativeRing@{Set} :=
  CommutativeRing.literal
    {| carrier := Integer;
       carrier_set := integer_set;
       zero := (of_nat 0);
       one := (of_nat 1);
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

(** Order, descent and division on natural numbers *)

Definition compare_gap : ∏ a b : N, Sum (nat_le a b) (nat_lt b a).
Proof.
  refine '(Nat.Nat_rect (λ a ↦ ∏ b, Sum (nat_le a b) (nat_lt b a)) _ _).
  - intro b. exact (Sum.inl (b,refl b)).
  - intros a row [|b].
    + exact (Sum.inr (a,refl _)).
    + elim (row b) using Sum.Sum_rect.
      * intros [d p]. exact (Sum.inl (d,ap Nat.succ p)).
      * intros [d p]. exact (Sum.inr (d,ap Nat.succ p)).
Defined.

Definition le_cases {a b : N} (h : nat_le a b) : Sum (a=b) (nat_lt a b).
Proof.
  elim h using Sig.Sig_rect. intros [|d] p.
  - exact (Sum.inl ((add_zero a)⁻¹ · p)%_eq).
  - exact (Sum.inr (d,((add_succ a d)⁻¹ · p)%_eq)).
Defined.

Definition nat_eq_dec (a b : N) : Sum (a=b) ((a=b) → Zero).
Proof.
  assert (apart : ∏ k d : N, (Nat.succ k+d=k) → Zero).
  { refine '(Nat.Nat_rect (λ k ↦ ∏ d, (Nat.succ k+d=k) → Zero) _ _).
    - intros d p. exact (succ_ne_zero p).
    - intros k h d p. exact (h d (ap nat_pred p)). }
  elim (compare_gap a b) using Sum.Sum_rect.
  - intro h. elim (le_cases h) using Sum.Sum_rect.
    + intro p. exact (Sum.inl p).
    + intros [d p]. exact (Sum.inr (λ q ↦ apart a d (p · q⁻¹)%_eq)).
  - intros [d p]. exact (Sum.inr (λ q ↦ apart b d (p · q)%_eq)).
Defined.

Definition nat_strong_induction (P : N → Type)
  (step : ∏ n, (∏ k, nat_lt k n → P k) → P n) : ∏ n, P n.
Proof.
  assert (lower : ∏ n k, nat_lt k n → P k).
  { refine '(Nat.Nat_rect (λ n ↦ ∏ k, nat_lt k n → P k) _ _).
    - intros k [d p]. exact (initial_to _ (succ_ne_zero p)).
    - intros n h k [d p]. elim (le_cases (a:=k) (b:=n) (d,ap nat_pred p)) using Sum.Sum_rect.
      + intro q. exact (transport P q⁻¹%_eq (step n h)).
      + exact (h k). }
  exact (λ n ↦ step n (lower n)).
Defined.

Definition natural_division (a d : N) :
  ∑ q r : N, (a = (Nat.succ d)*q + r) × nat_lt r (Nat.succ d).
Proof.
  revert a. apply nat_strong_induction. intros n smaller.
  elim (compare_gap (Nat.succ d) n) using Sum.Sum_rect.
  - intros [k p]. assert (below : nat_lt k n).
    { exists d. exact (ap Nat.succ (add_comm k d) · p)%_eq. }
    pose (v := smaller k below). exists (Nat.succ v.1). exists v.2.1.
    apply Sig.pair.
    + refine '(p⁻¹ · ap (nat_add (Nat.succ d)) v.2.2.1 · _)%_eq.
      rewrite (mul_succ (Nat.succ d) v.1). polynomial.
    + exact v.2.2.2.
  - intro h. exists 0. exists n. apply Sig.pair.
    + rewrite (mul_zero (Nat.succ d)). exact (refl _).
    + exact h.
Defined.

(** Each integer has exactly one signed representative. The fiber of the
    representation map is a proposition, so dependent quotient induction
    supplies its representative even in data-valued later arguments. *)

Inductive SignedMagnitude : Set :=
| nonnegative : N → SignedMagnitude
| negative : N → SignedMagnitude.

Definition signed_value : SignedMagnitude → Integer :=
  SignedMagnitude_rect (λ _ ↦ Integer) of_nat (λ n ↦ difference 0 (Nat.succ n)).
Definition magnitude : SignedMagnitude → N :=
  SignedMagnitude_rect (λ _ ↦ N) (id N) Nat.succ.

Definition signed_injective : ∏ s t, signed_value s = signed_value t → s=t.
Proof.
  intros [a|a] [b|b] p.
  - exact (ap nonnegative (of_nat_injective a b p)).
  - pose (q := (difference_effective (a,0) (0,Nat.succ b)).1 p).
    exact (initial_to _ (succ_ne_zero ((add_succ a b)⁻¹ · q)%_eq)).
  - pose (q := (difference_effective (b,0) (0,Nat.succ a)).1 p⁻¹%_eq).
    exact (initial_to _ (succ_ne_zero ((add_succ b a)⁻¹ · q)%_eq)).
  - exact (ap negative (ap nat_pred ((difference_effective (0,Nat.succ a) (0,Nat.succ b)).1 p)⁻¹%_eq)).
Defined.

Definition integer_normal_form : ∏ z : Integer, ∑ s, signed_value s = z.
Proof.
  refine '(quotient_ind_prop (λ z ↦ HProp.literal {| carrier := ∑ s, signed_value s = z; witness := _ |}) _).
  - intros u v. apply (Equiv.inverse (sigma_eq_equiv u v)).
    refine '(@Sig.pair _ _ (signed_injective u.1 v.1 (u.2 · v.2⁻¹)%_eq) _).
    apply integer_set.
  - intros [a b]. revert a. elim b using Nat.Nat_rect.
    + intro a. exact (nonnegative a,refl _).
    + intros k row [|a].
      * exact (negative k,refl _).
      * exists (row a).1. refine '((row a).2 · _)%_eq.
        apply (@Quotient.cocone Difference balanced). exact (add_succ a k).
Defined.

Definition absolute (z : Integer) := magnitude (integer_normal_form z).1.
Definition abs_signed (s : SignedMagnitude) : absolute (signed_value s) = magnitude s :=
  ap magnitude (signed_injective _ _ (integer_normal_form (signed_value s)).2).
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

Definition abs_mul : ∏ x y, absolute (x ⊗ y) = absolute x * absolute y.
Proof.
  refine '(integer_sign_cases (λ x ↦ ∏ y, absolute (x ⊗ y) = absolute x * absolute y) _ _).
  - intros a y. rewrite (abs_nat a). exact (abs_nat_product a y).
  - intros a y. rewrite (neg_mul (of_nat a) y). rewrite (abs_neg (of_nat a ⊗ y)).
    rewrite (abs_neg_nat a). exact (abs_nat_product a y).
Defined.

(** Divisibility in a commutative ring. A divisibility witness records the
    cofactor. For a nonzero divisor in a domain that cofactor is unique. *)

Definition divides (R : CommutativeRing) (a b : CommutativeRing.carrier R) :=
  ∑ c, b = CommutativeRing.mul R a c.
Definition unit (R : CommutativeRing) (a : CommutativeRing.carrier R) :=
  divides R a (CommutativeRing.one R).
Definition associated (R : CommutativeRing) (a b : CommutativeRing.carrier R) :=
  ∑ u, unit R u × (a = CommutativeRing.mul R u b).
Definition irreducible (R : CommutativeRing) (p : CommutativeRing.carrier R) :=
  ((p = CommutativeRing.zero R) → Zero) × ((unit R p → Zero) ×
  (∏ a b, p = CommutativeRing.mul R a b → Sum (unit R a) (unit R b))).
Definition prime (R : CommutativeRing) (p : CommutativeRing.carrier R) :=
  ((p = CommutativeRing.zero R) → Zero) × ((unit R p → Zero) ×
  (∏ a b, divides R p (CommutativeRing.mul R a b) → Sum (divides R p a) (divides R p b))).

Definition divides_refl (R : CommutativeRing) (a : CommutativeRing.carrier R) :
  divides R a a := (CommutativeRing.one R,(CommutativeRing.mul_one R a)⁻¹%_eq).
Definition divides_trans (R : CommutativeRing) (a b c : CommutativeRing.carrier R)
  (h : divides R a b) (k : divides R b c) : divides R a c :=
  (CommutativeRing.mul R h.1 k.1,
    (k.2 · ap (λ t ↦ CommutativeRing.mul R t k.1) h.2 · CommutativeRing.mul_assoc R a h.1 k.1)%_eq).
Definition one_unit (R : CommutativeRing) : unit R (CommutativeRing.one R) :=
  divides_refl R (CommutativeRing.one R).

Prod Inductive IntegralDomainStructure (R : CommutativeRing) :=
  nontrivial : (CommutativeRing.one R = CommutativeRing.zero R) → Zero;
  cancel : ∏ a, ((a = CommutativeRing.zero R) → Zero) →
    ∏ x y, CommutativeRing.mul R a x = CommutativeRing.mul R a y → x=y.

Definition abs_zero : ∏ z, absolute z = 0 → z = (of_nat 0).
Proof.
  refine '(integer_sign_cases (λ z ↦ absolute z = 0 → z=of_nat 0) _ _).
  - intros n p. exact (ap of_nat ((abs_nat n)⁻¹ · p)%_eq).
  - intros n p. exact (ap (λ k ↦ integer_neg (of_nat k)) ((abs_neg_nat n)⁻¹ · p)%_eq).
Defined.
Definition integer_nontrivial (p : of_nat 1=of_nat 0) : Zero := succ_ne_zero (of_nat_injective 1 0 p).

Definition natural_zero_product : ∏ a b : N, a*b=0 → Sum (a=0) (b=0).
Proof.
  intros [|a] [|b] p.
  - exact (Sum.inl (refl _)).
  - exact (Sum.inl (refl _)).
  - exact (Sum.inr (refl _)).
  - exact (initial_to _ (succ_ne_zero p)).
Defined.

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

Local Definition one_product : ∏ a b : N, a*b=1 → a=1.
Proof.
  intros [|[|a]] [|b] p.
  - exact (initial_to _ (succ_ne_zero p⁻¹%_eq)).
  - exact (initial_to _ (succ_ne_zero p⁻¹%_eq)).
  - exact (refl _).
  - exact (refl _).
  - exact (initial_to _ (succ_ne_zero (p⁻¹ · mul_zero (Nat.succ (Nat.succ a)))%_eq)).
  - change (Nat.succ (b + (Nat.succ a)*(Nat.succ b)) = 1) in p.
    assert (q : b + Nat.succ (b + a*(Nat.succ b)) = 0) by exact (ap nat_pred p).
    exact (initial_to _ (succ_ne_zero ((add_succ b (b+a*(Nat.succ b)))⁻¹ · q)%_eq)).
Defined.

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

(** Euclidean division, including a nonnegative remainder for a negative
    dividend. Dividing the predecessor of its magnitude avoids a separate
    exact-divisibility exception in the negative case. *)

Local Definition negative_division (n d : N) :
  ∑ q : Integer, ∑ r : N, (integer_neg (of_nat (Nat.succ n)) = of_nat (Nat.succ d) ⊗ q ⊕ of_nat r) × nat_lt r (Nat.succ d).
Proof.
  elim (natural_division n d) using Sig.Sig_rect. intros q [r [eqn [t bound]]].
  exists (integer_neg (of_nat (Nat.succ q))). exists t. apply Sig.pair.
  - apply (@Quotient.cocone Difference balanced).
    unfold balanced. cbn [product_pair sum_pair neg_pair Sig.pr1 Sig.pr2].
    change ((0+((Nat.succ d)*(Nat.succ q)+0*0+0)) = ((Nat.succ d)*0+0*(Nat.succ q)+t)+Nat.succ n).
    rewrite (mul_succ (Nat.succ d) q). rewrite eqn.
    rewrite (add_succ (((Nat.succ d)*0+0*(Nat.succ q))+t) ((Nat.succ d)*q+r)).
    change (Nat.succ (d + (Nat.succ d)*q + 0*0 + 0) = Nat.succ ((((Nat.succ d)*0+0*(Nat.succ q))+t) + ((Nat.succ d)*q+r))).
    apply (ap Nat.succ). lhs ((r+t)+(Nat.succ d)*q).
    + exact (ap (λ u ↦ u + (Nat.succ d)*q + 0*0 + 0) (ap nat_pred bound)⁻¹%_eq ·
             add_zero (((r+t)+(Nat.succ d)*q)+0) · add_zero ((r+t)+(Nat.succ d)*q))%_eq.
    + polynomial.
  - exists r. exact (ap Nat.succ (add_comm t r) · bound)%_eq.
Defined.

Definition division_by_positive (a : Integer) (d : N) :
  ∑ q : Integer, ∑ r : N, (a = of_nat (Nat.succ d) ⊗ q ⊕ of_nat r) × nat_lt r (Nat.succ d).
Proof.
  revert a. refine '(integer_sign_cases (λ a ↦ ∑ q : Integer, ∑ r : N,
    (a=of_nat (Nat.succ d) ⊗ q ⊕ of_nat r) × nat_lt r (Nat.succ d)) _ _).
  - intro n. elim (natural_division n d) using Sig.Sig_rect. intros q [r [p h]].
    exists (of_nat q). exists r. apply Sig.pair.
    + exact (ap of_nat p · of_nat_add _ _ · ap (λ t ↦ t ⊕ of_nat r) (of_nat_mul _ _))%_eq.
    + exact h.
  - intros [|n].
    + exists (of_nat 0). exists 0. apply Sig.pair.
      * balance.
      * exists d. exact (refl _).
    + exact (negative_division n d).
Defined.

Definition integer_division (a b : Integer) (nz : (b=of_nat 0) → Zero) :
  ∑ q : Integer, ∑ r : N, (a=b ⊗ q ⊕ of_nat r) × nat_lt r (absolute b).
Proof.
  revert nz. revert b. refine '(integer_sign_cases (λ b ↦ ((b=of_nat 0) → Zero) →
    ∑ q : Integer, ∑ r : N, (a=b ⊗ q ⊕ of_nat r) × nat_lt r (absolute b)) _ _).
  - intros [|d] h.
    + exact (initial_to _ (h (refl _))).
    + rewrite (abs_nat (Nat.succ d)). exact (division_by_positive a d).
  - intros [|d] h.
    + exact (initial_to _ (h (refl _))).
    + rewrite (abs_neg_nat (Nat.succ d)). elim (division_by_positive a d) using Sig.Sig_rect.
      intros q [r [p bound]]. exists (integer_neg q). exists r. apply Sig.pair.
      * rewrite (neg_mul (of_nat (Nat.succ d)) (integer_neg q)). rewrite (mul_neg (of_nat (Nat.succ d)) q).
        rewrite (neg_neg (of_nat (Nat.succ d) ⊗ q)). exact p.
      * exact bound.
Defined.

Local Definition integer_add_swap x y z : x ⊕ (y ⊕ z) = y ⊕ (x ⊕ z) :=
  ((integer_add_assoc x y z)⁻¹ · ap (λ t ↦ t ⊕ z) (integer_add_comm x y) · integer_add_assoc y x z)%_eq.
Local Definition integer_mul_swap x y z : x ⊗ (y ⊗ z) = y ⊗ (x ⊗ z) :=
  ((integer_mul_assoc x y z)⁻¹ · ap (λ t ↦ t ⊗ z) (integer_mul_comm x y) · integer_mul_assoc y x z)%_eq.
Local Definition integer_distrib_right x y z : (x ⊕ y) ⊗ z = x ⊗ z ⊕ y ⊗ z.
Proof. rewrite (integer_mul_comm (x ⊕ y) z). rewrite (integer_distrib z x y).
  rewrite (integer_mul_comm z x). rewrite (integer_mul_comm z y). exact (refl _). Defined.
Local Definition zero_add x := (integer_add_comm (of_nat 0) x · integer_add_zero x)%_eq.
Local Definition zero_mul x := (integer_mul_comm (of_nat 0) x · integer_mul_zero x)%_eq.
Local Definition one_mul x := (integer_mul_comm (of_nat 1) x · integer_mul_one x)%_eq.

Local Ltac2 integer_sum_view t :=
  lazy_match! t with | integer_add ?a ?b => Some (a,b) | _ => None end.
Local Ltac2 integer_product_view t :=
  lazy_match! t with | integer_mul ?a ?b => Some (a,b) | _ => None end.
Local Ltac2 Notation "ring_identity" :=
  cbn [CommutativeRing.add CommutativeRing.mul CommutativeRing.one CommutativeRing.zero integer_ring]; cbv beta;
  (* Retry other occurrences when the first candidate has incompatible
     operation instances. Each rewrite elaborates its law at the matched operands. *)
  repeat (multi_match! goal with
    | [ |- context [(?a ⊕ ?b) ⊗ ?c] ] => rewrite (integer_distrib_right $a $b $c)
    | [ |- context [?a ⊗ (?b ⊕ ?c)] ] => rewrite (integer_distrib $a $b $c)
    | [ |- context [(?a ⊗ ?b) ⊗ ?c] ] => rewrite (integer_mul_assoc $a $b $c)
    | [ |- context [(?a ⊕ ?b) ⊕ ?c] ] => rewrite (integer_add_assoc $a $b $c)
    | [ |- context [?a ⊗ (of_nat 0)] ] => rewrite (integer_mul_zero $a)
    | [ |- context [of_nat 0 ⊗ ?a] ] => rewrite (zero_mul $a)
    | [ |- context [?a ⊗ (of_nat 1)] ] => rewrite (integer_mul_one $a)
    | [ |- context [of_nat 1 ⊗ ?a] ] => rewrite (one_mul $a)
    | [ |- context [?a ⊕ (of_nat 0)] ] => rewrite (integer_add_zero $a)
    | [ |- context [of_nat 0 ⊕ ?a] ] => rewrite (zero_add $a)
    end; cbv beta);
  lazy_match! Control.goal () with
  | @eq _ ?x ?y =>
    let monomial := align_terms constr:(integer_mul) integer_product_view
      constr:(integer_mul_comm) constr:(integer_mul_swap) identical in
    let path := align_terms constr:(integer_add) integer_sum_view constr:(integer_add_comm)
      constr:(integer_add_swap) monomial x y in exact $path
  end.

Local Notation "a ∣ b" := (divides integer_ring a b) (at level 70) : formal_difference_scope.
Definition divides_sum (g x y : Integer) (h : g ∣ x) (k : g ∣ y) : g ∣ (x ⊕ y).
Proof.
  exists (h.1 ⊕ k.1). exact (ap (λ z ↦ z ⊕ y) h.2 ·
    ap (integer_add (g ⊗ h.1)) k.2 · (integer_distrib g h.1 k.1)⁻¹)%_eq.
Defined.
Definition divides_multiple (g x t : Integer) (h : g ∣ x) : g ∣ (x ⊗ t).
Proof. exists (h.1 ⊗ t). exact (ap (λ z ↦ z ⊗ t) h.2 · integer_mul_assoc g h.1 t)%_eq. Defined.

Prod Inductive BezoutGCD (R : CommutativeRing) (a b : CommutativeRing.carrier R) :=
  gcd : CommutativeRing.carrier R;
  divides_left : divides R gcd a;
  divides_right : divides R gcd b;
  left_coefficient : CommutativeRing.carrier R;
  right_coefficient : CommutativeRing.carrier R;
  identity : gcd = CommutativeRing.add R (CommutativeRing.mul R a left_coefficient)
                                         (CommutativeRing.mul R b right_coefficient).

Local Opaque integer_add integer_mul integer_neg of_nat absolute.

Local Definition bezout_step (a b q r : Integer) (p : a=b ⊗ q ⊕ r)
  (d : BezoutGCD integer_ring b r) : BezoutGCD integer_ring a b.
Proof.
  pose (g := BezoutGCD.gcd d).
  pose (s := BezoutGCD.left_coefficient d).
  pose (t := BezoutGCD.right_coefficient d).
  pose (h := BezoutGCD.divides_left d). pose (k := BezoutGCD.divides_right d).
  refine '(@BezoutGCD.literal _ _ _
    {| gcd := g;
       divides_left := _;
       divides_right := h;
       left_coefficient := t;
       right_coefficient := (s ⊕ integer_neg (q ⊗ t));
       identity := _ |}).
  - exact (transport (divides integer_ring g) p⁻¹%_eq (divides_sum g _ r (divides_multiple g b q h) k)).
  - refine '(BezoutGCD.identity d · _)%_eq.
    change (b ⊗ s ⊕ r ⊗ t = a ⊗ t ⊕ b ⊗ (s ⊕ integer_neg (q ⊗ t))).
    rewrite p. rewrite (integer_distrib b s (integer_neg (q ⊗ t))). rewrite (mul_neg b (q ⊗ t)).
    lhs ((b ⊗ s ⊕ r ⊗ t) ⊕ (b ⊗ (q ⊗ t) ⊕ integer_neg (b ⊗ (q ⊗ t)))).
    + rewrite (integer_add_neg (b ⊗ (q ⊗ t))). exact (integer_add_zero _)⁻¹%_eq.
    + ring_identity.
Defined.

Definition integer_bezout (a b : Integer) : BezoutGCD integer_ring a b.
Proof.
  refine '(nat_strong_induction (λ n ↦ ∏ x y, absolute y=n → BezoutGCD integer_ring x y)
    _ (absolute b) a b (refl _)).
  intros [|n] smaller x y measure.
  - rewrite (abs_zero y measure). refine '(@BezoutGCD.literal _ _ _
    {| gcd := x;
       divides_left := (divides_refl _ x);
       divides_right := _;
       left_coefficient := (of_nat 1);
       right_coefficient := (of_nat 0);
       identity := _ |}).
    + exists (of_nat 0). exact (integer_mul_zero x)⁻¹%_eq.
    + change (x = x ⊗ of_nat 1 ⊕ of_nat 0 ⊗ (of_nat 0)). ring_identity.
  - assert (nz : (y=of_nat 0) → Zero).
    { intro p. exact (succ_ne_zero (measure⁻¹ · ap absolute p · abs_nat 0)%_eq). }
    elim (integer_division x y nz) using Sig.Sig_rect. intros q [r [p bound]].
    exact (bezout_step x y q (of_nat r) p
      (smaller r (transport (nat_lt r) measure bound) y (of_nat r) (abs_nat r))).
Defined.

Definition gcd_greatest (a b : Integer) (d : BezoutGCD integer_ring a b) (c : Integer)
  (h : c ∣ a) (k : c ∣ b) : c ∣ BezoutGCD.gcd d :=
  transport (divides integer_ring c) (BezoutGCD.identity d)⁻¹%_eq
    (divides_sum c _ _ (divides_multiple c a _ h) (divides_multiple c b _ k)).

(** Euclid's lemma. An irreducible p has gcd with a either a unit or an
    associate of p. In the unit case multiply the Bézout identity by b. *)

Definition euclid_lemma (p : Integer) (irr : irreducible integer_ring p) (a b : Integer)
  (hab : p ∣ (a ⊗ b)) : Sum (p ∣ a) (p ∣ b).
Proof.
  pose (d := integer_bezout p a). pose (g := BezoutGCD.gcd d).
  pose (hp := BezoutGCD.divides_left d). pose (ha := BezoutGCD.divides_right d).
  pose (s := BezoutGCD.left_coefficient d). pose (t := BezoutGCD.right_coefficient d).
  elim (irr.2.2 g hp.1 hp.2) using Sum.Sum_rect.
  - intro u. apply Sum.inr.
    assert (gb : p ∣ (g ⊗ b)).
    { assert (e : g ⊗ b = p ⊗ (s ⊗ b) ⊕ (a ⊗ b) ⊗ t).
      { refine '(ap (λ z ↦ z ⊗ b) (BezoutGCD.identity d) · _)%_eq.
        change ((p ⊗ s ⊕ a ⊗ t) ⊗ b = p ⊗ (s ⊗ b) ⊕ (a ⊗ b) ⊗ t). ring_identity. }
      exact (transport (divides integer_ring p) e⁻¹%_eq
        (divides_sum p _ _ (s ⊗ b,refl _) (divides_multiple p _ t hab))). }
    assert (e : (g ⊗ b) ⊗ u.1 = b).
    { lhs ((g ⊗ u.1) ⊗ b). ring_identity. exact (ap (λ z ↦ z ⊗ b) u.2⁻¹%_eq · one_mul b)%_eq. }
    exact (transport (divides integer_ring p) e (divides_multiple p _ u.1 gb)).
  - intro u. apply Sum.inl. apply (divides_trans integer_ring p g a).
    + exists u.1. change (g=p ⊗ u.1).
      lhs (g ⊗ (of_nat 1)). exact (integer_mul_one g)⁻¹%_eq.
      exact (ap (integer_mul g) u.2 · (integer_mul_assoc g hp.1 u.1)⁻¹ · ap (λ z ↦ z ⊗ u.1) hp.2⁻¹%_eq)%_eq.
    + exact ha.
Defined.

Definition prime_of_irreducible (p : Integer) (h : irreducible integer_ring p) : prime integer_ring p :=
  (h.1,(h.2.1,euclid_lemma p h)).

Definition irreducible_of_prime (p : Integer) (h : prime integer_ring p) : irreducible integer_ring p.
Proof.
  refine '(@Sig.pair _ _ h.1 (@Sig.pair _ _ h.2.1 _)). intros a b eqn.
  assert (cofactor : ∏ x y, p=x ⊗ y → p ∣ x → unit integer_ring y).
  { intros x y e [k path]. exists k. apply (integer_cancel p h.1).
    change (p ⊗ of_nat 1 = p ⊗ (y ⊗ k)). rewrite (integer_mul_one p).
    refine '(e · ap (λ t ↦ t ⊗ y) path · _)%_eq. ring_identity. }
  elim (h.2.2 a b (CommutativeRing.one integer_ring,(eqn⁻¹ · (integer_mul_one p)⁻¹)%_eq))
    using Sum.Sum_rect.
  - intro v. exact (Sum.inr (cofactor a b eqn v)).
  - intro v. exact (Sum.inl (cofactor b a (eqn · integer_mul_comm a b)%_eq v)).
Defined.

Definition prime_iff_irreducible (p : Integer) : prime integer_ring p ↔ irreducible integer_ring p :=
  (irreducible_of_prime p,prime_of_irreducible p).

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

Prod Inductive Factorization (R : CommutativeRing) (x : CommutativeRing.carrier R) :=
  coefficient : CommutativeRing.carrier R;
  invertible : unit R coefficient;
  factors : Factors (CommutativeRing.carrier R);
  irreducibles : all_factors (irreducible R) factors;
  evaluates : x = CommutativeRing.mul R coefficient (product R factors).

Prod Inductive UniqueFactorizationDomainStructure (R : CommutativeRing) :=
  domain : IntegralDomainStructure R;
  existence : ∏ x, ((x=CommutativeRing.zero R) → Zero) → PropTrunc (Factorization R x);
  uniqueness : ∏ x, ((x=CommutativeRing.zero R) → Zero) → ∏ f g : Factorization R x,
    PropTrunc (Matching (associated R) (Factorization.factors f) (Factorization.factors g)).

(** Existence. Search the finite square of possible proper factors. If it
    is empty, multiplicativity of absolute value rules out every splitting
    into two nonunits, including splittings involving negative integers. *)

Definition unit_product (a b : Integer) (h : unit integer_ring a) (k : unit integer_ring b) :
  unit integer_ring (a ⊗ b).
Proof.
  exists (h.1 ⊗ k.1). change (of_nat 1 = (a ⊗ b) ⊗ (h.1 ⊗ k.1)).
  lhs ((a ⊗ h.1) ⊗ (b ⊗ k.1)).
  - exact ((integer_mul_one (of_nat 1))⁻¹ · ap (λ z ↦ z ⊗ (of_nat 1)) h.2 · ap (integer_mul (a ⊗ h.1)) k.2)%_eq.
  - ring_identity.
Defined.

Definition factorization_unit (x : Integer) (u : unit integer_ring x) : Factorization integer_ring x :=
  @Factorization.literal integer_ring x
    {| coefficient := x;
       invertible := u;
       factors := empty;
       irreducibles := One.pt;
       evaluates := (integer_mul_one x)⁻¹%_eq |}.

Definition factorization_single (p : Integer) (h : irreducible integer_ring p) : Factorization integer_ring p :=
  @Factorization.literal integer_ring p
    {| coefficient := (of_nat 1);
       invertible := (one_unit _);
       factors := (cons p empty);
       irreducibles := (h,One.pt);
       evaluates := (one_mul _ · integer_mul_one p)⁻¹%_eq |}.

Definition factorization_product (x y : Integer)
  (f : Factorization integer_ring x) (g : Factorization integer_ring y) : Factorization integer_ring (x ⊗ y).
Proof.
  pose (u := Factorization.coefficient f). pose (v := Factorization.coefficient g).
  pose (xs := Factorization.factors f). pose (ys := Factorization.factors g).
  refine '(@Factorization.literal integer_ring (x ⊗ y)
    {| coefficient := (u ⊗ v);
       invertible := (unit_product u v (Factorization.invertible f) (Factorization.invertible g));
       factors := (append_factors xs ys);
       irreducibles := (all_append _ xs ys (Factorization.irreducibles f) (Factorization.irreducibles g));
       evaluates := _ |}).
  refine '(ap (λ z ↦ z ⊗ y) (Factorization.evaluates f) ·
    ap (integer_mul (u ⊗ product integer_ring xs)) (Factorization.evaluates g) · _)%_eq.
  change ((u ⊗ product integer_ring xs) ⊗ (v ⊗ product integer_ring ys) =
    (u ⊗ v) ⊗ product integer_ring (append_factors xs ys)).
  rewrite (product_append integer_ring xs ys). ring_identity.
Defined.

Local Definition below (P : N → Type) (n : N) := ∑ k, nat_lt k n × P k.

Local Definition bounded_search (P : N → Type) (decide : ∏ n, Sum (P n) (P n → Zero)) :
  ∏ n, Sum (below P n) (below P n → Zero).
Proof.
  refine '(Nat.Nat_rect (λ n ↦ Sum (below P n) (below P n → Zero)) _ _).
  - apply Sum.inr. intros [k [[d e] _]]. exact (succ_ne_zero e).
  - intros n [w|absent].
    + apply Sum.inl. exists w.1. apply Sig.pair.
      * exists (Nat.succ w.2.1.1). exact (add_succ (Nat.succ w.1) w.2.1.1 · ap Nat.succ w.2.1.2)%_eq.
      * exact w.2.2.
    + elim (decide n) using Sum.Sum_rect.
      * intro h. apply Sum.inl. exists n. apply Sig.pair.
        -- exists 0. exact (add_zero (Nat.succ n)).
        -- exact h.
      * intro h. apply Sum.inr. intros [k [[d e] v]].
        elim (le_cases (a:=k) (b:=n) (d,ap nat_pred e)) using Sum.Sum_rect.
        -- intro p. exact (h (transport P p v)).
        -- intro t. exact (absent (k,(t,v))).
Defined.

Local Definition proper_splitting (n : N) := below (λ a ↦ below (λ b ↦ n=a*b) n) n.
Local Definition decide_splitting (n : N) : Sum (proper_splitting n) (proper_splitting n → Zero) :=
  bounded_search _ (λ a ↦ bounded_search _ (λ b ↦ nat_eq_dec n (a*b)) n) n.

Local Definition proper_factor_bound : ∏ a b : N,
  ((a*b=0) → Zero) → ((b=1) → Zero) → nat_lt a (a*b).
Proof.
  intros [|a] [|[|b]] nz nu.
  - exact (initial_to _ (nz (refl _))).
  - exact (initial_to _ (nz (refl _))).
  - exact (initial_to _ (nz (refl _))).
  - exact (initial_to _ (nz (mul_zero (Nat.succ a)))).
  - exact (initial_to _ (nu (refl _))).
  - exists (b+a*(Nat.succ b)). exact ((add_succ (Nat.succ a) (b+a*(Nat.succ b)))⁻¹ · (mul_succ (Nat.succ a) (Nat.succ b))⁻¹)%_eq.
Defined.

Local Definition irreducible_without_splitting (n : N) (nz : (n=0) → Zero)
  (nu : (n=1) → Zero) (none : proper_splitting n → Zero) : irreducible integer_ring (of_nat n).
Proof.
  apply Sig.pair.
  - intro h. exact (nz (of_nat_injective n 0 h)).
  - apply Sig.pair.
    + intro h. exact (nu ((abs_nat n)⁻¹ · integer_unit_abs _ h)%_eq).
    + intros a b e. elim (nat_eq_dec (absolute a) 1) using Sum.Sum_rect.
      * intro p. exact (Sum.inl (unit_of_abs_one a p)).
      * intro ha. elim (nat_eq_dec (absolute b) 1) using Sum.Sum_rect.
        -- intro p. exact (Sum.inr (unit_of_abs_one b p)).
        -- intro hb. pose (p := ((abs_nat n)⁻¹ · ap absolute e · abs_mul a b)%_eq).
           pose (q := (p · mul_comm (absolute a) (absolute b))%_eq).
           apply (initial_to _). apply none. exists (absolute a). apply Sig.pair.
           ++ exact (transport (nat_lt (absolute a)) p⁻¹%_eq
                (proper_factor_bound _ _ (λ z ↦ nz (p · z)%_eq) hb)).
           ++ exists (absolute b). apply Sig.pair.
              ** exact (transport (nat_lt (absolute b)) q⁻¹%_eq
                   (proper_factor_bound _ _ (λ z ↦ nz (q · z)%_eq) ha)).
              ** exact p.
Defined.

Definition factorize_natural : ∏ n : N, ((n=0) → Zero) → Factorization integer_ring (of_nat n).
Proof.
  refine '(nat_strong_induction (λ n ↦ ((n=0) → Zero) → Factorization integer_ring (of_nat n)) _).
  intros n smaller nz.
  elim (nat_eq_dec n 1) using Sum.Sum_rect.
  - intro p. exact (transport (λ k ↦ Factorization integer_ring (of_nat k)) p⁻¹%_eq
      (factorization_unit (of_nat 1) (one_unit _))).
  - intro nu. elim (decide_splitting n) using Sum.Sum_rect.
    + intros [a [ha [b [hb p]]]].
      assert (za : (a=0) → Zero).
      { intro e. exact (nz (p · ap (λ k ↦ k*b) e)%_eq). }
      assert (zb : (b=0) → Zero).
      { intro e. exact (nz (p · ap (nat_mul a) e · mul_zero a)%_eq). }
      exact (transport (Factorization integer_ring) (ap of_nat p · of_nat_mul a b)⁻¹%_eq
        (factorization_product _ _ (smaller a ha za) (smaller b hb zb))).
    + intro h. exact (factorization_single _ (irreducible_without_splitting n nz nu h)).
Defined.

Local Definition negate_factorization (x : Integer) (f : Factorization integer_ring x) :
  Factorization integer_ring (integer_neg x).
Proof.
  pose (u := Factorization.coefficient f). pose (h := Factorization.invertible f).
  refine '(@Factorization.literal integer_ring (integer_neg x)
    {| coefficient := (integer_neg u);
       invertible := _;
       factors := (Factorization.factors f);
       irreducibles := (Factorization.irreducibles f);
       evaluates := (ap integer_neg (Factorization.evaluates f) · (neg_mul _ _)⁻¹)%_eq |}).
  exists (integer_neg h.1). change (of_nat 1=integer_neg u ⊗ integer_neg h.1).
  rewrite (neg_mul u (integer_neg h.1)). rewrite (mul_neg u h.1). rewrite (neg_neg (u ⊗ h.1)).
  exact h.2.
Defined.

Definition integer_factorization : ∏ z : Integer, ((z=of_nat 0) → Zero) → Factorization integer_ring z.
Proof.
  refine '(integer_sign_cases (λ z ↦ ((z=of_nat 0) → Zero) → Factorization integer_ring z) _ _).
  - intros n nz. exact (factorize_natural n (λ p ↦ nz (ap of_nat p))).
  - intros n nz.
    assert (neg_zero : integer_neg (of_nat 0)=of_nat 0).
    { exact ((zero_add _)⁻¹ · integer_add_neg (of_nat 0))%_eq. }
    pose (h := factorize_natural n (λ p ↦ nz (ap (λ k ↦ integer_neg (of_nat k)) p · neg_zero)%_eq)).
    exact (negate_factorization (of_nat n) h).
Defined.

(** Uniqueness. Given an occurrence of p on the left, find an associate
    on the right, move its unit into the coefficient, and cancel p. *)

Definition associate_symmetric (R : CommutativeRing) (a b : CommutativeRing.carrier R)
  (h : associated R a b) : associated R b a.
Proof.
  elim h using Sig.Sig_rect. intros u [[v inverse_law] e]. exists v. apply Sig.pair.
  - exists u. exact (inverse_law · CommutativeRing.mul_comm R u v)%_eq.
  - refine '((CommutativeRing.mul_one R b)⁻¹ · CommutativeRing.mul_comm R b _ ·
      ap (λ z ↦ CommutativeRing.mul R z b) (inverse_law · CommutativeRing.mul_comm R u v)%_eq ·
      CommutativeRing.mul_assoc R v u b · ap (CommutativeRing.mul R v) e⁻¹%_eq)%_eq.
Defined.

Local Definition find_associate (p : Integer) (hp : irreducible integer_ring p) :
  ∏ ys, all_factors (irreducible integer_ring) ys → p ∣ product integer_ring ys →
    ∑ q zs, Removal q ys zs × associated integer_ring q p.
Proof.
  refine '(Factors_rect Integer (λ ys ↦ all_factors (irreducible integer_ring) ys →
    p ∣ product integer_ring ys → ∑ q zs, Removal q ys zs × associated integer_ring q p) _ _).
  - intros _ h. exact (initial_to _ (hp.2.1 h)).
  - intros y ys ih hs h. elim (euclid_lemma p hp y (product integer_ring ys) h) using Sum.Sum_rect.
    + intros [k eqn]. elim (hs.1.2.2 p k eqn) using Sum.Sum_rect.
      * intro u. exact (initial_to _ (hp.2.1 u)).
      * intro u. exists y. exists ys. apply Sig.pair. exact (remove_head ys).
        exists k. exact (u,(eqn · integer_mul_comm p k)%_eq).
    + intro k. elim (ih hs.2 k) using Sig.Sig_rect. intros q [zs [d hq]].
      exists q. exists (cons y zs). exact (remove_later y d,hq).
Defined.

Local Definition match_products : ∏ xs ys, all_factors (irreducible integer_ring) xs →
  all_factors (irreducible integer_ring) ys → ∏ u v, unit integer_ring u → unit integer_ring v →
  u ⊗ product integer_ring xs = v ⊗ product integer_ring ys → Matching (associated integer_ring) xs ys.
Proof.
  refine '(Factors_rect Integer (λ xs ↦ ∏ ys, all_factors (irreducible integer_ring) xs →
    all_factors (irreducible integer_ring) ys → ∏ u v, unit integer_ring u → unit integer_ring v →
    u ⊗ product integer_ring xs = v ⊗ product integer_ring ys → Matching (associated integer_ring) xs ys) _ _).
  - intros [|q qs] _ hs u v hu hv e.
    + exact match_empty.
    + assert (d : q ∣ u).
      { exists (v ⊗ product integer_ring qs).
        refine '((integer_mul_one u)⁻¹ · e · _)%_eq.
        change (v ⊗ (q ⊗ product integer_ring qs) = q ⊗ (v ⊗ product integer_ring qs)).
        exact (integer_mul_swap _ _ _). }
      exact (initial_to _ (hs.1.2.1 (divides_trans integer_ring q u (of_nat 1) d hu))).
  - intros p xs ih ys hs ht u v hu hv e.
    assert (d : p ∣ (v ⊗ product integer_ring ys)).
    { exists (u ⊗ product integer_ring xs). refine '(e⁻¹ · _)%_eq.
      change (u ⊗ (p ⊗ product integer_ring xs) = p ⊗ (u ⊗ product integer_ring xs)).
      exact (integer_mul_swap _ _ _). }
    elim (euclid_lemma p hs.1 v (product integer_ring ys) d) using Sum.Sum_rect.
    + intro k. exact (initial_to _ (hs.1.2.1 (divides_trans integer_ring p v (of_nat 1) k hv))).
    + intro k. elim (find_associate p hs.1 ys ht k) using Sig.Sig_rect.
      intros q [zs [rem assoc]].
      refine '(match_cons (associate_symmetric integer_ring q p assoc) rem
        (ih zs hs.2 (all_remove _ rem ht) u (v ⊗ assoc.1) hu (unit_product _ _ hv assoc.2.1) _)).
      apply (integer_cancel p hs.1.1).
      refine '(integer_mul_swap p u _ · e · ap (integer_mul v) (removal_product integer_ring rem) ·
        ap (λ z ↦ v ⊗ (z ⊗ product integer_ring zs)) assoc.2.2 · _)%_eq.
      change (v ⊗ ((assoc.1 ⊗ p) ⊗ product integer_ring zs) =
        p ⊗ ((v ⊗ assoc.1) ⊗ product integer_ring zs)). ring_identity.
Defined.

Definition integer_factorization_unique (x : Integer) (f g : Factorization integer_ring x) :
  Matching (associated integer_ring) (Factorization.factors f) (Factorization.factors g) :=
  match_products _ _ (Factorization.irreducibles f) (Factorization.irreducibles g)
    _ _ (Factorization.invertible f) (Factorization.invertible g)
    ((Factorization.evaluates f)⁻¹ · Factorization.evaluates g)%_eq.

Theorem integers_are_a_unique_factorization_domain : UniqueFactorizationDomainStructure integer_ring.
Proof.
  exact (@UniqueFactorizationDomainStructure.literal integer_ring
    {| domain := integer_domain;
       existence := (λ x nz ↦ ptr (integer_factorization x nz));
       uniqueness := (λ x _ f g ↦ ptr (integer_factorization_unique x f g)) |}).
Defined.

(** Reading a matching as a bijection of the existing finite index types. *)

Local Definition fin_cases {n : N} (P : Fin (Nat.succ n) → Type)
  (head : P Nat.first) (tail : ∏ i, P (Nat.next i)) (i : Fin (Nat.succ n)) : P i :=
  @Nat.Fin_rect (λ k j ↦ Nat.Nat_rect (λ k ↦ Fin k → Type) (λ _ ↦ One)
    (λ k _ j ↦ ∏ Q : Fin (Nat.succ k) → Type, Q Nat.first → (∏ t, Q (Nat.next t)) → Q j) k j)
    (λ _ _ h _ ↦ h) (λ _ j _ _ _ t ↦ t j) (Nat.succ n) i P head tail.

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

Theorem integer_factorization_permutation (z : Integer) (f g : Factorization integer_ring z) :
  (factor_count (Factorization.factors f) = factor_count (Factorization.factors g)) ×
  IndexMatching (associated integer_ring) (Factorization.factors f) (Factorization.factors g).
Proof. pose (m := integer_factorization_unique z f g). exact (matching_count m,matching_bijection m). Defined.

(** The numerical theorem. Normalize each algebraic factor by taking its
    absolute value. Associated factors then become equal, and the unit
    contributes one. Conversely a numerical factorization embeds with
    coefficient one, so algebraic uniqueness compares any two of them. *)

Definition natural_divides (d n : N) := ∑ k, n=d*k.
Definition natural_prime (p : N) :=
  nat_lt 1 p × (∏ d, natural_divides d p → Sum (d=1) (d=p)).

Local Definition greater_than_one : ∏ n : N, ((n=0) → Zero) → ((n=1) → Zero) → nat_lt 1 n.
Proof. intros [|[|n]] nz nu.
  - exact (initial_to _ (nz (refl _))).
  - exact (initial_to _ (nu (refl _))).
  - exists n. exact (refl _).
Defined.
Local Definition greater_one_nonzero {n : N} (h : nat_lt 1 n) (p : n=0) : Zero :=
  succ_ne_zero (h.2 · p)%_eq.
Local Definition greater_one_nonunit {n : N} (h : nat_lt 1 n) (p : n=1) : Zero :=
  succ_ne_zero (ap nat_pred (h.2 · p)%_eq).

Definition cancel_natural_mul (a : N) (nz : (a=0) → Zero) (b c : N) (e : a*b=a*c) : b=c :=
  of_nat_injective b c (integer_cancel (of_nat a) (λ p ↦ nz (of_nat_injective a 0 p)) _ _
    ((of_nat_mul a b)⁻¹ · ap of_nat e · of_nat_mul a c)%_eq).

Local Definition irreducible_abs_factors : ∏ p : Integer, irreducible integer_ring p →
  ∏ a b : N, absolute p=a*b → Sum (a=1) (b=1).
Proof.
  refine '(integer_sign_cases (λ p ↦ irreducible integer_ring p →
    ∏ a b : N, absolute p=a*b → Sum (a=1) (b=1)) _ _).
  - intros n h a b e. pose (p := ((abs_nat n)⁻¹ · e)%_eq).
    elim (h.2.2 (of_nat a) (of_nat b) (ap of_nat p · of_nat_mul a b)%_eq) using Sum.Sum_rect.
    + intro u. exact (Sum.inl ((abs_nat a)⁻¹ · integer_unit_abs _ u)%_eq).
    + intro u. exact (Sum.inr ((abs_nat b)⁻¹ · integer_unit_abs _ u)%_eq).
  - intros n h a b e. pose (p := ((abs_neg_nat n)⁻¹ · e)%_eq).
    elim (h.2.2 (integer_neg (of_nat a)) (of_nat b)
      (ap integer_neg (ap of_nat p · of_nat_mul a b)%_eq · (neg_mul _ _)⁻¹)%_eq) using Sum.Sum_rect.
    + intro u. exact (Sum.inl ((abs_neg_nat a)⁻¹ · integer_unit_abs _ u)%_eq).
    + intro u. exact (Sum.inr ((abs_nat b)⁻¹ · integer_unit_abs _ u)%_eq).
Defined.

Definition abs_irreducible_prime (p : Integer) (h : irreducible integer_ring p) : natural_prime (absolute p).
Proof.
  apply Sig.pair.
  - exact (greater_than_one _ (λ e ↦ h.1 (abs_zero p e)) (λ e ↦ h.2.1 (unit_of_abs_one p e))).
  - intros d [k e]. elim (irreducible_abs_factors p h d k e) using Sum.Sum_rect.
    + intro v. exact (Sum.inl v).
    + intro v. exact (Sum.inr (e · ap (nat_mul d) v · mul_one d)⁻¹%_eq).
Defined.

Definition natural_prime_irreducible (n : N) (h : natural_prime n) : irreducible integer_ring (of_nat n).
Proof.
  apply Sig.pair.
  - intro e. exact (greater_one_nonzero h.1 (of_nat_injective n 0 e)).
  - apply Sig.pair.
    + intro u. exact (greater_one_nonunit h.1 ((abs_nat n)⁻¹ · integer_unit_abs _ u)%_eq).
    + intros a b e. pose (p := ((abs_nat n)⁻¹ · ap absolute e · abs_mul a b)%_eq).
      elim (h.2 (absolute a) (absolute b,p)) using Sum.Sum_rect.
      * intro k. exact (Sum.inl (unit_of_abs_one a k)).
      * intro k. apply Sum.inr. apply unit_of_abs_one.
        apply (cancel_natural_mul n (greater_one_nonzero h.1)).
        exact (ap (λ t ↦ t * absolute b) k⁻¹%_eq · p⁻¹ · (mul_one n)⁻¹)%_eq.
Defined.

Definition abs_associated (a b : Integer) (h : associated integer_ring a b) : absolute a = absolute b :=
  (ap absolute h.2.2 · abs_mul h.1 b ·
   ap (λ t ↦ t * absolute b) (integer_unit_abs _ h.2.1) · add_zero (absolute b))%_eq.

Definition map_factors {A B} (f : A → B) : Factors A → Factors B :=
  Factors_rect A (λ _ ↦ Factors B) empty (λ a _ tail ↦ cons (f a) tail).
Definition all_map {A B} (f : A → B) (P : A → Type) (Q : B → Type) (h : ∏ a, P a → Q (f a))
  (xs : Factors A) : all_factors P xs → all_factors Q (map_factors f xs).
Proof. elim xs using (Factors_rect A). intros _. exact One.pt.
  intros a ts ih v. exact (h a v.1,ih v.2). Defined.
Definition natural_product : Factors N → N :=
  Factors_rect N (λ _ ↦ N) 1 (λ a _ tail ↦ a*tail).
Definition abs_product (xs : Factors Integer) :
  absolute (product integer_ring xs) = natural_product (map_factors absolute xs).
Proof. elim xs using (Factors_rect Integer). exact (abs_nat 1).
  intros a ts ih. exact (abs_mul a (product integer_ring ts) · ap (nat_mul (absolute a)) ih)%_eq. Defined.
Definition of_nat_product (xs : Factors N) :
  of_nat (natural_product xs) = product integer_ring (map_factors of_nat xs).
Proof. elim xs using (Factors_rect N). exact (refl _).
  intros a ts ih. exact (of_nat_mul a (natural_product ts) · ap (integer_mul (of_nat a)) ih)%_eq. Defined.

Definition NumericalFactorization (n : N) :=
  ∑ xs : Factors N, all_factors natural_prime xs × (n=natural_product xs).

Definition normalize_factorization (n : N) (f : Factorization integer_ring (of_nat n)) : NumericalFactorization n.
Proof.
  pose (xs := Factorization.factors f). pose (u := Factorization.coefficient f).
  exists (map_factors absolute xs). apply Sig.pair.
  - exact (all_map absolute _ _ abs_irreducible_prime xs (Factorization.irreducibles f)).
  - exact ((abs_nat n)⁻¹ · ap absolute (Factorization.evaluates f) · abs_mul u (product integer_ring xs) ·
      ap (λ t ↦ t * absolute (product integer_ring xs)) (integer_unit_abs u (Factorization.invertible f)) ·
      add_zero _ · abs_product xs)%_eq.
Defined.
Definition embed_factorization (n : N) (f : NumericalFactorization n) : Factorization integer_ring (of_nat n) :=
  @Factorization.literal integer_ring (of_nat n)
    {| coefficient := (of_nat 1);
       invertible := (one_unit _);
       factors := (map_factors of_nat f.1);
       irreducibles := (all_map of_nat _ _ natural_prime_irreducible f.1 f.2.1);
       evaluates := (ap of_nat f.2.2 · of_nat_product f.1 · (one_mul _)⁻¹)%_eq |}.

Local Definition map_removal {A B} (f : A → B) {y ys zs} (d : Removal y ys zs) :
  Removal (f y) (map_factors f ys) (map_factors f zs).
Proof. elim d using Removal_rect. intro ts. exact (remove_head _).
  intros x ts us _ ih. exact (remove_later (f x) ih). Defined.
Local Definition map_matching {A B C D} (f : A → C) (g : B → D)
  {r : A → B → Type} {s : C → D → Type} (h : ∏ a b, r a b → s (f a) (g b))
  {xs ys} (m : Matching r xs ys) : Matching s (map_factors f xs) (map_factors g ys).
Proof.
  elim m using Matching_rect. exact match_empty.
  intros x y ts us vs v d _ ih. exact (match_cons (h x y v) (map_removal g d) ih).
Defined.

Local Definition abs_of_nat_list (xs : Factors N) : map_factors absolute (map_factors of_nat xs) = xs.
Proof.
  elim xs using (Factors_rect N). exact (refl _).
  intros a ts ih. exact (ap (λ z ↦ cons z (map_factors absolute (map_factors of_nat ts))) (abs_nat a) ·
    ap (cons a) ih)%_eq.
Defined.

Definition NumericalUniqueness (n : N) := ∏ f g : NumericalFactorization n,
  PropTrunc ((factor_count f.1 = factor_count g.1) × IndexMatching (@eq N) f.1 g.1).

Definition numerical_factorization_from_ufd (U : UniqueFactorizationDomainStructure integer_ring) (n : N)
  (gt : nat_lt 1 n) : PropTrunc (NumericalFactorization n) × NumericalUniqueness n.
Proof.
  pose (nz := λ p ↦ greater_one_nonzero gt (of_nat_injective n 0 p)).
  apply Sig.pair.
  - exact (PropTrunc_rec prop_trunc_is_prop (λ f ↦ ptr (normalize_factorization n f))
      (UniqueFactorizationDomainStructure.existence U (of_nat n) nz)).
  - intros f g. refine '(PropTrunc_rec prop_trunc_is_prop _
      (UniqueFactorizationDomainStructure.uniqueness U (of_nat n) nz (embed_factorization n f) (embed_factorization n g))).
    intro m. pose (s := map_matching absolute absolute abs_associated m).
    pose (t := transport (λ xs ↦ Matching (@eq N) xs (map_factors absolute (map_factors of_nat g.1)))
      (abs_of_nat_list f.1) s).
    pose (v := transport (Matching (@eq N) f.1) (abs_of_nat_list g.1) t).
    exact (ptr (matching_count v,matching_bijection v)).
Defined.

Theorem fundamental_theorem_of_arithmetic (n : N) (gt : nat_lt 1 n) :
  PropTrunc (NumericalFactorization n) × NumericalUniqueness n.
Proof. exact (numerical_factorization_from_ufd integers_are_a_unique_factorization_domain n gt). Defined.

Theorem positive_integer_factorization (z : Integer) (gt : integer_lt (of_nat 1) z) :
  (z = of_nat (absolute z)) ×
  (PropTrunc (NumericalFactorization (absolute z)) × NumericalUniqueness (absolute z)).
Proof.
  pose (e := (gt.2 · (of_nat_add 1 (Nat.succ gt.1))⁻¹)%_eq).
  pose (p := (ap absolute e · abs_nat (Nat.succ (Nat.succ gt.1)))%_eq).
  apply Sig.pair.
  - exact (e · ap of_nat p⁻¹%_eq)%_eq.
  - apply fundamental_theorem_of_arithmetic.
    exact (transport (nat_lt 1) p⁻¹%_eq (gt.1,refl _)).
Defined.
