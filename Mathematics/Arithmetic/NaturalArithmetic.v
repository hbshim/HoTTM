From HoTTM Require Export Mathematics.Decisions.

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

(* The code, its decoder and the equality live at u. Eliminating into
   a universe of propositions requires just one higher level. *)
Definition nat_is_set@{u h | u < h} : is_set (Nat@{u}).
Proof.
  intros n m p q.
  pose (round_trip := @nat_decode_encode@{u u h u h u u u h u u h u h} n m).
  refine '((round_trip p)⁻¹ · _ · round_trip q)%_eq.
  apply (ap (nat_decode n m)). apply (HProp.witness (nat_code n m)).
Defined.

(* Polynomial identities below only need distributivity and permutation of
   summands and factors. Each rearrangement builds a native equality path. *)
Definition mul_swap (a b c : N) : a*(b*c) = b*(a*c) :=
  ((mul_assoc a b c)⁻¹ · ap (λ t ↦ t*c) (mul_comm a b) · mul_assoc b a c)%_eq.

Module NaturalIdentities.
Ltac2 sum_view t :=
  lazy_match! t with | nat_add ?a ?b => Some (a,b) | _ => None end.
Ltac2 product_view t :=
  lazy_match! t with | nat_mul ?a ?b => Some (a,b) | _ => None end.
Ltac2 identical a b :=
  let () := unify $a $b in constr:(refl $a).

Ltac2 rec extract_term op view comm swap atom x t :=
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

Ltac2 rec align_terms op view comm swap atom x y :=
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

Ltac2 expand_polynomial () :=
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
Ltac2 Notation "polynomial" :=
  cbv beta; expand_polynomial ();
  lazy_match! Control.goal () with
  | @eq _ ?x ?y =>
    let monomial := align_terms constr:(nat_mul) product_view constr:(mul_comm)
                                constr:(mul_swap) identical in
    let path := align_terms constr:(nat_add) sum_view constr:(add_comm) constr:(add_swap) monomial x y in
    exact $path
  end.
End NaturalIdentities.
Import NaturalIdentities.

(* Rigid instances reproduce the open sums inside the monomorphic integer quotient. *)
Section PolynomialUniverses.
  Universes i j t. Constraint 0 < i, i < j, j < t.
  Context (a b c d : Nat@{t}).
  Goal Nat.add@{i j} ((a + b) + c) d = Nat.add@{i j} (a + (b + c)) d.
  Proof. polynomial. Defined.
  Goal (a + b) * c = c * a + c * b.
  Proof. polynomial. Defined.
End PolynomialUniverses.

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

Definition natural_zero_product : ∏ a b : N, a*b=0 → Sum (a=0) (b=0).
Proof.
  intros [|a] [|b] p.
  - exact (Sum.inl (refl _)).
  - exact (Sum.inl (refl _)).
  - exact (Sum.inr (refl _)).
  - exact (initial_to _ (succ_ne_zero p)).
Defined.

Definition one_product : ∏ a b : N, a*b=1 → a=1.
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

Definition below (P : N → Type) (n : N) := ∑ k, nat_lt k n × P k.

Definition bounded_search (P : N → Type) (decide : ∏ n, Sum (P n) (P n → Zero)) :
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

Definition fin_cases {n : N} (P : Fin (Nat.succ n) → Type)
  (head : P Nat.first) (tail : ∏ i, P (Nat.next i)) (i : Fin (Nat.succ n)) : P i :=
  @Nat.Fin_rect (λ k j ↦ Nat.Nat_rect (λ k ↦ Fin k → Type) (λ _ ↦ One)
    (λ k _ j ↦ ∏ Q : Fin (Nat.succ k) → Type, Q Nat.first → (∏ t, Q (Nat.next t)) → Q j) k j)
    (λ _ _ h _ ↦ h) (λ _ j _ _ _ t ↦ t j) (Nat.succ n) i P head tail.

Definition natural_divides (d n : N) := ∑ k, n=d*k.
Definition natural_prime (p : N) :=
  nat_lt 1 p × (∏ d, natural_divides d p → Sum (d=1) (d=p)).

Definition greater_than_one : ∏ n : N, ((n=0) → Zero) → ((n=1) → Zero) → nat_lt 1 n.
Proof. intros [|[|n]] nz nu.
  - exact (initial_to _ (nz (refl _))).
  - exact (initial_to _ (nu (refl _))).
  - exists n. exact (refl _).
Defined.
Definition greater_one_nonzero {n : N} (h : nat_lt 1 n) (p : n=0) : Zero :=
  succ_ne_zero (h.2 · p)%_eq.
Definition greater_one_nonunit {n : N} (h : nat_lt 1 n) (p : n=1) : Zero :=
  succ_ne_zero (ap nat_pred (h.2 · p)%_eq).

Definition natural_le_antisym : ∏ a b : ℕ, nat_le a b → nat_le b a → a=b.
Proof.
  refine '(Nat.Nat_rect (λ a ↦ ∏ b, nat_le a b → nat_le b a → a=b) _ _).
  - intros [|b] h k. exact (refl _). exact (disprove (succ_ne_zero k.2)).
  - intros a ih [|b] h k. exact (disprove (succ_ne_zero h.2)).
    exact (ap Nat.succ (ih b (h.1,ap nat_pred h.2) (k.1,ap nat_pred k.2))).
Defined.
Definition lt_irreflexive : ∏ n : ℕ, nat_lt n n → Zero :=
  Nat.Nat_rect (λ n ↦ nat_lt n n → Zero) (λ h ↦ succ_ne_zero h.2) (λ n ih h ↦ ih (h.1,ap nat_pred h.2)).
