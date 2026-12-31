From HoTTM.Mathematics Require Export Arithmetic.FormalDivision Algebra.Fields FiniteTypes.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.

(** Congruence is the original witness-bearing divisibility of a difference.
    A nonzero modulus makes the cofactor unique by integer cancellation. *)
Local Open Scope formal_difference_scope.
(* Use the proved integer ring laws in symbolic calculations. *)
Local Opaque integer_add integer_neg integer_mul absolute.
Definition integer_subtract (a b : Integer) := a ⊕ integer_neg b.
(* The modulus and the sort of divisibility witnesses vary independently.
   The ring operations act on the fixed quotient of formal differences. *)
Definition modular_congruence@{i r h | 0 < h} (m : Nat@{i}) (a b : Integer) : Type@{r} :=
  divides@{r} integer_ring@{h} (of_nat@{i 0} m) (integer_subtract@{h 0} a b).
Definition multiple_shift (m : ℕ) (a b : Integer) := ∑ k : Integer, a=b ⊕ of_nat m ⊗ k.
Definition add_subtract (a b : Integer) : b ⊕ integer_subtract a b=a :=
  (FormalDifferences.integer_add_swap _ _ _ · ap (integer_add a) (integer_add_neg b) · integer_add_zero a)%_eq.
Definition congruence_shift m a b : modular_congruence m a b ↔ multiple_shift m a b.
Proof.
  pose (restore := add_subtract a b).
  apply Sig.pair.
  - intros [k p]. exact (k,(restore⁻¹ · ap (integer_add b) p)%_eq).
  - intros [k p]. exists k. apply (cancel_integer_add b).
    exact (restore · p)%_eq.
Defined.
Definition reverse_shift m a b (k : Integer) (p : a=b ⊕ of_nat m ⊗ k) :
  b=a ⊕ of_nat m ⊗ integer_neg k.
Proof.
  rewrite p. rewrite (mul_neg (of_nat m) k). rewrite (integer_add_assoc b (of_nat m ⊗ k) (integer_neg (of_nat m ⊗ k))).
  rewrite (integer_add_neg (of_nat m ⊗ k)). exact (integer_add_zero b)⁻¹%_eq.
Defined.
Definition modular_refl m a : modular_congruence m a a :=
  (congruence_shift _ _ _).2 (of_nat 0,((integer_add_zero a)⁻¹ ·
    ap (integer_add a) (integer_mul_zero (of_nat m))⁻¹%_eq)%_eq).
Definition modular_sym m a b (h : modular_congruence m a b) : modular_congruence m b a :=
  let shift := congruence_shift m in
  let s := (shift a b).1 h in (shift b a).2 (integer_neg s.1,reverse_shift m a b s.1 s.2).
Definition modular_trans m a b c (h : modular_congruence m a b) (j : modular_congruence m b c) :
  modular_congruence m a c.
Proof.
  pose (shift := congruence_shift m).
  pose (r := (shift a b).1 h). pose (s := (shift b c).1 j).
  apply (shift a c).2. exists (s.1 ⊕ r.1).
  exact (r.2 · ap (λ t ↦ t ⊕ of_nat m ⊗ r.1) s.2 · integer_add_assoc _ _ _ ·
         ap (integer_add c) (integer_distrib _ _ _)⁻¹%_eq)%_eq.
Defined.
Definition nonzero_embedding {m : ℕ} (nz : unequal m 0) : unequal (of_nat m) (of_nat 0) :=
  λ p ↦ nz (of_nat_injective m 0 p).
Definition multiple_is_prop (m a : Integer) (nz : unequal m (of_nat 0)) : is_prop (divides integer_ring m a).
Proof. intros u v. apply (subtype_eq (λ k ↦ integer_set _ _)).
  exact (integer_cancel m nz _ _ (u.2⁻¹ · v.2)%_eq). Defined.
Definition congruence_prop m (nz : unequal m 0) a b : HProp :=
  HProp.literal {| carrier := modular_congruence m a b; witness := multiple_is_prop _ _ (nonzero_embedding nz) |}.
Definition congruence_laws m : EquivalenceRelation.relation_pred (modular_congruence m) :=
  (modular_refl m, (modular_sym m, modular_trans m)).
Definition Residue (m : ℕ) : Type@{0} := SetQuotient (modular_congruence m).
Definition residue (m : ℕ) (a : Integer) : Residue m := quot a.
(** @math [4.3.10] For nonzero modulus, residue equality is congruence. *)
Definition residue_effective m (nz : unequal m 0) a b :
  (residue m a=residue m b) ↔ modular_congruence m a b :=
  quotient_effective (congruence_prop m nz) (congruence_laws m) a b.

Definition add_respects_congruence m a b (h : modular_congruence m a b) c :
  modular_congruence m (a ⊕ c) (b ⊕ c).
Proof. elim ((congruence_shift _ _ _).1 h) using Sig.Sig_rect. intros k p. apply (congruence_shift _ _ _).2. exists k.
  rewrite p, (integer_add_assoc b c (of_nat m ⊗ k)), (integer_add_assoc b (of_nat m ⊗ k) c).
  exact (ap (integer_add b) (integer_add_comm _ _)).
Defined.
Definition mul_respects_congruence m a b (h : modular_congruence m a b) c :
  modular_congruence m (a ⊗ c) (b ⊗ c).
Proof. elim ((congruence_shift _ _ _).1 h) using Sig.Sig_rect. intros k p. apply (congruence_shift _ _ _).2. exists (k ⊗ c).
  rewrite p. exact (FormalDifferences.integer_distrib_right _ _ _ ·
    ap (integer_add (b ⊗ c)) (integer_mul_assoc _ _ _))%_eq.
Defined.
Definition commuted_congruence m (op : Integer → Integer → Integer) (comm : ∏ x y, op x y=op y x)
  (left : ∏ a b, modular_congruence m a b → ∏ c, modular_congruence m (op a c) (op b c)) :
  ∏ c a b, modular_congruence m a b → modular_congruence m (op c a) (op c b).
Proof. intros c a b h. rewrite (comm c a). rewrite (comm c b). exact (left a b h c). Defined.
Definition neg_as_product (x : Integer) : integer_neg x=x ⊗ integer_neg (of_nat 1) :=
  (ap integer_neg (integer_mul_one x)⁻¹%_eq · (mul_neg x _)⁻¹)%_eq.
Definition neg_respects_congruence m a b (h : modular_congruence m a b) :
  modular_congruence m (integer_neg a) (integer_neg b).
Proof. rewrite (neg_as_product a). rewrite (neg_as_product b). exact (mul_respects_congruence m a b h _). Defined.

(* Descend the operations of integer_ring with the same small
   compatibility proofs. The reduction homomorphism then computes
   on representatives for all three operations. *)
Definition residue_add m : Residue m → Residue m → Residue m :=
  let respects := add_respects_congruence m in
  quotient_binary_operation integer_add respects
    (commuted_congruence m _ integer_add_comm respects).
Definition residue_mul m : Residue m → Residue m → Residue m :=
  let respects := mul_respects_congruence m in
  quotient_binary_operation integer_mul@{_ 0 0 0 0} respects
    (commuted_congruence m _ integer_mul_comm respects).
Definition residue_neg m : Residue m → Residue m :=
  quotient_map _ _ integer_neg@{_ 0} (neg_respects_congruence m).

Section QuotientRing.
  Context (m : ℕ).
  Local Notation Q := (Residue m).
  Local Notation q := (residue m).
  Local Definition law1 (f g : Q → Q) (p : ∏ x, f (q x)=g (q x)) : ∏ x, f x=g x :=
    quotient_ind_prop (λ x ↦ HProp.literal {| carrier := _; witness := quotient_is_set _ (f x) (g x) |}) p.
  Local Definition law2 (f g : Q → Q → Q) (p : ∏ x y, f (q x) (q y)=g (q x) (q y)) : ∏ x y, f x y=g x y :=
    quotient_ind_prop2 (λ x y ↦ HProp.literal {| carrier := _; witness := quotient_is_set _ (f x y) (g x y) |}) p.
  Local Definition law3 (f g : Q → Q → Q → Q) (p : ∏ x y z, f (q x) (q y) (q z)=g (q x) (q y) (q z)) :
    ∏ x y z, f x y z=g x y z := quotient_ind_prop3 (λ x y z ↦ HProp.literal {| carrier := _; witness := quotient_is_set _ (f x y z) (g x y z) |}) p.
End QuotientRing.
(* Residue m fixes a concrete quotient in Type@{0}. Share its ring laws across uses
   so that comparing two units does not expand independently instantiated laws. *)
Monomorphic Definition residue_ring (m : ℕ) : CommutativeRing@{0}.
Proof.
  refine '(CommutativeRing.literal
    {| carrier := (Residue m);
       carrier_set := (quotient_is_set _);
       zero := (residue m (of_nat 0));
       one := (residue m (of_nat 1));
       add := (residue_add m);
       neg := (residue_neg m);
       mul := (residue_mul m);
       add_comm := _;
       add_assoc := _;
       add_zero := _;
       add_neg := _;
       mul_comm := _;
       mul_assoc := _;
       mul_one := _;
       distrib := _ |}).
  - apply (law2 m). exact (λ a b ↦ ap (residue m) (integer_add_comm a b)).
  - apply (law3 m). exact (λ a b c ↦ ap (residue m) (integer_add_assoc a b c)).
  - apply (law1 m). exact (λ a ↦ ap (residue m) (integer_add_zero a)).
  - apply (law1 m). exact (λ a ↦ ap (residue m) (integer_add_neg a)).
  - apply (law2 m). exact (λ a b ↦ ap (residue m) (integer_mul_comm a b)).
  - apply (law3 m). exact (λ a b c ↦ ap (residue m) (integer_mul_assoc a b c)).
  - apply (law1 m). exact (λ a ↦ ap (residue m) (integer_mul_one a)).
  - apply (law3 m). exact (λ a b c ↦ ap (residue m) (integer_distrib a b c)).
Defined.

(** Only the zero multiple can be the difference between two bounded remainders. *)
Definition positive_shift_impossible (m r s t : ℕ) (bound : nat_lt r m)
  (p : of_nat r=of_nat s ⊕ of_nat m ⊗ of_nat (Nat.succ t)) : Zero.
Proof.
  pose (v := of_nat_injective r (s+m*Nat.succ t)
    (p · ap (integer_add (of_nat s)) (of_nat_mul _ _)⁻¹%_eq · (of_nat_add _ _)⁻¹)%_eq).
  apply (lt_irreflexive r). refine '(le_transitive bound _). exists (s+m*t).
  exact (add_swap m s (m*t) · ap (nat_add s) (mul_succ m t)⁻¹%_eq · v⁻¹)%_eq.
Defined.
Definition bounded_residue_unique (m r s : ℕ) (br : nat_lt r m) (bs : nat_lt s m)
  (h : modular_congruence m (of_nat r) (of_nat s)) : r=s.
Proof.
  elim ((congruence_shift _ _ _).1 h) using Sig.Sig_rect. intro k. revert k.
  refine '(integer_sign_cases (λ k ↦ of_nat r=of_nat s ⊕ of_nat m ⊗ k → r=s) _ _).
  - intros [|t] p.
    + exact (of_nat_injective _ _ (p · ap (integer_add _) (integer_mul_zero _) · integer_add_zero _)%_eq).
    + exact (disprove (positive_shift_impossible m r s t br p)).
  - intros [|t] p.
    + pose (z := ((FormalDifferences.zero_add _)⁻¹ · integer_add_neg (of_nat 0))%_eq :
                   integer_neg (of_nat 0)=of_nat 0).
      exact (of_nat_injective _ _ (p · ap (λ k ↦ of_nat s ⊕ of_nat m ⊗ k) z ·
        ap (integer_add _) (integer_mul_zero _) · integer_add_zero _)%_eq).
    + pose (q := reverse_shift m _ _ _ p).
      exact (disprove (positive_shift_impossible m s r t bs
        (q · ap (λ k ↦ of_nat r ⊕ of_nat m ⊗ k) (neg_neg _))%_eq)).
Defined.

Section Remainders.
  Context (m : ℕ) (nz : unequal m 0).
  Definition standard_remainder (a : Integer) : ∑ r : ℕ, nat_lt r m × modular_congruence m a (of_nat r).
  Proof.
    pose (v := integer_division a (of_nat m) (nonzero_embedding nz)).
    exists v.2.1. apply Sig.pair.
    - exact (transport (nat_lt v.2.1) (abs_nat m) v.2.2.2).
    - apply (congruence_shift _ _ _).2. exists v.1. exact (v.2.2.1 · integer_add_comm _ _)%_eq.
  Defined.
  Definition remainder_invariant a b (h : modular_congruence m a b) :
    (standard_remainder a).1=(standard_remainder b).1 :=
    let compose := modular_trans m in
    let u := standard_remainder a in let v := standard_remainder b in
    bounded_residue_unique m _ _ u.2.1 v.2.1
      (compose _ a _ (modular_sym m _ _ u.2.2) (compose a b _ h v.2.2)).
  Definition residue_index : Residue m → Fin m :=
    Quotient.rec _ _ (decidable_equality_is_set (fin_decides_equality m))
      (λ a ↦ bounded_index m (standard_remainder a).1 (standard_remainder a).2.1)
      (λ a b h ↦ fin_value_injective m _ _
        (bounded_value m _ _ · remainder_invariant a b h · (bounded_value m _ _)⁻¹)%_eq).
  Definition residue_fin_equiv : Residue m ≃ Fin m.
  Proof.
    apply (equivalence_from_inverses residue_index (λ i ↦ residue m (of_nat (fin_value i)))).
    - refine '(quotient_ind_prop (λ z ↦ HProp.literal {| carrier := z=residue m (of_nat (fin_value (residue_index z))); witness := quotient_is_set _ _ _ |}) _).
      intro a. pose (v := standard_remainder a).
      exact (Quotient.cocone v.2.2 · ap (λ k ↦ residue m (of_nat k)) (bounded_value _ _ v.2.1)⁻¹%_eq)%_eq.
    - intro i. pose (v := standard_remainder (of_nat (fin_value i))). apply fin_value_injective.
      exact (bounded_value m v.1 v.2.1 · bounded_residue_unique m _ _ v.2.1 (fin_bound i)
              (modular_sym m _ _ v.2.2))%_eq.
  Defined.
  Definition finite_residues : is_finite (Residue m) := ptr (m,residue_fin_equiv).
  Definition residue_cardinal : cardinal finite_residues=m := refl _.
End Remainders.

(** Identification of underlying types. The residue ring operations are defined on
    Residue m. The chosen equivalence computes the two representative maps. *)
Definition residue_eq_fin m (nz : unequal m 0) : Residue m = Fin m :=
  ua (residue_fin_equiv m nz).

Definition residue_decides_equality m (nz : unequal m 0) : equality_decision (Residue m).
Proof. rewrite (residue_eq_fin m nz). exact (fin_decides_equality m). Defined.

Definition standard_representative (m : ℕ) (nz : unequal m 0) (q : Residue m) :
  ∑ r : ℕ, nat_lt r m × ((residue m (of_nat r)=q) ×
    (∏ s, nat_lt s m → residue m (of_nat s)=q → r=s)).
Proof.
  pose (e := residue_fin_equiv m nz). pose (i := e q). exists (fin_value i). apply Sig.pair.
  - exact (fin_bound i).
  - pose (p := (Equiv.unit e q)⁻¹%_eq : residue m (of_nat (fin_value i))=q). apply Sig.pair. exact p.
    intros s h v. exact (bounded_residue_unique m _ _ (fin_bound i) h ((residue_effective m nz _ _).1 (p · v⁻¹)%_eq)).
Defined.

Definition residue_hom m : RingHom integer_ring (residue_ring m) :=
  @RingHom.literal integer_ring (residue_ring m)
    {| map := (residue m);
       preserves_zero := (refl _);
       preserves_one := (refl _);
       preserves_add := (λ _ _ ↦ refl _);
       preserves_neg := (λ _ ↦ refl _);
       preserves_mul := (λ _ _ ↦ refl _) |}.

Definition residue_power m (a : Integer) n := hom_ring_power (residue_hom m) a n.

Definition mod_zero_iff (m : ℕ) (nz : unequal m 0) (a : Integer) :
  (residue m a=residue m (of_nat 0)) ↔ divides integer_ring (of_nat m) a.
Proof.
  pose (v := residue_effective m nz a (of_nat 0)). pose (s := congruence_shift m a (of_nat 0)).
  apply Sig.pair.
  - intro p. elim (s.1 (v.1 p)) using Sig.Sig_rect. intros k q.
    exact (k,(q · FormalDifferences.zero_add _)%_eq).
  - intros [k q]. apply v.2. apply s.2. exists k.
    exact (q · (FormalDifferences.zero_add _)⁻¹)%_eq.
Defined.

(** Computation at quotient representatives and computation of a bounded residue are different operations. *)
Local Transparent integer_add integer_neg integer_mul absolute.
Example natural_numerals_compute : (2 : ℕ)=Nat.succ (Nat.succ Nat.zero) := refl _.
Example specified_cardinal_computes : cardinal (ptr (3,id_equiv (Fin 3)) : is_finite (Fin 3))=3 := refl _.
Example additive_power_computes : group_power (additive_group integer_ring) (of_nat 3) 4=of_nat 12 := refl _.
Example quotient_product_computes (m : ℕ) (a b : Integer) :
  residue_mul m (residue m a) (residue m b)=residue m (a ⊗ b) := refl _.
Example negative_remainder_computes :
  fin_value (residue_index 5 (λ p ↦ succ_ne_zero p) (residue 5 (integer_neg (of_nat 17))))=3 := refl _.
Example negative_residue_mod_five : residue 5 (integer_neg (of_nat 17))=residue 5 (of_nat 3).
Proof. apply (equiv_injective (residue_fin_equiv 5 (λ p ↦ succ_ne_zero p))). exact (refl _). Defined.
Example two_to_the_fourth_mod_five :
  modular_congruence 5 (ring_power integer_ring (of_nat 2) 4) (of_nat 1).
Proof. apply (congruence_shift _ _ _).2. exact (of_nat 3,refl _). Defined.

(** Reduction modulo a positive integer. All bounded representatives below
    refer to the quotient ring constructed above. *)
Definition residue_natural m (n : ℕ) := residue m (of_nat n).

Definition residue_representatives {m} (nz : unequal m 0) (P : Residue m → Type)
  (h : ∏ i : Fin m, P (residue_natural m (fin_value i))) (z : Residue m) : P z :=
  let e := residue_fin_equiv m nz in transport P (Equiv.unit e z)⁻¹%_eq (h (e z)).

Definition residue_section {m} (nz : unequal m 0) : RightInverse (residue m) :=
  (* The section needs the representative and its equation. The
     uniqueness comparison in standard_representative is unnecessary. *)
  let e := residue_fin_equiv m nz in
  {| RightInverse.inverse := λ z ↦ of_nat (fin_value (e z));
     RightInverse.counit := λ z ↦ (Equiv.unit e z)⁻¹%_eq |}.

Definition residue_congruence_reduction {m n} (multiple : natural_divides m n) a b :
  modular_congruence n a b → modular_congruence m a b :=
  divides_trans integer_ring (of_nat m) (of_nat n) _
    (of_nat multiple.1,(ap of_nat multiple.2 · of_nat_mul _ _)%_eq).
Definition residue_reduction {m n} (multiple : natural_divides m n) : Residue n → Residue m :=
  quotient_map _ _ (id Integer) (residue_congruence_reduction multiple).

(** Divisibility of the moduli makes reduction a ring homomorphism. The
    operations commute with reduction on representatives by computation. *)
Definition residue_reduction_hom {m n} (d : natural_divides m n) :
  RingHom (residue_ring n) (residue_ring m).
Proof.
  pose (f := residue_reduction d).
  (* Use the operations of the two fixed rings in all three laws. *)
  pose (source := residue_ring n).
  pose (target := residue_ring m).
  refine '(@RingHom.literal source target
    {| map := f;
       preserves_zero := (refl _);
       preserves_one := (refl _);
       preserves_add := _;
       preserves_neg := _;
       preserves_mul := _ |}).
  - exact (quotient_ind_prop2 (λ x y ↦ HProp.literal
      {| carrier := f (CommutativeRing.add source x y) = CommutativeRing.add target (f x) (f y);
         witness := quotient_is_set _ _ _ |}) (λ _ _ ↦ refl _)).
  - exact (quotient_ind_prop (λ x ↦ HProp.literal
      {| carrier := f (CommutativeRing.neg source x) = CommutativeRing.neg target (f x);
         witness := quotient_is_set _ _ _ |}) (λ _ ↦ refl _)).
  - exact (quotient_ind_prop2 (λ x y ↦ HProp.literal
      {| carrier := f (CommutativeRing.mul source x y) = CommutativeRing.mul target (f x) (f y);
         witness := quotient_is_set _ _ _ |}) (λ _ _ ↦ refl _)).
Defined.

Definition residue_remainder m n q r (division : n = r + m*q) :
  residue_natural m n = residue_natural m r :=
  Quotient.cocone ((congruence_shift m _ _).2
    (of_nat q, (ap of_nat division · of_nat_add r (m*q) ·
      ap (integer_add (of_nat r)) (of_nat_mul m q))%_eq)).

Definition residue_square m (x : Residue m) := residue_mul m x x.
Definition residue_cube m (x : Residue m) :=
  let mul := residue_mul m in mul (mul x x) x.

Definition square_remainder m i q r (h : i*i = r + m*q) :
  residue_square m (residue_natural m i) = residue_natural m r :=
  ((ap (residue m) (of_nat_mul i i))⁻¹ · residue_remainder m _ q r h)%_eq.
Definition cube_remainder m i q r (h : (i*i)*i = r + m*q) :
  residue_cube m (residue_natural m i) = residue_natural m r :=
  (ap (λ z ↦ residue_mul m z (residue_natural m i)) (ap (residue m) (of_nat_mul i i))⁻¹%_eq ·
   (ap (residue m) (of_nat_mul (i*i) i))⁻¹ · residue_remainder m _ q r h)%_eq.

Definition bounded_residue_injective {m} (nz : unequal m 0) {r s}
  (hr : nat_lt r m) (hs : nat_lt s m) :
  residue_natural m r = residue_natural m s → r = s :=
  λ p ↦ bounded_residue_unique m r s hr hs ((residue_effective m nz _ _).1 p).

(** Congruences checked on the quotient apply to integer representatives. *)
Definition integer_square_reduction m
  (square_fixed : ∏ x : Residue m, residue_square m x = x) (a b : Integer)
  (p : a = b ⊗ b) : residue m a = residue m b :=
  (ap (residue m) p · square_fixed (residue m b))%_eq.

Definition zero_residue_product m a b (h : residue m a = residue_natural m 0) :
  residue m (a ⊗ b) = residue_natural m 0 :=
  (ap (λ z ↦ residue_mul m z (residue m b)) h ·
   ap (residue m) (integer_mul_comm (of_nat 0) b · integer_mul_zero b)%_eq)%_eq.

Definition sum_remainder m a b q r (h : a+b = r + m*q) :
  residue_add m (residue_natural m a) (residue_natural m b) = residue_natural m r :=
  ((ap (residue m) (of_nat_add a b))⁻¹ · residue_remainder m _ q r h)%_eq.
