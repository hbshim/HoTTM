From HoTTM.Mathematics Require Export Algebra.Groups FiniteTypes.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.

Definition group_is_finite (G : Group) := is_finite (Group.carrier G).

Section LeftCosets.
  Context {G : Group} (H : Subgroup G).
  Local Notation Hs := (subgroup_carrier H).
  Local Infix "⋆" := (Group.multiply G) : fermat_group_scope.
  Local Open Scope fermat_group_scope.
  Definition coset_relation (x y : G) : HProp.
  Proof. refine 'HProp.literal {| carrier := ∑ h : Hs, x ⋆ h.1=y; witness := _ |}.
    intros u v. apply (subtype_eq (λ _ ↦ Group.carrier_set G _ _)).
    apply (subtype_eq (λ a ↦ HProp.witness (Subgroup.member H a))).
    exact (group_cancel_left G x _ _ (u.2 · v.2⁻¹)%_eq).
  Defined.
  Definition coset_laws : EquivalenceRelation.relation_pred (λ x y ↦ HProp.carrier (coset_relation x y)).
  Proof.
    constructor.
    - intro x. exact ((Group.identity G,Subgroup.contains_identity H), Group.identity_right G x).
    - constructor.
      + intros x y [[h mem] p].
        exists (Group.inverse G h,Subgroup.closed_inverse H h mem).
        exact (ap (λ t ↦ t ⋆ Group.inverse G h) p⁻¹%_eq · Group.associative G _ _ _ ·
               ap (Group.multiply G x) (Group.inverse_right G h) · Group.identity_right G x)%_eq.
      + intros x y z [[h a] p] [[k b] q].
        exists (h ⋆ k,Subgroup.closed_product H h k a b).
        exact ((Group.associative G x h k)⁻¹ · ap (λ t ↦ t ⋆ k) p · q)%_eq.
  Defined.
  Definition Cosets := SetQuotient (λ x y ↦ HProp.carrier (coset_relation x y)).
  Definition coset (x : G) : Cosets := quot x.
  Definition coset_fiber (q : Cosets) := ∑ y : G, q=coset y.
  Definition coset_at (x : G) : Hs ≃ coset_fiber (coset x).
  Proof.
    pose (f := λ h : Hs ↦ @Sig.pair _ (λ y ↦ coset x=coset y) (x ⋆ h.1)
      (@Quotient.cocone _ (λ a b ↦ HProp.carrier (coset_relation a b)) x _ (h,refl _))).
    pose (w := λ v : coset_fiber (coset x) ↦ (quotient_effective coset_relation coset_laws x v.1).1 v.2).
    apply (equivalence_from_inverses f (λ v ↦ (w v).1)).
    - intro h. apply (subtype_eq (λ a ↦ HProp.witness (Subgroup.member H a))).
      exact (group_cancel_left G x _ _ (w (f h)).2⁻¹%_eq).
    - intro v. apply (subtype_eq (λ _ ↦ quotient_is_set _ _ _)). exact (w v).2.
  Defined.
  Definition cosets_equivalent (q : Cosets) : PropTrunc (Hs ≃ coset_fiber q) :=
    quotient_ind_prop (λ q ↦ merely (Hs ≃ coset_fiber q)) (λ x ↦ ptr (coset_at x)) q.
  Definition coset_decision (d : ∏ x, decidable (Subgroup.member H x)) x y : decidable (coset_relation x y).
  Proof.
    refine '(decide_along _ _ (d (Group.multiply G (Group.inverse G x) y))).
    - intro h. exists (Group.multiply G (Group.inverse G x) y,h).
      exact ((Group.associative G _ _ _)⁻¹ · ap (λ t ↦ t ⋆ y) (Group.inverse_right G x) · Group.identity_left G y)%_eq.
    - intros [[a h] p]. exact (transport (λ t ↦ Subgroup.member H t)
        ((undo_left G x a)⁻¹ · ap (Group.multiply G (Group.inverse G x)) p)%_eq h).
  Defined.
  Definition coset_equivalence_from_representative q (v : ∑ a, coset a=q) : Hs ≃ coset_fiber q :=
    transport (λ z ↦ Hs ≃ coset_fiber z) v.2 (coset_at v.1).
  Definition enumerated_coset_equivalence (w : Enumeration (Group.carrier G))
    (d : ∏ x, decidable (Subgroup.member H x)) q : Hs ≃ coset_fiber q :=
    coset_equivalence_from_representative q (quotient_representatives _ coset_laws (coset_decision d) w q).
  Definition coset_decomposition (s : ∏ q, ∑ x, coset x=q) : (Cosets × Hs) ≃ Group.carrier G.
  Proof.
    refine '(equiv_compose (sigma_fiber_equiv (λ q ↦ coset_equivalence_from_representative q (s q))) _).
    apply (equivalence_from_inverses (λ u : ∑ q, coset_fiber q ↦ u.2.1)
      (λ x ↦ (coset x,(x,refl _)))).
    - intros [q [x p]]. revert q p. exact (eq_cod_based_rect (coset x)
        (λ q p ↦ (q,(x,p))=(coset x,(x,refl _)) :> (∑ z, coset_fiber z)) (refl _)).
    - intro x. exact (refl _).
  Defined.
End LeftCosets.

(** Lagrange for a finite subgroup, or equivalently for decidable membership in a finite group. *)
Definition subgroup_decidable {G : Group} (H : Subgroup G) (g : group_is_finite G)
  (h : is_finite (subgroup_carrier H)) (x : G) : decidable (Subgroup.member H x).
Proof.
  refine '(PropTrunc_rec (HProp.witness (decidability_prop (Subgroup.member H x))) _ h). intro w.
  refine '(decide_along _ _ (search_enumeration w (λ v : subgroup_carrier H ↦ v.1=x)
    (λ v ↦ finite_decides_equality g v.1 x))).
  - intros [[y hy] p]. exact (transport (λ a ↦ Subgroup.member H a) p hy).
  - intro hx. exact ((x,hx),refl x).
Defined.
Definition finite_cosets {G : Group} (H : Subgroup G) (g : group_is_finite G) (h : is_finite (subgroup_carrier H)) :=
  finite_quotient (coset_relation H) (coset_laws H) (coset_decision H (subgroup_decidable H g h)) g.
(** @math [3.1.50] For a finite group and finite subgroup, $|G|=[G:H]\,|H|$. *)
Theorem lagrange {G : Group} (H : Subgroup G) (g : group_is_finite G) (h : is_finite (subgroup_carrier H)) :
  cardinal g = cardinal (finite_cosets H g h) * cardinal h.
Proof.
  refine '(PropTrunc_rec (nat_is_set _ _) _
    (merely_quotient_representatives _ (coset_laws H) (coset_decision H (subgroup_decidable H g h)) g)).
  intro s. pose (q := finite_cosets H g h).
  exact (cardinal_eq_of_equiv g (finite_product q h) (equiv_inverse (coset_decomposition H s)) · cardinal_product q h)%_eq.
Defined.
Definition lagrange_divides {G : Group} (H : Subgroup G) (g : group_is_finite G) (h : is_finite (subgroup_carrier H)) :
  natural_divides (cardinal h) (cardinal g) :=
  (cardinal (finite_cosets H g h),(lagrange H g h · mul_comm _ _)%_eq).

Theorem lagrange_decidable_subgroup {G : Group} (H : Subgroup G)
  (g : group_is_finite G) (d : ∏ x, decidable (Subgroup.member H x)) :
  let h := finite_subset g (Subgroup.member H) d in
  cardinal g = cardinal (finite_cosets H g h) * cardinal h.
Proof. exact (lagrange H g (finite_subset g (Subgroup.member H) d)). Defined.

Section Periods.
  Context (G : Group) (x : G).
  Local Notation power := (group_power G x).
  Local Notation e := (Group.identity G).
  Definition returns (k : ℕ) := power (Nat.succ k)=e.
  Definition power_gap {a b : ℕ} (h : nat_lt a b) (p : power a=power b) : returns h.1 :=
    group_cancel_left G (power a) _ e
      ((power_add G x a (Nat.succ h.1))⁻¹ · map_small_eq power (add_succ a h.1 · h.2)%_eq ·
       p⁻¹ · (Group.identity_right G _)⁻¹)%_eq.
  Definition distinct_powers n (no : ∏ d, nat_lt d n → returns d → Zero) :
    injective (λ i : Fin (Nat.succ n) ↦ power (fin_value i)).
  Proof.
    assert (strict : ∏ a b : ℕ, nat_le b n → nat_lt a b → power a=power b → Zero).
    { intros a b bound h p. refine '(no h.1 _ (power_gap h p)).
      refine '(le_transitive _ bound). exists a. exact (ap Nat.succ (add_comm h.1 a) · h.2)%_eq. }
    intros i j p. apply fin_value_injective.
    pose (bi := NaturalNumber.le_pred (fin_bound i)). pose (bj := NaturalNumber.le_pred (fin_bound j)).
    elim (compare_gap (fin_value i) (fin_value j)) using Sum.Sum_rect.
    - intro h. elim (le_cases h) using Sum.Sum_rect. exact (id _).
      intro lt. exact (disprove (strict _ _ bj lt p)).
    - intro lt. exact (disprove (strict _ _ bi lt p⁻¹%_eq)).
  Defined.
  Definition least_return (g : group_is_finite G) : ∑ k, first_witness returns k.
  Proof.
    refine '(PropTrunc_rec (first_unique (λ i ↦ HProp.literal {| carrier := returns i; witness := Group.carrier_set G _ _ |})) _ g).
    intros [n a]. elim (first_below returns (λ i ↦ finite_decides_equality g _ _) n) using Sum.Sum_rect.
    - intro w. exact (w.1,w.2.2).
    - intro none. apply disprove. apply (lt_irreflexive n).
      apply (finite_injection_bound _ _ (λ i ↦ a (power (fin_value i)))).
      intros i j p. exact (distinct_powers n (λ d h t ↦ none (d,(h,t))) i j (equiv_injective a p)).
  Defined.
  Definition element_order (g : group_is_finite G) : ℕ := Nat.succ (least_return g).1.
  Definition power_order (g : group_is_finite G) : power (element_order g)=e := (least_return g).2.1.
  Definition power_remainder (g : group_is_finite G) (n : ℕ) :
    ∑ r, nat_lt r (element_order g) × (power n=power r).
  Proof.
    pose (v := natural_division n (least_return g).1). exists v.2.1. apply Sig.pair. exact v.2.2.2.
    exact (map_small_eq power v.2.2.1 · power_add G x _ _ ·
      ap (λ t ↦ Group.multiply G t (power v.2.1)) (power_of_multiple G x _ (power_order g) v.1) ·
      Group.identity_left G _)%_eq.
  Defined.
End Periods.

Theorem element_order_divides_iff (G : Group) (x : G) (g : group_is_finite G) (n : ℕ) :
  natural_divides (element_order G x g) n ↔ (group_power G x n=Group.identity G).
Proof.
  pose (k := (least_return G x g).1). apply Sig.pair.
  - intros [d p]. exact (map_small_eq (group_power G x) p · power_of_multiple G x _ (power_order G x g) d)%_eq.
  - intro h. elim (natural_division n k) using Sig.Sig_rect. intros d [r [p bound]].
    assert (ret : group_power G x r=Group.identity G).
    { refine '(_ · h)%_eq. exact ((Group.identity_left G _)⁻¹ ·
        ap (λ v ↦ Group.multiply G v (group_power G x r)) (power_of_multiple G x _ (power_order G x g) d)⁻¹%_eq ·
        (power_add G x _ _)⁻¹ · map_small_eq (group_power G x) p⁻¹%_eq)%_eq. }
    assert (zero : r=0).
    { revert ret. revert bound. elim r using Nat.Nat_rect.
      - intros _ _. exact (refl _).
      - intros j _ b v. exact (disprove ((least_return G x g).2.2 j (b.1,ap nat_pred b.2) v)). }
    exact (d,(p · ap (nat_add (Nat.succ k*d)) zero · add_zero _)%_eq).
Defined.

Section CyclicOrder.
  Universe u.
  Context (G : Group@{u}) (x : G) (g : group_is_finite G).
  Local Notation power := (group_power G x).
  Let k : ℕ := element_order G x g.
  Let H : Subgroup@{u u} G := cyclic_subgroup x.
  Definition inverse_power (n : ℕ) : ∑ d, power d = Group.inverse G (power n).
  Proof.
    pose (v := power_remainder G x g n). pose (d := Nat.succ v.2.1.1). exists d.
    apply (group_cancel_left G (power n)). refine '(_ · (Group.inverse_right G _)⁻¹)%_eq.
    exact (ap (λ t ↦ Group.multiply G t (power d)) v.2.2 · (power_add G x _ _)⁻¹ ·
      map_small_eq power (add_succ v.1 v.2.1.1 · v.2.1.2)%_eq · power_order G x g)%_eq.
  Defined.
  Definition word_exponent {z} (w : GeneratedBy x z) : ∑ n, power n=z.
  Proof. elim w using GeneratedBy_rect.
    - exact (1,power_one G x).
    - exact (0,refl _).
    - intros a b _ [i p] _ [j q]. exists (i+j).
      exact (power_add G x i j · ap (λ t ↦ Group.multiply G t (power j)) p · ap (Group.multiply G a) q)%_eq.
    - intros a _ [i p]. pose (v := inverse_power i). exact (v.1,(v.2 · ap (Group.inverse G) p)%_eq).
  Defined.
  Definition cyclic_index (z : subgroup_carrier H) : ∑ i : Fin k, power (fin_value i)=z.1.
  Proof.
    refine '(@PropTrunc_rec (GeneratedBy x z.1) (∑ i : Fin k, power (fin_value i)=z.1) _ _ z.2).
    - intros u v. apply (subtype_eq (λ i ↦ Group.carrier_set G _ _)).
      exact (distinct_powers G x _ (least_return G x g).2.2 u.1 v.1 (u.2 · v.2⁻¹)%_eq).
    - intro w. pose (a := word_exponent w). pose (v := power_remainder G x g a.1).
      exists (bounded_index k v.1 v.2.1).
      exact (map_small_eq power (bounded_value _ _ _) · v.2.2⁻¹ · a.2)%_eq.
  Defined.
  Definition enumerate_cyclic : Fin k ≃ subgroup_carrier H.
  Proof.
    pose (f := λ i : Fin k ↦ @Sig.pair _ (λ z ↦ Subgroup.member H z)
      (power (fin_value i)) (ptr (power_word x (fin_value i)))).
    apply (equivalence_from_inverses f (λ z ↦ (cyclic_index z).1)).
    - intro i. exact (distinct_powers G x _ (least_return G x g).2.2 _ _ (cyclic_index (f i)).2⁻¹%_eq).
    - intro z. apply (subtype_eq (λ a ↦ HProp.witness (Subgroup.member H a))). exact (cyclic_index z).2.
  Defined.
  Definition cyclic_finite : is_finite (subgroup_carrier H) := ptr (k,equiv_inverse enumerate_cyclic).
  Definition order_is_cyclic_cardinal : k=cardinal cyclic_finite := refl _.
  Theorem finite_group_power : power (cardinal g)=Group.identity G.
  Proof. pose (d := lagrange_divides H g cyclic_finite).
    exact (map_small_eq power d.2 · power_of_multiple G x k (power_order G x g) d.1)%_eq.
  Defined.
End CyclicOrder.
