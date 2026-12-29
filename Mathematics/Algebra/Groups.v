From HoTTM.Mathematics Require Export Arithmetic.NaturalArithmetic Decisions.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.

(** Groups and their homomorphisms. We use left cosets xH throughout. *)
(** @math [3.1.10] A monoid with inverses. *)
Prod Inductive Group :=
  carrier :> Type; carrier_set : is_set carrier;
  identity : carrier; multiply : carrier → carrier → carrier; inverse : carrier → carrier;
  associative : ∏ x y z, multiply (multiply x y) z = multiply x (multiply y z);
  identity_left : ∏ x, multiply identity x=x;
  identity_right : ∏ x, multiply x identity=x;
  inverse_left : ∏ x, multiply (inverse x) x=identity;
  inverse_right : ∏ x, multiply x (inverse x)=identity.
Prod Inductive GroupHom (G K : Group) :=
  map :> G → K;
  preserves_identity : map (Group.identity G)=Group.identity K;
  preserves_product : ∏ x y, map (Group.multiply G x y)=Group.multiply K (map x) (map y).
(** @math [3.1.20] A carrier predicate closed under the group operations. *)
Prod Inductive Subgroup (G : Group) :=
  member : G → HProp; contains_identity : member (Group.identity G);
  closed_product : ∏ x y, member x → member y → member (Group.multiply G x y);
  closed_inverse : ∏ x, member x → member (Group.inverse G x).
Definition subgroup_carrier {G} (H : Subgroup G) := ∑ x : G, Subgroup.member H x.

Definition subgroup_group {G : Group} (H : Subgroup G) : Group.
Proof.
  refine '(Group.literal
    {| carrier := (subgroup_carrier H);
       carrier_set := (subtype_is_set (Group.carrier_set G) (Subgroup.member H));
       identity := (Group.identity G,Subgroup.contains_identity H);
       multiply := (λ u v ↦ (Group.multiply G u.1 v.1,Subgroup.closed_product H _ _ u.2 v.2));
       inverse := (λ u ↦ (Group.inverse G u.1,Subgroup.closed_inverse H _ u.2));
       associative := _;
       identity_left := _;
       identity_right := _;
       inverse_left := _;
       inverse_right := _ |}).
  - intros u v w. apply (subtype_eq (λ x ↦ HProp.witness (Subgroup.member H x))). apply (Group.associative G).
  - intro u. apply (subtype_eq (λ x ↦ HProp.witness (Subgroup.member H x))). apply (Group.identity_left G).
  - intro u. apply (subtype_eq (λ x ↦ HProp.witness (Subgroup.member H x))). apply (Group.identity_right G).
  - intro u. apply (subtype_eq (λ x ↦ HProp.witness (Subgroup.member H x))). apply (Group.inverse_left G).
  - intro u. apply (subtype_eq (λ x ↦ HProp.witness (Subgroup.member H x))). apply (Group.inverse_right G).
Defined.
Definition subgroup_inclusion {G : Group} (H : Subgroup G) : GroupHom (subgroup_group H) G :=
  @GroupHom.literal (subgroup_group H) G
    {| map := Sig.pr1;
       preserves_identity := (refl _);
       preserves_product := (λ _ _ ↦ refl _) |}.

Declare Scope fermat_group_scope.
Delimit Scope fermat_group_scope with fermat_group.

Section GroupLaws.
  Context (G : Group).
  Local Infix "⋆" := (Group.multiply G) : fermat_group_scope.
  Local Open Scope fermat_group_scope.
  Local Notation e := (Group.identity G).
  Definition undo_left x y : Group.inverse G x ⋆ (x ⋆ y)=y :=
    ((Group.associative G _ _ _)⁻¹ · ap (λ t ↦ t ⋆ y) (Group.inverse_left G x) · Group.identity_left G y)%_eq.
  Definition group_cancel_left a x y (p : a ⋆ x=a ⋆ y) : x=y :=
    ((undo_left a x)⁻¹ · ap (Group.multiply G (Group.inverse G a)) p · undo_left a y)%_eq.
  Definition group_power (x : G) : ℕ → G :=
    Nat.Nat_rect (λ _ ↦ Group.carrier G) e (λ _ y ↦ x ⋆ y).
  (** @math [3.1.40] Addition of exponents becomes multiplication. *)
  Definition power_add (x : G) (n m : ℕ) : group_power x (n+m)=group_power x n ⋆ group_power x m.
  Proof. elim n using Nat.Nat_rect.
    - exact (Group.identity_left G _)⁻¹%_eq.
    - intros k ih. exact (ap (Group.multiply G x) ih · (Group.associative G _ _ _)⁻¹)%_eq.
  Defined.
  Definition power_one (x : G) : group_power x 1=x := Group.identity_right G x.
  Definition power_multiply (x : G) (n m : ℕ) : group_power x (n*m)=group_power (group_power x m) n.
  Proof. elim n using Nat.Nat_rect. exact (refl _).
    intros k ih. exact (power_add x m (k*m) · ap (Group.multiply G (group_power x m)) ih)%_eq.
  Defined.
  Definition power_identity (n : ℕ) : group_power e n=e :=
    Nat.Nat_rect (λ n ↦ group_power e n=e) (refl e) (λ k ih ↦ (Group.identity_left G _ · ih)%_eq) n.
  Definition power_of_multiple (x : G) (m : ℕ) (p : group_power x m=e) (k : ℕ) :
    group_power x (m*k)=e :=
    (map_small_eq (group_power x) (mul_comm m k) · power_multiply x k m · ap (λ t ↦ group_power t k) p · power_identity k)%_eq.
End GroupLaws.
Definition hom_power {G K} (f : GroupHom G K) (x : G) (n : ℕ) :
  f (group_power G x n)=group_power K (f x) n.
Proof. elim n using Nat.Nat_rect. exact (GroupHom.preserves_identity f).
  intros k ih. exact (GroupHom.preserves_product f x _ · ap (Group.multiply K (f x)) ih)%_eq. Defined.

Inductive GeneratedBy {G : Group} (x : G) : G → Type :=
| generator_word : GeneratedBy x x
| identity_word : GeneratedBy x (Group.identity G)
| product_word {a b} : GeneratedBy x a → GeneratedBy x b → GeneratedBy x (Group.multiply G a b)
| inverse_word {a} : GeneratedBy x a → GeneratedBy x (Group.inverse G a).
Arguments generator_word {G x}.
Arguments identity_word {G x}.
Arguments product_word {G x a b} _ _.
Arguments inverse_word {G x a} _.
(** @math [3.1.30] The subgroup generated by one element. *)
Definition cyclic_subgroup {G : Group} (x : G) : Subgroup G.
Proof.
  refine '(@Subgroup.literal G
    {| member := (λ a ↦ merely (GeneratedBy x a));
       contains_identity := (ptr identity_word);
       closed_product := _;
       closed_inverse := _ |}).
  - intros a b u v. refine '(PropTrunc_rec prop_trunc_is_prop _ u). intro p.
    exact (PropTrunc_rec prop_trunc_is_prop (λ q ↦ ptr (product_word p q)) v).
  - intros a h. exact (PropTrunc_rec prop_trunc_is_prop (λ p ↦ ptr (inverse_word p)) h).
Defined.
Definition cyclic_least {G : Group} (x : G) (H : Subgroup G) (hx : Subgroup.member H x) :
  ∏ a, Subgroup.member (cyclic_subgroup x) a → Subgroup.member H a.
Proof. intros a h. refine '(PropTrunc_rec (HProp.witness (Subgroup.member H a)) _ h). intro w.
  elim w using GeneratedBy_rect.
  - exact hx.
  - exact (Subgroup.contains_identity H).
  - intros u v _ hu _ hv. exact (Subgroup.closed_product H u v hu hv).
  - intros u _ hu. exact (Subgroup.closed_inverse H u hu).
Defined.
Definition power_word {G : Group} (x : G) (n : ℕ) : GeneratedBy x (group_power G x n) :=
  Nat.Nat_rect (λ n ↦ GeneratedBy x (group_power G x n)) identity_word (λ k h ↦ product_word generator_word h) n.

Derive Branches GeneratedBy.
