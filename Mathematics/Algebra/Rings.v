(** * Rings with two operations on one set *)
From HoTTM.Mathematics.Algebra Require Export Fields.

Prod Inductive Semigroup :=
  carrier :> Type;
  carrier_set : is_set carrier;
  multiply : carrier → carrier → carrier;
  associative : ∏ a b c, multiply (multiply a b) c = multiply a (multiply b c).

Prod Inductive Monoid :=
  semigroup (carrier; carrier_set; multiply; associative) :> Semigroup;
  identity : carrier;
  identity_left : ∏ a, multiply identity a = a;
  identity_right : ∏ a, multiply a identity = a.

Prod Inductive AbelianGroup :=
  group (carrier; carrier_set; identity; multiply; inverse; associative;
         identity_left; identity_right; inverse_left; inverse_right) :> Group;
  commutative : ∏ x y, multiply x y = multiply y x.

(** Only the carrier and its sethood proof are shared. *)
(** @math [3.2.10] An additive abelian group and a multiplicative monoid on one carrier, linked by both distributive laws. *)
Prod Inductive Ring :=
  additive (carrier; carrier_set; zero ::= identity; add ::= multiply; neg ::= inverse;
            add_assoc ::= associative; zero_add ::= identity_left; add_zero ::= identity_right;
            neg_add ::= inverse_left; add_neg ::= inverse_right;
            add_comm ::= commutative) :> AbelianGroup;
  multiplicative (carrier; carrier_set; mul ::= multiply; mul_assoc ::= associative;
                  one ::= identity; one_mul ::= identity_left; mul_one ::= identity_right) :> Monoid;
  distrib_left : ∏ x y z, mul x (add y z) = add (mul x y) (mul x z);
  distrib_right : ∏ x y z, mul (add x y) z = add (mul x z) (mul y z).

Definition underlying_ring (R : CommutativeRing) : Ring.
Proof.
  refine 'Ring.literal {|
    carrier := CommutativeRing.carrier R; carrier_set := CommutativeRing.carrier_set R;
    zero := CommutativeRing.zero R; add := CommutativeRing.add R; neg := CommutativeRing.neg R;
    add_assoc := CommutativeRing.add_assoc R; zero_add := left_zero R;
    add_zero := CommutativeRing.add_zero R; neg_add := Group.inverse_left (additive_group R);
    add_neg := CommutativeRing.add_neg R; add_comm := CommutativeRing.add_comm R;
    mul := CommutativeRing.mul R; mul_assoc := CommutativeRing.mul_assoc R;
    one := CommutativeRing.one R; one_mul := left_one R; mul_one := CommutativeRing.mul_one R;
    distrib_left := CommutativeRing.distrib R; distrib_right := _ |}.
  intros x y z. refine '(CommutativeRing.mul_comm R _ _ · CommutativeRing.distrib R z x y · _)%_eq.
  rewrite (CommutativeRing.mul_comm R z x). rewrite (CommutativeRing.mul_comm R z y). refl.
Defined.

Definition identity_hom (R : CommutativeRing) : RingHom R R :=
  @RingHom.literal R R {| map := id R; preserves_zero := refl _; preserves_one := refl _;
    preserves_add := λ _ _ ↦ refl _; preserves_neg := λ _ ↦ refl _; preserves_mul := λ _ _ ↦ refl _ |}.

Definition compose_hom {R S T} (g : RingHom S T) (f : RingHom R S) : RingHom R T :=
  @RingHom.literal R T {| map := λ x ↦ g (f x);
    preserves_zero := (ap g (RingHom.preserves_zero f) · RingHom.preserves_zero g)%_eq;
    preserves_one := (ap g (RingHom.preserves_one f) · RingHom.preserves_one g)%_eq;
    preserves_add := λ x y ↦ (ap g (RingHom.preserves_add f x y) · RingHom.preserves_add g _ _)%_eq;
    preserves_neg := λ x ↦ (ap g (RingHom.preserves_neg f x) · RingHom.preserves_neg g _)%_eq;
    preserves_mul := λ x y ↦ (ap g (RingHom.preserves_mul f x y) · RingHom.preserves_mul g _ _)%_eq |}.

Definition group_identity_hom (G : Group) : GroupHom G G :=
  @GroupHom.literal G G {| map := id G; preserves_identity := refl _;
    preserves_product := λ _ _ ↦ refl _ |}.

Definition group_compose_hom {G H K} (g : GroupHom H K) (f : GroupHom G H) : GroupHom G K :=
  @GroupHom.literal G K {| map := λ x ↦ g (f x);
    preserves_identity := (ap g (GroupHom.preserves_identity f) · GroupHom.preserves_identity g)%_eq;
    preserves_product := λ x y ↦ (ap g (GroupHom.preserves_product f x y) ·
      GroupHom.preserves_product g _ _)%_eq |}.
