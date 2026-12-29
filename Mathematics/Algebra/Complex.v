(** * Complex arithmetic over a commutative ring

    Order and inverses enter only in the field construction. *)
From HoTTM.Mathematics Require Export Algebra.Squares.
From HoTTM.Mathematics Require Import SetsAndEmbeddings.
Prod Inductive Complex (R : CommutativeRing) :=
  re : R;
  im : R.

Module ComplexNumbers.
  Import RingIdentities.
Section Laws.
  Context (R : CommutativeRing).
  Local Notation C := (Complex R).
  Local Notation mk := (@Complex.Build_Complex R).
  Local Notation plus := (CommutativeRing.add R).
  Local Notation times := (CommutativeRing.mul R).
  Local Notation opp := (CommutativeRing.neg R).
  Local Notation O := (CommutativeRing.zero R).
  Local Notation I := (CommutativeRing.one R).
  Local Notation re := Complex.re.
  Local Notation im := Complex.im.

  Definition ext (x y : C) (a : re x = re y) (b : im x = im y) : x = y.
  Proof.
    destruct x as [s t], y as [u v]. change (s = u) in a. change (t = v) in b.
    destruct a. destruct b. refl.
  Defined.
  Definition carrier_set : is_set C.
  Proof.
    refine '(set_of_reflexive_prop_relation (λ x y : C ↦ (re x = re y) × (im x = im y))
      (λ _ ↦ (refl _,refl _)) _ (λ x y p ↦ ext x y p.1 p.2)).
    intros x y. exact (HProp.witness (and
      HProp.literal {| carrier := re x = re y; witness := CommutativeRing.carrier_set R _ _ |}
      HProp.literal {| carrier := im x = im y; witness := CommutativeRing.carrier_set R _ _ |})).
  Defined.
  Definition scalar (x : R) := mk x O.
  Definition zero := scalar O.
  Definition one := scalar I.
  Definition i := mk O I.
  Definition add (x y : C) := mk (plus (re x) (re y)) (plus (im x) (im y)).
  Definition neg (x : C) := mk (opp (re x)) (opp (im x)).
  Definition mul (x y : C) :=
    mk (plus (times (re x) (re y)) (opp (times (im x) (im y))))
       (plus (times (re x) (im y)) (times (im x) (re y))).
  (** @math [5.3.20] $(x,y)\mapsto(x,-y)$. *)
  Definition conjugate (x : C) := mk (re x) (opp (im x)).
  Definition norm_squared (x : C) := plus (times (re x) (re x)) (times (im x) (im x)).
  Definition injective (x y : R) (h : scalar x = scalar y) : x = y := ap re h.

  Local Ltac2 Notation "components" :=
    apply ext; cbn [mul add neg scalar zero one conjugate norm_squared i Complex.re Complex.im].
  Definition add_comm (x y : C) : add x y = add y x.
  Proof. components. ring_identity R. ring_identity R. Defined.
  Definition add_assoc (x y z : C) : add (add x y) z = add x (add y z).
  Proof. components. ring_identity R. ring_identity R. Defined.
  Definition add_zero (x : C) : add x zero = x.
  Proof. components. ring_identity R. ring_identity R. Defined.
  Definition add_neg (x : C) : add x (neg x) = zero.
  Proof. components. all: apply (CommutativeRing.add_neg R). Defined.
  Definition mul_comm (x y : C) : mul x y = mul y x.
  Proof. components. ring_identity R. ring_identity R. Defined.
  Definition mul_assoc (x y z : C) : mul (mul x y) z = mul x (mul y z).
  Proof. components. ring_identity R. ring_identity R. Defined.
  Definition mul_one (x : C) : mul x one = x.
  Proof. components. ring_identity R. ring_identity R. Defined.
  Definition distrib (x y z : C) : mul x (add y z) = add (mul x y) (mul x z).
  Proof. components. ring_identity R. ring_identity R. Defined.

  Definition ring : CommutativeRing := CommutativeRing.literal {|
    carrier := C; carrier_set := carrier_set; zero := zero; one := one; add := add; neg := neg;
    mul := mul; add_comm := add_comm; add_assoc := add_assoc; add_zero := add_zero;
    add_neg := add_neg; mul_comm := mul_comm; mul_assoc := mul_assoc; mul_one := mul_one;
    distrib := distrib |}.
  Definition scalar_mul (x y : R) : scalar (times x y) = mul (scalar x) (scalar y).
  Proof. components. ring_identity R. ring_identity R. Defined.
  Definition embedding : RingHom R ring.
  Proof.
    refine '(@RingHom.literal R ring {| map := scalar; preserves_zero := refl _;
      preserves_one := refl _; preserves_add := _; preserves_neg := _; preserves_mul := scalar_mul |}).
    - intros x y. change (scalar (plus x y) = add (scalar x) (scalar y)).
      components. ring_identity R. ring_identity R.
    - intro x. change (scalar (opp x) = neg (scalar x)). components. ring_identity R. ring_identity R.
  Defined.
  (** @math [5.3.10] $i^2=-1$. *)
  Definition i_squared : mul i i = neg one.
  Proof. components. ring_identity R. ring_identity R. Defined.
  Definition involution (x : C) : conjugate (conjugate x) = x.
  Proof. components. ring_identity R. ring_identity R. Defined.
  Definition conjugate_add (x y : C) : conjugate (add x y) = add (conjugate x) (conjugate y).
  Proof. components. ring_identity R. ring_identity R. Defined.
  Definition conjugate_neg (x : C) : conjugate (neg x) = neg (conjugate x).
  Proof. components. ring_identity R. ring_identity R. Defined.
  Definition conjugate_mul (x y : C) : conjugate (mul x y) = mul (conjugate x) (conjugate y).
  Proof. components. ring_identity R. ring_identity R. Defined.
  Definition conjugate_scalar (x : R) : conjugate (scalar x) = scalar x.
  Proof. components. ring_identity R. ring_identity R. Defined.
  Definition conjugate_i : conjugate i = neg i.
  Proof. components. ring_identity R. ring_identity R. Defined.
  Definition norm_product (x : C) : mul x (conjugate x) = scalar (norm_squared x).
  Proof.
    components. unfold norm_squared. ring_identity R.
    rewrite (mul_neg R _ _). rewrite (CommutativeRing.mul_comm R (im x) (re x)).
    exact (Group.inverse_left (additive_group R) _).
  Defined.
  (** @math [5.3.30] The squared norm $x^2+y^2$ is multiplicative. *)
  Definition norm_mul (x y : C) : norm_squared (mul x y) = times (norm_squared x) (norm_squared y).
  Proof.
    apply injective.
    exact ((norm_product _)⁻¹ · ap (mul (mul x y)) (conjugate_mul x y) ·
      ring_interchange ring x y (conjugate x) (conjugate y) ·
      ap (λ t ↦ mul t (mul y (conjugate y))) (norm_product x) ·
      ap (mul (scalar (norm_squared x))) (norm_product y) · (scalar_mul _ _)⁻¹)%_eq.
  Defined.
  Context (P : PositiveCone R) (L : LinearOrderStructure P).
  Definition norm_nonnegative (x : C) : Squares.nonnegative P (norm_squared x) :=
    Squares.sum P L _ _ (Squares.square P L _) (Squares.square P L _).
  Definition definite (x : C) (h : norm_squared x = O) : x = zero :=
    ext x zero (Squares.component P L (re x) (im x) h)
      (Squares.component P L (im x) (re x) (CommutativeRing.add_comm R _ _ · h)%_eq).
  Context (K : FieldStructure R).
  Definition invert (x : C) (p : unequal x zero) : Divisibility.unit ring x.
  Proof.
    pose (u := FieldStructure.invert_nonzero K (norm_squared x) (λ e ↦ p (definite x e))).
    refine '(mul (conjugate x) (scalar u.1),_).
    exact (ap scalar u.2 · scalar_mul _ _ ·
      ap (λ t ↦ mul t (scalar u.1)) (norm_product x)⁻¹%_eq · mul_assoc _ _ _)%_eq.
  Defined.
  (** @math [5.3.40] Conjugation and the squared norm give division over the ordered field. *)
  Definition field : FieldStructure ring :=
    @FieldStructure.literal ring {| nontrivial := λ e ↦ FieldStructure.nontrivial K (ap re e);
      invert_nonzero := invert |}.
End Laws.
End ComplexNumbers.
