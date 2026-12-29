(** * Hamilton's quaternions

    Write a pair as a + b j with complex coefficients on the left.
    The rule j c = conjugate(c) j determines the product. *)
From HoTTM.Mathematics Require Export Algebra.Complex.
From HoTTM.Mathematics Require Import SetsAndEmbeddings.

Prod Inductive Quaternion (R : CommutativeRing) :=
  first : Complex R;
  second : Complex R.

Module Hamilton.
  Import RingIdentities.
Section Laws.
  Context (R : CommutativeRing).
  Local Notation C := (ComplexNumbers.ring R).
  Local Notation H := (Quaternion R).
  Local Notation mk := (@Quaternion.Build_Quaternion R).
  Local Notation a := Quaternion.first.
  Local Notation b := Quaternion.second.
  Local Notation plus := (CommutativeRing.add C).
  Local Notation times := (CommutativeRing.mul C).
  Local Notation opp := (CommutativeRing.neg C).
  Local Notation O := (CommutativeRing.zero C).
  Local Notation I := (CommutativeRing.one C).
  Local Notation bar := (ComplexNumbers.conjugate R).
  Local Notation inc := (ComplexNumbers.scalar R).
  Local Notation sq := (ComplexNumbers.norm_squared R).
  Local Notation radd := (CommutativeRing.add R).
  Local Notation rmul := (CommutativeRing.mul R).

  Definition ext (x y : H) (u : a x = a y) (v : b x = b y) : x = y.
  Proof.
    destruct x as [s t], y as [m n]. change (s = m) in u. change (t = n) in v.
    destruct u. destruct v. refl.
  Defined.
  Definition carrier_set : is_set H.
  Proof.
    refine '(set_of_reflexive_prop_relation (λ x y : H ↦ (a x = a y) × (b x = b y))
      (λ _ ↦ (refl _,refl _)) _ (λ x y p ↦ ext x y p.1 p.2)).
    intros x y. exact (HProp.witness (and
      HProp.literal {| carrier := a x = a y; witness := CommutativeRing.carrier_set C _ _ |}
      HProp.literal {| carrier := b x = b y; witness := CommutativeRing.carrier_set C _ _ |})).
  Defined.
  (** @math [5.4.10] Embed a complex number in the first coordinate of a complex pair. *)
  Definition of_complex (z : C) := mk z O.
  Definition scalar (x : R) := of_complex (inc x).
  Definition zero := of_complex O.
  Definition one := of_complex I.
  Definition i := of_complex (ComplexNumbers.i R).
  Definition j := mk O I.
  Definition k := mk O (ComplexNumbers.i R).
  Definition add (x y : H) := mk (plus (a x) (a y)) (plus (b x) (b y)).
  Definition neg (x : H) := mk (opp (a x)) (opp (b x)).
  Definition mul (x y : H) :=
    mk (plus (times (a x) (a y)) (opp (times (b x) (bar (b y)))))
       (plus (times (a x) (b y)) (times (b x) (bar (a y)))).
  Definition conjugate (x : H) := mk (bar (a x)) (opp (b x)).
  Definition norm_squared (x : H) := radd (sq (a x)) (sq (b x)).
  Definition injective (x y : C) (p : of_complex x = of_complex y) : x = y := ap a p.
  Definition scalar_injective (x y : R) (p : scalar x = scalar y) : x = y :=
    ComplexNumbers.injective R x y (injective _ _ p).

  Local Definition bar_zero : bar O = O := ComplexNumbers.conjugate_scalar R _.
  Local Definition bar_one : bar I = I := ComplexNumbers.conjugate_scalar R _.
  Local Definition bar_mul (x y : C) : bar (times x y) = times (bar x) (bar y) :=
    ComplexNumbers.conjugate_mul R x y.
  Local Definition bar_add (x y : C) : bar (plus x y) = plus (bar x) (bar y) :=
    ComplexNumbers.conjugate_add R x y.
  Local Definition bar_neg (x : C) : bar (opp x) = opp (bar x) := ComplexNumbers.conjugate_neg R x.
  Local Ltac2 Notation "components" :=
    apply ext; cbn [mul add neg of_complex zero one conjugate i j k Quaternion.first Quaternion.second].
  Local Ltac2 Notation "expand_bar" :=
    repeat (lazy_match! goal with
    | [ |- context [ComplexNumbers.conjugate _ (CommutativeRing.mul _ ?x ?y)] ] => rewrite (bar_mul $x $y)
    | [ |- context [ComplexNumbers.conjugate _ (CommutativeRing.add _ ?x ?y)] ] => rewrite (bar_add $x $y)
    | [ |- context [ComplexNumbers.conjugate _ (CommutativeRing.neg _ ?x)] ] => rewrite (bar_neg $x)
    | [ |- context [ComplexNumbers.conjugate ?r (ComplexNumbers.conjugate _ ?x)] ] => rewrite (ComplexNumbers.involution $r $x)
    | [ |- context [ComplexNumbers.conjugate _ (CommutativeRing.zero _)] ] => rewrite bar_zero
    | [ |- context [ComplexNumbers.conjugate _ (CommutativeRing.one _)] ] => rewrite bar_one
    | [ |- context [ComplexNumbers.conjugate ?r (ComplexNumbers.i _)] ] => rewrite (ComplexNumbers.conjugate_i $r)
    | [ |- context [ComplexNumbers.conjugate ?r (ComplexNumbers.scalar _ ?x)] ] => rewrite (ComplexNumbers.conjugate_scalar $r $x)
    end; cbv beta).
  Definition add_comm (x y : H) : add x y = add y x.
  Proof. components. ring_identity C. ring_identity C. Defined.
  Definition add_assoc (x y z : H) : add (add x y) z = add x (add y z).
  Proof. components. ring_identity C. ring_identity C. Defined.
  Definition add_zero (x : H) : add x zero = x.
  Proof. components. ring_identity C. ring_identity C. Defined.
  Definition add_neg (x : H) : add x (neg x) = zero.
  Proof. components. all: apply (CommutativeRing.add_neg C). Defined.
  Definition mul_assoc (x y z : H) : mul (mul x y) z = mul x (mul y z).
  Proof. components. expand_bar. ring_identity C. expand_bar. ring_identity C. Defined.
  Definition mul_one (x : H) : mul x one = x.
  Proof. components. expand_bar. ring_identity C. expand_bar. ring_identity C. Defined.
  Definition one_mul (x : H) : mul one x = x.
  Proof. components. ring_identity C. ring_identity C. Defined.
  Definition distrib_left (x y z : H) : mul x (add y z) = add (mul x y) (mul x z).
  Proof. components. expand_bar. ring_identity C. expand_bar. ring_identity C. Defined.
  Definition distrib_right (x y z : H) : mul (add x y) z = add (mul x z) (mul y z).
  Proof. components. ring_identity C. ring_identity C. Defined.
  Definition ring : Ring := Ring.literal {|
    carrier := H; carrier_set := carrier_set; zero := zero; one := one;
    add := add; neg := neg; add_assoc := add_assoc; add_comm := add_comm;
    zero_add := λ x ↦ (add_comm _ _ · add_zero x)%_eq; add_zero := add_zero;
    neg_add := λ x ↦ (add_comm _ _ · add_neg x)%_eq; add_neg := add_neg;
    mul := mul; mul_assoc := mul_assoc; mul_one := mul_one; one_mul := one_mul;
    distrib_left := distrib_left; distrib_right := distrib_right |}.
  Definition embedding_add (x y : C) : of_complex (plus x y) = add (of_complex x) (of_complex y).
  Proof. components. ring_identity C. ring_identity C. Defined.
  Definition embedding_neg (x : C) : of_complex (opp x) = neg (of_complex x).
  Proof. components. ring_identity C. ring_identity C. Defined.
  Definition embedding_mul (x y : C) : of_complex (times x y) = mul (of_complex x) (of_complex y).
  Proof. components. expand_bar. ring_identity C. ring_identity C. Defined.
  (** @math [5.4.20] $ij=k$. *)
  Definition ij : mul i j = k.
  Proof. components. expand_bar. ring_identity C. expand_bar. ring_identity C. Defined.
  (** @math [5.4.30] $ji=-k$. Order matters. *)
  Definition ji : mul j i = neg k.
  Proof. components. expand_bar. ring_identity C. expand_bar. ring_identity C. Defined.
  Definition i_squared : mul i i = neg one :=
    ((embedding_mul _ _)⁻¹ · ap of_complex (ComplexNumbers.i_squared R) · embedding_neg _)%_eq.
  Definition involution (x : H) : conjugate (conjugate x) = x.
  Proof. components. expand_bar. ring_identity C. ring_identity C. Defined.
  Definition conjugate_add (x y : H) : conjugate (add x y) = add (conjugate x) (conjugate y).
  Proof. components. expand_bar. ring_identity C. ring_identity C. Defined.
  (** @math [5.4.40] $\overline{pq}=\bar q\bar p$. *)
  Definition conjugate_mul (x y : H) : conjugate (mul x y) = mul (conjugate y) (conjugate x).
  Proof. components. expand_bar. ring_identity C. expand_bar. ring_identity C. Defined.
  Definition central (x : R) (y : H) : mul (scalar x) y = mul y (scalar x).
  Proof. unfold scalar. components. expand_bar. ring_identity C. expand_bar. ring_identity C. Defined.
  Definition scalar_mul (x y : R) : scalar (rmul x y) = mul (scalar x) (scalar y) :=
    (ap of_complex (ComplexNumbers.scalar_mul R x y) · embedding_mul _ _)%_eq.
  Local Definition sum_norms (x : H) :
    plus (times (a x) (bar (a x))) (times (b x) (bar (b x))) = inc (norm_squared x) :=
    (ap (λ t ↦ plus t (times (b x) (bar (b x)))) (ComplexNumbers.norm_product R (a x)) ·
     ap (plus (inc (sq (a x)))) (ComplexNumbers.norm_product R (b x)) ·
     (RingHom.preserves_add (ComplexNumbers.embedding R) _ _)⁻¹)%_eq.
  Definition norm_product (x : H) : mul x (conjugate x) = scalar (norm_squared x).
  Proof.
    unfold scalar. components.
    - refine '(_ · sum_norms x)%_eq. expand_bar. ring_identity C.
    - refine '(_ · CommutativeRing.add_neg C (times (b x) (a x)))%_eq.
      expand_bar. ring_identity C.
  Defined.
  (** @math [5.4.50] $\bar q q$ is scalar, the squared norm. *)
  Definition product_norm (x : H) : mul (conjugate x) x = scalar (norm_squared x).
  Proof.
    unfold scalar. components.
    - refine '(_ · sum_norms x)%_eq. expand_bar. ring_identity C.
    - refine '(_ · CommutativeRing.add_neg C (times (b x) (bar (a x))))%_eq.
      expand_bar. ring_identity C.
  Defined.
  Definition norm_mul (x y : H) : norm_squared (mul x y) = rmul (norm_squared x) (norm_squared y).
  Proof.
    apply scalar_injective.
    pose (s := scalar (norm_squared y)).
    exact ((norm_product _)⁻¹ · ap (mul (mul x y)) (conjugate_mul x y) ·
      (mul_assoc (mul x y) (conjugate y) (conjugate x))⁻¹ ·
      ap (λ t ↦ mul t (conjugate x))
        (mul_assoc x y (conjugate y) · ap (mul x) (norm_product y) · (central _ _)⁻¹)%_eq ·
      mul_assoc s x (conjugate x) · ap (mul s) (norm_product x) ·
      (scalar_mul _ _)⁻¹ · ap scalar (CommutativeRing.mul_comm R _ _))%_eq.
  Defined.

  Context (P : PositiveCone R) (L : LinearOrderStructure P).
  Definition norm_nonnegative (x : H) : Squares.nonnegative P (norm_squared x) :=
    Squares.sum P L _ _ (ComplexNumbers.norm_nonnegative R P L (a x))
      (ComplexNumbers.norm_nonnegative R P L (b x)).
  Definition definite (x : H) (h : norm_squared x = CommutativeRing.zero R) : x = zero.
  Proof.
    pose (u := ComplexNumbers.norm_nonnegative R P L (a x)).
    pose (v := ComplexNumbers.norm_nonnegative R P L (b x)).
    apply ext.
    - exact (ComplexNumbers.definite R P L _ (Squares.vanishing P L _ _ u v h)).
    - exact (ComplexNumbers.definite R P L _ (Squares.vanishing P L _ _ v u
        (CommutativeRing.add_comm R _ _ · h)%_eq)).
  Defined.

  Definition noncommutative : mul i j = mul j i → Zero.
  Proof.
    intro h. pose (p := (ij⁻¹ · h · ji)%_eq).
    pose (q := ap (λ x ↦ Complex.im (b x)) p).
    pose (r := PositiveCone.contains_one P).
    apply (PositiveCone.excludes_zero P).
    exact (transport (λ t ↦ HProp.carrier (PositiveCone.positive P t)) (CommutativeRing.add_neg R _)
      (PositiveCone.sum P _ _ r (transport (λ t ↦ HProp.carrier (PositiveCone.positive P t)) q r))).
  Defined.
  Context (K : FieldStructure R).
  Definition reciprocal (x : H) (h : unequal x zero) :=
    FieldStructure.invert_nonzero K (norm_squared x) (λ e ↦ h (definite x e)).
  Definition inverse (x : H) (h : unequal x zero) :=
    mul (conjugate x) (scalar (reciprocal x h).1).
  (** @math [5.4.70] $qq^{-1}=1$ for $q\ne 0$. *)
  Definition inverse_right (x : H) (h : unequal x zero) : mul x (inverse x h) = one :=
    ((mul_assoc _ _ _)⁻¹ · ap (λ t ↦ mul t (scalar (reciprocal x h).1)) (norm_product x) ·
      (scalar_mul _ _)⁻¹ · ap scalar (reciprocal x h).2⁻¹%_eq)%_eq.
  (** @math [5.4.60] $q^{-1}q=1$ for $q\ne0$. *)
  Definition inverse_left (x : H) (h : unequal x zero) : mul (inverse x h) x = one.
  Proof.
    pose (u := reciprocal x h).
    exact (mul_assoc _ _ _ · ap (mul (conjugate x)) (central u.1 x) ·
      (mul_assoc _ _ _)⁻¹ · ap (λ t ↦ mul t (scalar u.1)) (product_norm x) ·
      (scalar_mul _ _)⁻¹ · ap scalar u.2⁻¹%_eq)%_eq.
  Defined.
End Laws.
End Hamilton.
