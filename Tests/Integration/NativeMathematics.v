(** Native mathematical clients and closed universe contracts. *)
From HoTTM Require Import Foundation.
From HoTTM.Mathematics Require Import SmallTypes IdentityFamilies SequentialColimits Spheres.
From HoTTM.Mathematics Require Coequalizers QuiverRealizations Pushouts.

Definition descent_edge_levels@{o a f h k | o <= h, a <= h, h <= k, f < k} :=
  @QuiverRealizations.transport_edge@{o a f h k f f f}.

Definition domain_elimination_levels@{a m t k h | a <= k, m <= k, k <= t, t < h} :=
  @IdentityFamilies.eq_dom_rect_equiv@{a m t k h h}.
Definition codomain_elimination_levels@{a m t k h d | a <= k, m <= k, k <= t, t < h, m < d, a <= d} :=
  @IdentityFamilies.eq_cod_rect_equiv@{a m t k h h d}.

Section Transport.
  Context {A : Type} (P : A → Type) (x : A) (u v : P x) (q : u = v).

  Example transport_forward_refl : transport_eq_equiv P (refl x) u v q = q := refl _.
  Example transport_inverse_refl : Equiv.inverse (transport_eq_equiv P (refl x) u v) q = q := refl _.
  Example inverse_transport_forward_refl : inverse_transport_eq_equiv P (refl x) u v q = q := refl _.
  Example inverse_transport_inverse_refl : Equiv.inverse (inverse_transport_eq_equiv P (refl x) u v) q = q := refl _.
End Transport.

Definition transport_large_fiber@{i j | i < j} := @transport_eq_equiv@{i j j}.
Definition transport_large_base@{i j | j < i} := @transport_eq_equiv@{i j i}.
Definition inverse_transport_independent@{i j h | i <= h, j <= h} := @inverse_transport_eq_equiv@{i j h}.

Definition raise_large_index@{i j | i < j} := index_raise@{j i}.
Definition raise_large_count@{i j | i < j} := index_raise@{i j}.
Definition count_index_up@{i j | i < j} := index_nat@{i j}.
Definition count_index_down@{i j | i < j} := index_nat@{j i}.
Example raised_zero@{i j |} (k : trunc_index@{i}) :
  index_raise@{i j} k Nat.zero@{j} = k := refl _.
Example count_successor@{i j |} (k : trunc_index@{i}) :
  index_nat@{i j} (trunc_index_S k) = Nat.succ@{j} (index_nat@{i j} k) := refl _.

Definition locally_small_independent@{i j h d | i < h, j <= h} := locally_small@{i j h d}.
Definition locally_small_large_depth@{i j h d | i < h, j <= h, h < d} := locally_small@{i j h d}.
Definition locally_small_small_depth@{i j h d | i < h, j <= h, d < i} := locally_small@{i j h d}.
Definition small_sigma_levels@{i j h | i <= h, j <= h} := @small_sigma@{i j h h h}.

Definition iterate_large_index@{i j | j < i} := @iterate_stage@{i j i i}.
Definition iterate_large_fiber@{i j | i < j} := @iterate_stage@{i j j i}.
Definition iterate_separate@{i j h | i <= h, j <= h} := @iterate_stage@{i j h i}.
Definition addition_larger_left@{i j | j < i} := nat_add@{i j}.
Definition addition_larger_right@{i j | i < j} := nat_add@{i j}.
Example addition_on_zero@{i j |} (m : Nat@{j}) : nat_add@{i j} Nat.zero m = m := refl _.
Example addition_on_succ@{i j |} (n : Nat@{i}) (m : Nat@{j}) :
  nat_add@{i j} (Nat.succ n) m = Nat.succ (nat_add@{i j} n m) := refl _.

Section SequentialMaps.
  Context {X : Nat → Type} (f : ∏ n, X n → X (Nat.succ n)) (B : Type)
    (φ : ∏ n, X n → B) (d : ∏ n x, φ n x = φ (Nat.succ n) (f n x)).
  Example extend_leg n x : SequentialColimits.maps_equiv f B (φ,d) (TypeSequence.incl n x) = φ n x := refl _.
  Example restrict_cocone (k : TypeSequence.colimit X f → B) n x :
    (Equiv.inverse (SequentialColimits.maps_equiv f B) k).2 n x = ap k (TypeSequence.cocone n x) := refl _.
End SequentialMaps.

Section Iteration.
  Universes i j h.
  Constraint i <= h. Constraint j <= h.
  Context {X : Nat.Nat@{i} → Type@{j}} (step : ∏ n, X n → X (Nat.succ n)).
  Context (s : Sig.Sig@{h} Nat.Nat@{i} X) (k : Nat.Nat@{i}).
  Example iterate_zero : iterate_stage@{i j h i} step s Nat.zero = s := refl _.
  Example iterate_succ : iterate_stage@{i j h i} step s (Nat.succ k) =
    TypeSequence.F@{i j h} X step (iterate_stage@{i j h i} step s k) := refl _.
End Iteration.

Section CubicalBoundary.
  Context {A B : Type} (f g : A → B) {a b : A} (p : a=b) (q : f a=g a) (r : f b=g b).
  Context (s : (q · ap g p)%_eq = (ap f p · r)%_eq).
  Example boundary_is_square_lift :
    lift_eq_between_maps_boundary p q r s =
    Equiv.inverse (EqualitySquare.EqualitySquare.of_lift (f:=f) (g:=g)) (EqualitySquare.EqualitySquare.of_boundary s⁻¹%_eq) := refl _.
End CubicalBoundary.

Example circle_map_on_base (B : Type) (b : B) (p : b=b) :
  circle_maps_equiv B (b,p) Circle.base = b := refl _.
Example circle_loop_is_propositional (B : Type) (b : B) (p : b=b) :
  ap (circle_map_of_loop B (b,p)) Circle.loop = p := Circle_rec_beta_loop B b p.
Fail Definition circle_loop_is_judgmental (B : Type) (b : B) (p : b=b) :
  ap (circle_map_of_loop B (b,p)) Circle.loop = p := refl _.

Section InitialStage.
  Universes i j t h.
  Constraint i <= h, j <= t, t <= h.
  Context {X : Nat.Nat@{i} → Type@{j}} (s : ∏ n, X n → X (Nat.succ n))
    (a : X Nat.zero) (k : Nat.Nat@{i}).
  Definition initial_stage_at_fiber :
    iterate_stage@{i j h i} s (Nat.zero,a) k = (k,iterate_from_zero s a k) :=
    iterate_initial_stage s a k.
  Definition initial_stage_at_intermediate :
    iterate_stage@{i t h i} s (Nat.zero,a) k = (k,iterate_from_zero s a k) :=
    iterate_initial_stage s a k.
  Definition initial_stage_at_total :
    iterate_stage@{i h h i} s (Nat.zero,a) k = (k,iterate_from_zero s a k) :=
    iterate_initial_stage s a k.
End InitialStage.

From HoTTM.Mathematics Require Import Products DecidablePropositions.
Section ProductDecisions.
  Context {A B : Type} (no_A : A → 0) (dB : decidable B).
  Example negative_product_computes :
    decidable_prod (Sum.inr no_A) dB = Sum.inr (λ s : A × B ↦ no_A s.1) := refl _.
  Example positive_product_computes (a : A) (b : B) :
    decidable_prod (Sum.inl a) (Sum.inl b) = Sum.inl (a,b) := refl _.
End ProductDecisions.

Example negative_conjunction_computes (Q : DecidableProp) :
  DecidableProp.decision (dec_prop_and false_prop Q) = Sum.inr (λ s ↦ (λ a : 0 ↦ a) s.1) := refl _.

Module NumeralBridgeComputations.
  Import RocqNumberBridge.

  Definition hex_printer_instance@{n d p} :
    Nat.Nat@{n} → hexadecimal_uint@{p} := to_hexadecimal_uint@{n d p}.
  Definition decimal_reader_instance@{d r k} :
    int@{d d} → option@{r} Nat.Nat@{r} := of_int@{d r k}.
  Definition hex_reader_instance@{d r k} :
    hexadecimal_int@{d d} → option@{r} Nat.Nat@{r} := of_hexadecimal_int@{d r k}.
  Definition signed_reader_instance@{d h r i j} :
    num_int@{d d h h} → option@{r} Nat.Nat@{r} := of_num_int@{d h r i j}.

  Example decimal_print (n : ℕ) :
    to_uint n = DecimalDigits.reverse_digits (to_uint_little n (D0 DNil)) := refl _.
  Example hexadecimal_print (n : ℕ) :
    to_hexadecimal_uint n =
      HexadecimalDigits.reverse_digits (to_hexadecimal_uint_little n (x0 xNil)) := refl _.
  Example decimal_read (d : int) :
    of_int d = (match DecimalDigits.normalize_signed d with
                | dPos u => Some (of_uint u) | dNeg _ => None end) := refl _.
  Example hexadecimal_read (d : hexadecimal_int) :
    of_hexadecimal_int d = (match HexadecimalDigits.normalize_signed d with
                            | xPos u => Some (of_hexadecimal_uint u) | xNeg _ => None end) := refl _.
  Example same_literal : 31%nat = 0x1f%hexnat := refl _.
  Example decimal_negative_zero : of_int (dNeg (D0 DNil)) = Some 0%nat := refl _.
  Example hex_negative_zero : of_hexadecimal_int (xNeg (x0 xNil)) = Some 0%nat := refl _.
  Example decimal_carry : DecimalDigits.double (D9 DNil) = D8 (D1 DNil) := refl _.
  Example hex_carry : HexadecimalDigits.double (xf xNil) = xe (x1 xNil) := refl _.
End NumeralBridgeComputations.
