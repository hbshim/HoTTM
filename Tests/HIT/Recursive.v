From HoTTM.Mathematics Require Import HigherCells.
Higher Inductive Coil := hub : Coil; lap : Coil → hub = hub.
Check Coil_rect_beta_lap.
Section Trial.
  Context (P : Coil → Type) (u : P hub) (d : ∏ x, P x → Sig.lift P (lap x) u u).
  Higher Definition read : ∏ x : Coil, P x := hub => u; lap => d.
  Definition use x : apd read (lap x) = d x (read x) := read_beta_lap x.
End Trial.
Higher Inductive Rotor (L : Type) := center : Rotor L; twist : L → Rotor L → center = center.
Check Rotor_rect_beta_twist.
Higher Inductive Stair := | zero : Stair | rise : Stair → Stair; down : ∏ x : Stair, rise x = x.
Check Stair_rect_beta_down.
Higher Inductive Hide (A : Type) := entry : A → Hide A; blur : ∏ x y : Hide A, x = y.
Check Hide_rect_beta_blur.

Section Labelled.
  Context (L : Type) (Y : Type) (u : Y) (d : L → Rotor L → Y → u = u).
  Higher Definition wind : Rotor L → Y := twist => d; center => u.
  Definition labelled l x : ap wind (twist L l x) = d l x (wind x) := wind_beta_twist l x.
  Fail Higher Definition wrong : Rotor L → Y := center => u; twist => u.
End Labelled.
Section Contract.
  Context (P : Stair → Type) (z : P zero) (s : ∏ x, P x → P (rise x))
    (d : ∏ x (u : P x), Sig.lift P (down x) (s x u) u).
  Higher Definition count : ∏ x : Stair, P x := zero => z; rise => s; down => d.
  Definition successor x : count (rise x) = s x (count x) := count_beta_rise x.
  Definition seam x :
    transport (λ w ↦ Sig.lift P (down x) w (count x)) (successor x) (apd count (down x)) =
    d x (count x) := count_beta_down x.
End Contract.
Section Truncate.
  Context (A : Type) (P : Hide A → Type) (f : ∏ x, P (entry A x))
    (d : ∏ x y (u : P x) (v : P y), Sig.lift P (blur A x y) u v).
  Higher Definition trunc : ∏ x : Hide A, P x := entry => f; blur => d.
  Definition all_pairs x y : apd trunc (blur A x y) = d x y (trunc x) (trunc y) :=
    trunc_beta_blur x y.
End Truncate.
Fail Higher Inductive Unbased := base : Unbased; line : ∏ x : Unbased, base = x.
Fail Higher Inductive Multiple := z : Multiple; edge : Multiple → Multiple → z = z.
Print Assumptions use.
Print Assumptions labelled.
Print Assumptions seam.
Print Assumptions all_pairs.

Module Detect.
(** A test for a recursive-loop eliminator. The method actually uses its
    recursive argument, even when the motive is a constant family.
    The target is not a set. Its two chosen lifts cannot be identified. *)


Definition toggle := Two.Two_rect (λ _ ↦ Two) Two.one Two.zero.
Definition twice : ∏ t, toggle (toggle t) = t.
Proof. intro t. destruct t. exact (refl _). exact (refl _). Defined.
Definition swap : Two ≃ Two :=
  quasi_invertible_map_to_equiv
    (QuasiInvertibleMap.Build_QuasiInvertibleMap Two Two toggle toggle
      (λ t ↦ (twice t)⁻¹%_eq) twice).

Definition Y := Two × Type.
Definition include (T : Type) : Y := (Two.one, T).
Definition root := include Two.
Definition spin := ap include (ua swap).
Definition read (v : root = root) := idtoequiv (ap (λ z : Y ↦ z.2) v) Two.zero.
Definition reads (p : Two = Two) :
  read (ap include p) = idtoequiv p Two.zero :=
  ap (λ q : Two = Two ↦ idtoequiv q Two.zero) ((ap_compose include (λ z : Y ↦ z.2) p)⁻¹ · ap_id p)%_eq.
Definition differs (h : spin = refl root) : Zero :=
  two_one_ne_zero ((ap (λ e : Two ≃ Two ↦ e Two.zero) (ua_counit swap))⁻¹ ·
    (reads (ua swap))⁻¹ · ap read h)%_eq.
Definition higher (sets : is_set Y) : Zero := differs (sets _ _ _ _).
Definition pick (value : Y) : root = root :=
  Two.Two_rect (λ _ ↦ root = root) (refl root) spin value.1.

Section Check.
  Context {C : Type} (b : C) (turn : C → (b = b)).
  Definition P (_ : C) := Y.
  Definition active (x : C) (value : P x) : Sig.lift P (turn x) root root :=
    Sig.lift_const (pick value).
  Definition quiet (x : C) (_ : P x) : Sig.lift P (turn x) root root :=
    Sig.lift_const (refl root).
  Definition distinct x (h : active x root = quiet x root) : Zero :=
    differs (equiv_injective (@lift_const_equiv C Y b b (turn x) root root) h).
End Check.
Print Assumptions distinct.

Definition F (_ : Coil) := Y.
Higher Definition vary : ∏ x : Coil, F x := hub => root; lap => active hub lap.
Higher Definition fixed : ∏ x : Coil, F x := hub => root; lap => quiet hub lap.
Definition here : vary hub = root := refl _.
Definition sees_all x : apd vary (lap x) = active hub lap x (vary x) := vary_beta_lap x.
Definition noninterchangeable (h : apd vary (lap hub) = apd fixed (lap hub)) : Zero :=
  distinct hub lap hub ((vary_beta_lap hub)⁻¹ · h · fixed_beta_lap hub)%_eq.
Definition other : Y := (Two.zero, Two).
Definition changes x (h : active hub lap x root = active hub lap x other) : Zero :=
  distinct hub lap x h.
Print Assumptions noninterchangeable.
Print Assumptions changes.
End Detect.
