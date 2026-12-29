(** A line from a fixed point to every input is a contraction.
    The displayed method contracts each fiber at the transport of the
    chosen value. This implication needs no property of the base. *)
From HoTTM.Foundation Require Import PropositionalTruncation.

Section Fibers.
  Context {X : Type} {b : X} (p : ∏ x, b = x) (P : X → Type) (u : P b).
  Definition method := ∏ (x : X) (v : P x), Sig.lift P (p x) u v.
  Definition fiber (d : method) (x : X) : ContractibleType :=
    ContractibleType.literal {| carrier := P x;
      center := transport P (p x) u; contraction := d x |}.
  Definition unique (d : method) x (v : P x) : is_prop (Sig.lift P (p x) u v) :=
    HProp.witness (contractible_type_prop
      (@equality_in_contractible_type (fiber d x) (transport P (p x) u) v)).
End Fibers.

(** The one-point type realizes the initial such algebra. Only the point
    rule is judgmental. Use the given contraction for the line rule. *)
Definition C := One.
Definition base : C := One.pt.
Definition line : ∏ x : C, base = x := One.One_rect (λ x ↦ base = x) (refl base).

Section Sections.
  Context (P : C → Type) (u : P base) (d : method line P u).
  Definition section (x : C) : P x :=
    ContractibleType.center (fiber line P u d x).
  Definition beta_line x : apd section (line x) = d x (section x) :=
    unique line P u d x (section x) _ _.
End Sections.

Section Maps.
  Context (Y : Type) (u : Y) (d : ∏ (_ : C) (v : Y), u = v).
  Definition lift x v := (transportconst (line x) u · d x v)%_eq.
  Definition run : C → Y := section (λ _ ↦ Y) u lift.
  Definition beta_run x : ap run (line x) = d x (run x).
  Proof.
    apply (Eq.lcancel (transportconst (line x) u)).
    lhs (apd run (line x)).
    - inverse. exact (lower_beta run (line x)).
    - exact (beta_line (λ _ ↦ Y) u lift x).
  Defined.
End Maps.
