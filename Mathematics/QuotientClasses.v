(** * Quotient classes and surjections *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Colimits/Quotient.v, theories/Truncations/Core.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Import Decidability.

(** ** Equivalence classes *)

Definition quotient_class {A} (R : PropRelation A A) (z : SetQuotient (λ x y ↦ HProp.carrier (R x y))) (b : A) : HProp :=
  HProp.literal {| carrier := z=quot b; witness := quotient_is_set _ z (quot b) |}.

Definition decidable_quotient_class {A} (R : PropRelation A A) (e : EquivalenceRelation.relation_pred (λ x y ↦ HProp.carrier (R x y)))
  (dec : ∏ a b, decidable (HProp.carrier (R a b))) (z : SetQuotient (λ x y ↦ HProp.carrier (R x y))) (b : A) :
  decidable (quotient_class R z b) :=
  quotient_ind_prop (λ t ↦ HProp.literal {| carrier := decidable (quotient_class R t b);
                              witness := decidable_prop_unique (HProp.witness (quotient_class R t b)) |})
    (λ a ↦ decidable_under_iff ((quotient_effective R e a b).2,(quotient_effective R e a b).1) (dec a b)) z.

(** ** Surjections *)

Definition prop_disjunction (A B : Type) : HProp := merely (A + B).

Definition surjective_of_composite {A B C} (f : A → B) (g : B → C) (h : surjective (g ∘ f)) : surjective g :=
  λ c ↦ PropTrunc_rec prop_trunc_is_prop
    (λ s : Fiber.Fiber (g ∘ f) c ↦ ptr {| Fiber.point := f (Fiber.point s); Fiber.eq := Fiber.eq s |}) (h c).

Definition surjective_of_section {A B} (r : A → B) (s : B → A) (h : ∏ b, r (s b) = b) : surjective r :=
  λ b ↦ ptr {| Fiber.point := s b; Fiber.eq := h b |}.
