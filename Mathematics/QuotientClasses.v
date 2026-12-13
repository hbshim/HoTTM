(** * Quotient classes and surjections *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Colimits/Quotient.v, theories/Truncations/Core.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Import Decidability.

(** ** Equivalence classes *)

Definition quotient_class {A} (R : PropRelation A A) (z : SetQuotient (λ x y ↦ hProp.type (R x y))) (b : A) : hProp :=
  {| hProp.type := z=quot b; hProp.witness := quotient_isSet _ z (quot b) |}.

Definition decidable_quotient_class {A} (R : PropRelation A A) (e : EquivalenceRelation.relation_pred (λ x y ↦ hProp.type (R x y)))
  (dec : ∏ a b, decidable (hProp.type (R a b))) (z : SetQuotient (λ x y ↦ hProp.type (R x y))) (b : A) :
  decidable (quotient_class R z b) :=
  quotient_ind_prop (λ t ↦ {| hProp.type := decidable (quotient_class R t b);
                              hProp.witness := decidable_prop_unique (hProp.witness (quotient_class R t b)) |})
    (λ a ↦ decidable_iff ((quotient_effective R e a b).2,(quotient_effective R e a b).1) (dec a b)) z.

(** ** Surjections *)

Definition prop_disjunction (A B : Type) : hProp := merely (A + B).

Definition surjective_of_composite {A B C} (f : A → B) (g : B → C) (h : surjective (g ∘ f)) : surjective g :=
  λ c ↦ PropTrunc_rec PropTrunc_isprop
    (λ s : Fiber.Fiber (g ∘ f) c ↦ ptr {| Fiber.pt := f (Fiber.pt s); Fiber.eq := Fiber.eq s |}) (h c).

Definition surjective_of_section {A B} (r : A → B) (s : B → A) (h : ∏ b, r (s b) = b) : surjective r :=
  λ b ↦ ptr {| Fiber.pt := s b; Fiber.eq := h b |}.
