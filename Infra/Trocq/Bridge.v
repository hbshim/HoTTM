From Trocq Require Import Trocq.
From Trocq Require Export Common TypeWitness RelPaths.
Require Import HoTTM.Foundation.Equivalence.

Trocq Register Funext funext happly_funext.
Trocq Register RelationPaths relation_path path_relation_section.

(* The constructive graph used by ordinary transfers also represents ua e. *)
Lemma equiv_to_param_graph {A B : Type} (e : A ≃ B) :
  path_relation (ua e) = equiv_to_param e.
Proof.
  apply param44_ext. apply funext. intro a. apply funext. intro b.
  exact (path_relation_graph (ua e) a b ·
         ap (fun f : A ≃ B => (Equality.eq (f a) b : Type)) (ua_counit e)).
Defined.

Definition equiv_to_param_path {A B : Type} (e : A ≃ B) :
  relation_path (equiv_to_param e) = ua e :=
  (ap relation_path (equiv_to_param_graph e))⁻¹ · relation_path_section (ua e).
