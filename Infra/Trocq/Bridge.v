From Corelib.Init Require Logic.
From Trocq Require Import Stdlib Trocq NativeEquality.
From Trocq Require Export TypeWitness RelPaths.
Require Import HoTTM.Foundation.Equivalence.

Definition rocq_path_forall {A : Type} {B : A → Type} (f g : ∏ x : A, B x)
  (h : ∏ x : A, Logic.eq (f x) (g x)) : Logic.eq f g :=
  to_rocq_eq (funext (λ x ↦ from_rocq_eq (h x))).

Local Lemma apply_to_rocq_eq {A : Type} {B : A → Type} (f g : ∏ x : A, B x)
  (p : f = g) : Logic.eq (Stdlib.apD10 (to_rocq_eq p)) (λ x ↦ to_rocq_eq (happly p x)).
Proof.
  revert g p. apply (eqBased_rect f). exact (Logic.eq_refl _).
Defined.

Definition rocq_path_forall_beta {A : Type} {B : A → Type} (f g : ∏ x : A, B x)
  (h : ∏ x : A, Logic.eq (f x) (g x)) :
  Logic.eq (Stdlib.apD10 (rocq_path_forall f g h)) h.
Proof.
  pose (hn := (λ x ↦ from_rocq_eq (h x)) : f ∼ g).
  pose (beta := ap (λ k x ↦ to_rocq_eq (k x)) (happly_funext f hn)).
  pose (roundtrip := funext (λ x ↦ from_rocq_eq (eq_roundtrip (h x)))).
  exact (Logic.eq_trans (apply_to_rocq_eq f g (funext hn)) (to_rocq_eq (beta · roundtrip))).
Defined.

Definition rocq_path_forall_eta {A : Type} {B : A → Type} (f g : ∏ x : A, B x)
  (p : Logic.eq f g) : Logic.eq (rocq_path_forall f g (Stdlib.apD10 p)) p.
Proof.
  exact (match p as q in Logic.eq _ z
         return Logic.eq (rocq_path_forall f z (Stdlib.apD10 q)) q with
         | Logic.eq_refl _ => to_rocq_eq (ap to_rocq_eq (funext_happly f (refl f)))
         end).
Defined.


Trocq Register Funext rocq_path_forall rocq_path_forall_beta.
Trocq Register RelationPaths relation_path path_relation_section.

(* A native equivalence supplies both maps and homotopies for a Trocq relation. *)
Definition equiv_to_param {A B : Type} (e : A ≃ B) : Hierarchy.Param44.Rel A B :=
  Common.Iso.toParam
    (@Common.Iso.Build A B (eqv e) (eqvInv e)
      (λ x ↦ to_rocq_eq ((eqvUnit e x)⁻¹))
      (λ y ↦ to_rocq_eq (eqvCounit e y))).

(* The constructive graph used by ordinary transfers also represents ua e. *)
Lemma equiv_to_param_graph {A B : Type} (e : A ≃ B) :
  path_relation (ua e) = equiv_to_param e.
Proof.
  apply param44_ext. apply funext. intro a. apply funext. intro b.
  exact (path_relation_graph (ua e) a b ·
         ap (fun f : A ≃ B => (Logic.eq (f a) b : Type)) (ua_counit e)).
Defined.

Definition equiv_to_param_path {A B : Type} (e : A ≃ B) :
  relation_path (equiv_to_param e) = ua e :=
  (ap relation_path (equiv_to_param_graph e))⁻¹ · relation_path_section (ua e).

Definition Param10_native_paths
  (A A' : Type) (AR : Param2b0.Rel A A')
  (x : A) (x' : A') (xR : AR x x')
  (y : A) (y' : A') (yR : AR y y') :
  Param10.Rel (x = y) (x' = y') :=
  mkParam10 (λ p ↦ from_rocq_eq
    (Param_paths.paths_map A A' AR x x' xR y y' yR (to_rocq_eq p))).

Definition Param01_native_paths
  (A A' : Type) (AR : Param02b.Rel A A')
  (x : A) (x' : A') (xR : AR x x')
  (y : A) (y' : A') (yR : AR y y') :
  Param01.Rel (x = y) (x' = y') :=
  mkParam01 (λ p ↦ from_rocq_eq
    (Param_paths.paths_map A' A (Param02b_sym A A' AR)
      x' x xR y' y yR (to_rocq_eq p))).

Trocq Use Param10_native_paths Param01_native_paths.
