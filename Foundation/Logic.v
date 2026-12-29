From HoTTM.Foundation Require Export EqualityCube.

(*********)
(* HProp *)
(*********)

Prod Inductive HProp :=
  carrier :> Type;
  witness : ∏ (x y : carrier), x = y.
Notation is_prop := HProp.pred.
Export HProp (HProp_rect, HProp_rec, HProp_ind, HProp_sind).

Theorem prop_valued_pi_is_prop
  {X : Type} {P : X → Type} (h : ∏ x, is_prop (P x)) : is_prop (∏ x, P x).
Proof.
  intros f g. rewrite <- (funext f g). exact (λ x ↦ h x (f x) (g x)).
Defined.

Definition contractible_type_prop (A : ContractibleType) : HProp :=
  HProp.literal {| carrier := A; witness := λ x y ↦ ((ContractibleType.contraction A x)⁻¹ · ContractibleType.contraction A y)%_eq |}.

Definition contractibility_prop (A : Type) : HProp :=
  HProp.literal {| carrier := is_contractible A; witness := λ c ↦ ContractibleType.contraction (contractible_contractions c) |}.

Theorem terminal_objects_form_prop {C : Category} (u : categorically_univalent C) : is_prop (TerminalObject C).
Proof.
  intros [s hs] [t ht].
  pose (p := Equiv.inverse (object_eq_equiv_iso u s t) (terminal_isomorphism hs ht)).
  destruct p. apply (ap (λ h ↦ @TerminalObject.literal C {| obj := _; witness := h |})).
  exact (prop_valued_pi_is_prop (λ x ↦ HProp.witness (contractibility_prop _)) hs ht).
Defined.

Definition propositionality_prop (A : Type) : HProp.
Proof.
  refine 'HProp.literal {| carrier := ∏ x y : A, x = y; witness := _ |}.
  intros h k. rewrite <- (funext h k). intro x.
  rewrite <- (funext (h x) (k x)). intro y.
  exact (HProp.witness (contractible_type_prop (@equality_in_contractible_type (ContractibleType.literal {| carrier := A; center := x; contraction := (h x) |}) x y)) _ _).
Defined.

Univalence Definition iff_hprop_eq
  (A : HProp) (B : HProp) (d : A ↔ B) : HProp.carrier A = HProp.carrier B :> Type.
Proof.
  apply ua. equiv_from_qinv.
  exact QuasiInvertibleMap.literal {| map := d.1; inverse := d.2;
           unit := λ x ↦ HProp.witness A x _;
           counit := λ y ↦ HProp.witness B _ y |}.
Defined.

Definition empty_prop: HProp.
Proof.
  refine 'HProp.literal {| carrier := 0; witness := _ |}.
  intros x. elim x.
Defined.

Definition unit_prop: HProp.
Proof.
  refine 'HProp.literal {| carrier := 1; witness := _ |}.
  intros x y. elim x. elim y. exact (refl One.pt).
Defined.


(************************************)
(* Contractible types of initial and terminal maps *)
(************************************)

Definition maps_from_empty_contractible (A:Type) : ContractibleType.
Proof.
  construct.
  - exact (0 → A).
  - exact (fun (false : 0) => (Zero_rect (fun _ : 0 => A) false)).
  - intros f. rewrite <- (funext _ _). intros zero. elim zero.
Defined.

Definition initial_to (A:Type) : 0 → A := ContractibleType.center (maps_from_empty_contractible A).

Definition maps_to_unit_contractible (A:Type): ContractibleType.
Proof.
  construct.
  - exact (A → 1).
  - exact (λ (_:A) ↦ One.pt).
  - intros f. rewrite <- (funext _ _). intros x.
    exact (HProp.witness unit_prop One.pt (f x)).
Defined.

Definition terminal_to (A:Type) : A → 1 := ContractibleType.center (maps_to_unit_contractible A).

Include HoTTM.Infra.Tactics.contradiction.

(********************)
(* Π and ∑          *)
(********************)

Theorem sigma_prop (A:HProp) (B:A→HProp): HProp.
Proof.
  refine 'HProp.literal {| carrier := ∑ (x:A), B x; witness := _ |}.
  intros u v. rewrite (sigma_eq_type u v).
  exact (HProp.witness A u.1 v.1, HProp.witness (B v.1) _ v.2).
Defined.


Theorem sigma_to_pi_over_prop (P:HProp) (Q:P→Type): (∑ (x:P), Q x)→(∏ (x:P), Q x).
Proof.
  revert Q.
  refine '(match P with {| HProp.carrier := A; HProp.witness := e |} => _ end).
  intros Q w. elim w. intros a qa x.
  exact (transport Q (e a x) qa).
Defined.

Theorem prod_dist_fun {A:Type} {B: A → Type} {C: A → Type}:
  (∏ (x:A), (B x) → (C x)) → ((∏ (x:A), (B x)) → (∏ (x:A), (C x))).
Proof. intros fiber_map f. exact (λ x ↦ fiber_map x (f x)). Defined.

Univalence Theorem curry {A:Type} {B: A → Type} {C: (∑ (x:A), (B x)) → Type}:
  (∏ (w:(∑ (x:A), B x)), (C w)) = (∏ (x:A) (y: B x), C (x, y)).
Proof.
  ua.
  equiv_from_qinv.
  construct.
  - intros f. exact (λ x y ↦ (f (x, y))).
  - intros f w. elim w. exact (λ x y ↦ (f x y)).
  - unfold unit. intros f. refine '(funext_equiv _ _ _). intros w.
    elim w. intros x y. refl (f (x, y)).
  - unfold counit. intros f. refine '(funext_equiv _ _ _).
    intros x. cbv. lhs (f x). exact (refl (f x)).
Defined.


(****************************)
(* Temp: move to PointwiseEquality.v *)
(****************************)

Definition split_mono_to_qinvmap {A:Type} {B:HProp} (m:SplitMono A B):QuasiInvertibleMap A B :=
  QuasiInvertibleMap.literal {|
    map := SplitMono.map m;
    inverse := SplitMono.inverse m;
    unit := SplitMono.unit m;
    counit := λ y ↦ ((HProp.witness B) _ y)
  |}.

(************)
(* Negation *)
(************)

Theorem negation_prop : Type → HProp.
Proof.
  intros A. refine 'HProp.literal {| carrier := A→0; witness := _ |}.
  intros notA notA0.
  rewrite <- (funext _ _).
  intros a.
  contradiction (notA a).
Defined.

Notation "'¬' A" := (negation_prop A) : type_scope.

Definition double_negation_intro {A:Type} : A → ¬ (¬ A).
Proof. exact (fun a nota => (nota a)). Defined.

Univalence Definition triple_negation_eq_negation {A:Type} : (¬ ¬ ¬ A) = (¬ A) :> Type.
Proof.
  ua.
  equiv_from_qinv.
  construct.
  - intros nnna a. contradiction (nnna (double_negation_intro a)).
  - intros nota. exact (double_negation_intro nota).
  - unfold unit. intros nnna. exact (HProp.witness (¬ ¬ ¬ A) nnna _).
  - unfold counit. intros na. exact (HProp.witness (¬ A) _ na).
Defined.

Theorem negated_product_to_negation_map (A B:Type):
  ¬ (A × B) → (A → (¬ B)).
Proof.
  intros notab a. exact (λ (b:B) ↦ (notab (a, b))).
Defined.

(************************)
(* Decidability and LEM *)
(************************)

Definition decidability_prop : HProp → HProp.
Proof.
  intros A.
  refine 'HProp.literal {| carrier := A + (¬ A); witness := _ |}.
  intros [a | na] [b | nb].
  - exact (ap (fun x => Sum.inl x) (HProp.witness A a b)).
  - contradiction (nb a).
  - contradiction (na b).
  - exact (ap (fun x => Sum.inr x) (HProp.witness (¬ A) na nb)).
Defined.

Definition LEM := ∏ (P:HProp), decidability_prop P.
(** @math [1.2.30] Decide a proposition classically. *)
Axiom lem@{p d s z hd n hn hz} : LEM@{p d s z hd n hn hz}.

Definition has_decidable_equality (A:Type) (p:∏ (x y:A), is_prop (x=y)) :=
  (* Decidable Equality *)
  ∏ (x y:A), decidability_prop HProp.literal {| carrier := x = y; witness := p x y |}.

(*******************)
(* DeMorgan's Laws *)
(*******************)

Univalence Theorem negated_coproduct_eq_product_of_negations (A B:Type):
  (¬ (A + B)) = (¬ A) × (¬ B) :> Type.
Proof.
  ua.
  equiv_from_qinv.
  refine 'QuasiInvertibleMap.literal {| map := λ h ↦ (λ a ↦ h (Sum.inl a), λ b ↦ h (Sum.inr b));
             inverse := _; unit := _; counit := _ |}.
  - intros h s. elim s.
    + exact h.1.
    + exact h.2.
  - intros h. refine '(funext_equiv _ _ _). intro s. elim s.
    + intros a. exact (refl (h (Sum.inl a))).
    + intros b. exact (refl (h (Sum.inr b))).
  - intros h. elim h. intros na nb. exact (refl (na, nb)).
Defined.

Theorem sum_of_negations_to_negated_product (A B:Type) : (¬ A) + (¬ B) → ¬ (A × B).
Proof.
  intros [nota|notb] ab.
  - exact (nota ab.1).
  - exact (notb ab.2).
Defined.

Theorem negated_product_split_epi (A:HProp) (B:Type):
  SplitEpi ((¬ A) + (¬ B)) (¬ (A × B)).
Proof.
  construct.
  - exact (sum_of_negations_to_negated_product A B).
  - intros notab. elim (lem A).
    + intros a. exact (Sum.inr (negated_product_to_negation_map A B notab a)).
    + intros nota. exact (Sum.inl nota).
  - unfold counit. intros notab. exact (HProp.witness (¬(A×B)) _ notab).
Defined.

(************************)
(* Negations with ∏ / ∑ *)
(************************)

Theorem sigma_of_negations_to_negated_pi (A:Type) (B: A → Type):
    (∑ (x:A), ¬ (B x)) → ¬ (∏ (x:A), B x).
(* If there is an impossible fiber, not every fiber is possible. *)
Proof.
  intros s f. elim s.
  exact (fun (x:A) (notb : ¬ B x) => (notb (f x))).
Defined.

Definition negated_pi_split_mono (A:HProp) (B:A → HProp) :
  SplitMono (¬ (∏ x:A, B x)) (∑ x:A, ¬ (B x)).
Proof.
  construct.
  - intro n. elim (lem A) using Sum.Sum_rect.
    + intro a. exact (a, λ b ↦ n (λ x ↦ transport (λ y ↦ B y) (HProp.witness A a x) b)).
    + intro na. exact (initial_to _ (n (λ x ↦ initial_to (B x) (na x)))).
  - exact (sigma_of_negations_to_negated_pi A (λ x ↦ B x)).
  - intro n. exact (HProp.witness (¬ (∏ x : A, B x)) n _).
Defined.

Univalence Theorem negated_pi_eq_sigma_of_negations (A:HProp) (B:A → HProp) :
  (¬(∏ (x:A), B x)) = (∑ (x:A), ¬(B x)) :> Type.
(* (not (every fiber is possible)) = (there is an impossible fiber) *)
Proof.
  ua.
  equiv_from_qinv.
  exact (@split_mono_to_qinvmap _ (sigma_prop A (λ x ↦ ¬ (B x)))
           (negated_pi_split_mono A B)).
Defined.

(*******************************)
(* Double Negation Elimination *)
(*******************************)

Definition DNE := ∏ (P:HProp), (¬ ¬ P) → P.

(* Use the decision at the universe of the inner negation. The two
   negations may have different empty types and different carrier levels. *)
Definition dne : DNE.
Proof.
  intro P. elim (lem P) using Sum.Sum_rect.
  - intros a _. exact a.
  - intros na nna. elim (nna na) using Zero_rect.
Defined.

Theorem lem_is_prop : is_prop LEM.
Proof.
  intros f g.
  rewrite <- (funext _ _).
  intro P.
  exact (HProp.witness (decidability_prop P) (f P) (g P)).
Defined.

Theorem dne_is_prop : is_prop DNE.
Proof.
  intros f g.
  refine '(funext_equiv _ _ _).
  intro P.
  refine '(funext_equiv _ _ _).
  intro nnp.
  exact (HProp.witness P (f P nnp) (g P nnp)).
Defined.

Univalence Theorem lem_eq_dne : LEM = DNE.
Proof.
  ua.
  equiv_from_qinv.
  construct.
  - intros l P. elim (l P) using Sum.Sum_rect.
    + intros p _. exact p.
    + intros np nnp. exact (initial_to P (nnp np)).
  - intros d P. apply (d (decidability_prop P)). intro denied.
    rewrite (negated_coproduct_eq_product_of_negations P (¬ P)) in denied.
    exact (denied.2 denied.1).
  - intro l. exact (lem_is_prop _ _).
  - intro d. exact (dne_is_prop _ _).
Defined.

(**************)
(* True/False *)
(**************)

Definition witness_then_not_false (A:Type): A → ¬ 0.
Proof. intros x false. elim false. Defined.

Univalence Theorem negated_unit_eq_empty: (¬ 1) = 0 :> Type.
Proof.
  ua.
  equiv_from_qinv.
  construct.
  - exact (λ (f:¬ 1) ↦ (f One.pt)).
  - exact (Zero_rect (λ _ ↦ ¬ 1)).
  - intros notone. exact (HProp.witness (¬ 1) notone _).
  - intros zero. exact (HProp.witness empty_prop _ zero).
Defined.

Univalence Theorem negated_empty_eq_unit: (¬ 0) = 1 :> Type.
Proof.
  ua.
  equiv_from_qinv.
  construct.
  - exact (λ _ ↦ One.pt).
  - intros one zero. exact zero.
  - intro notzero. exact (HProp.witness (¬ 0) notzero _).
  - intro one. exact (HProp.witness unit_prop _ one).
Defined.

(*******************)
(* Classical Logic *)
(*******************)

Definition and (A B:HProp) : HProp.
Proof.
  refine 'HProp.literal {| carrier := (HProp.carrier A) × (HProp.carrier B); witness := _ |}.
  intros x. elim x. intros a b y. elim y. intros a' b'.
  exact (ap (λ z ↦ (z, b)) (HProp.witness A a a')
       · ap (λ z ↦ (a', z)) (HProp.witness B b b'))%_eq.
Defined.

Definition or (A B:HProp) : Type := (HProp.carrier A) + (HProp.carrier B).

Theorem transpose {A B:Type}: (A → B) → ((¬ B) → (¬ A)).
Proof. intros f notb a. exact (notb (f a)). Defined.

Theorem arrow_intro (A B:Type): B → (A → B).
Proof. intros b. exact (λ (x:A) ↦ b). Defined.

Theorem s_combinator {A B C:Type}: (A → (B → C)) → (A → B) → (A → C).
Proof. intros f g x. exact ((f x) (g x)). Defined.

Definition no_contradiction (A:Type): ¬ (A × (¬ A)).
Proof. change (A × (¬ A) → 0). intros H. exact (H.2 H.1). Defined.
