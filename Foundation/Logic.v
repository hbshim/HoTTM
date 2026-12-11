From HoTTM.Foundation Require Export CubicalPaths.
(* Keep the foundation's equality notation when opening the transfer commands. *)
From Trocq Require Export -(notations) Trocq.
From HoTTM.Infra Require Export Datatypes.
From HoTTM.Infra.Trocq Require Export Bridge.

(*********)
(* hProp *)
(*********)

Prod Inductive hProp := {
  hprop :> Type;
  isprop : ∏ (x y : hprop), x = y
}.
Export hProp (hProp(..), hprop_pred).
Notation hprop := hProp.hprop (only parsing).
Notation isprop := hProp.isprop (only parsing).
Notation hprop_pred := hProp.hprop_pred (only parsing).

Definition contr_is_hprop (A : Contr) : hProp :=
  Build_hProp A (λ x y ↦ ((iscontr A x)⁻¹ · iscontr A y)%_eq).

Definition contr_pred_is_hprop (A : Type) : hProp :=
  Build_hProp (contr_pred A) (λ c ↦ iscontr (contractible_contractions c)).

Definition hPropEq_is_hProp (A : Type) : hProp.
Proof.
  refine '(Build_hProp (∏ x y : A, x = y) _).
  intros h k. apply (eqv (funext_equiv _ _)). intro x. apply (eqv (funext_equiv _ _)). intro y.
  exact (isprop (contr_is_hprop (@eq_in_contr (Build_Contr A x (h x)) x y)) _ _).
Defined.

Univalence Definition iff_hprop_eq@{a b t s +}
  (A : hProp@{a}) (B : hProp@{b}) (d : A ↔ B) : hprop A = hprop B :> Type@{t}.
Proof.
  apply ua@{t b s}. apply qinvmap_to_equiv@{t b t}.
  exact {| qim_map := d.1; qim_inv := d.2;
           qim_unit := λ x ↦ isprop A x _; qim_counit := λ y ↦ isprop B _ y |}.
Defined.

Definition hPropZero: hProp.
Proof.
  refine '(Build_hProp 0 _).
  intros x. elim x.
Defined.

Definition hPropOne: hProp.
Proof.
  refine '(Build_hProp 1 _).
  intros x y. elim x. elim y. exact (refl One.pt).
Defined.


(************************************)
(* Initial/Terminal maps are hProps *)
(************************************)

Definition InitialMap (A:Type) : Contr.
Proof.
  construct.
  - exact (0 → A).
  - exact (fun (false : 0) => (Zero_rect (fun _ : 0 => A) false)).
  - intros f. apply (eqv (funext_equiv _ _)). intros zero. elim zero.
Defined.

Definition initial_to (A:Type) : 0 → A := contr_base (InitialMap A).

Definition TerminalMap (A:Type): Contr.
Proof.
  construct.
  - exact (A → 1).
  - exact (λ (_:A) ↦ One.pt).
  - intros f. apply (eqv (funext_equiv _ _)). intros x.
    exact (isprop hPropOne One.pt (f x)).
Defined.

Definition terminal_to (A:Type) : A → 1 := contr_base (TerminalMap A).

Include Tactics.LogicTactics.

(********************)
(* Π and ∑          *)
(********************)

Theorem sigma_is_prop (A:hProp) (B:A→hProp): hProp.
Proof.
  construct.
  - exact (∑ (x:A), B x).
  - intros u v. trocq_path (sig_eq u v) using (equiv_sig_eq u v).
    exact (isprop A u.1 v.1, isprop (B v.1) _ v.2).
Defined.


Theorem SigOnPropToPi (P:hProp) (Q:P→Type): (∑ (x:P), Q x)→(∏ (x:P), Q x).
Proof.
  revert Q.
  refine '(match P with Build_hProp A paths => _ end).
  intros Q w. elim w. intros a qa x.
  exact (transport Q (paths a x) qa).
Defined.

Theorem prod_dist_fun {A:Type} {B: A → Type} {C: A → Type}:
  (∏ (x:A), (B x) → (C x)) → ((∏ (x:A), (B x)) → (∏ (x:A), (C x))).
Proof. intros fiber_map f. exact (λ x ↦ fiber_map x (f x)). Defined.

Univalence Theorem curry {A:Type} {B: A → Type} {C: (∑ (x:A), (B x)) → Type}:
  (∏ (w:(∑ (x:A), B x)), (C w)) = (∏ (x:A) (y: B x), C (x, y)).
Proof.
  ua.
  apply qinvmap_to_equiv.
  construct.
  - intros f. exact (λ x y ↦ (f (x, y))).
  - intros f w. elim w. exact (λ x y ↦ (f x y)).
  - unfold unit. intros f. apply (eqv (funext_equiv _ _)). intros w.
    elim w. intros x y. refl (f (x, y)).
  - unfold counit. intros f. apply (eqv (funext_equiv _ _)).
    intros x. cbv. lhs (f x). exact (refl (f x)).
Defined.


(****************************)
(* Temp: move to Homotopy.v *)
(****************************)

Definition split_mono_to_qinvmap {A:Type} {B:hProp} (m:SplitMono A B):QInvMap A B :=
  {|
    qim_map := smono_map m;
    qim_inv := smono_inv m;
    qim_unit := smono_unit m;
    qim_counit := λ y ↦ ((isprop B) _ y)
  |}.

(************)
(* Negation *)
(************)

Theorem negProp : Type → hProp.
Proof.
  intros A. refine '(Build_hProp (A→0) _).
  intros notA notA0.
  apply (eqv (funext_equiv _ _)).
  intros a.
  contradiction (notA a).
Defined.

Notation "'¬' A" := (negProp A) : type_scope.

Definition DNeg {A:Type} : A → ¬ (¬ A).
Proof. exact (fun a nota => (nota a)). Defined.

Univalence Definition TNegRed {A:Type} : (¬ ¬ ¬ A) = (¬ A) :> Type.
Proof.
  ua.
  apply qinvmap_to_equiv.
  construct.
  - intros nnna a. contradiction (nnna (DNeg a)).
  - intros nota. exact (DNeg nota).
  - unfold unit. intros nnna. exact (isprop (¬ ¬ ¬ A) nnna _).
  - unfold counit. intros na. exact (isprop (¬ A) _ na).
Defined.

Theorem NegProd_Fun (A B:Type):
  ¬ (A × B) → (A → (¬ B)).
Proof.
  intros notab a. exact (λ (b:B) ↦ (notab (a, b))).
Defined.

(************************)
(* Decidability and LEM *)
(************************)

Definition isDec : hProp → hProp.
Proof.
  intros A.
  refine '(Build_hProp (A + (¬ A)) _).
  intros [a | na] [b | nb].
  - exact (ap (fun x => Sum.inl x) (isprop A a b)).
  - contradiction (nb a).
  - contradiction (na b).
  - exact (ap (fun x => Sum.inr x) (isprop (¬ A) na nb)).
Defined.

Definition LEM := ∏ (P:hProp), isDec P.

Definition hasDecEq (A:Type) (p:∏ (x y:A), hprop_pred (x=y)) :=
  (* Decidable Equality *)
  ∏ (x y:A), isDec (Build_hProp (x = y) (p x y)).

(*******************)
(* DeMorgan's Laws *)
(*******************)

Univalence Theorem deMorgan_NegCoprod (A B:Type):
  (¬ (A + B)) = (¬ A) × (¬ B) :> Type.
Proof.
  ua.
  apply qinvmap_to_equiv.
  refine '{| qim_map := λ h ↦ (λ a ↦ h (Sum.inl a), λ b ↦ h (Sum.inr b));
             qim_inv := _; qim_unit := _; qim_counit := _ |}.
  - intros h s. elim s.
    + exact h.1.
    + exact h.2.
  - intros h. apply (eqv (funext_equiv _ _)). intro s. elim s.
    + intros a. exact (refl (h (Sum.inl a))).
    + intros b. exact (refl (h (Sum.inr b))).
  - intros h. elim h. intros na nb. exact (refl (na, nb)).
Defined.

Theorem SumNeg_to_NegProd (A B:Type) : (¬ A) + (¬ B) → ¬ (A × B).
Proof.
  intros [nota|notb] ab.
  - exact (nota ab.1).
  - exact (notb ab.2).
Defined.

Theorem prop_SumNeg_eq_NegProd  (lem:LEM) (A:hProp) (B:Type):
  SplitEpi ((¬ A) + (¬ B)) (¬ (A × B)).
Proof.
  construct.
  - exact (SumNeg_to_NegProd A B).
  - intros notab. elim (lem A).
    + intros a. exact (Sum.inr (NegProd_Fun A B notab a)).
    + intros nota. exact (Sum.inl nota).
  - unfold counit. intros notab. exact (isprop (¬(A×B)) _ notab).
Defined.

(************************)
(* Negations with ∏ / ∑ *)
(************************)

Theorem SigmaNeg_to_NegPi (A:Type) (B: A → Type):
    (∑ (x:A), ¬ (B x)) → ¬ (∏ (x:A), B x).
(* If there is an impossible fiber, not every fiber is possible. *)
Proof.
  intros s f. elim s.
  exact (fun (x:A) (notb : ¬ B x) => (notb (f x))).
Defined.

Definition negPi_sigmaNeg_split_mono (lem:LEM) (A:hProp) (B:A → hProp) :
  SplitMono (¬ (∏ x:A, B x)) (∑ x:A, ¬ (B x)).
Proof.
  construct.
  - intro n. elim (lem A) using Sum.Sum_rect.
    + intro a. exact (a, λ b ↦ n (λ x ↦ transport (λ y ↦ B y) (isprop A a x) b)).
    + intro na. exact (initial_to _ (n (λ x ↦ initial_to (B x) (na x)))).
  - exact (SigmaNeg_to_NegPi A (λ x ↦ B x)).
  - intro n. exact (isprop (¬ (∏ x : A, B x)) n _).
Defined.

Univalence Theorem prop_NegPi_eq_SigmaNeg (lem:LEM) (A:hProp) (B:A → hProp) :
  (¬(∏ (x:A), B x)) = (∑ (x:A), ¬(B x)) :> Type.
(* (not (every fiber is possible)) = (there is an impossible fiber) *)
Proof.
  ua.
  apply qinvmap_to_equiv.
  exact (@split_mono_to_qinvmap _ (sigma_is_prop A (λ x ↦ ¬ (B x)))
           (negPi_sigmaNeg_split_mono lem A B)).
Defined.

(*******************************)
(* Double Negation Elimination *)
(*******************************)

Definition DNE := ∏ (P:hProp), (¬ ¬ P) → P.

Theorem lemIsProp : hProp.pred LEM.
Proof.
  intros f g.
  apply (eqv (funext_equiv _ _)).
  intro P.
  exact (isprop (isDec P) (f P) (g P)).
Defined.

Theorem dneIsProp : hProp.pred DNE.
Proof.
  intros f g.
  apply (eqv (funext_equiv _ _)).
  intro P.
  apply (eqv (funext_equiv _ _)).
  intro nnp.
  exact (isprop P (f P nnp) (g P nnp)).
Defined.

Univalence Theorem lemEqDne : LEM = DNE.
Proof.
  ua.
  apply qinvmap_to_equiv.
  construct.
  - intros lem P. elim (lem P) using Sum.Sum_rect.
    + intros p _. exact p.
    + intros np nnp. exact (initial_to P (nnp np)).
  - intros dne P. apply (dne (isDec P)). intro denied.
    trocq_path (deMorgan_NegCoprod P (¬ P)) in denied as parts.
      (* using (equiv_neg_coprod P (¬ P)) in denied as parts. *)
    exact (parts.2 parts.1).
  - intro lem. exact (lemIsProp _ _).
  - intro dne. exact (dneIsProp _ _).
Defined.

(**************)
(* True/False *)
(**************)

Definition witness_then_not_false (A:Type): A → ¬ 0.
Proof. intros x false. elim false. Defined.

Univalence Theorem eq_zero_not_one: (¬ 1) = 0 :> Type.
Proof.
  ua.
  apply qinvmap_to_equiv.
  construct.
  - exact (λ (f:¬ 1) ↦ (f One.pt)).
  - exact (Zero_rect (λ _ ↦ ¬ 1)).
  - intros notone. exact (isprop (¬ 1) notone _).
  - intros zero. exact (isprop hPropZero _ zero).
Defined.

Univalence Theorem eq_one_not_zero: (¬ 0) = 1 :> Type.
Proof.
  ua.
  apply qinvmap_to_equiv.
  construct.
  - exact (λ _ ↦ One.pt).
  - intros one zero. exact zero.
  - intro notzero. exact (isprop (¬ 0) notzero _).
  - intro one. exact (isprop hPropOne _ one).
Defined.

(*******************)
(* Classical Logic *)
(*******************)

Definition and (A B:hProp) : hProp.
Proof.
  refine '(Build_hProp ((hprop A) × (hprop B)) _).
  intros x. elim x. intros a b y. elim y. intros a' b'.
  exact (ap (λ z ↦ (z, b)) (isprop A a a')
       · ap (λ z ↦ (a', z)) (isprop B b b'))%_eq.
Defined.

Definition or (A B:hProp) : Type := (hprop A) + (hprop B).

Theorem transpose {A B:Type}: (A → B) → ((¬ B) → (¬ A)).
Proof. intros f notb a. exact (notb (f a)). Defined.

Theorem arrow_intro (A B:Type): B → (A → B).
Proof. intros b. exact (λ (x:A) ↦ b). Defined.

Theorem s_combinator {A B C:Type}: (A → (B → C)) → (A → B) → (A → C).
Proof. intros f g x. exact ((f x) (g x)). Defined.

Definition no_contradiction (A:Type): ¬ (A × (¬ A)).
Proof. change (A × (¬ A) → 0). intros H. exact (H.2 H.1). Defined.
