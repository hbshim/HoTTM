From HoTTM.Foundation Require Export EqCube.

(*********)
(* hProp *)
(*********)

Prod Inductive hProp := {
  type :> Type;
  witness : ∏ (x y : type), x = y
}.
Notation isProp := hProp.pred.
Export hProp (hProp_rect, hProp_rec, hProp_ind, hProp_sind).

Theorem prop_valued_pi_is_prop {X : Type} {P : X → Type}
  (h : ∏ x, isProp (P x)) : isProp (∏ x, P x).
Proof.
  intros f g. trocq_path (funext f g). exact (λ x ↦ h x (f x) (g x)).
Defined.

Definition contr_is_hprop (A : Contr) : hProp :=
  {| hProp.type := A; hProp.witness := λ x y ↦ ((iscontr A x)⁻¹ · iscontr A y)%_eq |}.

Definition contr_pred_is_hprop (A : Type) : hProp :=
  {| hProp.type := contr_pred A; hProp.witness := λ c ↦ iscontr (contractible_contractions c) |}.

Definition hPropEq_is_hProp (A : Type) : hProp.
Proof.
  refine '{| hProp.type := ∏ x y : A, x = y; hProp.witness := _ |}.
  intros h k. trocq_path (funext h k). intro x.
  trocq_path (funext (h x) (k x)). intro y.
  exact (hProp.witness (contr_is_hprop (@eq_in_contr (Build_Contr A x (h x)) x y)) _ _).
Defined.

Univalence Definition iff_hprop_eq@{a b t s +}
  (A : hProp@{a}) (B : hProp@{b}) (d : A ↔ B) : hProp.type A = hProp.type B :> Type@{t}.
Proof.
  apply ua@{t b s}. equiv_from_qinv.
  exact {| QuasiInvertibleMap.map := d.1; QuasiInvertibleMap.inv := d.2;
           QuasiInvertibleMap.unit := λ x ↦ hProp.witness A x _;
           QuasiInvertibleMap.counit := λ y ↦ hProp.witness B _ y |}.
Defined.

Definition hPropZero: hProp.
Proof.
  refine '{| hProp.type := 0; hProp.witness := _ |}.
  intros x. elim x.
Defined.

Definition hPropOne: hProp.
Proof.
  refine '{| hProp.type := 1; hProp.witness := _ |}.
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
  - intros f. trocq_path (funext _ _). intros zero. elim zero.
Defined.

Definition initial_to (A:Type) : 0 → A := contr_base (InitialMap A).

Definition TerminalMap (A:Type): Contr.
Proof.
  construct.
  - exact (A → 1).
  - exact (λ (_:A) ↦ One.pt).
  - intros f. trocq_path (funext _ _). intros x.
    exact (hProp.witness hPropOne One.pt (f x)).
Defined.

Definition terminal_to (A:Type) : A → 1 := contr_base (TerminalMap A).

Include HoTTM.Infra.Tactics.contradiction.

(********************)
(* Π and ∑          *)
(********************)

Theorem sigma_is_prop (A:hProp) (B:A→hProp): hProp.
Proof.
  refine '{| hProp.type := ∑ (x:A), B x; hProp.witness := _ |}.
  intros u v. trocq_path (sig_eq u v) using (equiv_sig_eq u v).
  exact (hProp.witness A u.1 v.1, hProp.witness (B v.1) _ v.2).
Defined.


Theorem SigOnPropToPi (P:hProp) (Q:P→Type): (∑ (x:P), Q x)→(∏ (x:P), Q x).
Proof.
  revert Q.
  refine '(match P with {| hProp.type := A; hProp.witness := e |} => _ end).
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
(* Temp: move to Homotopy.v *)
(****************************)

Definition split_mono_to_qinvmap {A:Type} {B:hProp} (m:SplitMono A B):QuasiInvertibleMap A B :=
  {|
    QuasiInvertibleMap.map := SplitMono.map m;
    QuasiInvertibleMap.inv := SplitMono.inv m;
    QuasiInvertibleMap.unit := SplitMono.unit m;
    QuasiInvertibleMap.counit := λ y ↦ ((hProp.witness B) _ y)
  |}.

(************)
(* Negation *)
(************)

Theorem negProp : Type → hProp.
Proof.
  intros A. refine '{| hProp.type := A→0; hProp.witness := _ |}.
  intros notA notA0.
  trocq_path (funext _ _).
  intros a.
  contradiction (notA a).
Defined.

Notation "'¬' A" := (negProp A) : type_scope.

Definition DNeg {A:Type} : A → ¬ (¬ A).
Proof. exact (fun a nota => (nota a)). Defined.

Univalence Definition TNegRed {A:Type} : (¬ ¬ ¬ A) = (¬ A) :> Type.
Proof.
  ua.
  equiv_from_qinv.
  construct.
  - intros nnna a. contradiction (nnna (DNeg a)).
  - intros nota. exact (DNeg nota).
  - unfold unit. intros nnna. exact (hProp.witness (¬ ¬ ¬ A) nnna _).
  - unfold counit. intros na. exact (hProp.witness (¬ A) _ na).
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
  refine '{| hProp.type := A + (¬ A); hProp.witness := _ |}.
  intros [a | na] [b | nb].
  - exact (ap (fun x => Sum.inl x) (hProp.witness A a b)).
  - contradiction (nb a).
  - contradiction (na b).
  - exact (ap (fun x => Sum.inr x) (hProp.witness (¬ A) na nb)).
Defined.

Definition LEM := ∏ (P:hProp), isDec P.
Axiom lem@{p d s z hd n hn hz} : LEM@{p d s z hd n hn hz}.

Definition hasDecEq (A:Type) (p:∏ (x y:A), isProp (x=y)) :=
  (* Decidable Equality *)
  ∏ (x y:A), isDec {| hProp.type := x = y; hProp.witness := p x y |}.

(*******************)
(* DeMorgan's Laws *)
(*******************)

Univalence Theorem deMorgan_NegCoprod (A B:Type):
  (¬ (A + B)) = (¬ A) × (¬ B) :> Type.
Proof.
  ua.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ h ↦ (λ a ↦ h (Sum.inl a), λ b ↦ h (Sum.inr b));
             QuasiInvertibleMap.inv := _; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros h s. elim s.
    + exact h.1.
    + exact h.2.
  - intros h. refine '(funext_equiv _ _ _). intro s. elim s.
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

Theorem prop_SumNeg_eq_NegProd (A:hProp) (B:Type):
  SplitEpi ((¬ A) + (¬ B)) (¬ (A × B)).
Proof.
  construct.
  - exact (SumNeg_to_NegProd A B).
  - intros notab. elim (lem A).
    + intros a. exact (Sum.inr (NegProd_Fun A B notab a)).
    + intros nota. exact (Sum.inl nota).
  - unfold counit. intros notab. exact (hProp.witness (¬(A×B)) _ notab).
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

Definition negPi_sigmaNeg_split_mono (A:hProp) (B:A → hProp) :
  SplitMono (¬ (∏ x:A, B x)) (∑ x:A, ¬ (B x)).
Proof.
  construct.
  - intro n. elim (lem A) using Sum.Sum_rect.
    + intro a. exact (a, λ b ↦ n (λ x ↦ transport (λ y ↦ B y) (hProp.witness A a x) b)).
    + intro na. exact (initial_to _ (n (λ x ↦ initial_to (B x) (na x)))).
  - exact (SigmaNeg_to_NegPi A (λ x ↦ B x)).
  - intro n. exact (hProp.witness (¬ (∏ x : A, B x)) n _).
Defined.

Univalence Theorem prop_NegPi_eq_SigmaNeg (A:hProp) (B:A → hProp) :
  (¬(∏ (x:A), B x)) = (∑ (x:A), ¬(B x)) :> Type.
(* (not (every fiber is possible)) = (there is an impossible fiber) *)
Proof.
  ua.
  equiv_from_qinv.
  exact (@split_mono_to_qinvmap _ (sigma_is_prop A (λ x ↦ ¬ (B x)))
           (negPi_sigmaNeg_split_mono A B)).
Defined.

(*******************************)
(* Double Negation Elimination *)
(*******************************)

Definition DNE := ∏ (P:hProp), (¬ ¬ P) → P.

(* Use the decision at the universe of the inner negation. The two
   negations may have different empty types and different carrier levels. *)
Definition dne@{p nn zn hnn hzn n z hn hz} : DNE@{p nn zn hnn hzn n z hn hz}.
Proof.
  intro P. elim (lem@{p n n z hn n hn hz} P) using Sum.Sum_rect@{n nn}.
  - intros a _. exact a.
  - intros na nna. elim (nna na) using Zero_rect.
Defined.

Theorem lemIsProp : isProp LEM.
Proof.
  intros f g.
  trocq_path (funext _ _).
  intro P.
  exact (hProp.witness (isDec P) (f P) (g P)).
Defined.

Theorem dneIsProp : isProp DNE.
Proof.
  intros f g.
  refine '(funext_equiv _ _ _).
  intro P.
  refine '(funext_equiv _ _ _).
  intro nnp.
  exact (hProp.witness P (f P nnp) (g P nnp)).
Defined.

Univalence Theorem lemEqDne : LEM = DNE.
Proof.
  ua.
  equiv_from_qinv.
  construct.
  - intros l P. elim (l P) using Sum.Sum_rect.
    + intros p _. exact p.
    + intros np nnp. exact (initial_to P (nnp np)).
  - intros d P. apply (d (isDec P)). intro denied.
    trocq_path (deMorgan_NegCoprod P (¬ P)) in denied as parts.
      (* using (equiv_neg_coprod P (¬ P)) in denied as parts. *)
    exact (parts.2 parts.1).
  - intro l. exact (lemIsProp _ _).
  - intro d. exact (dneIsProp _ _).
Defined.

(**************)
(* True/False *)
(**************)

Definition witness_then_not_false (A:Type): A → ¬ 0.
Proof. intros x false. elim false. Defined.

Univalence Theorem eq_zero_not_one: (¬ 1) = 0 :> Type.
Proof.
  ua.
  equiv_from_qinv.
  construct.
  - exact (λ (f:¬ 1) ↦ (f One.pt)).
  - exact (Zero_rect (λ _ ↦ ¬ 1)).
  - intros notone. exact (hProp.witness (¬ 1) notone _).
  - intros zero. exact (hProp.witness hPropZero _ zero).
Defined.

Univalence Theorem eq_one_not_zero: (¬ 0) = 1 :> Type.
Proof.
  ua.
  equiv_from_qinv.
  construct.
  - exact (λ _ ↦ One.pt).
  - intros one zero. exact zero.
  - intro notzero. exact (hProp.witness (¬ 0) notzero _).
  - intro one. exact (hProp.witness hPropOne _ one).
Defined.

(*******************)
(* Classical Logic *)
(*******************)

Definition and (A B:hProp) : hProp.
Proof.
  refine '{| hProp.type := (hProp.type A) × (hProp.type B); hProp.witness := _ |}.
  intros x. elim x. intros a b y. elim y. intros a' b'.
  exact (ap (λ z ↦ (z, b)) (hProp.witness A a a')
       · ap (λ z ↦ (a', z)) (hProp.witness B b b'))%_eq.
Defined.

Definition or (A B:hProp) : Type := (hProp.type A) + (hProp.type B).

Theorem transpose {A B:Type}: (A → B) → ((¬ B) → (¬ A)).
Proof. intros f notb a. exact (notb (f a)). Defined.

Theorem arrow_intro (A B:Type): B → (A → B).
Proof. intros b. exact (λ (x:A) ↦ b). Defined.

Theorem s_combinator {A B C:Type}: (A → (B → C)) → (A → B) → (A → C).
Proof. intros f g x. exact ((f x) (g x)). Defined.

Definition no_contradiction (A:Type): ¬ (A × (¬ A)).
Proof. change (A × (¬ A) → 0). intros H. exact (H.2 H.1). Defined.
