Require Export HoTTM.Foundation.Homotopy.

Notation isequiv := ishae.
(* Notation "f ':' A '≃' B" := (@isequiv A B f) (at level 70, no associativity). *)

Definition hEquivalence (A B:Type) := (∑ (f: A → B), (isequiv f)).

Notation "A '≃' B" := (hEquivalence A B).

Definition heqv {A B:Type} (equiv:A≃B) := (pr₁ equiv)
    : A → B.
Coercion heqv : hEquivalence >-> Funclass.

Definition heqvInv {A B: Type} (equiv:A ≃B) := (pr₁ (pr₂ equiv))
    : B → A.

Definition heqvUnit {A B:Type} (equiv:A ≃B) :=  (pr₁ (pr₂ (pr₂ equiv)))
    : (id A) ∼ ((heqvInv equiv) ∘ (heqv equiv)).

Definition heqvCounit {A B:Type} (equiv:A≃B) := (pr₁ (pr₂ (pr₂ (pr₂ equiv))))
    : ((heqv equiv) ∘ (heqvInv equiv)) ∼ (id B).

Definition idtoeqv0 {A B: Type} : (A = B) → (A ≃ B).
Proof.
  intros p.
  refine '(pair (@transport Type (id Type) A B p) _).
  cbv beta. apply qhinv_to_ishae.
  elim p. intros A0. simpl.
  unfold qhinv.
  refine '(pair (id A0) _). cbv beta.
  apply pair.
  - unfold hunit. intros x. cbv. exact (refl x).
  - unfold hcounit. intros x. cbv. exact (refl x).
Defined.

(********************)
(* Univalence Axiom *)
(********************)

Axiom ua : ∏ {A B:Type}, (A≃B) → (A=B).
Axiom uaUniq : ∏ {A B:Type}, (id (A=B)) ∼ ((@ua A B)∘(@idtoeqv0 A B)).
Axiom uaComp : ∏ {A B:Type}, ((@idtoeqv0 A B) ∘ (@ua A B)) ∼ (id (A≃B)).
Axiom uaRCoh
  : ∏ {A B:Type} (p:A=B), (ap idtoeqv0 (uaUniq p)) = ((uaComp (idtoeqv0 p)) ⁻¹).

Theorem idtoeqv {A B:Type}: (A=B) ≃ (A≃B).
Proof.
  refine '(pair idtoeqv0 (pair ua _)). simpl.
  refine '(pair uaUniq _). simpl.
  refine '(pair uaComp _). simpl.
  exact uaRCoh.
Defined.

(* Eval cbv in (heqvInv idtoeqv). *)
(* Eval cbv in (heqvUnit idtoeqv). *)
(* Eval cbv in (heqvCounit idtoeqv). *)

(* Definition fAppend {A B:Type} {f g:A→B} (p:f=g) {C:Type} (h:B→C) := *)
(*   (funext (hAppend (happly p) h)): h∘f = h∘g. *)

(********************)
(* SIGMA Identities equivalence *)
(********************)

Section SigmaIdentity.

  Context {A:Type} {B: A→ Type}.

  Theorem SIGMA_uniq : ∏ (s: ∑ (x:A), B x), s = pair (pr1 s) (pr2 s).
    (* Inductive `pair` is not judmental *)
    (* exact (refl {| pr1 := pr1 s; pr2 := pr2 s|}). *)
    intros s.
    elim s. intros x0 y0. cbv. simpl.
    exact (refl {| pr1 := x0; pr2 := y0 |}).
  Defined.

  Theorem SigId (w w': ∑ (x:A), (B x)):
    (w = w') = (∑ p : pr₁ w = pr₁ w', transport p (pr₂ w) = pr₂ w').
  Proof.
    apply ua. unfold hEquivalence.
    refine '(pair _ _).
    - intros p. elim p. intros w0.
      refine '(pair (refl (pr1 w0)) _).
      exact (refl (pr2 w0)).
    - simpl. apply qhinv_to_ishae. unfold qhinv.
      refine '(pair _ _).
      elim w'; elim w. simpl.
      intros w₁ w₂ w'₁ w'₂.
      intros H. elim H.
      intros p₁ p₂.
      revert p₂. clear H. revert w₂ w'₂.
      elim p₁. cbv.
      intros a b b' q.
      elim q.
      intro b''.
      exact (refl {| pr1 := a; pr2 := b'' |}).
      apply pair.
      + unfold hunit.
        intro p. unfold compose. unfold id. elim p.
        intro w0. elim w0. intros a b. cbv.
        exact (refl (refl {| pr1 := a; pr2 := b |})).
      + elim w. intros w₁ w₂.
      elim w'. intros w'₁ w'₂.
      unfold hcounit.
      unfold pr₁. unfold pr₂.
      intros W. unfold id. unfold compose.
      elim W.
      intros p1.
      clear W. revert w₂ w'₂.
      elim p1.
      cbv delta beta.           (* need for `elim p₂` *)
      intros a b b' p2. elim p2.
      intros b''.
      exact (refl {| pr1 := refl a; pr2 := refl b'' |}).
  Defined.

End SigmaIdentity.
