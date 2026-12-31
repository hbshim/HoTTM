From HoTTM.Infra Require Export (notations) RocqNumberBridge.
(* Keep digit constructors such as RocqNumberBridge.x0 qualified in mathematical proofs. *)
Export BasicTypes.
Export RocqNumberBridge (option(..), BinPositive(..), BinNat(..)).
Include HoTTM.Infra.Tactics.refl.
Include HoTTM.Infra.Tactics.cancel_concat.CancelConcat.
Include HoTTM.Infra.Tactics.simplify_concat.SimplifyConcat.
Export HoTTM.Infra.Tactics.eq_elim.EqualityElimination.

Declare Scope eq_scope.
Delimit Scope eq_scope with eq.
Local Open Scope eq_scope.

Section Identity.
  (* Let the generated Set eliminator specialize eq_rect at level 0. *)
  Local Set Universe Minimization ToSet.

  Inductive eq@{u} {A : Type@{u}} : A → A → Type :=
  | refl : ∏ (x:A), (@eq A x x).
End Identity.

Register eq   as trocq.paths.
Register refl as trocq.idpath.
Bind Scope eq_scope with eq.

Notation "a '=' b :> A" := (@eq A a b) : type_scope.
Notation "a '=' b" := (eq a b) : type_scope.

(** The two predicative universes require just identity. Keep closure
    theorems at the stages that supply their mathematical hypotheses. *)
Structure HProp :=
  carrier :> Type;
  witness : ∏ (x y : carrier), x = y.
Notation is_prop := HProp.pred.
Export HProp (HProp_rect, HProp_rec, HProp_ind, HProp_sind).

Definition is_set (A:Type)
  := ∏ (x y: A) (p q: x = y), (p = q).

Structure HSet :=
  carrier :> Type;
  witness : is_set carrier.

Notation eq_unbased_rect := eq_rect (only parsing).

Module Eq.

  (** @math [1.1.10] Follow $p$ by $q$. *)
  Definition concat@{u} {A:Type@{u}} {x y z:A} :
    (eq@{u} x y) → ((eq@{u} y z) → (eq@{u} x z)).
  Proof.
    intro p. revert z. elim p using eq_rect@{u u}. clear x y p; intros x.
    intros z q. elim q using eq_rect@{u u}. clear x z q. intros x.
    exact (refl@{u} x).
  Defined.
  (* The two eliminations compute a path once both operands reach refl. *)
  Arguments concat {A x y z} !_%_eq !_%_eq.
  Register concat as trocq.concat.

  Local Notation "p '·' q" := (concat p q) : eq_scope.

  Definition assoc@{u} {A:Type@{u}}{x y z w:A}
    (p: eq@{u} x y) (q: eq@{u} y z) (r: eq@{u} z w):
    eq@{u} (concat@{u} p (concat@{u} q r)) (concat@{u} (concat@{u} p q) r).
  Proof.
    revert z w q r. elim p using eq_rect@{u u}. clear x y p. intros x.
    intros z w q. revert w. elim q using eq_rect@{u u}. clear x z q; intros x.
    intros w r. elim r using eq_rect@{u u}. clear x w r; intros x.
    simpl. exact (refl@{u} (refl@{u} x)).
  Defined.

  (* Equivalence.eq_inversion identifies the two identity types via this map. *)

  Definition inv@{u} {A:Type@{u}} {x y : A}:
    (eq@{u} x y) → (eq@{u} y x).
  Proof.
    intros p. elim p using eq_rect@{u u}. clear x y p; intros x.
    exact (refl@{u} x).
  Defined.

  Arguments inv {A x y} p%_eq.
  Register Eq.inv as trocq.inverse.

  Local Notation "p '⁻¹'" := (inv p) : eq_scope.

  Definition linv@{u} {A:Type@{u}} {x y:A} (p: eq@{u} x y):
    eq@{u} (concat@{u} (inv@{u} p) p) (refl@{u} y).
  Proof.
    elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
    exact (refl@{u} (refl@{u} x)).
  Defined.

  Definition rinv@{u} {A:Type@{u}} {x y:A} (p: eq@{u} x y):
    eq@{u} (concat@{u} p (inv@{u} p)) (refl@{u} x).
  Proof.
    elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
    exact (refl@{u} (refl@{u} x)).
  Defined.

  Definition counit@{u} {A:Type@{u}} {x y:A} (p: eq@{u} x y):
    eq@{u} p (concat@{u} p (refl@{u} y)).
  Proof.
    elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
    exact (refl@{u} (refl@{u} x)).
  Defined.

  Definition unit@{u} {A:Type@{u}} {x y:A} (p: eq@{u} x y):
    eq@{u} (concat@{u} (refl@{u} x) p) p.
  Proof.
    elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
    exact (refl@{u} (refl@{u} x)).
  Defined.

  Definition invol@{u} {A:Type@{u}} {x y:A} (p: eq@{u} x y):
    eq@{u} (inv@{u} (inv@{u} p)) p.
    elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
    exact (refl@{u} (refl@{u} x)).
  Defined.

  Theorem lcancel@{u} {A:Type@{u}} {x y z:A} (p: eq@{u} x y) {q r: eq@{u} y z}:
    (eq@{u} (concat@{u} p q) (concat@{u} p r)) → (eq@{u} q r).
  Proof.
    revert z q r. elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
    intros z q r β. (* β : refl x · q = refl x · r *)
    exact (concat@{u} (concat@{u} (inv@{u} (unit@{u} q)) β) (unit@{u} r)).
  Defined.

  Theorem rcancel@{u} {A:Type@{u}} {x y z:A} {p q: eq@{u} x y} (r: eq@{u} y z):
    (eq@{u} (concat@{u} p r) (concat@{u} q r)) → (eq@{u} p q).
  Proof.
    revert x p q. elim r using eq_rect@{u u}. clear y z r; intros y; simpl.
    intros x p q α. (* α : p · refl y = q · refl y *)
    exact (concat@{u} (concat@{u} (counit@{u} p) α) (inv@{u} (counit@{u} q))).
  Defined.

  Theorem div@{u} {A:Type@{u}} {x y z:A}
    {p: eq@{u} x y} {q: eq@{u} y z} {r: eq@{u} x z}:
    (eq@{u} (concat@{u} p q) r) → (eq@{u} q (concat@{u} (inv@{u} p) r)).
  Proof.
    revert z q r. elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
    intros z q r β. (* β: refl x · q = r *)
    exact (concat@{u}
             (concat@{u} (inv@{u} (unit@{u} q)) β)
             (inv@{u} (unit@{u} r))).
  Defined.

  Theorem codiv@{u} {A:Type@{u}} {x y z:A}
    {p: eq@{u} x z} {q: eq@{u} x y} {r: eq@{u} y z}:
    (eq@{u} p (concat@{u} q r)) → (eq@{u} (concat@{u} p (inv@{u} r)) q).
  Proof.
    revert x p q. elim r using eq_rect@{u u}. clear y z r; intros y; simpl.
    intros x p q α. (* α : p = q · refl y *)
    exact (concat@{u}
             (concat@{u} (inv@{u} (counit@{u} p)) α)
             (inv@{u} (counit@{u} q))).
  Defined.

End Eq.

Module EqNotations.
  Notation "p '·' q" := (Eq.concat p q) : eq_scope.
  Notation "p '⁻¹'" := (Eq.inv p) : eq_scope.

  Include HoTTM.Infra.Tactics.lhs.
  Include HoTTM.Infra.Tactics.rhs.
  Include HoTTM.Infra.Tactics.inverse.
End EqNotations.
Export EqNotations.

(********************)
(* Non-dependent ap *)
(********************)

(** @math [1.1.20] Carry a path through a map. *)
Definition ap@{u} {A:Type@{u}} {B:Type@{u}}(f: A → B) {x y: A}:
  (eq@{u} x y) → (eq@{u} (f x) (f y)).
Proof.
  intros p. elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
  exact (refl@{u} (f x)).
Defined.
Register ap as trocq.ap.

(** Apply a map to an equality and change both endpoints along the supplied equalities. *)
Definition ap_with_endpoints {X Y : Type} (m : X → Y) {x y : X} {a b : Y}
  (l : m x = a) (r : m y = b) (p : x = y) := (l⁻¹ · ap m p · r)%_eq.

Theorem ap_id@{u} {A:Type@{u}} {x y:A} (p: eq@{u} x y):
  (eq@{u} (ap@{u} (id A)  p) p).
Proof. elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
       exact (refl@{u} (refl@{u} x)).
Defined.

Definition ap_compose@{u} {A B C:Type@{u}}
  (f: A → B) (g: B → C) {x y:A} (p: eq@{u} x y):
  (eq@{u}
     (ap@{u} (g ∘ f) p)
     (((ap@{u} g) ∘ (ap@{u} f)) p)).
Proof.
  elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
  exact (refl@{u} (refl@{u} (g (f x)))).
Defined.

Theorem ap_concat@{u|} {A:Type@{u}} {B:Type@{u}}
  (f: A→B) {x y z:A} (p: eq@{u} x y) (q: eq@{u} y z):
  (eq@{u}
     (ap@{u} f (Eq.concat@{u} p q))
     (Eq.concat@{u} (ap@{u} f p) (ap@{u} f q))).
Proof.
  revert z q. elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
  intros z q.
  pose (α := (ap@{u} (ap@{u} f) (Eq.unit@{u} q))).
  pose (α0 := (Eq.inv@{u} (Eq.unit@{u} (ap@{u} f q)))).
  exact (Eq.concat@{u} α α0).
Defined.

Definition ap_inv@{u} {A B:Type@{u}}
  (f: A → B) {x y:A} (p: eq@{u} x y):
  (eq@{u} (ap@{u} f (Eq.inv@{u} p)) (Eq.inv@{u} (ap@{u} f (p)))).
Proof.
  elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
  exact (refl@{u} (refl@{u} (f x))).
Defined.

(******************)
(* More on Eq.inv *)
(******************)

Definition invconcat_to_concatinv@{u} {A:Type@{u}} {x y z:A}
  (p: eq@{u} x y) (q: eq@{u} y z):
  (eq@{u}
     (Eq.inv@{u} (Eq.concat@{u} p q))
     (Eq.concat@{u} (Eq.inv@{u} q) (Eq.inv@{u} p))).
Proof.
  revert z q. elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
  intros z q.
  pose (α := (ap@{u} Eq.inv@{u} (Eq.unit@{u} q))).
  pose (α0 := (Eq.counit@{u} (Eq.inv@{u} q))).
  exact (Eq.concat@{u} α α0).
Defined.

Theorem inveq_to_eqinv@{u} {A:Type@{u}} {x y:A}
  {p: eq@{u} x y} {q: eq@{u} y x}:
  (eq@{u} (Eq.inv@{u} p) q) → (eq@{u} p (Eq.inv@{u} q)).
Proof.
  intros α.
  pose (αinv := ap@{u} Eq.inv@{u} α).
  pose (α0 := (Eq.inv@{u} (Eq.invol@{u} p))).
  exact (Eq.concat@{u} α0 αinv).
Defined.

Theorem inveqinv_to_eq@{u} {A:Type@{u}} {x y:A} {p q: eq@{u} x y}:
  (eq@{u} (Eq.inv@{u} p) (Eq.inv@{u} q)) → (eq@{u} p q).
Proof.
  intro αinv.
  pose (α := (Eq.inv@{u} (Eq.invol@{u} p))).
  pose (α0 := (ap@{u} Eq.inv@{u} αinv)).
  pose (α1 := (Eq.invol@{u} q)).
  exact (Eq.concat@{u} (Eq.concat@{u} α α0) α1).
Defined.

(*************)
(* Transport *)
(*************)

(** @math [1.1.30] Move a point of a fiber along a path in the base. *)
Definition transport@{u} {A:Type@{u}} (B: A → Type@{u}) {x y:A} :
  (eq@{u} x y) → (B x → B y).
Proof.
  intros p.
  elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
  exact (id (B x)).
Defined.

(* Close the deferred index helpers at the first common point where
   both equality and transport are available. *)
Resolve Branch Obligations.
Derive Branches eq.
Check Branch Obligations.

Theorem two_one_ne_zero@{i} (p : @eq@{i} Two@{i} Two.one@{i} Two.zero@{i}) : Zero@{0}.
Proof.
  exact (@transport@{i} Two@{i} (λ b ↦ match b with
    | Two.zero => Zero@{0} | Two.one => One@{0} end) _ _ p One.pt@{0}).
Defined.

Definition transportconst@{u} {A B:Type@{u}} {x y:A}
  (p:eq@{u} x y) (b:B): (eq@{u} (transport@{u} (λ (_:A) ↦ B) p b) b).
Proof.
  revert b.
  elim p using eq_rect@{u u}. clear x y p; intros x; simpl.
  intros b. exact (refl@{u} b).
Defined.

Definition transport_compose@{u}
  {A B:Type@{u}} (C: B → Type@{u})
  (f: A → B) {x y: A} (p: eq@{u} x y) (u: C (f x)) :
  eq@{u} (transport@{u} (λ t ↦ C (f t)) p u) (transport@{u} C (ap@{u} f p) u).
Proof. revert u.
       elim p using eq_rect@{u u}; clear x y p; intros x; simpl.
       intros u. exact (refl@{u} u).
Defined.

(**************)
(* EqIndEquiv *)
(**************)

Theorem typefamily_on_eqs_unbased_to_based@{u u0 |}:
  (∏ (A:Type@{u}) (P:∏ (x0 y0:A), ((eq@{u} x0 y0) → Type@{u0})),
    ( (∏ (x1:A), (P x1 x1 (refl@{u} x1))) → (∏ (x y:A) (p:eq@{u} x y), P x y p)))
  → (∏ (A:Type@{u}) (a:A) (Q: ∏ (b0:A), ((eq@{u} a b0) → Type@{u0})),
     ( (Q a (refl@{u} a)) → (∏ (b:A) (q: eq@{u} a b), Q b q) )).
Proof.
  intros J A a Q base_based b q.
  revert base_based. revert Q.
  (* Primitive path elimination generalizes the fixed endpoint and its family.
     J is used below only at reflexivity, with a constant motive. *)
  destruct q as [x].
  intros Q base_based.

  pose (P :=
    (λ (s t : A) (_ : eq@{u} s t) ↦ Q x (refl@{u} x))
    : ∏ s t : A, eq@{u} s t → Type@{u0}).

  assert (base_unbased : ∏ s : A, P s s (refl@{u} s)).
  { intro s. exact base_based. }

  exact (J A P base_unbased x x (refl@{u} x)).
Defined.

(* Generalizing the based family makes the case motive live at max(u,u0+1).
   The primitive case accepts that sort directly in both orientations. *)
Definition eq_dom_rect@{u u0 |} (A: Type@{u}) (a: A)
  (Q : ∏ (a0:A), (eq@{u} a a0) → Type@{u0}):
  (Q a (refl@{u} a)) → ∏ (b: A) (q: eq@{u} a b), (Q b q).
Proof.
  intros d b q. revert Q d.
  destruct q as [x]. intros Q d. exact d.
Defined.

Arguments eq_dom_rect [A] a Q _ b q.
Register eq_dom_rect as trocq.paths_ind.

Definition eq_cod_rect@{u u0 |} (A: Type@{u}) (a: A)
  (Q : ∏ (a0:A), (eq@{u} a0 a) → Type@{u0}):
  (Q a (refl@{u} a)) → ∏ (b: A) (q: eq@{u} b a), (Q b q).
Proof.
  intros d b q. revert Q d.
  destruct q as [x]. intros Q d. exact d.
Defined.

Arguments eq_cod_rect [A] a Q _ b q.
Definition eq_cod_based_rect@{u u0 |} := @eq_cod_rect@{u u0}.
Arguments eq_cod_based_rect [A] a P d y p : rename.

(** Change the domain of a section along an equality of fibres. Its other
    dependencies continue to refer to the original base. All three
    universes are independent. *)
Definition reindex_section@{a i j |} {A : Type@{a}} (P : A → Type@{i})
  {a b : A} (p : a = b) (C : P a → Type@{j}) :
  (∏ y : P b, C (eq_cod_rect b (λ z _ ↦ P z) y a p)) → ∏ x : P a, C x.
Proof. revert C. destruct p. exact (λ C h ↦ h). Defined.

(* Section EqIndEquiv. *)

(*   Theorem typefamily_on_eqs_based_to_unbased@{u} {A:Type@{u}} (a:A) (Q: ∏ (b0:A), ((a = b0) → Type@{u})): *)
(*     ((Q a (refl a)) → (∏ (b:A) (q:a=b), Q b q)) *)
(*     → ∑ (P:∏ (x0 y0:A), (x0=y0 → Type@{u})), *)
(*       ((P a a (refl a)) → ∏ (x y:A) (p:x=y), P x y p). *)
(*   Proof. *)
(*     intro H. *)
(*     refine '((λ x y p ↦ ∏ k: ((x = y) → (a = y)), Q y (k p)), _). *)
(*     exact (λ d x y p k ↦ H (d (λ r ↦ r)) y (k p)). *)
(*   Defined. *)

(* End EqIndEquiv. *)

Local Close Scope eq_scope.
