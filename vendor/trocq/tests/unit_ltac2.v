From Trocq Require Import Trocq TrocqLtac2.
(* The public import supplies the native tactic and its proof language. *)
Goal BasicTypes.One.One. let witness := constr:(BasicTypes.One.pt) in exact $witness. Qed.

Set Universe Polymorphism.

Section Transfer.
  Context (A B C : Type) (backB : B -> A) (backC : C -> A).
  Definition defaultB := mkParam01 backB.
  Definition viaB := mkParam01 backB.
  Definition viaC := mkParam01 backC.
  Trocq Use defaultB.
  Trocq RelatedWith viaB viaB.
  Trocq RelatedWith viaC viaC.

  Definition bare2 (b : B) : A. Proof. trocq. exact b. Defined.
  Definition to2 (b : B) : A. Proof. trocq to B. exact b. Defined.
  Definition with2 (c : C) : A. Proof. trocq with viaC viaB. exact c. Defined.
  Definition both2 (c : C) : A. Proof. trocq to C with viaC. exact c. Defined.

  Example same_bare : Equality.eq bare2 backB := Equality.refl _.
  Example same_to : Equality.eq to2 backB := Equality.refl _.
  Example same_with : Equality.eq with2 backC := Equality.refl _.
  Example same_both : Equality.eq both2 backC := Equality.refl _.

  Ltac2 by_label target label :=
    trocq to $target with $label.

  Goal C -> A.
    intro h.
    Fail trocq with missing_label.
    Fail trocq to C with viaB.
    by_label (Constr.type (Control.hyp @h)) @viaC.
    exact h.
  Qed.

  Goal B -> A.
    intro h.
    TrocqLtac2.transfer None [@viaB; @viaC].
    exact h.
  Qed.

  Goal B -> A.
    intro h. first [ trocq with; exact h | fail ].
  Qed.

  (* The same target expression must elaborate separately in each branch. *)
  Definition defaultC := mkParam01 backC.
  Trocq Use defaultC.
  Goal (BasicTypes.product (B -> A) (C -> A)).
    split > [ intro h | intro h ].
    all: trocq to ltac2:(let t := Constr.type (Control.hyp @h) in exact $t) with.
    all: exact h.
  Qed.
End Transfer.
