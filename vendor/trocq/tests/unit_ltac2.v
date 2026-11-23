From Trocq Require Import Trocq TrocqLtac2.
(* Importing the interface still permits ordinary Ltac1 scripts. *)
Goal True. let witness := constr:(I) in exact witness. Qed.

From Ltac2 Require Import Ltac2.
From Trocq Require Import TrocqLtac2 Trocq.

Set Universe Polymorphism.

Section Transfer.
  Context (A B C : Type) (backB : B -> A) (backC : C -> A).
  Definition defaultB := mkParam01 backB.
  Definition viaB := mkParam01 backB.
  Definition viaC := mkParam01 backC.
  Trocq Use defaultB.
  Trocq RelatedWith viaB viaB.
  Trocq RelatedWith viaC viaC.

  Local Set Default Proof Mode "Classic".
  Definition bare1 (b : B) : A. Proof. trocq. exact b. Defined.
  Definition to1 (b : B) : A. Proof. trocq to B. exact b. Defined.
  Definition with1 (c : C) : A. Proof. trocq with viaC viaB. exact c. Defined.
  Definition both1 (c : C) : A. Proof. trocq to C with viaC. exact c. Defined.

  Local Set Default Proof Mode "Ltac2".
  Definition bare2 (b : B) : A. Proof. trocq. exact b. Defined.
  Definition to2 (b : B) : A. Proof. trocq to B. exact b. Defined.
  Definition with2 (c : C) : A. Proof. trocq with viaC viaB. exact c. Defined.
  Definition both2 (c : C) : A. Proof. trocq to C with viaC. exact c. Defined.

  Example same_bare : eq bare1 bare2 := eq_refl.
  Example same_to : eq to1 to2 := eq_refl.
  Example same_with : eq with1 with2 := eq_refl.
  Example same_both : eq both1 both2 := eq_refl.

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
  Goal ((B -> A) * (C -> A))%type.
    split > [ intro h | intro h ].
    all: trocq to ltac2:(let t := Constr.type (Control.hyp @h) in exact $t) with.
    all: exact h.
  Qed.
End Transfer.
