"""Exercise both structure commands in a fresh interactive Rocq session."""

import os
from pathlib import Path
import subprocess


SESSION = """From HoTTM.Foundation Require Import Equality.
From HoTTM.Tests.Integration Require Import Predicates.
Example imported_computes (A : Type) (B : A → Type) (C : ∏ x, B x → Type)
    (x : A) (y : B x) : PredicateTests.b_pred A B C x y = C x y := refl _.
About PredicateTests.TwoFields.Pair.first.
Module ImportedTrees.
  Import PredicateTests.RecursiveFields.
  Print Structure Tree.
  Example imported_child :
    Tree.children (@Tree.literal {| A := One; children := λ _ ↦ leaf |}) One.pt = leaf := refl _.
  Example imported_copy (X : Type) (k : X → Tree) :
    copy (Tree.node X k) = Tree.node X (λ i ↦ copy (k i)) := refl _.
  Example imported_section (B X : Type) (k : X → Annotated.Annotated B) :
    Annotated.pred B X k = B := refl _.
End ImportedTrees.

Module Manual.
  Inductive Manual := { item : 1 }.
  Derive Predicates Manual.
  Fail Check Manual.literal {| item := One.pt |}.
  Derive Structure Predicates Manual.
  Back.
  Fail Check Manual.literal {| item := One.pt |}.
  Fail Check @Manual.literal {| item := One.pt; |}.
  Check Manual.item.
  Derive Structure Predicates Manual.
  Definition inside := Manual.literal {| item := One.pt |}.
End Manual.
Example manual_replay : Manual.literal {| item := One.pt |} = Manual.inside := refl _.
Example explicit_replay : @Manual.literal {| item := One.pt; |} = Manual.inside := refl _.

Prod Inductive Replay := replay item : 1; extra : 2.
Back.
Fail Import Replay.
Fail Check Replay.
Fail Check replay.
Fail Check Replay_rect.
Fail Check Replay.item.
Fail Check Replay.pred.
Fail Check Replay.literal {| item := One.pt |}.
Prod Inductive Replay := replay item : 2; extra : 1.
Example replay_computes (t : 2) : Replay.item_pred t = 1 := refl _.
Example replay_literal : Replay.item (Replay.literal {| extra := One.pt; item := Two.zero |}) = Two.zero := refl _.
Example replay_final (u : 1) : Replay.pred u = 2 := refl _.
Fail Check Replay.extra_pred.
Reset Replay.
Fail Import Replay.
Fail Check Replay.item_pred.
Fail Check replay_computes.

Module Scoped.
Section Parameters.
Context (A : Type).
Fail Prod Inductive Unowned := item : A.
Prod Inductive Scoped := pack item : A.
Back.
Fail Check Scoped.
Fail Check pack.
Fail Check item.
Fail Check pred.
Fail Prod Inductive Scoped := pack item : A; pred : A.
Fail Check item_pred.
Prod Inductive Scoped := pack item : A; extra : A.
End Parameters.
Example discharged_literal (A : Type) (x : A) :
  item (Scoped.literal {| item := x; extra := x |}) = x := refl _.
Example discharged_parameters (A : Type) (x : A) :
  @Scoped.literal A {| extra := x; item := x; |} = @pack A x x := refl _.
End Scoped.
Example scoped_computes (A : Type) (x : A) : Scoped.item (Scoped.pack A x x) = x := refl _.

Definition reserved_pred := 1.
Prod Inductive Retry := retry early : 2; reserved : 1; reserved_pred : 1.
Fail Import Retry.
Fail Check Retry.
Fail Check retry.
Fail Check Retry.early.
Fail Check Retry.early_pred.
Prod Inductive Retry := retry early : 2; reserved : 1.
Example retry_computes (t : 2) : Retry.early_pred t = reserved_pred := refl _.

Fail Prod Inductive PredCollision := pred : 1.
Fail Check PredCollision.pred.
Prod Inductive Branch := | branch_l (l : 1) | branch_r (r : 2).
Back.
Fail Check Branch.branch_r.pred.
Fail Print Structure Branch.branch_l.
Fail Check Branch.branch_r.literal {| r := Two.one |}.
Fail Prod Inductive Branch := | branch_l (l : 1) | branch_r (r : 2) (pred : 1).
Fail Import Branch.
Prod Inductive Branch := | branch_r (r : 2) | branch_l (l : 1).
Fail Derive Predicates Branch.
Example branch_replay : Branch.branch_r.literal {| r := Two.one |} = Branch.branch_r Two.one := refl _.
Reset Branch.
Fail Check Branch.branch_l.pred.
Fail Prod Inductive Chain := link test : Chain → One.
Fail Check Chain.test.
Prod Inductive Chain := link rest : option Chain.
Back.
Fail Print Structure Chain.
Fail Check Chain.literal {| rest := None |}.
Fail Check Chain.pred.
Prod Inductive Chain := | link (rest : Chain).
Example recursive_replay : Chain.pred = Chain := refl _.
Fail Check Chain.rest.
Fail Fixpoint spin (c : Chain) : Zero := spin c.
Fail Prod Inductive TooSmall : Set := | node (A : Type) (k : A → TooSmall).
Prod Inductive Modes {A : Type} [B : Type] (R : A → B → Type) :=
  make first : A; second : B; evidence : R first second.
Print Implicit Modes.make.
Print Implicit Modes.first_pred.
Print Implicit Modes.pred.
Print Implicit Modes.evidence.
Quit.
"""


def main():
    build = Path("_build-local/default")
    result = subprocess.run(
        ["rocq", "repl", "-q", "-noinit",
         "-Q", build / "Foundation", "HoTTM.Foundation",
         "-Q", build / "Infra", "HoTTM.Infra",
         "-Q", build / "Tests/Integration", "HoTTM.Tests.Integration"],
        input=SESSION, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        check=True)
    output = result.stdout
    report = Path(os.environ["TROCQ_REPORT_DIR"]) / "predicate-state.log"
    report.write_text(output)
    # The repl continues after the deliberate collision. Every other command,
    # including each Fail check for a withdrawn name, must succeed.
    expected = ("reserved_pred already exists", "expected exactly one constructor",
                'Non strictly positive occurrence of "Chain"', "is a primitive projection",
                "Recursive definition of spin is ill-formed", "Universe inconsistency",
                "Fields ( A; children )", "imported_child is defined",
                "imported_copy is defined", "imported_section is defined", "recursive_replay is defined", "branch_replay is defined",
                "imported_computes is defined", "retry_computes is defined",
                "Prod Inductive cannot open a module inside a section",
                "explicit_replay is defined", "discharged_parameters is defined",
                "discharged_literal is defined", "scoped_computes is defined")
    if (output.count("Argument B is implicit\nArgument A is implicit and maximally inserted") != 3
            or "Arguments A, B, R are implicit and maximally inserted" not in output
            or "replay_literal is defined" not in output
            or "manual_replay is defined" not in output
            or output.count("Error:") != 1 or "Anomaly" in output
            or any(message not in output for message in expected)
            or output.count("item_pred is defined\npred is defined\nModule Replay is defined") != 2
            or "early_pred is defined\npred is defined\nModule Retry is defined" not in output):
        raise ValueError(f"Predicate import, undo or rollback failed. See {report}")
    print(f"Verified compiled predicate imports, declaration feedback, undo and rollback. See {report}")


if __name__ == "__main__":
    main()
