"""Exercise Prod Inductive in a fresh interactive Rocq session."""

import os
from pathlib import Path
import subprocess


SESSION = """From HoTTM.Foundation Require Import Equality.
From HoTTM.Tests.Integration Require Import Predicates.
Example imported_computes (A : Type) (B : A → Type) (C : ∏ x, B x → Type)
    (x : A) (y : B x) : PredicateTests.b_pred A B C x y = C x y := refl _.
About PredicateTests.TwoFields.Pair.first.

Prod Inductive Replay := replay { item : 1; extra : 2 }.
Back.
Fail Import Replay.
Fail Check Replay.
Fail Check replay.
Fail Check Replay_rect.
Fail Check Replay.item.
Fail Check Replay.pred.
Prod Inductive Replay := replay { item : 2; extra : 1 }.
Example replay_computes (t : 2) : Replay.item_pred t = 1 := refl _.
Example replay_final (u : 1) : Replay.pred u = 2 := refl _.
Fail Check Replay.extra_pred.
Reset Replay.
Fail Import Replay.
Fail Check Replay.item_pred.
Fail Check replay_computes.

Definition reserved_pred := 1.
Prod Inductive Retry := retry { early : 2; reserved : 1; reserved_pred : 1 }.
Fail Import Retry.
Fail Check Retry.
Fail Check retry.
Fail Check Retry.early.
Fail Check Retry.early_pred.
Prod Inductive Retry := retry { early : 2; reserved : 1 }.
Example retry_computes (t : 2) : Retry.early_pred t = reserved_pred := refl _.

Fail Prod Inductive PredCollision := { pred : 1 }.
Fail Check PredCollision.pred.
Fail Prod Inductive Branch := branch_l (l : 1) | branch_r (r : 2).
Fail Prod Inductive Chain := link (rest : Chain).
Quit.
"""


def main():
    build = Path("_build-local/default")
    result = subprocess.run(
        ["rocq", "repl", "-q", "-noinit",
         "-Q", build / "Foundation", "HoTTM.Foundation",
         "-Q", build / "Infra", "HoTTM.Infra",
         "-Q", build / "Infra/Core", "HoTTM.Infra",
         "-Q", build / "Tests/Integration", "HoTTM.Tests.Integration"],
        input=SESSION, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        check=True)
    output = result.stdout
    report = Path(os.environ["TROCQ_REPORT_DIR"]) / "predicate-state.log"
    report.write_text(output)
    # The repl continues after the deliberate collision. Every other command,
    # including each Fail check for a withdrawn name, must succeed.
    expected = ("reserved_pred already exists", "expected exactly one constructor",
                "recursive constructor fields are unsupported", "is a primitive projection",
                "imported_computes is defined", "retry_computes is defined")
    if (output.count("Error:") != 1 or "Anomaly" in output
            or any(message not in output for message in expected)
            or output.count("item_pred is defined\npred is defined\nModule Replay is defined") != 2
            or "early_pred is defined\npred is defined\nModule Retry is defined" not in output):
        raise ValueError(f"Predicate import, undo or rollback failed. See {report}")
    print(f"Verified compiled predicate imports, declaration feedback, undo and rollback. See {report}")


if __name__ == "__main__":
    main()
