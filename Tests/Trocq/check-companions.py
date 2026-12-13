"""Exercise Rocq's interactive undo and reload companions from newly compiled libraries."""

from pathlib import Path
import subprocess
import tempfile

from audit_contexts import HOTTM_LOAD_PATH, REPORTS, ROOT

IMPORTS = """From HoTTM.Infra Require Import TrocqBridge.
From HoTTM.Foundation Require Import Equivalence.
"""
UNDO = """Univalence Definition replay {A B : Type} (e : A ≃ B) : A = B.
Proof.
ua.
exact e.
Defined.
Back.
Fail Check replay.
Fail Check replay_equiv.
Definition replay {A B : Type} (e : A ≃ B) := ua e.
Definition replay_equiv {A B : Type} (e : A ≃ B) := e.
Definition moved {A B : Type} (e : A ≃ B) (x : A) : B.
Proof. trocq_path (replay e) in x as y. exact y. Defined.
Example undo_uses_path {A B : Type} (e : A ≃ B) (x : A) :
  moved e x = map (id_to_param (replay e)) x := refl _.
Check undo_uses_path.
Quit.
"""


def main():
    report = REPORTS / "trocq-companions.log"
    with tempfile.TemporaryDirectory(prefix="hottm-companions-") as tmp, report.open("w") as log:
        work = Path(tmp)
        result = subprocess.run(["rocq", "repl", "-q", "-noinit", *HOTTM_LOAD_PATH],
                                input=IMPORTS + UNDO, cwd=work, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, check=True)
        log.write(result.stdout)
        # rocq repl reports individual vernacular errors without exiting nonzero.
        if ("Error:" in result.stdout or "Anomaly" in result.stdout
                or result.stdout.count("was not found in the current environment") != 2
                or "undo_uses_path is defined" not in result.stdout):
            raise ValueError(f"Companion undo failed. See {report}")
        for witness in ("first", "second"):
            (work / "Producer.v").write_text(IMPORTS + f"""
Univalence Theorem selected {{A B : Type}} (first second : A ≃ B) : A = B.
Proof. ua. exact {witness}. Defined.
""")
            (work / "Consumer.v").write_text(IMPORTS + f"""
Require Producer.
Definition imported {{A B : Type}} (first second : A ≃ B) (x : A) : B.
Proof. trocq_path (Producer.selected first second) in x as y. exact y. Defined.
Example imported_body {{A B : Type}} (first second : A ≃ B) :
  Producer.selected_equiv first second = {witness} := refl _.
Example imported_computes {{A B : Type}} (first second : A ≃ B) (x : A) :
  imported first second x = Equiv.map {witness} x := refl _.
""")
            print(f"Recompiling Producer and Consumer with the {witness} equivalence.", file=log, flush=True)
            for source in ("Producer.v", "Consumer.v"):
                subprocess.run(["rocq", "compile", "-q", "-noinit", *HOTTM_LOAD_PATH, source],
                               cwd=work, stdout=log, stderr=subprocess.STDOUT, check=True)
            subprocess.run(["sh", "Tests/Trocq/check-kernel.sh", str(work), "Consumer"],
                           cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, check=True)
    print(f"Verified interactive undo and two compiled companion imports. Rocq output: {report}")


if __name__ == "__main__":
    main()
