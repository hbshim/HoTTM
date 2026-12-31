"""Exercise Rocq's interactive undo and reload companions from newly compiled libraries."""

import tempfile
from pathlib import Path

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


def check(run, load):
    # The REPL reports individual vernacular errors without exiting nonzero.
    output = run("rocq", "repl", "-q", "-noinit", *load, stdin=IMPORTS + UNDO, capture=True)
    if ("Error:" in output or "Anomaly" in output
            or output.count("was not found in the current environment") != 2
            or "undo_uses_path is defined" not in output):
        raise ValueError(f"Companion undo failed.\n{output}")
    with tempfile.TemporaryDirectory(prefix="hottm-companions-") as tmp:
        work = Path(tmp)
        flags = [*load, "-Q", work, ""]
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
            for source in ("Producer.v", "Consumer.v"):
                run("rocq", "compile", "-q", "-noinit", *flags, work / source)
            run("rocq", "check", "-silent", *flags, "Consumer")
    print("Verified interactive undo and two compiled companion imports.", flush=True)
