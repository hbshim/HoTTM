"""Check STM undo, errors before elaboration, and the compiled client assumptions."""

import os
from pathlib import Path
import subprocess
import tempfile

from native_paths import native_paths


build = Path(os.environ["DUNE_BUILD_DIR"]) / "default"
rocq = ["rocq", "repl", "-q", "-noinit", *native_paths(),
        "-Q", build / "Foundation", "HoTTM.Foundation",
        "-Q", build / "Infra", "HoTTM.Infra",
        "-Q", build / "Tests/StructureNamespaces", "HoTTMNamespaceTests"]
imports = "From HoTTMNamespaceTests Require Import Branches BranchClient IndexWitness.\n"
session = imports + """
Prod Inductive Withdraw := | a x : Two; y : x = x | b (x : One).
Back.
Fail Import Withdraw.
Fail Print Structure Withdraw.a.
Fail Check Withdraw.b.pred.
Fail Check Withdraw.a.literal {| x := Two.one; y := refl _ |}.
Fail Prod Inductive Withdraw := | b (x : One) | a (pred : Two).
Fail Check Withdraw.b.Data.
Prod Inductive Withdraw := | b (x : One) | a x : Two; y : x = x.
Example after_undo : Withdraw.a.literal {| y := refl Two.one; x := Two.one |} =
  Withdraw.a Two.one (refl _) := refl _.
Print Structure Withdraw.a.
Reset Withdraw.
Fail Check Withdraw.a.inject.
Fail Check after_undo.
Print Prod Constructors.
Print Assumptions IndexWitness.unpack_pack.
Print Assumptions IndexWitness.detect.
Print Assumptions IndexWitness.two_witnesses.
Quit.
"""
result = subprocess.run(rocq, input=session, text=True, stdout=subprocess.PIPE,
                        stderr=subprocess.STDOUT, check=True).stdout
for expected in ("after_undo is defined", "Fields ( x; y )", "Constructor Reverse.D.any",
                 "Constructor Forward.D.zero", "ua_counit", "ua :"):
    if expected not in result:
        raise ValueError(f"Missing {expected!r}\n{result}")
if ("Anomaly" in result or "Error:" in result or "Constructor Withdraw." in result
        or result.count("Closed under the global context") != 2):
    raise ValueError(result)

# A syntax error can precede Fail. Run each through a fresh parser.
with tempfile.TemporaryDirectory() as directory:
    path = Path(directory) / "Malformed.v"
    for body in ("| a x : Two; | b", "| a x : Two;; y : One | b",
                 "| a x : Two; .", "| a (x : Two) |", "| a { x : Two; y : One } | b"):
        path.write_text(imports + "Prod Inductive Bad := " + body.rstrip(".") + ".\n")
        result = subprocess.run([*rocq, "-batch", "-l", path], text=True,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        if (result.returncode == 0 or "Anomaly" in result.stdout
                or "line 2" not in result.stdout or "Error:" not in result.stdout):
            raise ValueError(f"Unexpected diagnostic for {body}\n{result.stdout}")
print("Constructor imports, assumptions, rollback and malformed alternatives passed.")
