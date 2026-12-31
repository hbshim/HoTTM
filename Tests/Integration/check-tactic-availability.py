"""Compile and replay the actual foundation under its logical names in an empty load path."""

import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

from native_paths import native_paths


ROOT = Path(__file__).resolve().parents[2]
TESTS = ROOT / "Tests/Integration"

CANCEL_GOAL = """Goal forall (A : Type) (x y z : A) (p : x = y) (q r : y = z)
  (h : q = r), (p · q)%_eq = (p · r)%_eq.
  intros A x y z p q r h.
"""
BASED_GOAL = """Goal forall (A : Type) (x y : A) (p : x = y)
  (P : ∏ z : A, x = z → Type) (b : P x (refl x)), P y p.
  intros A x y p P b. eq_elim? p.
"""
SIG_GOAL = """Goal forall (w : ∑ x : A, B x), w = w.
  intro w. sig_eq_elim. exact (refl _, refl _).
Qed.
"""
NO_SCHEMES = """From HoTTM.Infra.Tactics Require Import All.
Unset Elimination Schemes.
Inductive eq {A : Type} : forall (x y : A), Type := refl (x : A) : eq x x.
Goal forall (A : Type) (x y : A) (p : eq x y), eq x y.
  intros A x y p. eq_elim? p. Fail eq_elim p. exact p.
Qed.
"""


def insert(source, anchor, *, before="", after=""):
    if source.count(anchor) != 1:
        raise ValueError(f"Expected one declaration boundary for {anchor!r}")
    return source.replace(anchor, before + anchor + after)


def run(args, env, *, script=None, expect=()):
    result = subprocess.run(["rocq", *args], env=env, input=script, text=True,
                            stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    # The interactive toplevel continues after a failed sentence and exits zero.
    if (result.returncode or "Error:" in result.stdout or "Anomaly" in result.stdout
            or any(fragment not in result.stdout for fragment in expect)):
        raise AssertionError(f"{' '.join(map(str, args))}\n{result.stdout}")


def main():
    env = dict(os.environ, ROCQPATH="", COQPATH="")
    with tempfile.TemporaryDirectory(prefix="hottm-tactics-") as tmp:
        root = Path(tmp)
        infra, core, tests = (root / name for name in ("Infra", "Foundation", "Integration"))
        for directory in (infra, core, tests):
            directory.mkdir()
        paths = [*native_paths(), "-Q", infra, "HoTTM.Infra", "-Q", core, "HoTTM.Foundation",
                 "-Q", tests, "HoTTM.Tests.Integration"]
        flags = ["-q", "-noinit", *paths]

        def compile_source(src, directory, text=None):
            target = directory / src.name
            if text is None:
                shutil.copyfile(src, target)
            else:
                target.write_text(text)
            run(["c", *flags, target], env)
            return target

        def interactive(source, *, expect=()):
            run(["repl", *flags, "-topfile", source], env,
                script=source.read_text() + "\nQuit.\n", expect=expect)

        tactics = infra / "Tactics"
        tactics.mkdir()
        bootstrap = subprocess.check_output(
            [sys.executable, ROOT / "tools/live-build.py", "--print-bootstrap-sources"], text=True).splitlines()
        for path in bootstrap:
            if path.startswith("Infra/Tactics/"):
                compile_source(ROOT / path, tactics)
        fixture = compile_source(TESTS / "TacticAvailability.v", tests)
        interactive(fixture, expect=("Unavailable declaration: HoTTM.Foundation.Equality.eq.",
                                     "HoTTM.Tests.Integration.TacticAvailability.apA."))
        run(["repl", *flags], env, script="""From HoTTM.Infra.Tactics Require Import All.
Require HoTTM.Tests.Integration.TacticAvailability.
Ltac2 Eval let _ := TacticEnv.term
  [@HoTTM; @Tests; @Integration; @TacticAvailability; @Outer; @Inner; @local_type] in ().
Definition replayed := Prop.
Ltac2 Eval let _ := TacticEnv.term [@Top; @replayed] in ().
Reset replayed.
Ltac2 Eval Control.assert_true (Option.is_none (Env.get [@Top; @replayed])).
Definition replayed := Set.
Ltac2 Eval let t := TacticEnv.term [@Top; @replayed] in
  Control.assert_true (Constr.equal (eval cbv in $t) constr:(Set)).
Quit.
""")
        run(["check", "-silent", *paths, "HoTTM.Tests.Integration.TacticAvailability"], env)
        run(["repl", *flags, "-top", "HoTTM.Foundation.Equality"], env, script=NO_SCHEMES,
            expect=("No equality eliminator is available for p.",
                    "Unavailable declaration: HoTTM.Foundation.Equality.eq_rect."))

        source = ROOT / "Foundation"
        for name in ("Notations.v", "BasicTypes.v"):
            compile_source(source / name, core)
        compile_source(ROOT / "Infra" / "RocqNumberBridge.v", infra)

        # Exercise cancel_concat on identical goals on either side of the production ap.
        # The mixed survey runs while eq_rect exists and eq_dom_rect is still absent.
        equality = source / "Equality.v"
        contents = insert(equality.read_text(), "Definition eq_dom_rect",
                          before=BASED_GOAL + "  Fail eq_elim p. revert b. revert P.\n"
                                 "  eq_elim p. exact (fun x P b => b).\nQed.\n")
        contents = insert(contents, "Register eq_dom_rect as trocq.paths_ind.",
                          after="\n" + BASED_GOAL + "  eq_elim p. exact b.\nQed.\n")
        contents = insert(contents, "Definition ap@{", before=CANCEL_GOAL + "  Fail cancel_concat.\nAbort.\n")
        contents = insert(contents, "Register ap as trocq.ap.",
                          after="\n" + CANCEL_GOAL + "  cancel_concat. exact h.\nQed.\n")
        interactive(compile_source(equality, core, contents),
                    expect=("Unavailable declaration: HoTTM.Foundation.Equality.ap.",
                            "Unavailable declaration: HoTTM.Foundation.Equality.eq_dom_rect.",
                            "No applicable equality eliminator for p. Tried eq_rect.",
                            "Using eq_rect.", "Using eq_dom_rect."))

        # Replay the same foundational prefix as the live backend between our two probes.
        start = bootstrap.index("Foundation/Equality.v") + 1
        end = bootstrap.index("Foundation/Equivalence.v")
        for path in bootstrap[start:end]:
            compile_source(ROOT / path, root / Path(path).parent)
        equivalence = source / "Equivalence.v"
        compile_source(equivalence, core,
                       insert(equivalence.read_text(), "End SigmaIdentity.", before=SIG_GOAL))
        compile_source(TESTS / "ForeignSorts.v", tests)
        compile_source(TESTS / "EqualityElimination.v", tests)
        run(["check", "-silent", *paths, "HoTTM.Tests.Integration.EqualityElimination"], env)
    print("Verified foundation-free import, exact lookup, section discharge, and incremental "
          "use of the real Equality.ap in rocq c and rocq repl. Kernel checks passed.")


if __name__ == "__main__":
    main()
