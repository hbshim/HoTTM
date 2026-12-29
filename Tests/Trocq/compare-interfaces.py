"""Cross-check generated rules without loading both implementations in one process.

Run from the historical shell with its bridge and graph translator built.
The native side can be a retained source-only mathematics check or a
separate cache populated by the native Makefile.
"""
import argparse
from itertools import product
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile


CLIENT = """From HoTTM.Infra Require Import TrocqHITTranslation.
Set Universe Polymorphism.
Definition go (A B : Type) (r : Param44.Rel A B)
    (H : ∏ (x y : A), x = y → x = y) : ∏ (x y : B), x = y → x = y.
Proof. trocq_relation r in H as moved. exact moved. Defined.
Definition pull (A B : Type) (e : A ≃ B) (y : B) : A.
Proof. trocq_path (ua e). exact y. Defined.
Fail Example pull_reduces (A B : Type) (e : A ≃ B) : pull A B e = Equiv.inverse e := refl _.
Definition realized (A B : Type) (e : A ≃ B) (y : B) : A.
Proof. trocq_path (ua e) using e. exact y. Defined.
Example realized_reduces (A B : Type) (e : A ≃ B) : realized A B e = Equiv.inverse e := refl _.
Higher Inductive Edge := | l : Edge | r : Edge; seam : l = r.
From Trocq Require Import Hierarchy Param_arrow Param_forall Param_Type.
Set Printing Universes.
Set Printing Width 10000.
Set Printing All.
"""

LEVELS = ("0", "1", "2a", "2b", "3", "4")
RULES = []
for a, b in product(LEVELS, repeat=2):
    ext = "_ext" if {a, b} & {"2b", "3", "4"} else ""
    RULES.extend(f"Param{a}{b}{suffix}" for suffix in ("_sym", "_arrow" + ext, "_forall" + ext, "_Type44"))
EXAMPLES = ["go", "pull", "realized", "Edge_rect_beta_seam", "Edge_rec_beta_seam"]
PROBE = CLIENT + "".join(f"About {name}.\nPrint Assumptions {name}.\n" for name in EXAMPLES + RULES)
LIFTS = runpy.run_path(str(Path(__file__).with_name("check-native-rules.py")))["raised_lifts"]


def compile_probe(directory, flags, env, name, source):
    (directory / name).write_text(source)
    result = subprocess.run(["rocq", "c", "-q", "-noinit", *flags, name], cwd=directory,
                            env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    if result.returncode:
        raise RuntimeError(result.stdout)
    return result.stdout


def contracts(output):
    # Keep every supplied universe and constraint, including levels absent
    # from the printed type. Do not allow Rocq to add levels with a '+'.
    declarations = re.findall(r"(?m)^(Param\w+)@\{([^}]+)\} : (.*)\n\(\* [^|]+\|= ([^*]*)\*\)", output)
    if [row[0] for row in declarations] != RULES:
        raise ValueError("Missing or unrecognized generated signatures")
    result = [CLIENT]
    for name, levels, typ, constraints in declarations:
        bounds = ", ".join(s.strip() for s in constraints.strip().splitlines())
        result.append(f"Definition check_{name}@{{{levels} | {bounds}}} : {typ} := @{name}.")
    return "\n".join(result) + "\n", [len(row[1].split()) for row in declarations]


def metadata(output):
    # Exclude source positions and the historical solver trace. Require
    # exact client signatures, assumptions, implicit arguments and opacity.
    before, rules = output.split("Param00_sym@{", 1)
    result = [line for line in before.splitlines()
              if not line.startswith(("[solve]", "Declared in "))]
    if any(f"{name} is transparent" not in result for name in EXAMPLES):
        raise ValueError("Missing client signatures")
    if rules.count("Closed under the global context") != len(RULES) or "Axioms:" in rules:
        raise ValueError("Unexpected assumptions of a generated rule")
    selected = [line for line in rules.splitlines()
                if line.startswith(("Arguments ", "Expands to:")) or " is " in line]
    if any(f"{name} is transparent" not in selected for name in RULES):
        raise ValueError("Missing transparent generated rules")
    return result + selected


def paths(root):
    return ["-Q", root / "Foundation", "HoTTM.Foundation", "-Q", root / "Infra", "HoTTM.Infra"]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    choice = parser.add_mutually_exclusive_group(required=True)
    choice.add_argument("--native", type=Path, help="retained native mathematics directory")
    choice.add_argument("--build-root", type=Path, help="native HOTTM_BUILD_ROOT")
    options = parser.parse_args()
    baseline = Path(os.environ["DUNE_BUILD_DIR"]).resolve() / "default"
    if options.native:
        prefix = options.native.resolve()
        build = prefix / "_build"
        modules = prefix / "HoTTM"
    else:
        prefix = options.build_root.resolve() / ".trocq-dev"
        build = options.build_root.resolve() / "_build-local"
        modules = build / "default"
    runtime = {str(Path(subprocess.check_output(["ocamlfind", "query", p], text=True).strip()).parent)
               for p in ("rocq-runtime", "zarith")}
    flags = ["-boot", "-R", prefix / "Ltac2", "Ltac2", "-R", prefix / "Trocq", "Trocq", *paths(modules)]
    with tempfile.TemporaryDirectory(prefix="interface-pair-") as tmp:
        root = Path(tmp)
        left, right, empty = root / "baseline", root / "native", root / "empty"
        for d in left, right, empty:
            d.mkdir()
        env = dict(os.environ, ROCQPATH="", COQPATH="", ROCQLIB=str(empty),
                   OCAMLPATH=os.pathsep.join([str(build / "install/default/lib"), *sorted(runtime)]))
        installations = [(left, paths(baseline), os.environ), (right, flags, env)]
        outputs = [compile_probe(*entry, "Parity.v", PROBE) for entry in installations]
        if metadata(outputs[0]) != metadata(outputs[1]):
            raise ValueError("The two interfaces differ in client signatures or declaration metadata")
        (old, arity), (new, current) = map(contracts, outputs)
        for entry in installations:
            compile_probe(*entry, "OldInterfaces.v", old)
            compile_probe(*entry, "NewInterfaces.v", new)
            compile_probe(*entry, "Lifts.v", "From HoTTM.Infra Require Import TrocqBridge.\n" +
                          "\n".join(LIFTS()) + "\n")
        changed = [name for name, a, b in zip(RULES, arity, current, strict=True) if a != b]
        print(f"Both backends checked both sets of {len(RULES)} closed rule signatures.")
        print(f"Matched {len(EXAMPLES)} client interfaces, assumptions and transparency.")
        print("Both backends checked 36 list lifts at five strictly ordered levels.")
        print(f"Universe instance lengths differ on {len(changed)} rules. Positional instances need review.")
        for name, a, b in zip(RULES, arity, current, strict=True):
            if a != b:
                print(f"{name}  {a} -> {b}")


if __name__ == "__main__":
    main()
