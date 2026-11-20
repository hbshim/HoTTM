"""Compare the stock registry with the full, kernel-checked Trocq derivation."""

import os
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BUILD = ROOT / "_build-local"
TESTS = ROOT / "vendor/trocq/tests/inductives"
LOAD = ["-Q", str(BUILD / "default/Foundation/Core"), "HoTTM.Foundation"]
DATATYPES = ("prod", "list", "option", "sum", "Box", "Tree")
RULES = [f"{name}_rel44" for name in DATATYPES]
BINARY = ["prod_R", "pair_R", "list_R", "nil_R", "cons_R", "Box_R", "box_R", "Tree_R", "leaf_R", "branch_R"]
USES = ["product_twice", "list_twice", "box_twice", "tree_twice", "pair_witness_twice", "box_witness_twice"]


def compile_file(directory, name, source):
    path = directory / f"{name}.v"
    path.write_text(source)
    return subprocess.run(["rocq", "compile", "-q", *LOAD, path.name], cwd=directory,
                          stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)


def check_registrations(directory, log):
    fixture = (TESTS / "registered_product.v").read_text()
    shared = compile_file(directory, "registered_product", fixture)
    if shared.returncode:
        raise RuntimeError(shared.stdout)
    version = os.environ.get("TROCQ_ROCQ_ELPI_VERSION", "3.4.0")
    probes = []
    for head, target in (("prod", "prod_R"), ("pair", "pair_R")):
        probe = (f'Require Import registered_product.\n'
                 f'Elpi derive.param2.register "{head}" "{target}".\n'
                 f'Elpi check_binary_registration "{head}" "{target}".\n')
        probes.append((head, target, probe))
    probes.append(("Wrapped", "prod_R", (TESTS / "derive_registered_product.v").read_text()))
    for head, target, probe in probes:
        for local in (False, True):
            imports = "From Trocq Require Import Relnm.\n" if local else ""
            name = ("Local" if local else "Stock") + head
            run = compile_file(directory, name, imports + probe)
            log.write(f"{name}, Rocq-Elpi {version}\n{run.stdout}")
            if not local and version == "3.4.0":
                diagnostic = f"Universe polymorphic gref {target} used with the 'global' term constructor"
                if run.returncode and diagnostic in run.stdout:
                    continue
            elif run.returncode == 0:
                continue
            raise RuntimeError(f"Unexpected {name} result with Rocq-Elpi {version}")


def main():
    output = BUILD / "trocq-inductives.log"
    with tempfile.TemporaryDirectory(prefix="hottm-derive-test-") as tmp, output.open("w") as log:
        directory = Path(tmp)
        check_registrations(directory, log)
        fixture = (TESTS / "polymorphic.v").read_text() + "\nSet Printing Universes.\n"
        for index, name in enumerate(RULES + BINARY + USES + ["tree_transfer"]):
            fixture += f'Redirect "{index}-type" About {name}.\n'
            fixture += f'Redirect "{index}-axioms" Print Assumptions {name}.\n'
        run = compile_file(directory, "PolymorphicInductives", fixture)
        log.write(run.stdout)
        if run.returncode:
            raise RuntimeError(f"Polymorphic inductive test failed. See {output}")
        for index, name in enumerate(RULES + BINARY + USES + ["tree_transfer"]):
            about = (directory / f"{index}-type.out").read_text()
            axioms = (directory / f"{index}-axioms.out").read_text()
            log.write(about + axioms)
            if f"{name} is universe polymorphic" not in about or "Closed under the global context" not in axioms:
                raise RuntimeError(f"Unexpected universes or assumptions for {name}")
            # The negative control in Independent deliberately puts i above eq_sym.
            if name not in USES and re.search(r"(?:[\w.]+\.\w+\s*(?:<|=)|(?:<[:=]?|=)\s*[\w.]+\.\w+)", about):
                raise RuntimeError(f"Global universe constraint on {name}")
        project = (TESTS.parent / "_CoqProject.std").read_text().splitlines()
        upstream = ["Top." + ".".join(Path(line).with_suffix("").parts)
                    for line in project if line.startswith("inductives/") and line.endswith(".v")]
        log.flush()
        subprocess.run(["sh", "Infra/Trocq/check-kernel.sh", tmp, "-R", str(TESTS.parent), "Top",
                        "PolymorphicInductives", *upstream],
                       cwd=ROOT, stdout=log, stderr=subprocess.STDOUT, check=True)
    print(f"Verified both registries, 36 classes each for {', '.join(DATATYPES)}, "
          f"and {len(USES)} independent pairs of instances. Rocq output: {output}")


if __name__ == "__main__":
    main()
