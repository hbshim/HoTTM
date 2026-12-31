"""Generate independent order and variance tests for the native rule builder."""
import argparse
from itertools import product
import os
from pathlib import Path
import subprocess
import tempfile

import native_signatures

# Represent each direction by the data it contains. No implementation paths
# or graph traversal are shared with the OCaml weakening code.
DATA = {"0": set(), "1": {"f"}, "2a": {"f", "in"}, "2b": {"f", "out"},
        "3": {"f", "in", "out"}, "4": {"f", "in", "out", "section"}}
CLASSES = list(product(DATA, repeat=2))
ARROW = dict(zip(DATA, ("0", "1", "2b", "2a", "3", "4"), strict=True))
FORALL = dict(zip(DATA, ("0", "2a", "4", "2a", "4", "4"), strict=True))


def raised_lifts():
    # The input relation, the two lifted carriers and the result relation
    # need not live at the same level.
    yield "From Trocq Require Import Param_list."
    for m, n in CLASSES:
        cls = f"Param{m}{n}"
        yield (f"Definition lift_{m}{n}@{{i j h l k + | i < j, j < h, h < l, l < k +}} "
               f"(A B : Type@{{i}}) (r : {cls}.Rel@{{j}} A B) : "
               f"{cls}.Rel@{{k}} (List.List@{{h}} A) (List.List@{{l}} B) := list_rel{m}{n} A B r.")


def matrix():
    yield "From HoTTM.Infra Require Import TrocqBridge."
    yield "Section Order. Context {A B : Type}."
    for m, n in CLASSES:
        src = f"Param{m}{n}"
        yield f"Section Source. Context (r : {src}.Rel A B)."
        yield f"Definition reverse_{m}{n} : Param{n}{m}.Rel B A."
        yield "Proof. let w := trocq_converse constr:(r) in exact $w. Defined."
        yield f"Example reversed_{m}{n} a b : Param{n}{m}.R B A reverse_{m}{n} b a = {src}.R A B r a b := refl _."
        for p, q in CLASSES:
            dst = f"Param{p}{q}"
            name = f"weak_{m}{n}_{p}{q}"
            body = f"ltac2:(let w := trocq_weaken @{dst} constr:(r) in exact $w)"
            decl = f"Definition {name} : {dst}.Rel A B := {body}."
            if DATA[p] <= DATA[m] and DATA[q] <= DATA[n]:
                yield decl
                yield f"Example {name}_R : {dst}.R A B {name} = {src}.R A B r := refl _."
            else:
                yield "Fail " + decl
        yield "End Source."
    yield "End Order."
    for dep, need in (("false", ARROW), ("true", FORALL)):
        for m, n in CLASSES:
            cls = f"Param{m}{n}"
            dom = f"Param{need[n]}{need[m]}"
            yield "Section Function. Universes i j k. Constraint i < j, j < k."
            yield "Context {A A' : Type@{i}} (r : Param44.Rel@{i} A A')."
            if dep == "true":
                yield "Context (B : A → Type@{j}) (B' : A' → Type@{j})."
                yield f"Context (s : ∏ a a', {dom}.R A A' r a a' → {cls}.Rel@{{j}} (B a) (B' a'))."
                target = "(∏ a, B a) (∏ a', B' a')"
            else:
                yield f"Context (B B' : Type@{{j}}) (s : {cls}.Rel@{{j}} B B')."
                target = "(A → B) (A' → B')"
            name = f"fn_{dep}_{m}{n}"
            yield f"Definition {name} : {cls}.Rel@{{k}} {target}."
            yield (f"Proof. let w := trocq_function_rule {dep} @{cls} constr:(r) constr:(B) "
                   "constr:(B') constr:(s) in exact $w. Defined.")
            yield "End Function."
            yield f"Print Assumptions {name}."
    yield from raised_lifts()


def check_signatures(work, compile_one):
    rules = list(native_signatures.signatures(CLASSES, ARROW, FORALL))
    (work / "NativeSignatures.v").write_text("\n".join(native_signatures.source(rules)) + "\n")
    native_signatures.verify(compile_one("NativeSignatures.v"), rules)


def main():
    argparse.ArgumentParser(description=__doc__).parse_args()
    build = Path(os.environ.get("DUNE_BUILD_DIR", "_build-local")).resolve() / "default"
    prefix = Path(os.environ["TROCQ_PREFIX"]).resolve(strict=True)
    load = ["-boot", "-R", prefix / "Ltac2", "Ltac2", "-R", prefix / "Trocq", "Trocq",
            "-Q", build / "Foundation", "HoTTM.Foundation", "-Q", build / "Infra", "HoTTM.Infra"]
    with tempfile.TemporaryDirectory(prefix="trocq-native-") as tmp:
        def compile_one(name):
            return subprocess.run(["rocq", "c", "-noinit", "-q", *load, name],
                                  cwd=tmp, text=True, stdout=subprocess.PIPE, check=True).stdout

        check_signatures(Path(tmp), compile_one)
        path = Path(tmp) / "NativeRules.v"
        path.write_text("\n".join(matrix()) + "\n")
        output = compile_one(path.name)
        if output.count("Closed under the global context") != 18 or output.count("Axioms:") != 54:
            raise RuntimeError(output)
        subprocess.run(["rocq", "check", "-silent", *load, "-Q", tmp, "", "NativeRules", "NativeSignatures"],
                       cwd=tmp, check=True)
    print("Verified 400 weakenings, 896 rejections, 36 converses and 72 function rules.")


if __name__ == "__main__":
    main()
