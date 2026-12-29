"""Optional Corelib interoperability. Never run this inside the independence gate.

Keep the native library closed. Only the separate client is given the stock
datatype library. Reuse the comparison fixture and its declaration inventory.
"""
import argparse
from itertools import product
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile

from audit_contexts import OLD_CEILING, audit_contexts
from native_clients import HERE, LEVELS, checks

STOCK = runpy.run_path(str(HERE / "check-inductives.py"))
PAIRS = {"product_twice": "prod_rel44", "list_twice": "list_rel44",
         "box_twice": "Box_rel44", "tree_twice": "Tree_rel44",
         "pair_witness_twice": "pair_R", "box_witness_twice": "box_R",
         "template_twice": "RawTemplate_rel44", "template_cons_twice": "raw_R"}


def fixture():
    source = (STOCK["TESTS"] / "polymorphic.v").read_text()
    # Keep supplied relations and clients. The separate raw Elpi template
    # diagnostic still belongs to the comparison suite.
    first = source[:source.index("(* Direct stock translation")]
    uses = source[source.index("Section Independent."):source.index("(* Inspect the universe instances")]
    transfer = source[source.index("(* Force translation"):source.index('Elpi Query derive lp:{{ coq.locate "tree_transfer"')]
    first = first.replace("From Trocq Require Import Trocq Relnm.",
                          "From HoTTM.Infra Require Import TrocqBridge.\n"
                          "Require Corelib.Init.Datatypes Corelib.Init.Logic.")
    first = re.sub(r'Elpi derive.param2.register [^\n]+\n', '', first)
    first = first.replace('#[prefix="Bool_", only(trocq_poly)] Elpi derive Corelib.Init.Datatypes.bool.',
                          'Trocq Derive Corelib.Init.Datatypes.bool as Bool.')
    first = first.replace('#[prefix="Empty_", only(trocq_poly)] Elpi derive Corelib.Init.Logic.False.',
                          'Trocq Derive Corelib.Init.Logic.False as Empty using EmptyR.')
    for name in ("prod", "sum", "list", "option"):
        first = first.replace(f'#[only(trocq_poly)] Elpi derive Corelib.Init.Datatypes.{name}.',
                              f'Trocq Derive Corelib.Init.Datatypes.{name} using {name}_R.')
    first = first.replace('#[only(trocq_poly)] Elpi derive ', 'Trocq Derive ')
    out = [first, uses, transfer, "Trocq Audit tree_transfer Tree_rel44."]
    for prefix in (*STOCK["DATATYPES"], *STOCK["CLOSED_TYPES"]):
        name = {"Bool": "bool", "Empty": "False"}.get(prefix, prefix)
        head = "Corelib.Init.Datatypes." + name if name[0].islower() else name
        if name == "False":
            head = "Corelib.Init.Logic.False"
        out.extend(checks(head, prefix))
        relation = "EmptyR" if name == "False" else name + "_R"
        out.append(f"Trocq Check Binary {head} {relation}.")
    for name in ("pair", "cons", "inl", "Some", "None"):
        out.append(f"Trocq Check Binary Corelib.Init.Datatypes.{name} {name}_R.")
    for name in ("box", "branch", "raw"):
        out.append(f"Trocq Check Binary {name} {name}_R.")
    names = STOCK["RULES"] + STOCK["BINARY"] + STOCK["USES"] + STOCK["EXAMPLES"]
    if set(PAIRS) != set(STOCK["USES"]):
        raise ValueError("Update the instance checks for the stock clients")
    for i, name in enumerate(names):
        out.append(f'Redirect "{i}-type" About {name}.')
        out.append(f'Redirect "{i}-axioms" Print Assumptions {name}.')
    return "\n".join(out) + "\n", names


def verify(native, directory):
    corelib = Path(subprocess.check_output(["rocq", "c", "-where"], text=True).strip()) / "theories"
    runtime = [str(Path(subprocess.check_output(["ocamlfind", "query", p], text=True).strip()).parent)
               for p in ("rocq-runtime", "zarith")]
    os.environ.update(COQPATH="", ROCQPATH="",
                      OCAMLPATH=os.pathsep.join([str(native / "_build/install/default/lib"), *runtime]))
    load = ["-boot", "-R", str(corelib), "Corelib"]
    for root in ("Ltac2", "HoTTM", "Trocq"):
        load.extend(["-R", str(native / root), root])
    # Keep the two original Corelib equality controls in the only client
    # that deliberately maps the stock theories.
    control = directory / "StockRewrite.v"
    control.write_text("""From HoTTM.Infra Require Import TrocqBridge.
Require Corelib.Init.Logic.
Section Clauses.
  Context {A : Type} (a b : A).
  Example foreign_relation (P : A → Type) (p : Corelib.Init.Logic.eq a b) (h : P a) : P b.
  Proof. rewrite <- p. exact h. Defined.
End Clauses.
Module NativeReflexivity.
  Example native_reflexivity (A : Type) (a : A) : @Corelib.Init.Logic.eq A a a.
  Proof. Fail refl. Fail refl a. reflexivity. Qed.
End NativeReflexivity.
""")
    subprocess.run(["rocq", "c", "-q", "-noinit", *load, control.name], cwd=directory, check=True)
    subprocess.run(["rocq", "check", "-silent", *load, "-Q", ".", "", "StockRewrite"],
                   cwd=directory, check=True)
    source, names = fixture()
    library = "PolymorphicInductives"
    (directory / f"{library}.v").write_text(source)
    subprocess.run(["rocq", "c", "-q", "-noinit", "-output-directory", ".", *load, f"{library}.v"],
                   cwd=directory, check=True)
    for i, name in enumerate(names):
        about = (directory / f"{i}-type.out").read_text()
        axioms = (directory / f"{i}-axioms.out").read_text()
        if f"{name} is universe polymorphic" not in about or "Closed under the global context" not in axioms:
            raise ValueError(about + axioms)
    subprocess.run(["rocq", "check", "-silent", *load, "-Q", ".", "", library], cwd=directory, check=True)
    rules = [f"{n}_rel{m}{k}" for n in (*STOCK["DATATYPES"], *STOCK["CLOSED_TYPES"])
             for m, k in product(LEVELS, repeat=2)]
    inspected = [*rules, *STOCK["BINARY"], *STOCK["USES"], *STOCK["EXAMPLES"],
                 "TemplatePair_rel44", "Param44_Bool", "Param2a0_nat", "EmptyR", "Vector.Param44"]
    above = {name: {OLD_CEILING} for name in PAIRS}
    for name in ("template_twice", "template_cons_twice"):
        above[name].add(library + ".RawTemplate.u0")
    sources = {"Box": ("poly", ""), "Tree": ("poly", ""), "Corelib.Init.Datatypes.list": ("mono", "v0"),
               "RawTemplate": ("mono", "v0"), "TemplatePair": ("mono", "v0,v1"),
               "Mixed": ("mono", "v0,-"), "nat_R": ("poly", ""), "bool_R": ("poly", "")}
    with tempfile.TemporaryDirectory(prefix="interop-audit-") as inspector:
        audit_contexts(inspector, library, inspected, above=above, sources=sources, native_root=native,
                       interop=(corelib, directory), instances=PAIRS.items())
    print("Verified 360 native lifts on the stock fixture and eight independent pairs of instances.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", type=Path, required=True, help="source-only build retained with --keep")
    args = parser.parse_args()
    with tempfile.TemporaryDirectory(prefix="stock-interop-") as work:
        verify(args.native.resolve(strict=True), Path(work))
