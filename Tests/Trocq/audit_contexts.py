"""Inspect compiled declarations in a separate Rocq process, after kernel checking."""

import csv
import gzip
import os
from pathlib import Path
import re
import shutil
import subprocess

ROOT = Path(__file__).resolve().parents[2]
BUILD = ROOT / "_build-local"
REPORTS = Path(os.environ.get("TROCQ_REPORT_DIR", BUILD))
HOTTM_LOAD_PATH = [
    "-Q", str(BUILD / "default/Foundation"), "HoTTM.Foundation",
    "-Q", str(BUILD / "default/Infra"), "HoTTM.Infra",
    "-Q", str(BUILD / "default/Tests/Trocq"), "HoTTM.Tests.Trocq",
]
OLD_CEILING = "Corelib.Init.Logic.Logic_lemmas.equality.u0"


def audit_contexts(work, library, names, *, above=(), sources=None, stock_template=None, imports="",
                   native_root=None, interop=None, instances=()):
    sources = sources or {}
    if not isinstance(above, dict):
        above = {name: {OLD_CEILING} for name in above}
    work = Path(work)
    plugin = work / "univ-audit"
    plugin.mkdir()
    shutil.copyfile(Path(__file__).with_name("audit") / "universe_context.mlg",
                    plugin / "universe_context.mlg")
    (plugin / "META").write_text('package "plugin" (directory = "."\n'
                                 'plugin(native) = "universe_context.cmxs")\n')
    subprocess.run(["rocq", "preprocess-mlg", "universe_context.mlg"], cwd=plugin, check=True)
    subprocess.run(["ocamlfind", "ocamlopt", "-rectypes", "-thread", "-shared", "-package",
                    "rocq-runtime.vernac", "-o", "universe_context.cmxs", "universe_context.ml"],
                   cwd=plugin, check=True)
    # Separate controls exercise an upper bound present only in a constraint,
    # a fixed sort appearing only in a transparent body, and the ceiling's origin.
    inspector = work / "InspectContexts.v"
    flags = HOTTM_LOAD_PATH
    output = REPORTS
    control = "Corelib.Init.Logic.eq_sym"
    ceiling = OLD_CEILING
    preamble = ""
    if native_root is not None:
        flags = ["-boot", "-noinit"]
        for root in ("Ltac2", "HoTTM", "Trocq", "Demo"):
            flags += ["-R", str(native_root / root), root]
        output = native_root
        control = "rigid_probe"
        ceiling = "InspectContexts.audit_limit"
        preamble = "Fail Require Corelib.Init.Logic.\n"
        if interop is not None:
            # The optional stock test has its own output and load paths.
            # Never add Corelib to any of the independence checks.
            corelib, output = interop
            flags += ["-R", str(corelib), "Corelib", "-Q", str(output), ""]
            preamble = "Require Corelib.Init.Datatypes Corelib.Init.Logic.\n"
    pairs = "\n".join(f"Inspect Distinct Instances {d} {h}." for d, h in instances)
    inspector.write_text(f"""{preamble}From Trocq Require Import Trocq Relnm.
{imports}
Require Import {library}.
Monomorphic Universe audit_limit.
Monomorphic Definition rigid_probe (X : Type@{{audit_limit}}) := X.
Polymorphic Definition upper_probe@{{i | i < audit_limit}} (A : Type@{{i}}) := A.
Polymorphic Definition body_probe@{{i | audit_limit < i}} : Type@{{i}} := Type@{{audit_limit}}.
Declare ML Module "univ-audit.plugin".
Inspect Universe Contexts.
{pairs}
""")
    report = output / f"{library}-contexts.tsv"
    manifest = work / "context-names"
    names = list(dict.fromkeys(names))
    controls = ["upper_probe", "body_probe", control]
    if stock_template:
        controls.append(stock_template + "_R")
    manifest.write_text("\n".join([*names, *sources, *controls]) + "\n")
    edges = work / "edges.tsv"
    env = dict(os.environ, OCAMLPATH=os.pathsep.join([str(work), os.getenv("OCAMLPATH", "")]),
               HOTTM_AUDIT_REPORT=str(report), HOTTM_AUDIT_NAMES=str(manifest), HOTTM_AUDIT_EDGES=str(edges))
    subprocess.run(["rocq", "compile", "-q", *flags, inspector.name],
                   cwd=work, env=env, check=True)
    with edges.open("rb") as src, gzip.open(output / f"{library}-constraints.tsv.gz", "wb") as dst:
        shutil.copyfileobj(src, dst)
    with report.open() as f:
        rows = {r["name"]: r for r in csv.DictReader(f, delimiter="\t")}
    limit = "InspectContexts.audit_limit"
    if (rows[control]["type-globals"] != ceiling
            or rows["upper_probe"]["fixed-constraints"] != f"v0<{limit}"
            or rows["upper_probe"]["type-globals"]
            or rows["body_probe"]["body-globals"] != limit):
        raise ValueError(f"Universe audit controls failed in {report}")
    for name in names:
        row = rows[name]
        bounds = row["fixed-constraints"].split(",") if row["fixed-constraints"] else []
        requested = above.get(name, set())
        # A permitted fixed level must occur strictly below an abstract level.
        found = {b.rsplit("<", 1)[0] for b in bounds if re.fullmatch(r".+<v\d+", b)}
        expected_bound = len(bounds) == len(found) and found == requested
        if (row["kind"] != "poly" or int(row["levels"]) == 0 or not expected_bound or row["type-globals"]
                or row["body-globals"] or row["template-defaults"] or row["body-kind"] not in {"transparent", "inductive"}):
            raise ValueError(f"Unexpected universe context for {name}: {row}")
    for source, expected in sources.items():
        row = rows[source]
        if (row["kind"], row["template-slots"]) != expected:
            raise ValueError(f"Unexpected source universe metadata: {row}")
    if stock_template:
        default = rows[stock_template]["template-defaults"]
        if not default or rows[stock_template + "_R"]["type-globals"] != default:
            raise ValueError(f"Stock template regression did not expose the expected default in {report}")
    print(f"Inspected {len(names)} compiled universe contexts in {report}")
