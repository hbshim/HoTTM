"""Source-only native Trocq build for the isolated -boot check."""
from concurrent.futures import FIRST_COMPLETED, ThreadPoolExecutor, wait
from graphlib import TopologicalSorter
from pathlib import Path
import re
import runpy
import shutil

from native_clients import cases, derivation, inductive_clients, unit_clients
from native_editor import discovery
from native_signatures import check_clients

ROOT = Path(__file__).resolve().parents[2]
theory = runpy.run_path(str(ROOT / "tools/native-transfer.py"))
THEORY_MODULES = theory["MODULES"]


def integration_sources(work, run):
    """Keep original logical paths, including the two separate test theories."""
    for category, directory in (("Integration", "HoTTM/Tests/Integration"),
                                ("StructureNamespaces", "HoTTMNamespaceTests"),
                                ("HIT", "HoTTM/HITTests")):
        (work / directory).mkdir(parents=True, exist_ok=True)
        for src in sorted((ROOT / "Tests" / category).glob("*.v")):
            path = Path(directory) / src.name
            text = src.read_text()
            (work / path).write_text(text)
            yield path
    arithmetic = ROOT / "Tests/Integration/arithmetic-cases.py"
    path = Path("HoTTM/Tests/Integration/ArithmeticCases.v")
    (work / path).write_text(run("python3", "-B", arithmetic, capture=True))
    yield path
    yield from guide_sources(work, run)


def guide_sources(work, run):
    """Use the same extracts, terminology check and downstream guide client as Dune."""
    docs = ROOT / "docs"
    examples = docs / "examples"
    extract = ("python3", "-B", examples / "check_examples.py")
    run(*extract, docs / "HoTTM-manual.md", examples / "Manual.v")
    directory = Path("HoTTM/docs/examples")
    (work / directory).mkdir(parents=True, exist_ok=True)
    for name, src in (("Manual", None), ("ArithmeticGuide", "arithmetic.md"),
                      ("TrocqGuide", "trocq-tutorial.md"), ("ProdInductiveGuide", "ProdInductive.md"),
                      ("ProdInductiveClient", None)):
        path = directory / (name + ".v")
        text = (examples / path.name).read_text() if src is None else run(*extract, docs / src, capture=True)
        (work / path).write_text(text)
        yield path


def build(work, run, load, mathematics):
    theory["generate"](work, run)
    load = [*load, "-R", "Trocq", "Trocq"]
    modules = []

    def compile_one(path, *args):
        print(f"Compiling {path}", flush=True)
        output = run("rocq", "c", "-q", "-noinit", *load, *args, str(path), capture=True)
        modules.append(".".join(Path(path).with_suffix("").parts))
        return output

    def copy(name, dst):
        (work / dst).parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(ROOT / name, work / dst)
        return dst

    def compile_group(files):
        # rocq dep -sort follows imports into already verified stages.
        # Build only this group. All other imports must already have a .vo.
        deps = run("rocq", "dep", "-noinit", *load, *files, capture=True)
        names = set(map(Path, files))
        graph = {}
        for line in deps.splitlines():
            left, sep, right = line.partition(":")
            if not sep or not left.split() or not left.split()[0].endswith(".vo"):
                raise ValueError(f"Unexpected dependency line: {line}")
            path = Path(left.split()[0]).with_suffix(".v")
            graph[path] = {Path(dep).with_suffix(".v") for dep in right.split()
                           if dep.endswith(".vo")} & names
        if set(graph) != names:
            raise ValueError(f"Dependency inventory mismatch: {set(graph) ^ names}")
        order = TopologicalSorter(graph)
        order.prepare()
        pending = {}
        with ThreadPoolExecutor(max_workers=4) as pool:
            while order.is_active():
                for path in order.get_ready():
                    pending[pool.submit(compile_one, path)] = path
                done, _ = wait(pending, return_when=FIRST_COMPLETED)
                for task in done:
                    task.result()
                    order.done(pending.pop(task))

    for name in THEORY_MODULES:
        compile_one(f"Trocq/{name}.v", "-require-import", "HoTTM.Foundation.Notations",
                    "-require-import", "HoTTM.Infra.TrocqPointwise")
    compile_one(copy("Infra/TrocqBridge.v", "HoTTM/Infra/TrocqBridge.v"))
    for name in ("MapLifecycle", "FunextTest", "FunextCoverage", "NativeTransfers"):
        output = compile_one(copy(f"Tests/Trocq/{name}.v", f"Demo/{name}.v"))
        if "Corelib." in output or "elpi." in output.lower():
            raise ValueError(output)
    for path, text in cases():
        (work / path).parent.mkdir(parents=True, exist_ok=True)
        (work / path).write_text(text)
        output = compile_one(path)
        if path == "Demo/SortRules.v":
            check_sorts(output)
        if path.endswith("/FunextExhaustive.v"):
            runpy.run_path(str(ROOT / "Tests/Trocq/check-funext.py"))["verify"](output)
            for kind in ("arrow", "forall"):
                report = (work / f"high-{kind}.out").read_text()
                if set(re.findall(r"^(?:[\w.]+\.)?(ua[\w]*)\s*:", report, re.M)) != {"ua", "ua_counit"}:
                    raise ValueError(report)
    for path, source in unit_clients():
        (work / path).write_text(source)
        compile_one(path, "-require-import", "HoTTM.Foundation.Notations")
    for path, source in inductive_clients():
        (work / path).write_text(source)
        compile_one(path)
    matrix = compile_one(copy("Tests/Trocq/NativeAuxiliary.v.in", "Demo/NativeAuxiliary.v"))
    if matrix.count("Closed under the global context") != 13 or "Axioms:" in matrix:
        raise ValueError(matrix)
    univalence = runpy.run_path(str(ROOT / "Tests/Trocq/check-univalence.py"))
    names, coverage = univalence["coverage_source"]()
    (work / "Demo/UniverseCoverage.v").write_text(coverage)
    compile_one("Demo/UniverseCoverage.v")
    with (work / "univalence.log").open("w") as log:
        univalence["verify"](work, names, log)
    print(f"Verified terms and assumptions for {len(names)} universe and transfer cases.", flush=True)
    (work / "Demo/NativeDerivation.v").write_text(derivation())
    compile_one("Demo/NativeDerivation.v")
    compile_one(copy("Tests/Trocq/NativeTemplates.v.in", "Demo/NativeTemplates.v"))
    compile_one(copy("Tests/Trocq/NativeAbstraction.v.in", "Demo/NativeAbstraction.v"))
    (work / "Demo/GraphOwner.v").write_text(
        "From HoTTM.Infra Require Import TrocqBridge.\n"
        "Trocq Map Category.quiver as imported_graph.\n")
    compile_one("Demo/GraphOwner.v")
    (work / "Demo/GraphImport.v").write_text(
        "From HoTTM.Infra Require Import TrocqBridge.\n"
        "Require Demo.GraphOwner.\nFail Trocq Print Graph Category.quiver.\n"
        "Import Demo.GraphOwner.\nTrocq Print Graph Category.quiver.\n")
    compile_one("Demo/GraphImport.v")
    compile_one(copy("Tests/Trocq/NativeRuleOwner.v.in", "Demo/RuleOwner.v"))
    compile_one(copy("Tests/Trocq/NativeRuleImport.v.in", "Demo/RuleImport.v"))
    undo = run("rocq", "repl", "-q", "-noinit", *load, capture=True, stdin=UNDO)
    if "Error:" in undo or "Anomaly" in undo or not all(
            name + " is defined" in undo for name in ("replacement_computes", "after_undo")):
        raise ValueError(undo)
    runpy.run_path(str(ROOT / "Tests/Trocq/check-companions.py"))["check"](run, load)
    rules = runpy.run_path(str(ROOT / "Tests/Trocq/check-native-rules.py"))
    rules["check_signatures"](work / "Demo", lambda name: compile_one("Demo/" + name))
    matrix = rules["matrix"]
    (work / "Demo/NativeRules.v").write_text("\n".join(matrix()) + "\n")
    output = compile_one("Demo/NativeRules.v")
    if output.count("Closed under the global context") != 18 or output.count("Axioms:") != 54:
        raise ValueError(output)
    if mathematics:
        files = [ROOT / "Foundation.v", ROOT / "Infra/TrocqHITTranslation.v",
                 *sorted((ROOT / "Foundation").glob("*.v")),
                 *sorted((ROOT / "Mathematics").rglob("*.v"))]
        todo = []
        for path in files:
            rel = path.relative_to(ROOT)
            dst = Path("HoTTM") / rel
            if not (work / dst).exists():
                todo.append(copy(rel, dst))
        compile_group(todo)
        check_clients(work, compile_one)
        run("python3", "-B", ROOT / "Tests/Integration/check-foundation-chain.py", "--native-root", work)
        compile_one(copy("Tests/TrocqTest.v", "HoTTM/Tests/TrocqTest.v"))
        fixtures = list(integration_sources(work, run))
        load.extend(["-R", "HoTTMNamespaceTests", "HoTTMNamespaceTests"])
        compile_group(fixtures)
        runpy.run_path(str(ROOT / "Tests/Integration/check-predicate-state.py"))["check"](run, load)
        run("python3", "-B", ROOT / "Tests/HIT/audit.py", "--native-root", work)
    discovery(compile_one, work, mathematics)
    imports = "From HoTTM.Infra Require Import TrocqBridge.\n"
    if mathematics:
        imports += "From HoTTM Require Import Foundation.\n"
    (work / "Demo/Isolation.v").write_text(imports +
        "Fail Require Corelib.Init.Ltac.\nFail Require Corelib.Init.Logic.\n"
        "Fail Require Corelib.Init.Datatypes.\nFail Require elpi.elpi.\nPrint Libraries.\n")
    output = compile_one("Demo/Isolation.v")
    if "Corelib." in output or "elpi." in output.lower() or "Trocq.Trocq" not in output:
        raise ValueError(output)
    return load, modules

UNDO = """From HoTTM.Infra Require Import TrocqBridge.
Trocq Map Category.quiver as old_graph.
Back.
Fail Check old_graph.
Fail Trocq Print Graph Category.quiver.
Trocq Map Category.quiver as replacement.
Definition replay : Category → QuiverH.
Proof. let r := trocq_graph constr:(Category.quiver) in exact (Param40.map _ _ $r). Defined.
Example replacement_computes : replay = Category.quiver := refl _.
Definition rule := mkParam01 (λ _ : One ↦ Two.zero).
Trocq Use rule.
Back.
Goal Two.
Fail trocq to One.
Abort.
Definition other := mkParam01 (λ _ : One ↦ Two.one).
Trocq Use other.
Definition fresh : Two.
Proof. trocq to One. exact One.pt. Defined.
Example after_undo : fresh = Two.one := refl _.
Quit.
"""


def check_sorts(output):
    from native_clients import LEVELS
    from itertools import product
    reports = re.split(r"(?m)^(?:Axioms:|Closed under the global context)", output)[1:]
    if len(reports) != 36:
        raise ValueError(output)
    for (m, n), report in zip(product(LEVELS, repeat=2), reports, strict=True):
        expected = set()
        if {"2b", "3", "4"} & {m, n}:
            expected.add("ua")
        if "4" in (m, n):
            expected.add("ua_counit")
        observed = set(re.findall(r"(?m)^([\w.]+)\s*:", report))
        if observed != expected:
            raise ValueError(f"Unexpected assumptions in type_{m}{n}: {report}")
