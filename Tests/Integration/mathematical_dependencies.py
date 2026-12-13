"""Check source imports and the constants in compiled statements and proof terms."""

from collections import defaultdict
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
REFERENCES = {
    "vendor/trocq/examples/std/" + name + ".v"
    for name in ("Vector_tuple", "int_to_Zp", "square_and_cube_mod7", "flt3_step")
}
TECHNICAL = {
    "Ltac2.Ltac2", "Ltac2.Printf", "Ltac2.Unification", "elpi.elpi",
    "elpi.apps.derive", "elpi.apps.derive.param2", "elpi.apps.derive.projK",
}
REGISTRY = {"elpi.apps.derive.derive.param2.param_db", "elpi.apps.derive.derive.param2.store_param"}
# These regressions deliberately present Rocq's registered equality to its native tactics.
FOREIGN_CONTROLS = {
    "HoTTM.Tests.Integration.SyntheticRewrite.NativeReflexivity.native_reflexivity",
    "HoTTM.Tests.Integration.SyntheticRewrite.foreign_relation",
}


def vernacular(text):
    """Remove nested Rocq comments and quoted strings before reading commands."""
    depth = 0
    quoted = False
    start = 0
    parts = []
    for token in re.finditer(r'\(\*|\*\)|""|"', text):
        value = token.group()
        if depth:
            depth += (value == "(*") - (value == "*)")
        elif quoted:
            if value == '"':
                quoted = False
        elif value in ('(*', '"', '""'):
            parts.append(text[start:token.start()])
            parts.append(" ")
            depth = int(value == "(*")
            quoted = value == '"'
        if not depth and not quoted:
            start = token.end()
    parts.append(text[start:])
    return "".join(parts)


def source_imports():
    sources = [p for directory in ("Foundation", "Infra", "Mathematics", "Tests", "docs/examples", "vendor/trocq")
               for p in (ROOT / directory).rglob("*.v") if not p.is_symlink()]
    sources.extend(ROOT.glob("*.v"))
    local = {p.stem for p in sources}
    ident = r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*"
    require = re.compile(rf"\b(?:From\s+({ident})\s+)?Require\s+(?:(?:Import|Export)\s+)?"
                         rf"({ident}(?:\s+{ident})*)\s*\.(?!\w)")
    inventory = {}
    for p in sorted(sources):
        name = p.relative_to(ROOT).as_posix()
        if name in REFERENCES:
            continue
        external = set()
        for prefix, modules in require.findall(vernacular(p.read_text())):
            for m in modules.split():
                full = f"{prefix}.{m}" if prefix else m
                head = full.split(".")[0]
                if head in {"HoTTM", "Trocq", "Trocq_examples", "HoTTMNamespaceTests"}:
                    continue
                if head in local and head != "Stdlib":
                    continue
                external.add(full)
        if external:
            inventory[name] = external
    return inventory


def check_imports():
    inventory = source_imports()
    unexpected = [(path, module) for path, modules in inventory.items() for module in modules - TECHNICAL]
    if unexpected:
        raise ValueError(f"Unexpected external Require: {unexpected}")
    doc = (ROOT / "docs/external-dependencies.md").read_text()
    documented = {}
    for line in doc.splitlines():
        if line.startswith("| `") and ".v` |" in line:
            cells = line.split("|")
            documented[cells[1].strip().strip("`")] = set(re.findall(r"`([\w.]+)`", cells[2]))
    if inventory != documented:
        keys = set(inventory) | set(documented)
        differences = {k: sorted(inventory.get(k, ())) for k in keys if inventory.get(k) != documented.get(k)}
        raise ValueError(f"Update the external import inventory: {differences}")
    return inventory


def inspect_terms(libraries, loadpath, prefixes=("HoTTM.", "HoTTMNamespaceTests.", "Trocq.")):
    """Inspect the direct edges of every owned declaration, including opaque proofs."""
    with tempfile.TemporaryDirectory(prefix="hottm-dependencies-") as tmp:
        work = Path(tmp)
        plugin = work / "hottm-term-audit"
        plugin.mkdir()
        src = Path(__file__).with_name("mathematical_dependencies.mlg")
        shutil.copyfile(src, plugin / src.name)
        (plugin / "META").write_text('package "plugin" (directory = "." plugin(native) = "references.cmxs")\n')
        subprocess.run(["rocq", "preprocess-mlg", src.name], cwd=plugin, check=True)
        subprocess.run(["ocamlfind", "ocamlopt", "-rectypes", "-thread", "-shared", "-package",
                        "rocq-runtime.vernac", "-o", "references.cmxs", src.with_suffix(".ml").name],
                       cwd=plugin, check=True)
        report = Path(os.environ.get("HOTTM_TERM_REFERENCES", str(work / "references.tsv")))
        probe = work / "Inspect.v"
        probe.write_text("".join(f"Require {lib}.\n" for lib in sorted(set(libraries)))
                         + 'Declare ML Module "hottm-term-audit.plugin".\nInspect Term References.\n')
        env = {**os.environ, "HOTTM_TERM_REFERENCES": str(report), "HOTTM_TERM_ROOTS": ":".join(prefixes),
               "OCAMLPATH": os.pathsep.join([str(work), os.environ.get("OCAMLPATH", "")])}
        subprocess.run(["rocq", "repl", "-q", "-noinit", "-batch", *loadpath, "-l", probe], env=env, check=True)
        return [line.split("\t") for line in report.read_text().splitlines()]


def check_terms(rows):
    graph = defaultdict(set)
    foreign = defaultdict(set)
    metadata = set()
    for owner, kind, edges in rows:
        graph[owner].update(edges.split())
        if (kind == "type" and owner.rsplit(".", 1)[-1].startswith("param_")
                and "elpi.apps.derive.derive.param2.param_db" in edges.split()):
            metadata.add(owner)
    for owner, edges in graph.items():
        for ref in edges:
            if ref in graph and ref not in metadata and ref not in FOREIGN_CONTROLS:
                continue
            if owner in metadata and ref in REGISTRY:
                continue
            if owner in FOREIGN_CONTROLS and ref.startswith("Corelib.Init.Logic.eq"):
                continue
            foreign[owner].add(ref)
    if foreign:
        details = "\n".join(f"{owner}: {' '.join(sorted(refs))}" for owner, refs in sorted(foreign.items()))
        raise ValueError(f"External mathematical dependencies:\n{details}")
    print(f"Checked {len(graph)} kernel declarations, including {len(metadata)} Elpi registry entries.", flush=True)


if __name__ == "__main__":
    # The isolated backend compiles the vendored unit tests under Rocq's Top root.
    tests = ROOT / "vendor/trocq/tests"
    build = Path(os.environ["DUNE_BUILD_DIR"]) / "default"
    with (tests / "_CoqProject.std").open() as manifest:
        units = [line.strip() for line in manifest if line.strip().endswith(".v")]
    libraries = ["Top." + Path(unit).with_suffix("").as_posix().replace("/", ".") for unit in units]
    loadpath = ["-Q", build / "Foundation", "HoTTM.Foundation", "-Q", build / "Infra", "HoTTM.Infra",
                "-R", Path(os.environ["TROCQ_PREFIX"]) / "Trocq", "Trocq", "-R", tests, "Top",
                "-R", Path(os.environ["TROCQ_BUILD_ROCQPATH"]) / "elpi", "elpi"]
    check_terms(inspect_terms(libraries, loadpath, ("Top.", "HoTTM.", "Trocq.")))
    print(f"Inspected the mathematical dependencies of {len(libraries)} isolated Trocq test libraries.")
