"""Check source imports and the constants in compiled statements and proof terms."""

import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile


ROOT = Path(__file__).resolve().parents[2]
TECHNICAL = {"Ltac2.Ltac2", "Ltac2.Printf", "Ltac2.Unification"}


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
    sources = [p for directory in ("Foundation", "Infra", "Mathematics", "Tests", "docs/examples")
               for p in (ROOT / directory).rglob("*.v") if not p.is_symlink()]
    sources.extend(ROOT.glob("*.v"))
    local = {p.stem for p in sources}
    ident = r"[A-Za-z_][\w']*(?:\.[A-Za-z_][\w']*)*"
    require = re.compile(rf"\b(?:From\s+({ident})\s+)?Require\s+(?:(?:Import|Export)\s+)?"
                         rf"({ident}(?:\s+{ident})*)\s*\.(?!\w)")
    inventory = {}
    for p in sorted(sources):
        name = p.relative_to(ROOT).as_posix()
        external = set()
        commands = re.sub(r"\bFail\s+Require\s+[^.\s]+(?:\.[^.\s]+)*\.", "", vernacular(p.read_text()))
        for prefix, modules in require.findall(commands):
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
