"""Rocq 9.1.1 native readout. All compiler output stays in a disposable directory."""
from bisect import bisect_left
import hashlib
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
TESTS = ROOT / "Tests/Universes"
sys.path.insert(0, str(ROOT / "Tests/Integration"))
from native_paths import native_paths

FIELDS = ("levels", "constraints", "strict", "qualities", "template_qualities",
          "template_levels", "template_constraints", "interface", "body_only",
          "constraint_only", "unused", "type_entries", "body_entries")
ROOTS = ("HoTTM.", "HoTTMNamespaceTests.", "Trocq.")


def build_plugin(work, package, source):
    # Same native preprocessing and Findlib layout as Tests/Trocq/audit_contexts.py.
    plugin = work / package
    plugin.mkdir()
    shutil.copyfile(source, plugin / source.name)
    if source.suffix == ".mlg":
        subprocess.run(["rocq", "preprocess-mlg", source.name], cwd=plugin, check=True)
    (plugin / "META").write_text(f'package "plugin" (directory = "." plugin(native) = "{source.stem}.cmxs")\n')
    subprocess.run(["ocamlfind", "ocamlopt", "-rectypes", "-thread", "-shared", "-package",
                    "rocq-runtime.vernac,rocq-runtime.plugins.ltac2", "-o", source.stem + ".cmxs",
                    source.stem + ".ml"], cwd=plugin, check=True)


def locations(library, obj, content, info):
    # Some generators write positions within synthetic input. Keep a line only
    # when the corresponding identifier really is at that byte offset.
    newlines = [m.start() for m in re.finditer(b"\n", content)]
    with obj.with_suffix(".glob").open() as glob:
        for line in glob:
            if not line.startswith(("def ", "prf ", "rec ", "proj ", "scheme ", "ind ", "constr ")):
                continue
            tag, span, scope, leaf = line.split()
            name = ".".join([library, leaf] if scope == "<>" else [library, scope, leaf])
            start, end = map(int, span.split(":"))
            meta = {"glob_kind": tag}
            if content[start:end+1] == leaf.encode():
                meta["line"] = 1 + bisect_left(newlines, start)
            info[name] = meta


def source_owner(name, row, info):
    """Only link back to a field/block that has a matching declaration."""
    scope, _, leaf = name.rpartition(".")
    if leaf.endswith("_pred"):
        field = name.removesuffix("_pred")
        if info.get(field, {}).get("glob_kind") == "proj":
            return field
    if leaf == "pred" or row["kind"] == "constructor" or row.get("glob_kind") == "scheme":
        block = scope + "." + scope.rpartition(".")[2]
        if info.get(block, {}).get("glob_kind") in {"rec", "ind"}:
            return block


def inventory(build, prefix):
    """Find every compiled library. Generated constants need no .glob line."""
    # Check the staged template expansions too, even on a read-only build.
    with tempfile.TemporaryDirectory(prefix="hottm-transfer-inputs-") as tmp:
        generated = Path(tmp) / "generated"
        subprocess.run([sys.executable, "-B", ROOT / "tools/native-transfer.py", generated], check=True)
        for path in (generated / "Trocq").rglob("*.v"):
            if path.read_bytes() != (prefix / path.relative_to(generated)).read_bytes():
                raise ValueError(f"Stale native transfer input {path.name}. Run make all.")
    sources, info = {}, {}
    objects = set()
    for base in (build, prefix / "Trocq"):
        for obj in sorted(base.rglob("*.vo")):
            rel = obj.relative_to(base).with_suffix(".v")
            source = obj.with_suffix(".v")
            with obj.with_suffix(".glob").open() as glob:
                digest, header = glob.readline().strip(), glob.readline().strip()
            if not header.startswith(tuple("F" + p for p in ROOTS)) or header[1:] in sources:
                raise ValueError(f"Unexpected or duplicate library {header} in {rel}")
            content = source.read_bytes()
            # Rocq embeds the source MD5 in .glob. This is a freshness check.
            if digest != "DIGEST " + hashlib.md5(content, usedforsecurity=False).hexdigest():
                raise ValueError(f"Stale .glob for {rel}. Run make all.")
            if base != build:
                rel = Path("Infra/Transfer") / rel
                if (ROOT / (str(rel) + ".in")).is_file():
                    rel = Path(str(rel) + ".in")
            if (ROOT / rel).is_file() and rel.suffix == ".v" and (ROOT / rel).read_bytes() != content:
                raise ValueError(f"Source differs from build for {rel}. Run make all.")
            if rel.suffix == ".v" and (ROOT / rel).is_file():
                locations(header[1:], obj, content, info)
            sources[header[1:]] = rel.as_posix()
            objects.add(rel)
    required = set(ROOT.glob("*.v"))
    for folder in ("Foundation", "Mathematics", "Infra"):
        required.update((ROOT / folder).rglob("*.v"))
    required.update((ROOT / "Infra/Transfer").rglob("*.v.in"))
    missing = sorted(p.relative_to(ROOT).as_posix() for p in required
                     if not p.name.startswith(".#") and p.relative_to(ROOT) not in objects)
    if missing:
        raise ValueError(f"Missing compiled sources {missing}. Run make all.")
    return sources, info


def paths(build):
    return [*native_paths(), "-exclude-dir", "HIT", "-exclude-dir", "StructureNamespaces",
            "-R", build, "HoTTM",
            "-Q", build / "Tests/HIT", "HoTTM.HITTests",
            "-Q", build / "Tests/StructureNamespaces", "HoTTMNamespaceTests"]


def environment(work, roots):
    return dict(os.environ, HOTTM_COSTS=str(work / "costs.tsv"), HOTTM_COST_ROOTS=":".join(roots),
                OCAMLPATH=os.pathsep.join([str(work), os.environ["OCAMLPATH"]]), ROCQPATH="", COQPATH="")


def read_rows(path):
    rows = {}
    with path.open() as stream:
        for line in stream:
            tag, *fields = line.rstrip("\n").split("\t")
            if tag == "D":
                name, kind, *counts = fields
                if name in rows:
                    raise ValueError(f"Duplicate kernel name {name}")
                row = dict(zip(FIELDS, map(int, counts), strict=True))
                if sum(row[k] for k in ("interface", "body_only", "constraint_only", "unused")) != row["levels"]:
                    raise ValueError(f"Inconsistent parameter partition in {name}")
                if row["body_entries"] == -1:
                    row["body_entries"] = None
                if kind == "opaque":
                    # Some parameters invisible in the type can occur in the sealed proof.
                    for key in ("body_only", "constraint_only", "unused"):
                        row[key] = None
                row.update(kind=kind, edges=[])
                rows[name] = row
            elif tag == "E":
                side, head, uses, distinct, entries, exclusive = fields
                row["edges"].append(dict(side=side, head=sys.intern(head), uses=int(uses),
                                         distinct=int(distinct), entries=int(entries),
                                         exclusive=None if row["kind"] == "opaque" else int(exclusive)))
            else:
                raise ValueError(f"Unexpected audit row {tag}")
    if not rows:
        raise ValueError("No declarations inspected")
    for row in rows.values():
        row["edges"].sort(key=lambda e: (-e["entries"], e["head"], e["side"]))
    return rows


def scan(work, build, sources, info):
    # Like native_audit.py, require without importing short names or loading Corelib.
    probe = work / "Inspect.v"
    probe.write_text("".join(f"Require {name}.\n" for name in sorted(sources))
                     + 'Declare ML Module "hottm-costs.plugin".\nInspect Universe Costs.\n')
    subprocess.run(["rocq", "repl", "-q", "-noinit", "-batch",
                    *paths(build), "-l", probe], cwd=work, env=environment(work, ROOTS), check=True)
    rows = read_rows(work / "costs.tsv")
    for name, row in rows.items():
        library = name.rpartition(".")[0]
        while library and library not in sources:
            library = library.rpartition(".")[0]
        if not library:
            raise ValueError(f"No source library for {name}")
        row["library"] = library
        row.update(info.get(name, {}))
        if "line" not in row:
            owner = source_owner(name, row, info)
            if owner and "line" in info[owner]:
                row.update(source_owner=owner, owner_line=info[owner]["line"])
    for root in ROOTS:
        if not any(name.startswith(root) for name in rows):
            raise ValueError(f"No declarations for {root}")
    return rows
