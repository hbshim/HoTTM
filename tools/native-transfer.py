"""Materialize the native Trocq theory in a new build directory.

Only the OCaml class generator and the checked Gallina sources in
Infra/Transfer participate. No legacy plugin, database or build products.
"""
import argparse
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[1]
THEORY = ROOT / "Infra/Transfer"
# Compile in this order after the prefix through Equivalence.
MODULES = ("HoTTNotations", "Stdlib", "Hierarchy", "Common", "TypeWitness", "Param_lemmas",
           "RelPaths", "Param_arrow", "Param_forall", "Param_Type", "Param_Prop", "Param",
           "generic/Param_paths", "generic/Param_prod", "generic/Param_sigma",
           "generic/Param_trans", "TrocqLtac2", "Relnm", "generic/Param_Empty",
           "generic/Param_bool", "generic/Param_nat", "generic/Param_sum",
           "generic/Param_option", "generic/Param_list", "Param_native",
           "generic/Param_vector", "Trocq")
BLOCKS = {
    "Hierarchy": ("hierarchy", "identities"),
    "Param": ("dispatch",),
    **{"Param_" + kind: (kind,) for kind in ("arrow", "forall", "Type", "Prop")},
}
MARKER = re.compile(r"^\(\* Generate (\w+) \*\)$", re.MULTILINE)


def inputs():
    paths = {name + (".v.in" if name in BLOCKS else ".v") for name in MODULES}
    found = {p.relative_to(THEORY).as_posix() for p in THEORY.rglob("*")
             if p.is_file() and p.name.endswith((".v", ".v.in"))}
    if found != paths:
        raise ValueError(f"Unexpected transfer source inventory: {sorted(found ^ paths)}")
    return paths


def generate(work, run):
    """Build the generator locally, then fill the seven checked insertion points."""
    inputs()
    out = work / "Trocq"
    out.mkdir()
    with tempfile.TemporaryDirectory(prefix="generator-", dir=work) as tmp:
        folder = Path(tmp)
        files = ["trocq_class.ml", "trocq_generate.ml"]
        for name in files:
            shutil.copyfile(ROOT / "Infra/plugin" / name, folder / name)
        # ocamlopt emits intermediate files next to its inputs.
        run("ocamlopt", "-I", folder, "-o", folder / "generate", *(folder / n for n in files))
        templates = {p.name[:-5]: p for p in THEORY.glob("*.v.in")}
        if set(templates) != set(BLOCKS):
            raise ValueError("The native Trocq template inventory changed")
        for name, path in templates.items():
            text = path.read_text()
            if tuple(MARKER.findall(text)) != BLOCKS[name]:
                raise ValueError(f"Missing or reordered insertion point in {path}")
            def emit(match):
                return run(folder / "generate", match[1], capture=True)
            (out / (name + ".v")).write_text(MARKER.sub(emit, text))
    for source in sorted(THEORY.rglob("*.v")):
        dst = out / source.relative_to(THEORY)
        if dst.exists():
            raise ValueError(f"Duplicate module {dst}")
        dst.parent.mkdir(exist_ok=True, parents=True)
        shutil.copyfile(source, dst)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("directory", type=Path, help="a new directory for the Trocq source tree")
    work = parser.parse_args().directory.resolve()
    work.mkdir()

    def run(*args, capture=False):
        return subprocess.run(args, cwd=work, stdout=subprocess.PIPE if capture else None,
                              check=True, text=True).stdout

    generate(work, run)
