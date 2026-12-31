"""Compare the public inductives and constructors at the branch migration.

Run once per installation with its own DUNE_BUILD_DIR, TROCQ_PREFIX and
plugin environment. The current source identifies the affected files.
"""
import argparse
import difflib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

from native_paths import native_paths

ROOT = Path(__file__).resolve().parents[2]


def capture():
    build = Path(os.environ["DUNE_BUILD_DIR"]).resolve(strict=True) / "default"
    modules, names = [], {}
    for tree in ("Foundation", "Infra", "Mathematics"):
        for source in sorted((ROOT / tree).rglob("*.v")):
            branches = re.findall(r"(?m)^\s*Derive Branches (?:Deferred )?(\w+)\.", source.read_text())
            if not branches:
                continue
            glob = (build / source.relative_to(ROOT)).with_suffix(".glob")
            lines = glob.read_text().splitlines()
            module = lines[1].removeprefix("F")
            modules.append(module)
            families = []
            for line in lines:
                if not line.startswith(("ind ", "constr ")):
                    continue
                kind, _, namespace, name = line.split()
                if kind == "ind":
                    families.append(name)
                full = ".".join(s for s in (module, namespace, name) if s != "<>")
                if full in names:
                    raise ValueError(f"Duplicate declaration {full}")
                names[full] = kind
            if sorted(families) != sorted(branches):
                raise ValueError(f"Branch inventory of {module}: {branches} versus {families}")
    if not names:
        raise ValueError("No branch declarations found")
    queries = ["Require " + " ".join(modules) + ".",
               "Set Printing Universes. Set Printing All. Set Printing Width 10000."]
    keys = sorted(names)
    for i, name in enumerate(keys):
        queries.append(f'Redirect "about{i}" About {name}.')
        if names[name] == "ind":
            queries.append(f'Redirect "ind{i}" Print {name}.')
    records = {}
    with tempfile.TemporaryDirectory(prefix="ordinary-") as tmp:
        base = Path(tmp)
        probe = base / "Inventory.v"
        probe.write_text("\n".join(queries) + "\n")
        subprocess.run(["rocq", "repl", "-q", "-noinit", "-batch", *native_paths(),
                        "-R", build, "HoTTM", "-output-directory", base, "-l", probe], check=True, cwd=base)
        for i, name in enumerate(keys):
            text = (base / f"about{i}.out").read_text()
            if name not in text or "not a defined object" in text:
                raise ValueError(f"Could not inspect {name}: {text}")
            if names[name] == "ind":
                text += (base / f"ind{i}.out").read_text()
            records[name] = re.sub(r"(?m)^Declared in .*\n", "", text)
    print(f"Inspected {len(modules)} modules, {list(names.values()).count('ind')} families and "
          f"{list(names.values()).count('constr')} constructors.")
    return json.dumps(records, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


def mandatory_language(previous):
    """Apply precisely the reviewed changes to pre-language printer output."""
    records = json.loads(previous)

    def replace(key, before, after):
        if before not in records[key]:
            raise ValueError(f"Expected {before!r} in the earlier {key}")
        records[key] = records[key].replace(before, after)

    for name in ("decimal", "hexadecimal", "hexadecimal_int", "int", "num_int", "num_uint", "number"):
        replace(f"HoTTM.Infra.RocqNumberBridge.{name}", f"\nVariant {name}@", f"\nInductive {name}@")
    replace("HoTTM.Mathematics.Arithmetic.FormalDifferences.SignedMagnitude", " Set", " Type@{0}")
    for name in ("attach_edge", "attaching_relation"):
        replace(f"HoTTM.Mathematics.Topology.Attaching.{name}", "Logic.HProp.", "Equality.HProp.")
    return json.dumps(records, ensure_ascii=False, indent=2, sort_keys=True) + "\n"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group(required=True)
    mode.add_argument("--record", type=Path)
    mode.add_argument("--compare", type=Path)
    mode.add_argument("--compare-before-language", type=Path,
                      help="check the exact ten declaration changes from the mandatory language migration")
    args = parser.parse_args()
    result = capture()
    if args.record:
        with args.record.open("x") as output:
            output.write(result)
    else:
        if args.compare_before_language:
            original = mandatory_language(args.compare_before_language.read_text())
        else:
            original = args.compare.read_text()
        if original != result:
            raise SystemExit("".join(difflib.unified_diff(
                original.splitlines(True), result.splitlines(True), "prior", "current")))
        if args.compare_before_language:
            print("Verified seven numeral declarations, one least-level spelling and two HProp references.")
        print("All other declarations, levels, constraints and argument modes agree.")
