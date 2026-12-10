"""Check the direct compiled dependencies and the exports seen by a fresh client of each stage."""
import os
from pathlib import Path
import re
import subprocess
import tempfile


# One public term (or notation) per stage, including the two aggregate imports.
STAGES = [
    ("Notations", "(∏ A : Type, A)"),
    ("BasicTypes", "@Sig.pair"),
    ("Equality", "@transport"),
    ("Homotopy", "@homotopy"),
    ("Equivalence", "@funext_equiv"),
    ("EqSquare", "@DepEqSq"),
    ("EqCube", "@DepEqCube"),
    ("CubicalPaths", "@EqCube.fill_left"),
    ("Logic", "hProp"),
    ("Set", "@isSet"),
    ("NaturalNumber", "@nat_add"),
    ("Relation", "@Relation"),
    ("FreeEqGrpd", "@FreeEqGrpd_rect"),
    ("TypeSequence", "@TypeSequence.colimit"),
    ("PropositionalTruncation", "@ptr"),
    ("SmallImage", "@small_image"),
    ("Truncation", "@SetTrunc_rect"),
    ("Quotient", "@Quotient.rect"),
    ("RelationalComposition", "@rel_comp"),
    ("HigherInductives", "@Circle_rec_beta_loop"),
]


def main():
    source = Path(__file__).resolve().parents[2] / "Foundation"
    root = Path(os.environ["DUNE_BUILD_DIR"]).resolve() / "default"
    modules = [name for name, _ in STAGES]
    sources = {p.relative_to(source).as_posix() for p in source.rglob("*.v")
               if not p.name.startswith(".#")}
    if sources != {name + ".v" for name in modules}:
        raise ValueError("The Foundation directory and the tested stages differ")
    flags = ["-q", "-noinit", "-batch", "-exclude-dir", "Core", "-R", root, "HoTTM",
             "-Q", root / "Infra/Core", "HoTTM.Infra"]
    with tempfile.TemporaryDirectory() as tmp:
        client = Path(tmp) / "Client.v"
        for i, (name, _) in enumerate(STAGES):
            glob = (root / "Foundation" / (name + ".glob")).read_text()
            requires = re.findall(r"^R\d+:\d+ HoTTM\.Foundation\.(\w+) <> <> lib$", glob, re.M)
            expected = modules[max(0, i - 1):i]
            if requires != expected:
                raise ValueError(f"{name} directly requires {requires}, expected {expected}")
            checks = "".join(f"Check {term}.\n" for _, term in STAGES[:i + 1])
            client.write_text(f"Require Import HoTTM.Foundation.{name}.\n" + checks)
            subprocess.run(["rocq", "repl", *flags, "-l", client], check=True, stdout=subprocess.DEVNULL)
    print(f"Verified all {len(STAGES)} foundational imports and their cumulative exports.")


if __name__ == "__main__":
    main()
