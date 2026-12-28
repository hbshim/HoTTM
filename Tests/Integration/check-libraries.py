"""Recheck every compiled library in the ordinary HoTTM build with Rocq's kernel."""

import os
from pathlib import Path
import subprocess
import tempfile

from mathematical_dependencies import (REFERENCES, ROOT, check_imports, check_terms, inspect_terms)


def main():
    build = Path(os.environ["DUNE_BUILD_DIR"]) / "default"
    libraries = []
    for obj in sorted(build.rglob("*.vo")):
        # Rocq records the logical name after the source digest in the .glob.
        with obj.with_suffix(".glob").open(encoding="utf-8") as glob:
            glob.readline()
            header = glob.readline().strip()
        if not header.startswith(("FHoTTM.", "FHoTTMNamespaceTests.")):
            raise ValueError(f"Unexpected library header {header!r} for {obj}")
        libraries.append(header[1:])

    required = {"HoTTM.Foundation", "HoTTM.Mathematics.NumberTheory.FundamentalTheoremOfArithmetic",
                "HoTTM.Mathematics.NumberTheory.FermatLittleTheorem", "HoTTM.Tests.Integration.CategoricalAlgebra",
                "HoTTM.Tests.Integration.SyntheticRewrite", "HoTTM.Tests.Integration.ModularTransfer",
                "HoTTM.Mathematics.Arithmetic", "HoTTM.docs.examples.ArithmeticGuide",
                "HoTTM.Tests.Integration.IntegerPolynomials", "HoTTM.Tests.Integration.SignedDivision",
                "HoTTM.Tests.Integration.ArithmeticClient", "HoTTM.Tests.Integration.ArithmeticCases",
                "HoTTM.Tests.Integration.ArithmeticTransfer",
                "HoTTM.Tests.Integration.NumberSystems", "HoTTM.Tests.Integration.RealNumbers",
                "HoTTM.Tests.Integration.Hamilton", "HoTTM.Tests.Integration.OrderedTower", "HoTTM.Tests.TrocqTest"}
    missing = required.difference(libraries)
    if missing:
        raise ValueError(f"Missing compiled libraries: {', '.join(sorted(missing))}")

    # These two Dune test theories have logical roots outside their directory names.
    print(f"Rechecking {len(libraries)} compiled HoTTM libraries", flush=True)
    paths = ["-R", build, "HoTTM",
             "-Q", build / "Tests/HIT", "HoTTM.HITTests",
             "-Q", build / "Tests/StructureNamespaces", "HoTTMNamespaceTests",
             "-R", Path(os.environ["TROCQ_PREFIX"]) / "Trocq", "Trocq",
             "-R", Path(os.environ["TROCQ_BUILD_ROCQPATH"]) / "elpi", "elpi"]
    subprocess.run(["rocq", "check", "-silent", *paths, *libraries], check=True)
    check_imports()
    with tempfile.TemporaryDirectory(prefix="hottm-trocq-examples-") as tmp:
        output = Path(tmp)
        example_root = ROOT / "vendor/trocq/examples"
        examples = sorted(p for p in example_root.rglob("*.v")
                          if not p.is_symlink() and p.relative_to(ROOT).as_posix() not in REFERENCES)
        example_paths = [*paths, "-Q", output, "Trocq_examples"]
        for src in examples:
            local = output / src.name
            local.write_bytes(src.read_bytes())
            subprocess.run(["rocq", "compile", "-q", "-noinit", *example_paths,
                            "-require-import", "HoTTM.Infra.TrocqPointwise", local], check=True)
        checked = [*libraries, "Trocq.Param_Prop", *["Trocq_examples." + p.stem for p in examples]]
        subprocess.run(["rocq", "check", "-silent", *example_paths,
                        *["Trocq_examples." + p.stem for p in examples]], check=True)
        check_terms(inspect_terms(checked, example_paths,
                                  ("HoTTM.", "HoTTMNamespaceTests.", "Trocq.", "Trocq_examples.")))
    print("Kernel recheck passed.")


if __name__ == "__main__":
    main()
