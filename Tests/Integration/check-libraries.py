"""Recheck every compiled library in the ordinary HoTTM build with Rocq's kernel."""

import os
from pathlib import Path
import subprocess
import tempfile

from mathematical_dependencies import ROOT, check_imports, inspect_terms
from native_paths import native_paths
from kernel_context import check_kernel_context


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
    paths = [*native_paths(), "-R", build, "HoTTM",
             "-Q", build / "Tests/HIT", "HoTTM.HITTests",
             "-Q", build / "Tests/StructureNamespaces", "HoTTMNamespaceTests"]
    prefix = Path(os.environ["TROCQ_PREFIX"])
    for name in ("Ltac2", "Trocq"):
        modules = sorted(".".join(p.relative_to(prefix).with_suffix("").parts)
                         for p in (prefix / name).rglob("*.vo"))
        if len(modules) != {"Ltac2": 38, "Trocq": 27}[name]:
            raise ValueError(f"Incomplete {name} installation")
        libraries.extend(modules)
    check_imports()
    with tempfile.TemporaryDirectory(prefix="hottm-trocq-examples-") as tmp:
        output = Path(tmp)
        examples = sorted((ROOT / "Tests/Trocq/Examples").glob("*.v"))
        if len(examples) != 11:
            raise ValueError("Expected all eleven transfer examples")
        example_paths = [*paths, "-Q", output, "Trocq_examples"]
        for src in examples:
            local = output / src.name
            local.write_bytes(src.read_bytes())
            subprocess.run(["rocq", "compile", "-q", "-noinit", *example_paths,
                            "-require-import", "HoTTM.Infra.TrocqPointwise", local], check=True)
        checked = [*libraries, *["Trocq_examples." + p.stem for p in examples]]
        verification = subprocess.run(["rocq", "check", "-silent", "-o", *example_paths, *checked],
                                      text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        print(verification.stdout, flush=True)
        verification.check_returncode()
        check_kernel_context(verification.stdout, mathematics=True)
        rows = inspect_terms(checked, example_paths, ("HoTTM.", "HoTTMNamespaceTests.", "Trocq.", "Trocq_examples."))
        owners = {name for name, _, _ in rows}
        if not all(any(name.startswith(root) for name in owners)
                   for root in ("HoTTM.", "HoTTMNamespaceTests.", "Trocq.", "Trocq_examples.")):
            raise ValueError("Missing native term inventory")
        outside = {(name, ref) for name, _, refs in rows for ref in refs.split() if ref not in owners}
        if outside:
            raise ValueError(f"External mathematical references: {sorted(outside)}")
        print(f"Checked all {len(owners)} native declarations including opaque proofs.")
    print("Kernel recheck passed.")


if __name__ == "__main__":
    main()
