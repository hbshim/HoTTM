"""Recheck every compiled library in the ordinary HoTTM build with Rocq's kernel."""

import os
from pathlib import Path
import subprocess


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

    required = {"HoTTM.Foundation", "HoTTM.FundamentalTheoremOfArithmetic",
                "HoTTM.FermatLittleTheorem", "HoTTM.Tests.Integration.CategoricalAlgebra",
                "HoTTM.Tests.TrocqTest"}
    missing = required.difference(libraries)
    if missing:
        raise ValueError(f"Missing compiled libraries: {', '.join(sorted(missing))}")

    # These two Dune test theories have logical roots outside their directory names.
    print(f"Rechecking {len(libraries)} compiled HoTTM libraries", flush=True)
    subprocess.run([
        "rocq", "check", "-silent", "-R", build, "HoTTM",
        "-Q", build / "Tests/HIT", "HoTTM.HITTests",
        "-Q", build / "Tests/StructureNamespaces", "HoTTMNamespaceTests",
        "-R", Path(os.environ["TROCQ_PREFIX"]) / "Trocq", "Trocq",
        "-R", Path(os.environ["TROCQ_BUILD_ROCQPATH"]) / "elpi", "elpi",
        *libraries,
    ], check=True)
    print("Kernel recheck passed.")


if __name__ == "__main__":
    main()
