"""Exercise the live Trocq manifest with two Rocq libraries at the same path."""

import os
from pathlib import Path
import runpy
import subprocess
import sys
import tempfile


guard_path = Path("tools/live-build.py").resolve()
make = sys.argv[1]


def compile_provider(universe):
    source = Path("external/elpi/elpi.v")
    source.write_text(f"Definition handoff_generation := {universe}.\n")
    subprocess.run(["rocq", "c", "-q", "-noinit", "-Q", "external/elpi", "elpi", source],
                   check=True)


with tempfile.TemporaryDirectory() as directory:
    original = Path.cwd()
    checkout = Path(directory) / "checkout"
    checkout.mkdir()
    cache = Path(directory).resolve() / "cache"
    try:
        os.chdir(checkout)
        os.environ.pop("HOTTM_BUILD_ROOT", None)
        os.environ["XDG_CACHE_HOME"] = str(cache)
        guard = runpy.run_path(str(guard_path))
        guard = runpy.run_path(str(guard_path.parent.parent / "Tests/Trocq/comparison/handoff.py"),
                               init_globals=guard)
        build = guard["BUILD"]
        if not build.is_relative_to(cache / "hottm"):
            raise RuntimeError("Expected build artifacts in the machine-local cache")
        prefix = build / ".trocq-dev"
        object_file = prefix / "Trocq/generic/Trocq.vo"
        for path in (checkout / "external/elpi", checkout / "external/elpi_elpi",
                     checkout / "vendor/trocq/std/generic", build / "_build-trocq",
                     build / "_build-local/default/Foundation",
                     build / "_build-local/default/Infra"):
            path.mkdir(parents=True)
        os.environ["TROCQ_BUILD_ROCQPATH"] = str(Path("external").resolve())
        os.environ["ROCQPATH"] = os.environ["TROCQ_BUILD_ROCQPATH"]
        os.environ.pop("COQPATH", None)

        # A miniature vendor install runs the real builder and real Rocq loader.
        # Only the provider changes between builds; even its pathname is stable.
        vendor = Path("vendor/trocq")
        (vendor / "Makefile.common").touch()
        (vendor / "Makefile.local.common").touch()
        (vendor / "std/generic/Trocq.v").write_text("")
        # Only the Ltac2 entry point depends on the provider that will change.
        (vendor / "std/generic/TrocqLtac2.v").write_text("Require elpi.elpi.\n")
        for name in ("Common", "TypeWitness", "RelPaths", "Relnm"):
            (vendor / f"std/{name}.v").write_text("Require Trocq.generic.Trocq.\n")
        (vendor / "Makefile").write_text(
            "install-std:\n"
            "\tmkdir -p install/Trocq\n"
            "\tcp -R std/. install/Trocq/\n"
            "\tcd install && rocq c -q -noinit -Q Trocq Trocq Trocq/generic/Trocq.v\n"
            "\tcd install && rocq c -q -noinit -Q Trocq Trocq Trocq/generic/TrocqLtac2.v\n"
            "\tcd install && for file in Trocq/*.v; do "
            "rocq c -q -noinit -Q Trocq Trocq \"$$file\" || exit 1; done\n"
        )
        compile_provider("Prop")
        generation = "same-provider-path-and-toolchain"
        first = guard["backend"](make, generation)
        manifest = prefix / guard["BACKEND_RECORD"]
        before = manifest.read_bytes()
        compile_provider("Set")
        rejected = guard["load_backend"](prefix)
        diagnostic = " ".join(rejected.stdout.split())
        if (manifest.read_bytes() != before or rejected.returncode == 0 or
                "inconsistent assumptions over library elpi.elpi" not in diagnostic):
            raise RuntimeError("Expected the intact installation to require the previous Elpi library")
        repaired = guard["backend"](make, generation)
        guard["load_backend"](prefix).check_returncode()
        timestamp = object_file.stat().st_mtime_ns
        if (first == repaired or guard["backend"](make, generation) != repaired or
                timestamp != object_file.stat().st_mtime_ns):
            raise RuntimeError("Expected one repair followed by reuse of the compatible installation")
    finally:
        os.chdir(original)

print("Verified automatic Trocq repair and incremental reuse after a same-path Elpi change.")
