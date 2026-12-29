"""Build the project's Dune theories in isolation with a native transfer installation.

Rocq records the identities of compiled prerequisites. Trocq must be built
against the *same* foundation files as Dune uses for the bridge, even if
a separate standalone build has already checked the same sources.
"""
import argparse
import os
from pathlib import Path
import runpy
import shutil
import subprocess
import tempfile

from native_build import ROOT, theory
from native_dune import client

bootstrap = runpy.run_path(str(Path(__file__).with_name("check-bootstrap.py")))


def prepare(src, run):
    """Use the existing project stanzas, logical names, module lists and flags."""
    for entry in ("dune-project", "dune", "Foundation.v", "Tests/dune", "Tests/TrocqTest.v"):
        (src / entry).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / entry, src / entry)
    for entry in ("Foundation", "Mathematics", "Infra", "Tests/Integration", "Tests/HIT",
                  "Tests/StructureNamespaces", "docs"):
        for path in (ROOT / entry).rglob("*"):
            if not path.is_file() or path.is_symlink():
                continue
            if path.name != "dune" and path.suffix not in {".v", ".md", ".ml", ".mlg", ".mli", ".py"}:
                continue
            dst = src / path.relative_to(ROOT)
            dst.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(path, dst)
    run("python3", "-B", ROOT / "docs/examples/check_examples.py",
        src / "docs/HoTTM-manual.md", src / "docs/examples/Manual.v")


def verify(work, full):
    src, prefix, build = work / "source", work / "backend", work / "_build"
    for directory in (src, prefix):
        directory.mkdir()
    paths = {str(Path(subprocess.check_output(["ocamlfind", "query", p], text=True).strip()).parent)
             for p in ("rocq-runtime", "zarith")}
    plugins = build / "install/default/lib"
    env = {k: v for k, v in os.environ.items() if not k.startswith("TROCQ_")}
    env.update(TROCQ_PREFIX=str(prefix), ROCQPATH="", COQPATH="", DUNE_BUILD_DIR=str(build), DUNE_CACHE="disabled",
               OCAMLPATH=os.pathsep.join([str(plugins), *sorted(paths)]))

    def run(*args, cwd=prefix, capture=False):
        result = subprocess.run(args, cwd=cwd, env=env, text=True,
                                stdout=subprocess.PIPE if capture else None,
                                stderr=subprocess.STDOUT if capture else None)
        if result.returncode and capture:
            print(result.stdout)
        result.check_returncode()
        return result.stdout

    def dune(*targets):
        run("dune", "build", "--root", ".", "-j", "4", *targets, cwd=src)

    if "version 9.1.1" not in run("rocq", "-v", capture=True):
        raise ValueError("The Ltac2 adaptation requires Rocq 9.1.1")
    ltac = bootstrap["ltac2"]["source_directory"]()
    bootstrap["copy_ltac2"](ltac, prefix / "Ltac2")
    empty = work / "empty-lib"
    empty.mkdir()
    env["ROCQLIB"] = str(empty)
    theory["generate"](prefix, run)
    prepare(src, run)
    dune("HoTTM.install")
    bootstrap["inspect_plugins"](run, plugins)
    load = ["-boot", "-R", "Ltac2", "Ltac2"]
    ltac_files = sorted(p.relative_to(prefix) for p in (prefix / "Ltac2").glob("*.v"))
    order = run("rocq", "dep", "-noinit", *load, "-sort", *ltac_files, capture=True).split()
    if len(order) != 38 or set(map(Path, order)) != set(ltac_files):
        raise ValueError(f"Unexpected Ltac2 sources: {order}")
    for path in order:
        run("rocq", "c", "-q", "-noinit", *load, path)
    dune("Infra/TrocqPointwise.vo", "Foundation/Equivalence.vo")
    output = build / "default"
    load += ["-R", "Trocq", "Trocq"]
    early = ["-Q", output / "Foundation", "HoTTM.Foundation", "-Q", output / "Infra", "HoTTM.Infra"]
    for module in theory["MODULES"]:
        run("rocq", "c", "-q", "-noinit", *load, *early, "-require-import", "HoTTM.Foundation.Notations",
            "-require-import", "HoTTM.Infra.TrocqPointwise", f"Trocq/{module}.v")
    dune("Infra/TrocqBridge.vo")
    targets = ["Foundation.vo", "Tests/TrocqTest.vo", "Tests/HIT/Walkthrough.vo",
               "Tests/Integration/SyntheticRewrite.vo", "docs/examples/TrocqGuide.vo"]
    if full:
        targets += [".", "@docs/examples/runtest"]
    dune(*targets)
    probe = src / "NativeReplay.v"
    for name, previous in (("before_edit", None), ("after_edit", "before_edit")):
        probe.write_text(client(name, previous, True))
        dune("NativeReplay.vo")
        response = run("dune", "rocq", "top", "--root", ".", "NativeReplay.v", "--", "-batch",
                       "-l", probe, cwd=src, capture=True)
        if "Error:" in response or name + "_graph" not in response or name + "Segment_rect_beta_seam" not in response:
            raise ValueError(response)
    libraries = []
    for obj in sorted(output.rglob("*.vo")):
        with obj.with_suffix(".glob").open() as glob:
            next(glob)
            header = next(glob).strip()
        if not header.startswith(("FHoTTM.", "FHoTTMNamespaceTests.")):
            raise ValueError(f"Unexpected object {obj}: {header}")
        libraries.append(header[1:])
    load += ["-R", output, "HoTTM", "-R", output / "Tests/HIT", "HoTTM.HITTests"]
    if (output / "Tests/StructureNamespaces").is_dir():
        load += ["-R", output / "Tests/StructureNamespaces", "HoTTMNamespaceTests"]
    bootstrap["verify"](run, load, libraries, mathematics=True)
    run("python3", "-B", ROOT / "Tests/Trocq/native_audit.py", work, "--project", *libraries)
    print(f"Verified {len(libraries)} Dune libraries against the native installation.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--full", action="store_true", help="also build the full Dune project and guide tests")
    parser.add_argument("--keep", type=Path, help="new directory to retain for independent inspection")
    options = parser.parse_args()
    if options.keep is not None:
        work = options.keep.resolve()
        work.mkdir()
        verify(work, options.full)
    else:
        with tempfile.TemporaryDirectory(prefix="native-project-") as tmp:
            verify(Path(tmp), options.full)
