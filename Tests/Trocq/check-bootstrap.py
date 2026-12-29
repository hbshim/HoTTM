"""Check HoTTM with neither Elpi nor Corelib on the load path.

Use a temporary source tree and the pinned Nix shell. The two source edits are
for Rocq 9.1.1 only. Preserve the upstream headers in the disposable
copies and refuse to guess if the installed sources change.
"""
from pathlib import Path
import argparse
import os
import re
import runpy
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
ltac2 = runpy.run_path(str(ROOT / "tools/native-ltac2.py"))
copy_ltac2 = ltac2["copy_ltac2"]
CLIENT = """From HoTTM.Infra Require Import TrocqPointwise.
From HoTTM.Foundation Require Import Equivalence Equality.
Fail Require Corelib.Init.Ltac.
Fail Require Corelib.Init.Logic.
Fail Require Corelib.Init.Datatypes.
Fail Require elpi.elpi.
Fail Require Trocq.Trocq.
Local Open Scope eq_scope.
Definition bootstrap_reflexivity (A : Type) (x : A) : x = x.
Proof. refl. Defined.
Definition modes (A : Type) (x : A) : A.
Proof.
  let a := constr:(x) in
  ltac1:(t |- exact t) (Ltac1.of_constr a).
Defined.
Definition no_easy (A : Type) (x : A) : A.
Proof.
  Fail now (()).
  Fail ltac1:(easy).
  exact x.
Defined.
Example modes_compute (A : Type) (x : A) : modes A x = x := refl _.
Set Printing All.
Print bootstrap_reflexivity.
Print Assumptions bootstrap_reflexivity.
Print Libraries.
"""


def inspect_plugins(run, prefix):
    packages = {"predicates", "rewrite", "hits", "ua", "transfer", "discovery", "language"}
    files = sorted((prefix / "HoTTM").glob("*/*.cmxs"))
    if {p.parent.name for p in files} != packages or len(files) != len(packages):
        raise ValueError(f"Unexpected native plugin inventory: {files}")
    for path in files:
        package = "HoTTM." + path.parent.name
        resolved = Path(run("ocamlfind", "query", package, capture=True).strip())
        if not resolved.samefile(path.parent):
            raise ValueError(f"{package} resolves outside this build: {resolved}")
        closure = run("ocamlfind", "query", "-recursive", "-format", "%p", package, capture=True)
        # The META dependency list and the actual compiled OCaml units are
        # different observations. In particular stale code may outlive META.
        linkage = run("ocamlobjinfo", path, capture=True)
        if f"Name: {path.stem.capitalize()}" not in linkage.splitlines():
            raise ValueError(f"Cannot identify the native plugin in {path}")
        for line in [*closure.splitlines(), *linkage.splitlines()]:
            if line.startswith("File "):
                continue
            if re.search(r"(?i)(?:^|[\s./_-])(?:elpi|corelib)(?:$|[\s./_-])", line):
                raise ValueError(f"Unexpected dependency of {package}: {line}")
    print(f"Checked Findlib resolution and native linkage for {len(files)} plugins.", flush=True)


def check(work, native, mathematics):
    # Only Rocq's runtime and Zarith are needed from the OCaml search path.
    paths = {Path(subprocess.check_output(["ocamlfind", "query", p], text=True).strip()).parent
             for p in ("rocq-runtime", "zarith")}
    build = work / "_build"
    env = dict(os.environ, ROCQPATH="", COQPATH="", DUNE_CACHE="disabled",
               OCAMLPATH=os.pathsep.join(map(str, sorted(paths))), DUNE_BUILD_DIR=str(build))
    for key in list(env):
        if key.startswith("TROCQ_"):
            del env[key]
    # Deny the stock theory directory to the -boot jobs and kernel checker.
    empty_lib = work / "empty-lib"
    empty_lib.mkdir()

    def run(*args, capture=False, stdin=None):
        process_env = dict(env, ROCQLIB=str(empty_lib)) if args[0] == "rocq" and "-boot" in args else env
        result = subprocess.run(args, cwd=work, env=process_env, text=True, input=stdin,
                              stdout=subprocess.PIPE if capture else None,
                              stderr=subprocess.STDOUT if capture else None)
        if result.returncode:
            if capture:
                print(result.stdout)
            result.check_returncode()
        return result.stdout

    if "version 9.1.1" not in run("rocq", "-v", capture=True):
        raise ValueError("The Ltac2 source adaptation requires Rocq 9.1.1")
    # Do not use archives or a META file from the normal HoTTM build.
    shutil.copyfile(ROOT / "dune-project", work / "dune-project")
    plugin = work / "Infra/plugin"
    plugin.mkdir(parents=True)
    for path in (ROOT / "Infra/plugin").iterdir():
        if path.suffix in {".ml", ".mli", ".mlg"} or path.name == "dune":
            shutil.copyfile(path, plugin / path.name)
    editor = work / "Infra/emacs"
    editor.mkdir()
    for name in ("dune", "hottm_discovery.mlg"):
        shutil.copyfile(ROOT / "Infra/emacs" / name, editor / name)
    run("dune", "build", "--root", ".", "HoTTM.install")
    env["OCAMLPATH"] = str(build / "install/default/lib") + os.pathsep + env["OCAMLPATH"]
    inspect_plugins(run, build / "install/default/lib")
    for forbidden in ("rocq-elpi.elpi", "elpi"):
        if subprocess.run(["ocamlfind", "query", forbidden], cwd=work, env=env,
                          capture_output=True).returncode == 0:
            raise ValueError(f"{forbidden} available during isolation check")
    ltac = ltac2["source_directory"]()
    copy_ltac2(ltac, work / "Ltac2")
    sources = run("python3", ROOT / "tools/live-build.py", "--print-bootstrap-sources",
                  capture=True).splitlines()
    if len(sources) != 29 or "Infra/Tactics/elim.v" not in sources:
        raise ValueError("Review the guarded foundation prefix")
    for name in sources:
        dst = work / "HoTTM" / name
        dst.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(ROOT / name, dst)
    (work / "Demo").mkdir()
    (work / "Demo/Client.v").write_text(CLIENT)
    load = ["-boot", "-R", "Ltac2", "Ltac2", "-R", "HoTTM", "HoTTM", "-R", "Demo", "Demo"]
    files = [p.relative_to(work) for folder in ("Ltac2", "HoTTM")
             for p in sorted((work / folder).rglob("*.v"))]
    ordered = run("rocq", "dep", "-noinit", *load, "-sort", *files, capture=True).split()
    if set(map(Path, ordered)) != set(files) or len(ordered) != 67:
        raise ValueError(f"Unexpected bootstrap inventory: {ordered}")
    for path in ordered:
        run("rocq", "c", "-q", "-noinit", *load, path)
    output = run("rocq", "c", "-q", "-noinit", *load, "Demo/Client.v", capture=True)
    print(output, flush=True)
    if ("Closed under the global context" not in output or "@refl A x" not in output
            or "Corelib." in output or "elpi." in output):
        raise ValueError("Unexpected proof or loaded library")
    modules = [p[:-2].replace("/", ".") for p in ordered] + ["Demo.Client"]
    verify(run, load, modules)
    print(f"Verified {len(modules)} bootstrap libraries and seven native plugin closures.", flush=True)
    if native or mathematics:
        from native_build import build
        load, additional = build(work, run, load, mathematics)
        verify(run, load, modules + additional, mathematics)
        run("python3", "-B", ROOT / "Tests/Trocq/native_audit.py", work)
        run("python3", "-B", ROOT / "Tests/Trocq/native_dune.py", work,
            *(["--graph"] if mathematics else []))
        run("python3", "-B", ROOT / "Tests/Trocq/native_editor.py", work,
            *(["--graph"] if mathematics else []))
        print(f"Verified {len(modules + additional)} isolated libraries.")


def verify(run, load, modules, mathematics=False):
    summary = run("rocq", "check", "-silent", "-o", *load, *modules, capture=True)
    print(summary)
    check_context = runpy.run_path(str(ROOT / "Tests/Integration/kernel_context.py"))["check_kernel_context"]
    check_context(summary, mathematics)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", action="store_true", help="include native transfer and the class matrix")
    parser.add_argument("--mathematics", action="store_true", help="also compile the foundation, mathematics and HIT clients")
    parser.add_argument("--keep", type=Path, help="retain a fresh directory for inspection and paired measurements")
    args = parser.parse_args()
    if args.keep is None:
        with tempfile.TemporaryDirectory(prefix="hottm-bootstrap-") as tmp:
            check(Path(tmp), args.native, args.mathematics)
    else:
        work = args.keep.resolve()
        work.mkdir()
        check(work, args.native, args.mathematics)
