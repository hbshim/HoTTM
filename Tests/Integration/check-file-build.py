"""Exercise the guarded file entry point with real Rocq in a disposable source tree."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import tempfile
import time

from filelock import FileLock

project = Path(__file__).resolve().parents[2]


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


with tempfile.TemporaryDirectory(prefix="hottm-file-") as tmp:
    root = Path(tmp).resolve() / "src"
    cache = root.parent / "cache"
    root.mkdir()
    for name in ("Makefile", "dune", "dune-project", "flake.nix", "flake.lock", "Foundation.v"):
        shutil.copy2(project / name, root / name)
    for name in ("Foundation", "Infra"):
        shutil.copytree(project / name, root / name, symlinks=True,
                        ignore=shutil.ignore_patterns(".git", "_build*", "*.vo", "*.vos", "*.vok",
                                                      "*.glob", "*.aux", ".DS_Store", ".#*"))
    (root / "tools").mkdir()
    for name in ("live-build.py", "native-transfer.py", "native-ltac2.py"):
        shutil.copy2(project / "tools" / name, root / "tools" / name)
    fixture = root / "GuardTests"
    fixture.mkdir()
    base = fixture / "Base.v"
    leaf = fixture / "Leaf.v"
    base.write_text("From HoTTM.Foundation Require Import BasicTypes.\nDefinition unit_probe := Type.\n")
    leaf.write_text("From HoTTM.GuardTests Require Import Base.\nDefinition leaf := unit_probe.\n")
    (fixture / "Later.v").write_text("From HoTTM.GuardTests Require Import Leaf.\nCheck leaf.\n")
    (fixture / "Broken.v").write_text("Check missing_guard_test_name.\n")
    objects = cache / "_build-local/default/GuardTests"
    state = cache / "_build-trocq/live.json"
    env = dict(os.environ, HOTTM_BUILD_ROOT=str(cache))

    def build(label, source, *, success=True, target="file"):
        start = time.monotonic()
        result = subprocess.run(["make", "-j8", target, f"HOTTM_FILE={source}"], env=env, cwd=root,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
        print(f"{label}: {time.monotonic() - start:.2f} s, exit {result.returncode}", flush=True)
        if (result.returncode == 0) != success:
            raise RuntimeError(result.stdout)
        return result.stdout

    early = root / "Foundation/BasicTypes.v"
    later_source = root / "Foundation/Equivalence.v"
    original_early, original_later = early.read_text(), later_source.read_text()
    later_source.write_text(original_later + "\nCheck missing_downstream_name.\n")
    build("compile an early foundation with a broken downstream proof", "Foundation/Notations.v")
    early.write_text(original_early + "\nGoal Type.\nProof.\n")
    log = build("prepare an unfinished bootstrap script", "Foundation/BasicTypes.v", target="rocq-deps")
    session = json.loads(next(row.removeprefix("HOTTM_SESSION ") for row in log.splitlines()
                              if row.startswith("HOTTM_SESSION ")))
    assert not (cache / ".trocq-dev").exists()
    assert not (cache / "_build-local/default/Foundation/BasicTypes.vo").exists()
    probe = root.parent / "Probe.v"
    probe.write_text("From HoTTM.Foundation Require Import Notations.\nFail Require Trocq.Trocq. Fail Require Corelib.Init.Ltac. Fail Require elpi.elpi.\n")
    subprocess.run(["dune", "rocq", "top", "--root", ".", "--no-build", "Foundation/BasicTypes.v",
                    "--", "-batch", "-l", probe], check=True, cwd=root,
                   env=env | session["environment"])
    early.write_text(original_early)
    # Fail early so this test also covers cleanup of the first-install link.
    early.write_text(original_early + "\nCheck missing_bootstrap_name.\n")
    prefix = cache / ".trocq-dev"
    log = build("failed first bootstrap", "GuardTests/Leaf.v", success=False)
    assert "missing_bootstrap_name" in log
    assert not prefix.exists() and not prefix.is_symlink()
    early.write_text(original_early)
    later_source.write_text(original_later)
    build("first downstream target fails after bootstrap", "GuardTests/Broken.v", success=False)
    assert state.is_file() and (prefix / ".hottm-backend.json").is_file()
    assert not prefix.is_symlink()
    # A second compilation after publishing Trocq would postdate its objects.
    foundation = cache / "_build-local/default/Foundation/Equivalence.vo"
    assert foundation.stat().st_mtime_ns < (prefix / "Trocq/Trocq.vo").stat().st_mtime_ns
    assert (cache / "_build-local/default/Infra/Tactics/elim.vo").is_file()
    log = build("recover and compile only the leaf closure", "GuardTests/Leaf.v")
    assert "Building Trocq from source" not in log
    assert "Refreshing Dune build directory (toolchain or checkout changed)" not in log
    assert (objects / "Base.vo").is_file() and not (objects / "Later.vo").exists()
    build("prepare a script whose last command fails", "GuardTests/Broken.v", target="rocq-deps")
    assert not (objects / "Broken.vo").exists()
    partial = objects / "Broken.glob"
    assert not partial.exists()
    partial.write_text("unfinished index")
    saved_time = (objects / "Leaf.vo").stat().st_mtime_ns
    log = build("discard an orphan index without rebuilding the closure", "GuardTests/Leaf.v")
    assert "Discarding incomplete Rocq index: default/GuardTests/Broken.glob" in log
    assert "Refreshing Dune rules" not in log and not partial.exists()
    assert saved_time == (objects / "Leaf.vo").stat().st_mtime_ns
    build("build a downstream client explicitly", "GuardTests/Later.v")
    later = (objects / "Later.vo").stat().st_mtime_ns
    leaf_time = (objects / "Leaf.vo").stat().st_mtime_ns
    build("unchanged leaf", "GuardTests/Leaf.v")
    assert leaf_time == (objects / "Leaf.vo").stat().st_mtime_ns
    old_time = leaf.stat()
    leaf.write_text(leaf.read_text() + "Definition another_leaf := leaf.\n")
    os.utime(leaf, ns=(old_time.st_atime_ns, old_time.st_mtime_ns))
    build("leaf edit with restored mtime", "GuardTests/Leaf.v")
    assert leaf_time != (objects / "Leaf.vo").stat().st_mtime_ns
    assert later == (objects / "Later.vo").stat().st_mtime_ns

    early.write_text(early.read_text() + "\nDefinition guarded_compilation_probe := Type.\n")
    base.write_text(base.read_text() + "Check BasicTypes.guarded_compilation_probe.\n")
    log = build("change to the bootstrap foundation", "GuardTests/Leaf.v")
    assert "Building Trocq from source" in log
    assert later == (objects / "Later.vo").stat().st_mtime_ns

    previous = json.loads(state.read_text())["backend"]
    rule = root / "Infra/Transfer/Trocq.v"
    rule.write_text(rule.read_text() + "\nDefinition guarded_backend_change := Type.\n")
    log = build("Trocq source and installed rule change", "GuardTests/Leaf.v")
    assert "Building Trocq from source" in log
    assert previous != json.loads(state.read_text())["backend"]
    assert later == (objects / "Later.vo").stat().st_mtime_ns

    # A stale library at exactly the same installed path must not survive.
    library = cache / ".trocq-dev/Trocq/Trocq.vo"
    expected = sha(library)
    library.write_bytes(b"foreign provider")
    log = build("repair a substituted Trocq library", "GuardTests/Leaf.v")
    assert "Building Trocq from source" in log and sha(library) == expected
    stamp = library.stat().st_mtime_ns
    build("reuse the repaired installation", "GuardTests/Leaf.v")
    assert stamp == library.stat().st_mtime_ns

    obj = objects / "Leaf.vo"
    valid_hash = sha(obj)
    obj.chmod(0o644)
    obj.write_bytes(b"obsolete product")
    (cache / "_build-local/.db").write_bytes(b"obsolete rule database")
    log = build("repair object and Dune rule database", "GuardTests/Leaf.v")
    assert "Discarding changed Dune product: default/GuardTests/Leaf.vo" in log
    assert sha(obj) == valid_hash
    (root.parent / "other.v").write_text("Check Type.\n")
    build("reject a target outside the checkout", "../other.v", success=False)
    with FileLock(str(cache / "_build-trocq/live.lock")):
        check = subprocess.run(["python3", "tools/live-build.py", "--editor-status"],
                               cwd=root, env=env, text=True, capture_output=True)
        assert check.returncode and "build in progress" in check.stderr
        waiter = subprocess.Popen(["make", "-j8", "file", "HOTTM_FILE=GuardTests/Leaf.v"],
                                  cwd=root, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        try:
            waiter.communicate(timeout=0.5)
        except subprocess.TimeoutExpired:
            pass
        else:
            raise AssertionError("The file builder ran past the held live lock")
    output, _ = waiter.communicate(timeout=120)
    assert waiter.returncode == 0, output.decode()

print("Verified dependency closure, failure recovery, backend invalidation and product repair.")
