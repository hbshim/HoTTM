"""Guard the two incremental build systems at their shared library boundary."""

import hashlib
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import uuid

from filelock import FileLock


def build_root():
    checkout = Path(__file__).resolve().parents[1]
    if override := os.environ.get("HOTTM_BUILD_ROOT"):
        root = Path(override).resolve()
    else:
        cache = Path(os.environ.get("XDG_CACHE_HOME") or "")
        if not cache.is_absolute():
            cache = Path.home() / ".cache"
        key = hashlib.sha256(os.fsencode(checkout)).hexdigest()[:24]
        root = (cache / "hottm" / key).resolve()
    if root.is_relative_to(checkout):
        sys.exit(f"Choose a machine-local HoTTM build directory outside {checkout}: {root}")
    return root


BUILD = build_root()
DUNE = BUILD / "_build-local"
FOUNDATION = DUNE / "default/Foundation"
CACHE = BUILD / "_build-trocq"
PREFIX = BUILD / ".trocq-dev"
VENDOR = Path("vendor/trocq")
BACKEND_RECORD = ".hottm-backend.json"
# These are the only foundational objects against which the vendor is built.
BOOTSTRAP_SOURCES = (
    *("Infra/Tactics/" + name + ".v" for name in (
        "TacticEnv", "Concat", "refl", "lhs", "rhs", "inverse", "construct",
        "pathelim", "sig_eq_elim", "contradiction", "ua", "cancel_concat",
        "simplify_concat", "eq_elim", "All",
    )),
    "Foundation/Notations.v", "Foundation/BasicTypes.v", "Infra/Datatypes.v",
    "Infra/RocqNumberBridge.v", "Foundation/Equality.v", "Foundation/Homotopy.v",
    "Foundation/Graphs.v", "Foundation/Categories.v", "Foundation/GroupoidAlgebra.v",
    "Foundation/BaseChange.v", "Foundation/EqualityAlgebra.v", "Foundation/DependentEquality.v",
    "Foundation/Equivalence.v",
)


def digest(path):
    if path.is_symlink():
        return "link:" + os.readlink(path)
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def fingerprint(value):
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()


def read_record(path):
    try:
        value = json.loads(path.read_text())
        return value if isinstance(value, dict) else {}
    except (FileNotFoundError, ValueError, UnicodeError):
        return {}


def save_record(path, value):
    temp = path.with_suffix(".tmp")
    temp.write_text(json.dumps(value, sort_keys=True) + "\n")
    temp.replace(path)


def files(root):
    # Never walk through a synced directory symlink.
    for directory, subdirs, names in os.walk(root):
        base = Path(directory)
        for name in subdirs:
            if (base / name).is_symlink():
                yield base / name
        for name in names:
            yield base / name


def remove(path):
    if path.is_symlink() or not path.is_dir():
        path.unlink(missing_ok=True)
    else:
        shutil.rmtree(path)


def make(command, *args, cwd=None):
    # Recursive GNU Make can pass its jobserver as inherited file descriptors.
    subprocess.run([command, *args], cwd=cwd, check=True, close_fds=False)


def toolchain():
    # Mutable installations can supply a generation ID from their provisioner.
    # Without one, each independent invocation starts from known sources.
    generation = os.environ.get("HOTTM_TOOLCHAIN_ID") or uuid.uuid4().hex
    programs = ("rocq", "ocamlc", "ocamlopt", "ocamlfind", "elpi", "dune",
                "cc", "as", "ar", "ranlib", "ld")
    executables = {p: os.path.realpath(shutil.which(p) or p) for p in programs}
    config = {name: os.environ.get(name, "") for name in
              ("TROCQ_BUILD_ROCQPATH", "TROCQ_BUILD_OCAMLPATH", "OCAMLPARAM",
               "OCAMLFIND_CONF", "NIX_CFLAGS_COMPILE", "NIX_LDFLAGS")}
    return fingerprint([generation, executables, config])


def backend_sources():
    # The vendor uses links from std/generic into generic/. Preserve the link
    # layout and copy only build inputs, even if someone ran make in vendor/.
    sources = [VENDOR / name for name in ("Makefile", "Makefile.common", "Makefile.local.common")]
    configs = {"Makefile", "Makefile.rocq.local", "Makefile.rocq.local-late", "_CoqProject"}
    for name in ("std", "generic", "elpi"):
        for path in files(VENDOR / name):
            if not path.name.startswith((".", "#")) and (
                path.suffix in {".v", ".elpi"} or path.name in configs
                or (path.is_symlink() and path.is_dir())
            ):
                sources.append(path)
    return sources


def installed_files(prefix):
    return {str(p.relative_to(prefix)): digest(p) for p in files(prefix)
            if p != prefix / BACKEND_RECORD}


def load_backend(prefix):
    # Use the consumer's logical mappings. An input-addressed package can have
    # the same installation path on two hosts and different Rocq assumptions.
    external = Path(os.environ["TROCQ_BUILD_ROCQPATH"]).resolve()
    prefix = prefix.resolve()
    separator = os.environ.get("HOTTM_PATH_SEPARATOR", os.pathsep)
    env = dict(os.environ, TROCQ_PREFIX=str(prefix),
               ROCQPATH=separator.join((str(prefix), str(external))))
    result = subprocess.run(
        ["rocq", "repl", "-q", "-noinit", "-batch",
         "-Q", external / "elpi_elpi", "elpi_elpi", "-Q", external / "elpi", "elpi",
         "-Q", FOUNDATION, "HoTTM.Foundation", "-Q", DUNE / "default/Infra", "HoTTM.Infra",
         "-Q", prefix / "Trocq", "Trocq",
         "-require", "elpi.elpi", "-require", "Trocq.generic.Trocq",
         "-require", "Trocq.Common", "-require", "Trocq.TypeWitness", "-require", "Trocq.RelPaths",
         "-require", "Trocq.Relnm", "-require", "Trocq.generic.TrocqLtac2"],
        env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True,
    )
    if result.returncode:
        print(f"Rocq rejected the Trocq installation at {prefix}:\n{result.stdout}",
              file=sys.stderr, flush=True)
    return result


def backend(command, identity):
    sources = backend_sources()
    key = fingerprint([identity, digest(Path(__file__)), {str(p): digest(p) for p in sources},
                       {name: digest(obj) for name in BOOTSTRAP_SOURCES
                        if (obj := (DUNE / "default" / name).with_suffix(".vo")).is_file()}])
    record = read_record(PREFIX / BACKEND_RECORD) if not PREFIX.is_symlink() else {}
    if (record.get("inputs") == key and (PREFIX / "Trocq/generic/Trocq.vo").is_file()
            and record.get("files") == installed_files(PREFIX)
            and load_backend(PREFIX).returncode == 0):
        installed = record["files"]
    else:
        print("Building Trocq from source for the active Rocq libraries.", flush=True)
        # This sibling of vendor/trocq has the same depth for the vendor's
        # relative -Q path. Elpi records physical source locations in objects.
        # Keep the staging name stable across repairs in the same checkout.
        stage = CACHE / "backend"
        remove(stage)
        stage.mkdir()
        try:
            for src in sources:
                dst = stage / src.relative_to(VENDOR)
                dst.parent.mkdir(parents=True, exist_ok=True)
                shutil.copy2(src, dst, follow_symlinks=False)
            new = stage / "install"
            # The vendor installs from its std/ subdirectory.
            make(command, "install-std", "COQLIBINSTALL=../install", cwd=stage)
            installed = installed_files(new)
            if "Trocq/generic/Trocq.vo" not in installed:
                raise RuntimeError("The vendor install did not produce Trocq/generic/Trocq.vo")
            load_backend(new).check_returncode()
            save_record(new / BACKEND_RECORD, {"inputs": key, "files": installed})
            if PREFIX.exists() or PREFIX.is_symlink():
                PREFIX.rename(stage / "previous")
            try:
                new.rename(PREFIX)
            except OSError:
                if (stage / "previous").exists():
                    (stage / "previous").rename(PREFIX)
                raise
        finally:
            remove(stage)
    # These installed files are inputs to Dune's Rocq consumers.
    return fingerprint({p: d for p, d in installed.items()
                        if Path(p).suffix in {".vo", ".elpi", ".cmxs"}})


def dune_files():
    products = {}
    for directory in (DUNE / "default", DUNE / "install"):
        if directory.is_symlink():
            products[str(directory.relative_to(DUNE))] = digest(directory)
        else:
            for path in files(directory):
                # Rocq's editor session also writes timing data and empty
                # quick-build markers. A nonempty .vos is a compiled library.
                if not path.is_symlink() and (path.suffix == ".aux" or
                        (path.suffix in {".vos", ".vok"} and path.stat().st_size == 0)):
                    continue
                products[str(path.relative_to(DUNE))] = digest(path)
    return products


def run(command, goals):
    identity = toolchain()
    context = [identity, str(Path.cwd())]
    state_path = CACHE / "live.json"
    state = read_record(state_path)
    db = DUNE / ".db"
    backup = CACHE / "live-rule-db"
    if DUNE.is_symlink() or not DUNE.is_dir() or state.get("context") != context:
        if DUNE.exists() or DUNE.is_symlink():
            print("Refreshing Dune build directory (toolchain or checkout changed).", flush=True)
            remove(DUNE)
        state = {}
    else:
        if not db.is_file() or digest(db) != state.get("db"):
            # 'dune rocq top' updates .db too. Reuse the last verified rule
            # records and let Dune compare them against today's source digests.
            remove(db)
            if backup.is_file() and digest(backup) == state.get("db"):
                shutil.copyfile(backup, db)
        expected = state.get("files", {})
        products = dune_files()
        if expected != products:
            # Dune trusts its multi-output rule records even when a synced
            # target is missing. Dropping only the file-digest DB is insufficient.
            print("Refreshing Dune rules after a missing or changed product.", flush=True)
            db.unlink(missing_ok=True)
        for name, actual in products.items():
            if expected.get(name) != actual:
                print("Discarding changed Dune product:", name, flush=True)
                remove(DUNE / name)
    # Synchronized edits can preserve mtimes. Retain the rule database and
    # recompute file digests so Dune can decide which rules actually changed.
    (DUNE / ".digest-db").unlink(missing_ok=True)
    make(command, "_bootstrap")
    dependency = backend(command, identity)
    if state.get("backend") is not None and state["backend"] != dependency:
        # rocqdep can omit installed libraries. Reconsider the Dune graph
        # when the verified external objects change under the same prefix.
        db.unlink(missing_ok=True)
        (DUNE / ".digest-db").unlink(missing_ok=True)
        # Reestablish the plugin installation before any Rocq consumer runs.
        # This also recreates the rule DB when trocq is the only goal.
        make(command, "_plugins")
    for target in ("foundations", "all", "integration", "check-kernel"):
        if target in goals:
            make(command, "_" + target)
    db_digest = digest(db)
    if not backup.is_file() or db_digest != digest(backup):
        temp = backup.with_suffix(".tmp")
        shutil.copyfile(db, temp)
        temp.replace(backup)
    save_record(state_path, {"context": context, "db": db_digest,
                             "backend": dependency, "files": dune_files()})


if __name__ == "__main__":
    if sys.argv[1:] == ["--print-build-root"]:
        print(BUILD)
        sys.exit(0)
    if sys.argv[1:] == ["--print-bootstrap-sources"]:
        for name in BOOTSTRAP_SOURCES:
            print(name)
        sys.exit(0)
    CACHE.mkdir(parents=True, exist_ok=True)
    with FileLock(str(CACHE / "live.lock")):
        try:
            run(sys.argv[1], set(sys.argv[2:]))
        except subprocess.CalledProcessError as error:
            sys.exit(error.returncode)
