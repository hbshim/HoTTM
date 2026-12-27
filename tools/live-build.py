"""Guard the two incremental build systems at their shared library boundary."""

import hashlib
import json
import os
from pathlib import Path
import re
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
        "simplify_concat", "eq_elim", "rewrite", "All",
    )),
    "Foundation/Notations.v", "Foundation/BasicTypes.v",
    "Infra/RocqNumberBridge.v", "Foundation/Equality.v", "Foundation/PointwiseEquality.v",
    "Foundation/Quiver.v", "Foundation/Category.v", "Foundation/Groupoid.v",
    "Foundation/EqualityAlgebra.v", "Foundation/DependentEquality.v",
    "Foundation/Equivalence.v", "Infra/TrocqPointwise.v",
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


def toolchain(generation=None):
    # Mutable installations can supply a generation ID from their provisioner.
    # Without one, each independent invocation starts from known sources.
    generation = os.environ.get("HOTTM_TOOLCHAIN_ID") or generation or uuid.uuid4().hex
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


def bootstrap_objects():
    return {name: digest(obj) for name in BOOTSTRAP_SOURCES
            if (obj := (DUNE / "default" / name).with_suffix(".vo")).is_file()}


def backend(command, identity):
    sources = backend_sources()
    key = fingerprint([identity, digest(Path(__file__)), {str(p): digest(p) for p in sources},
                       bootstrap_objects()])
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
            # Only these two vendor files import HoTTM's native notation.
            # The other files use the Rocq prelude and Trocq's own grammar.
            make(command, "install-std", "COQLIBINSTALL=../install",
                 "COQEXTRAFLAGS=-require-import HoTTM.Infra.TrocqPointwise",
                 "--eval=TypeWitness.vo RelPaths.vo: private COQFLAGS += -noinit",
                 cwd=stage)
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


def editor_stamp(roots):
    """Detect edits, replacements and new inputs, including preserved mtimes."""
    entries = []
    for root, products in roots:
        for directory, dirs, names in os.walk(root):
            if not products:
                dirs[:] = [d for d in dirs if not d.startswith((".", "_build"))
                           and d != "bak"]
            for subdir in dirs:
                path = os.path.join(directory, subdir)
                if os.path.islink(path):
                    entries.append((path, os.readlink(path)))
            for name in names:
                suffix = os.path.splitext(name)[1]
                if products:
                    if suffix not in {".vo", ".vos", ".cmxs", ".elpi"} and name != "META":
                        continue
                elif (name.startswith((".", "#")) or name.endswith("~") or
                      suffix in {".vo", ".vos", ".vok", ".glob", ".aux", ".pyc"}):
                    continue
                path = os.path.join(directory, name)
                try:
                    info = os.stat(path)
                except FileNotFoundError:
                    entries.append((path, None))
                    continue
                if products and suffix == ".vos" and info.st_size == 0:
                    continue
                entries.append((path, info.st_ino, info.st_size,
                                info.st_ctime_ns, info.st_mtime_ns))
    return fingerprint(sorted(entries))


def editor_sources():
    return editor_stamp([(Path("."), False)])


def editor_products():
    external = Path(os.environ["TROCQ_BUILD_ROCQPATH"])
    roots = (DUNE / "default", DUNE / "install", PREFIX, external / "elpi", external / "elpi_elpi")
    return fingerprint([toolchain("mutable"), editor_stamp([(root, True) for root in roots])])


def editor_session(identity, products, inputs, env):
    # Locate Library reports physical object paths. Findlib public package
    # names identify dynamically loaded native archives in Print ML Modules.
    libraries = {str((DUNE / name).resolve()): value for name, value in products.items()
                 if name.endswith((".vo", ".vos"))}
    installed = read_record(Path(env["TROCQ_PREFIX"]) / BACKEND_RECORD).get("files", {})
    libraries.update({str(PREFIX / name): value for name, value in installed.items()
                      if name.endswith(".vo")})
    external = Path(os.environ["TROCQ_BUILD_ROCQPATH"])
    for theory in ("elpi", "elpi_elpi"):
        libraries.update({str(p.resolve()): digest(p.resolve())
                          for p in (external / theory).rglob("*.vo")})
    plugins = {}
    lib = DUNE / "install/default/lib"
    for archive in (lib / "HoTTM").rglob("*.cmxs"):
        package = ".".join(archive.parent.relative_to(lib).parts)
        plugins[package] = digest(archive.resolve())
    return {"context": [identity, str(DUNE)], "sources": inputs, "products": editor_products(),
            "libraries": libraries, "plugins": plugins,
            "environment": {k: env[k] for k in ("DUNE_BUILD_DIR", "DUNE_CACHE", "OCAMLPATH",
                                                 "ROCQPATH", "TROCQ_PREFIX")},
            "elpi": fingerprint({p: v for p, v in installed.items() if p.endswith(".elpi")})}


def checkpoint(context, dependency, state_path, db, backup):
    db_digest = digest(db)
    if not backup.is_file() or db_digest != digest(backup):
        temp = backup.with_suffix(".tmp")
        shutil.copyfile(db, temp)
        temp.replace(backup)
    products = dune_files()
    save_record(state_path, {"context": context, "db": db_digest,
                             "backend": dependency, "files": products})
    return products


def bootstrap_environment():
    # Dune requires the external theory's directory to exist. The stable
    # prefix has no Trocq imports. Keep stale vendor objects off its load path.
    prefix = CACHE / "bootstrap"
    theory = prefix / "Trocq"
    if (prefix.is_symlink() or (prefix.exists() and
            (not prefix.is_dir() or set(prefix.iterdir()) != {theory} or
             theory.is_symlink() or not theory.is_dir() or any(theory.iterdir())))):
        remove(prefix)
    theory.mkdir(parents=True, exist_ok=True)
    separator = os.environ.get("HOTTM_PATH_SEPARATOR", os.pathsep)
    rocqpath = separator.join([str(prefix), os.environ["TROCQ_BUILD_ROCQPATH"]])
    return dict(os.environ, TROCQ_PREFIX=str(prefix), ROCQPATH=rocqpath)


def prepare_backend(command, identity, previous, db):
    cold = not (PREFIX / "Trocq/generic/Trocq.vo").is_file()
    if cold:
        env = bootstrap_environment()
        make(command, "_bootstrap", "ROCQPATH=" + env["ROCQPATH"], "TROCQ_PREFIX=" + env["TROCQ_PREFIX"])
    else:
        make(command, "_bootstrap")
    dependency = backend(command, identity)
    if cold:
        # The first Dune invocation uses a provisional external theory path.
        # Settle its rules with the installed path before accepting the cache.
        before = bootstrap_objects()
        make(command, "_bootstrap")
        if before != bootstrap_objects():
            dependency = backend(command, identity)
    if previous is not None and previous != dependency:
        # rocqdep can omit installed libraries. Reconsider the Dune graph
        # when the verified external objects change under the same prefix.
        db.unlink(missing_ok=True)
        (DUNE / ".digest-db").unlink(missing_ok=True)
        # Reestablish the plugin installation before any Rocq consumer runs.
        # This also recreates the rule DB when trocq is the only goal.
        make(command, "_plugins")
    return dependency


def run(command, goals):
    # Recursive Make inherits the jobserver. Dune 3.23 accepts a numeric
    # limit via DUNE_JOBS and otherwise chooses its own parallelism.
    jobs = re.search(r"(?:^|\s)-j\s*(\d+)(?:\s|$)", os.environ.get("MAKEFLAGS", ""))
    if jobs:
        os.environ["DUNE_JOBS"] = jobs[1]
    if goals & {"file", "rocq-deps"}:
        path = Path(os.environ.get("HOTTM_FILE", "")).resolve()
        if not (path.suffix == ".v" and path.is_relative_to(Path.cwd()) and path.is_file()):
            sys.exit("Set HOTTM_FILE to a .v source in this checkout.")
        source = "./" + str(path.relative_to(Path.cwd()))
    inputs = editor_sources() if "rocq-deps" in goals else None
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
    env = os.environ.copy()
    dependency = state.get("backend")
    early = bool(goals) and goals <= {"file", "rocq-deps"} and source[2:] in BOOTSTRAP_SOURCES
    if early:
        # This prefix is the input to Trocq. Building its consumers here
        # would prevent editing an unfinished foundational declaration.
        make(command, "_plugins")
        env = bootstrap_environment()
    else:
        dependency = prepare_backend(command, identity, dependency, db)
    if goals & {"file", "rocq-deps"} and (not state or state.get("backend") != dependency):
        # A syntax error in the first edited proof must not discard a verified
        # native installation and bootstrap on the following invocation.
        checkpoint(context, dependency, state_path, db, backup)
    for target in ("foundations", "all", "integration", "check-kernel"):
        if target in goals:
            make(command, "_" + target)
    if "file" in goals:
        subprocess.run(["dune", "build", "--root", ".", source + "o"], env=env, check=True)
    if "rocq-deps" in goals:
        # Dune prepares exactly the session it would launch, even if the
        # visited proof is unfinished. Include the actual toplevel flags in
        # the compatibility check (load paths and theory flags can change).
        launcher = Path("Infra/emacs/hottm-pg-dune-top").resolve()
        flags = subprocess.check_output(
            ["dune", "rocq", "top", "--root", ".", "--toplevel", launcher, source],
            env=dict(env, HOTTM_PG_PRINT_ARGS="1"))
    products = checkpoint(context, dependency, state_path, db, backup)
    if inputs is not None:
        if inputs != editor_sources():
            sys.exit("HoTTM sources changed during dependency preparation. Repeat the command.")
        # Return this invocation's snapshot while still holding the lock.
        session = editor_session(identity, products, inputs, env)
        session["flags"] = hashlib.sha256(flags).hexdigest()
        print("HOTTM_SESSION " + json.dumps(session), flush=True)


if __name__ == "__main__":
    if sys.argv[1:] == ["--print-build-root"]:
        print(BUILD)
        sys.exit(0)
    if sys.argv[1:] == ["--print-bootstrap-sources"]:
        for name in BOOTSTRAP_SOURCES:
            print(name)
        sys.exit(0)
    CACHE.mkdir(parents=True, exist_ok=True)
    lock = FileLock(str(CACHE / "live.lock"))
    if sys.argv[1:] == ["--editor-status"]:
        from filelock import Timeout
        try:
            with lock.acquire(timeout=0):
                print(editor_sources(), editor_products())
        except Timeout:
            sys.exit("HoTTM build in progress. Continue after it finishes.")
        sys.exit(0)
    with lock:
        try:
            run(sys.argv[1], set(sys.argv[2:]))
        except subprocess.CalledProcessError as error:
            sys.exit(error.returncode)
