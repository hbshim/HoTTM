"""Guard the two incremental build systems at their shared library boundary."""

import hashlib
import json
import os
from pathlib import Path
import re
import runpy
import shutil
import subprocess
import sys
import time
import uuid

from filelock import FileLock, Timeout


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
TOOLS = Path(__file__).resolve().parent
BACKEND_RECORD = ".hottm-backend.json"
# These are the only foundational objects against which the transfer theory is built.
BOOTSTRAP_SOURCES = (
    *("Infra/Tactics/" + name + ".v" for name in (
        "TacticEnv", "elim", "Concat", "refl", "lhs", "rhs", "inverse", "construct",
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
    programs = ("rocq", "ocamlc", "ocamlopt", "ocamlfind", "dune",
                "cc", "as", "ar", "ranlib", "ld")
    executables = {}
    for program in (*programs, "python3", "make"):
        path = shutil.which(program)
        if path:
            info = os.stat(path)
            executables[program] = (os.path.realpath(path), info.st_ino, info.st_size,
                                    info.st_ctime_ns, info.st_mtime_ns)
        else:
            executables[program] = None
    config = {name: os.environ.get(name, "") for name in
              ("TROCQ_BUILD_OCAMLPATH", "OCAMLPARAM",
               "OCAMLFIND_CONF", "NIX_CFLAGS_COMPILE", "NIX_LDFLAGS",
               "ROCQLIB", "ROCQRUNTIMELIB", "OCAMLLIB", "CAML_LD_LIBRARY_PATH",
               "HOTTM_PATH_SEPARATOR")}
    config["HOTTM_UNIVERSES"] = os.environ.get("HOTTM_UNIVERSES", "on")
    config["HOTTM_PATH_SEPARATOR"] = os.environ.get("HOTTM_PATH_SEPARATOR", os.pathsep)
    return fingerprint([generation, executables, config])


def installed_files(prefix):
    return {str(p.relative_to(prefix)): digest(p) for p in files(prefix)
            if p != prefix / BACKEND_RECORD}


def bootstrap_objects():
    return {name: digest(obj) for name in BOOTSTRAP_SOURCES
            if (obj := (DUNE / "default" / name).with_suffix(".vo")).is_file()}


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
    def check_walk(error):
        if not isinstance(error, FileNotFoundError):
            raise error

    for root, products in roots:
        for directory, dirs, names in os.walk(root, onerror=check_walk):
            if not products:
                dirs[:] = [d for d in dirs if not d.startswith((".", "_build"))
                           and d not in {"bak", "vendor"}]
            for subdir in dirs:
                path = os.path.join(directory, subdir)
                if os.path.islink(path):
                    entries.append((path, os.readlink(path)))
            for name in names:
                suffix = os.path.splitext(name)[1]
                if products:
                    if suffix not in {".vo", ".vos", ".cmxs"} and name != "META":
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
    roots = (DUNE / "default", DUNE / "install", PREFIX, CACHE / "bootstrap")
    return fingerprint([toolchain("mutable"), editor_stamp([(root, True) for root in roots])])


def editor_session(identity, products, inputs, env):
    # Locate Library reports physical object paths. Findlib public package
    # names identify dynamically loaded native archives in Print ML Modules.
    libraries = {str((DUNE / name).resolve()): value for name, value in products.items()
                 if name.endswith((".vo", ".vos"))}
    installed = read_record(Path(env["TROCQ_PREFIX"]) / BACKEND_RECORD).get("files", {})
    libraries.update({str(Path(env["TROCQ_PREFIX"]) / name): value for name, value in installed.items()
                      if name.endswith(".vo")})
    plugins = {}
    lib = DUNE / "install/default/lib"
    for archive in (lib / "HoTTM").rglob("*.cmxs"):
        package = ".".join(archive.parent.relative_to(lib).parts)
        plugins[package] = digest(archive.resolve())
    return {"context": [identity, str(DUNE)], "sources": inputs, "products": editor_products(),
            "libraries": libraries, "plugins": plugins,
            "environment": {k: env[k] for k in ("DUNE_BUILD_DIR", "DUNE_CACHE", "OCAMLPATH",
                                                 "ROCQPATH", "TROCQ_PREFIX")}}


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


def ltac2_inputs(identity):
    if "version 9.1.1" not in subprocess.check_output(["rocq", "-v"], text=True):
        raise RuntimeError("The Ltac2 source adaptation requires Rocq 9.1.1")
    src = runpy.run_path(str(TOOLS / "native-ltac2.py"))["source_directory"]()
    key = fingerprint([identity, digest(TOOLS / "native-ltac2.py"), digest(Path(__file__)),
                       {p.name: digest(p.resolve()) for p in src.glob("*.v")}])
    return src, key


def run_at(work):
    def invoke(*args, capture=False):
        return subprocess.run(args, cwd=work, check=True, text=True,
                              stdout=subprocess.PIPE if capture else None).stdout
    return invoke


def verified(prefix, key):
    if prefix.is_symlink() or (prefix / BACKEND_RECORD).is_symlink():
        return None
    record = read_record(prefix / BACKEND_RECORD)
    if (record.get("ltac2") == key and (prefix / "Ltac2/Ltac2.vo").is_file()
            and record.get("files") == installed_files(prefix)):
        return record
    return None


def publish(stage, prefix, record):
    record["files"] = installed_files(stage)
    save_record(stage / BACKEND_RECORD, record)
    previous = prefix.with_suffix(".previous")
    remove(previous)
    if prefix.is_symlink() or prefix.exists():
        prefix.rename(previous)
    try:
        stage.rename(prefix)
    except OSError:
        if previous.exists() or previous.is_symlink():
            previous.rename(prefix)
        raise
    remove(previous)
    return record


def bootstrap_environment(identity):
    # Never expose stale Trocq objects while editing the early foundation.
    prefix = CACHE / "bootstrap"
    src, key = ltac2_inputs(identity)
    if not (verified(prefix, key) and (prefix / "Trocq").is_dir()
            and not (prefix / "Trocq").is_symlink() and not any((prefix / "Trocq").iterdir())):
        print("Rebuilding Ltac2 from Rocq 9.1.1 sources under -boot.", flush=True)
        stage = CACHE / "ltac2-build"
        remove(stage)
        stage.mkdir()
        (stage / "Trocq").mkdir()
        runpy.run_path(str(TOOLS / "native-ltac2.py"))["copy_ltac2"](src, stage / "Ltac2")
        invoke = run_at(stage)
        flags = ["-boot", "-noinit", "-R", "Ltac2", "Ltac2"]
        files = sorted(p.relative_to(stage) for p in (stage / "Ltac2").glob("*.v"))
        order = invoke("rocq", "dep", *flags, "-sort", *files, capture=True).split()
        if len(order) != 38 or set(map(Path, order)) != set(files):
            raise ValueError("Unexpected Ltac2 dependency inventory")
        for path in order:
            invoke("rocq", "c", "-q", *flags, path)
        publish(stage, prefix, {"ltac2": key})
    return dict(os.environ, TROCQ_PREFIX=str(prefix), ROCQPATH="")


def load_backend(prefix):
    return subprocess.run(
        ["rocq", "repl", "-q", "-boot", "-noinit", "-batch",
         "-R", prefix / "Ltac2", "Ltac2", "-R", prefix / "Trocq", "Trocq",
         "-Q", FOUNDATION, "HoTTM.Foundation", "-Q", DUNE / "default/Infra", "HoTTM.Infra",
         "-require", "Trocq.Trocq", "-require", "Trocq.TypeWitness", "-require", "Trocq.RelPaths",
         "-require", "Trocq.Relnm", "-require", "Trocq.TrocqLtac2"])


def prepare_backend(command, identity, previous, db):
    theory = runpy.run_path(str(TOOLS / "native-transfer.py"))
    _, key = ltac2_inputs(identity)
    record = verified(PREFIX, key)
    if record is None:
        early = Path(bootstrap_environment(identity)["TROCQ_PREFIX"])
        # On first installation keep Dune's -R arguments identical across
        # both bootstrap checks. Only verified Ltac2 and an empty Trocq are
        # visible through this temporary link under the build lock.
        try:
            PREFIX.symlink_to(early, target_is_directory=True)
        except FileExistsError:
            # Never follow or replace a pre-existing, unverified installation
            # until the staged backend has passed its load check.
            make(command, "_bootstrap", "TROCQ_PREFIX=" + str(early))
        else:
            try:
                make(command, "_bootstrap")
            finally:
                if PREFIX.readlink() != early:
                    raise RuntimeError("Unexpected bootstrap link target")
                PREFIX.unlink()
    else:
        make(command, "_bootstrap")
    sources = [TOOLS / "native-transfer.py", Path("Infra/plugin/trocq_class.ml"),
               Path("Infra/plugin/trocq_generate.ml"),
               *(theory["THEORY"] / name for name in theory["inputs"]())]
    inputs = fingerprint([key, {str(p): digest(p.resolve()) for p in sources}, bootstrap_objects()])
    if not (record and record.get("inputs") == inputs and load_backend(PREFIX).returncode == 0):
        print("Building Trocq from source against the active Dune foundation.", flush=True)
        early = Path(bootstrap_environment(identity)["TROCQ_PREFIX"])
        stage = CACHE / "native-install"
        remove(stage)
        stage.mkdir()
        shutil.copytree(early / "Ltac2", stage / "Ltac2")
        invoke = run_at(stage)
        theory["generate"](stage, invoke)
        for module in theory["MODULES"]:
            invoke("rocq", "c", "-q", "-boot", "-noinit", "-R", "Ltac2", "Ltac2",
                   "-R", "Trocq", "Trocq", "-Q", FOUNDATION, "HoTTM.Foundation",
                   "-Q", DUNE / "default/Infra", "HoTTM.Infra",
                   "-require-import", "HoTTM.Foundation.Notations",
                   "-require-import", "HoTTM.Infra.TrocqPointwise", f"Trocq/{module}.v")
        load_backend(stage).check_returncode()
        record = publish(stage, PREFIX, {"ltac2": key, "inputs": inputs})
        before = bootstrap_objects()
        make(command, "_bootstrap")
        if before != bootstrap_objects():
            raise RuntimeError("Foundation changed during native installation. Retry from the new prefix.")
    dependency = fingerprint({p: d for p, d in record["files"].items() if p.endswith(".vo")})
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
        # A failed first compilation can leave an incomplete index. Discard
        # it before comparing with the checkpoint. No verified output was
        # lost if neither snapshot contains the corresponding object.
        for name in products.keys() - expected.keys():
            if name.endswith(".glob"):
                obj = name.removesuffix(".glob") + ".vo"
                if obj not in products and obj not in expected:
                    print("Discarding incomplete Rocq index:", name, flush=True)
                    remove(DUNE / name)
                    del products[name]
        if expected != products:
            # Dune trusts its multi-output rule records even when a synced
            # target is missing. Dropping only the file-digest DB is insufficient.
            changed = sorted(name for name in expected.keys() | products.keys()
                             if expected.get(name) != products.get(name))
            print(f"Refreshing Dune rules after {len(changed)} product changes: "
                  + ", ".join(changed[:4]), flush=True)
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
        env = bootstrap_environment(identity)
        make(command, "_plugins", "TROCQ_PREFIX=" + env["TROCQ_PREFIX"])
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
        print("Preparing Dune dependencies and launch flags.", flush=True)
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


def editor_status(lock):
    """One nonblocking, guarded sample. Never retain validity between calls."""
    try:
        with lock.acquire(timeout=0):
            return f"{editor_sources()} {editor_products()}"
    except Timeout:
        return "busy"


def serve_editor(lock):
    # One private pipe per physical checkout. No socket, build or command API.
    script = Path(__file__).resolve()
    original = digest(script)
    checkout = Path.cwd()
    for line in sys.stdin:
        if not re.fullmatch(r"[0-9]{1,20}\n", line):
            sys.exit("Invalid editor request")
        if checkout != Path.cwd() or digest(script) != original:
            sys.exit("HoTTM status helper changed. Repeat the command.")
        print(line.rstrip(), editor_status(lock), flush=True)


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
    if sys.argv[1:] == ["--editor-server"]:
        serve_editor(lock)
        sys.exit(0)
    if sys.argv[1:] == ["--editor-status"]:
        status = editor_status(lock)
        if status == "busy":
            sys.exit("HoTTM build in progress. Continue after it finishes.")
        print(status)
        sys.exit(0)
    editor = "rocq-deps" in sys.argv[2:]
    started = time.monotonic()
    if editor:
        print("Waiting for the HoTTM build lock.", flush=True)
    with lock:
        acquired = time.monotonic()
        if editor:
            print(f"Build lock acquired after {acquired - started:.3f}s. Checking products.", flush=True)
        try:
            run(sys.argv[1], set(sys.argv[2:]))
        except subprocess.CalledProcessError as error:
            sys.exit(error.returncode)
        finally:
            if editor:
                print(f"Guarded preparation took {time.monotonic() - acquired:.3f}s.", flush=True)
