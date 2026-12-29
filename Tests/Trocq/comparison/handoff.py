"""Historical provider handoff fixture. Run only in the comparison suite."""

VENDOR = Path("vendor/trocq")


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
