"""Read Rocq's parsed sentences, globalization ranges and discharged declarations."""

import concurrent.futures
import gzip
import hashlib
import json
import os
import shutil
import subprocess
import tempfile
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
PREFIX = b'Declare ML Module "hottm-outline.reader".\n'
SUFFIX = b"\nSet Printing Universes.\nHoTTMOutlineFinish.\n"
UPSTREAM = {"flt3_step", "int_to_Zp", "square_and_cube_mod7", "Vector_tuple"}


def run(args, cwd=ROOT, env=None):
    result = subprocess.run(
        args,
        cwd=cwd,
        env=env,
        stdout=subprocess.PIPE,
        stderr=subprocess.STDOUT,
        check=False,
    )
    if result.returncode:
        raise RuntimeError(
            f"Exit {result.returncode}: {' '.join(map(str, args))}\n"
            + result.stdout.decode(errors="replace")[-3500:]
        )
    return result.stdout


def tracked():
    return [
        Path(os.fsdecode(item))
        for item in run(["git", "ls-files", "-z", "*.v"]).split(b"\0")
        if item
    ]


def sources():
    index = {}
    aliases = {}
    for path in tracked():
        actual = (ROOT / path).resolve().relative_to(ROOT)
        if actual != path:
            aliases[str(path)] = str(actual)
            continue
        if path.parts[:3] == ("vendor", "trocq", "examples") and path.stem in UPSTREAM:
            index[str(path)] = None
        elif path.parts[:3] == ("vendor", "trocq", "examples"):
            index[str(path)] = "Trocq_examples." + path.stem
        elif path.parts[:3] == ("vendor", "trocq", "tests"):
            index[str(path)] = "Top." + ".".join(path.with_suffix("").parts[3:])
        elif path.parts[:2] == ("vendor", "trocq"):
            tail = (
                path.with_suffix("").parts[3:]
                if path.parts[2] == "std"
                else path.with_suffix("").parts[2:]
            )
            index[str(path)] = "Trocq." + (
                path.stem if tail[:2] == ("generic", "inductives") else ".".join(tail)
            )
        elif path.parts[:2] == ("Tests", "HIT"):
            index[str(path)] = "HoTTM.HITTests." + path.stem
        elif path.parts[:2] == ("Tests", "StructureNamespaces"):
            index[str(path)] = "HoTTMNamespaceTests." + path.stem
        else:
            index[str(path)] = "HoTTM." + ".".join(path.with_suffix("").parts)
    return index, aliases


def records(data):
    pos = 0
    while pos < len(data):
        record = []
        while data[pos] != 10:
            colon = data.index(b":", pos)
            end = colon + 1 + int(data[pos:colon])
            record.append(data[colon + 1 : end].decode())
            pos = end
        pos += 1
        yield record


def compile_reader(work):
    plugin = work / "hottm-outline"
    plugin.mkdir()
    shutil.copyfile(HERE / "outline.mlg", plugin / "outline.mlg")
    shutil.copyfile(HERE / "computation.ml", plugin / "computation.ml")
    (plugin / "META").write_text(
        'package "reader" (directory = "." plugin(native) = "outline.cmxs")\n'
    )
    run(["rocq", "preprocess-mlg", "outline.mlg"], plugin)
    run(
        [
            "ocamlfind",
            "ocamlopt",
            "-rectypes",
            "-thread",
            "-shared",
            "-package",
            "rocq-runtime.stm",
            "-o",
            "outline.cmxs",
            "computation.ml",
            "outline.ml",
        ],
        plugin,
    )


def capture(path, lib, work, build, prefix, cache):
    source = (ROOT / path).read_bytes()
    unit = work / "inspect" / lib / (lib.rsplit(".", 1)[-1] + ".v")
    unit.parent.mkdir(parents=True, exist_ok=True)
    program = source
    expected_failure = None
    if (
        path == "vendor/trocq/tests/inductives/derive_registered_product.v"
        and os.environ.get(
            "TROCQ_BUILD_ROCQ_ELPI_VERSION",
            os.environ.get("TROCQ_ROCQ_ELPI_VERSION", ""),
        ).startswith("3.4.")
    ):
        # The project tests this exact stock-Elpi failure in check-inductives.py.
        # All mathematical declarations precede it. Preserve their native offsets.
        command = b'Elpi derive.param2 "Wrapped".'
        expected_failure = source.index(command)
        program = source[:expected_failure] + source[expected_failure:].replace(
            command, b"Fail " + command, 1
        ).replace(b"Check Wrapped_R.", b"Fail Check Wrapped_R.", 1)
    unit.write_bytes(PREFIX + program + SUFFIX)
    out = unit.with_suffix(".outline")
    glob = unit.with_suffix(".glob")
    own = work / "units"
    args = [
        "rocq",
        "c",
        "-q",
        *(
            []
            if path.startswith("vendor/")
            and not path.startswith("vendor/trocq/examples/")
            else ["-noinit"]
        ),
        "-bytecode-compiler",
        "yes",
        "-Q",
        build,
        "HoTTM",
        "-Q",
        build / "Tests/HIT",
        "HoTTM.HITTests",
        "-Q",
        build / "Tests/StructureNamespaces",
        "HoTTMNamespaceTests",
        "-R",
        prefix / "Trocq",
        "Trocq",
        "-R",
        prefix / "Trocq/Elpi",
        "Trocq.Elpi",
    ]
    # Fixtures import their peers. Keep the ordinary, already-built mathematical
    # libraries authoritative while compiling each instrumented source independently.
    for sub, name in (
        ("HoTTM/Tests/Trocq", "HoTTM.Tests.Trocq"),
        ("Top", "Top"),
        ("Trocq_examples", "Trocq_examples"),
    ):
        (own / sub).mkdir(parents=True, exist_ok=True)
        args += ["-R", own / sub, name]
    args += ["-Q", unit.parent, lib.rsplit(".", 1)[0]]
    env = {
        **os.environ,
        "OCAMLPATH": str(work) + os.pathsep + os.environ.get("OCAMLPATH", ""),
        "HOTTM_OUTLINE_OUTPUT": str(out),
    }
    run([*args, unit], unit.parent, env)
    if lib.startswith(("Top.", "HoTTM.Tests.Trocq.", "Trocq_examples.")):
        peer = (own / Path(*lib.split("."))).with_suffix(".vo")
        peer.parent.mkdir(parents=True, exist_ok=True)
        temp_peer = peer.with_suffix(".part")
        shutil.copyfile(unit.with_suffix(".vo"), temp_peer)
        temp_peer.replace(peer)
    rows = list(records(out.read_bytes()))
    globtext = glob.read_text()
    if not globtext.startswith(
        "DIGEST " + hashlib.md5(unit.read_bytes()).hexdigest() + "\nF" + lib + "\n"
    ):
        raise ValueError(f"Unexpected Rocq globalization file for {lib}")
    item = {
        "lib": lib,
        "rows": rows,
        "glob": globtext,
        "sha": hashlib.sha256(source).hexdigest(),
        "expected_failure": expected_failure,
    }
    cache.parent.mkdir(parents=True, exist_ok=True)
    temp = cache.with_suffix(".tmp")
    with gzip.open(temp, "wt", encoding="utf-8") as f:
        json.dump(item, f, ensure_ascii=False, separators=(",", ":"))
    temp.replace(cache)


def collect(index, cache, jobs):
    build = Path(os.environ["DUNE_BUILD_DIR"]) / "default"
    prefix = Path(os.environ["TROCQ_PREFIX"])
    if not (build / "Foundation.vo").exists():
        raise ValueError("Build HoTTM with make all before generating its reference.")
    files = {path: cache / (lib + ".json.gz") for path, lib in index.items() if lib}
    with tempfile.TemporaryDirectory(prefix="hottm-outline-") as directory:
        work = Path(directory)
        compile_reader(work)
        remaining = [
            path
            for path, file in files.items()
            if not file.exists()
            or path.startswith(
                (
                    "Tests/Trocq/",
                    "vendor/trocq/tests/inductives/",
                    "vendor/trocq/examples/",
                )
            )
        ]
        # Retry dependent fixtures when their peer libraries have become available.
        # Dependencies of an unfinished batch can be anywhere in the source order.
        while remaining:
            failures = {}
            with concurrent.futures.ThreadPoolExecutor(max_workers=jobs) as pool:
                futures = {
                    pool.submit(
                        capture, path, index[path], work, build, prefix, files[path]
                    ): path
                    for path in remaining
                }
                for task in concurrent.futures.as_completed(futures):
                    try:
                        task.result()
                    except (RuntimeError, ValueError) as exc:
                        failures[futures[task]] = str(exc)
            if len(failures) == len(remaining):
                raise RuntimeError(
                    "\n\n".join(f"{p}\n{e}" for p, e in sorted(failures.items()))
                )
            remaining = list(failures)
    return files


def inventory(index, jobs):
    """Reuse only complete captures of this mathematical tree and reader/toolchain."""
    h = hashlib.sha256()
    for part in [
        run(
            [
                "git",
                "ls-files",
                "-s",
                "-z",
                "--",
                "*.v",
                "*.ml",
                "*.mlg",
                "*.elpi",
                "*dune*",
                "flake.*",
                "*Makefile*",
                "*_CoqProject*",
            ]
        ),
        run(["rocq", "-v"]),
        (HERE / "outline.mlg").read_bytes(),
        (HERE / "computation.ml").read_bytes(),
        Path(__file__).read_bytes(),
    ]:
        h.update(part)
        h.update(b"\0")
    base = Path(os.environ["DUNE_BUILD_DIR"]).parent / "mathematical-reference"
    base.mkdir(parents=True, exist_ok=True)
    final = base / h.hexdigest()
    files = {p: final / (lib + ".json.gz") for p, lib in index.items() if lib}
    if not final.is_dir():
        with tempfile.TemporaryDirectory(dir=base, prefix=".capture-") as tmp:
            data = Path(tmp) / "data"
            data.mkdir()
            collect(index, data, jobs)
            try:
                data.rename(final)
            except OSError:
                if not final.is_dir():
                    raise
    if not all(file.is_file() for file in files.values()):
        raise ValueError("Incomplete reference cache: " + str(final))
    return files
