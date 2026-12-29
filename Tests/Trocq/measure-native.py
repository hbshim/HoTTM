"""Paired fresh-process measurements for two already verified installations.

Run in the comparison checkout's shell, pointing --native at a retained
source-only mathematics build. Each trial gets a new directory and the same
source and logical name. Optional Dune timings distinguish a cold client
build from a no-op, a single edit and a fresh toplevel replay. Both libraries
are prebuilt. No editor session is opened.
"""
import argparse
import json
import os
from pathlib import Path
import resource
import shutil
import statistics
import subprocess
import sys
import tempfile
import time

IMPORT = "From HoTTM.Infra Require Import TrocqBridge.\n"
GRAPH = "From HoTTM.Infra Require Import TrocqHITTranslation.\n"
TRANSFER = """
Definition move_{i} (A B : Type) (r : Param44.Rel A B)
  (h : ∏ (x y : A), x = y → x = y) : ∏ (x y : B), x = y → x = y.
Proof. trocq_relation r in h as k. exact k. Defined.
"""
HIT = """
Higher Inductive Interval{i} := | left{i} : Interval{i} | right{i} : Interval{i};
  seam{i} : left{i} = right{i}.
Check Interval{i}_rect_beta_seam{i}.
"""
CLIENTS = {"startup": "", "import": IMPORT,
           "transfer": IMPORT + "".join(TRANSFER.format(i=i) for i in range(8)),
           "graph_import": GRAPH, "graph": GRAPH + "".join(HIT.format(i=i) for i in range(4))}


def trial():
    # Use a fresh parent for every observation. For Dune, peak is the
    # reported child maximum, not a sum across simultaneous processes.
    start = time.monotonic()
    result = subprocess.run(sys.argv[2:], capture_output=True, text=True)
    wall = time.monotonic() - start
    if result.returncode:
        raise SystemExit(result.stdout + result.stderr)
    r = resource.getrusage(resource.RUSAGE_CHILDREN)
    peak = r.ru_maxrss if sys.platform == "darwin" else 1024 * r.ru_maxrss
    print(json.dumps({"wall_s": wall, "cpu_s": r.ru_utime + r.ru_stime, "peak_bytes": peak,
                      "vo_bytes": Path(os.getenv("PROBE_OBJECT", "Probe.vo")).stat().st_size}))


def run(args, env):
    result = subprocess.run([sys.executable, Path(__file__).resolve(), "--trial", *args],
                            cwd=env["PROBE_DIR"], env=env, stdout=subprocess.PIPE, text=True, check=True)
    return json.loads(result.stdout)


def report(key, samples):
    for name, rows in samples.items():
        median = {k: statistics.median(row[k] for row in rows) for k in rows[0]}
        print(json.dumps({"client": key, "backend": name, "median": median, "runs": rows}), flush=True)


def dune_workload(trials, rounds):
    tasks = ("client_cold", "client_noop", "client_edit", "client_top")
    samples = {k: {name: [] for name, _, _ in trials} for k in tasks}
    for i in range(rounds + 1):
        for name, command, environment in trials[::1 if i % 2 else -1]:
            with tempfile.TemporaryDirectory(prefix="trocq-dune-cost-") as tmp:
                work = Path(tmp)
                shutil.copyfile(Path(__file__).resolve().parents[2] / "dune-project", work / "dune-project")
                # Strip "rocq c -q", retaining the exact two load paths.
                flags = " ".join(json.dumps(str(x)) for x in command[3:])
                stdlib = "(stdlib no)" if name == "native" else "(theories Ltac2 elpi_elpi elpi Trocq)"
                (work / "dune").write_text(f"""(rocq.theory
 (name Paired) {stdlib}
 (rocqdep_flags (:standard {flags}))
 (flags (:standard {flags})))
""")
                (work / "Base.v").write_text(IMPORT + GRAPH + HIT.format(i=0))
                source = "From Paired Require Import Base.\n" + IMPORT + TRANSFER.format(i=1)
                probe = work / "Probe.v"
                probe.write_text(source)
                env = dict(environment, PROBE_DIR=tmp, PROBE_OBJECT="_build/default/Probe.vo",
                           DUNE_BUILD_DIR=str(work / "_build"), DUNE_CACHE="disabled")
                build = ["dune", "build", "--root", ".", "Probe.vo"]
                top = ["dune", "rocq", "top", "--root", ".", "Probe.v", "--", "-batch", "-l", str(probe)]
                for key in tasks:
                    if key == "client_edit":
                        probe.write_text(source + TRANSFER.format(i=2) + "Check move_2.\n")
                    result = run(top if key == "client_top" else build, env)
                    if i:
                        samples[key][name].append(result)
    for key, rows in samples.items():
        report(key, rows)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native", required=True, type=Path)
    parser.add_argument("--rounds", default=4, type=int)
    parser.add_argument("--dune", action="store_true", help="also time cold and incremental client builds and replay")
    options = parser.parse_args()
    root = options.native.resolve()
    baseline = Path(os.environ["DUNE_BUILD_DIR"]).resolve() / "default"
    runtime = {str(Path(subprocess.check_output(["ocamlfind", "query", p], text=True).strip()).parent)
               for p in ("rocq-runtime", "zarith")}
    base = ["rocq", "c", "-q", "-noinit"]
    legacy = base + ["-Q", baseline / "Foundation", "HoTTM.Foundation",
                     "-Q", baseline / "Infra", "HoTTM.Infra"]
    native = base + ["-boot", "-R", root / "HoTTM", "HoTTM", "-R", root / "Ltac2", "Ltac2",
                     "-R", root / "Trocq", "Trocq"]
    env = dict(os.environ, ROCQPATH="", COQPATH="",
               OCAMLPATH=os.pathsep.join([str(root / "_build/install/default/lib"), *sorted(runtime)]))
    trials = [("comparison", legacy, os.environ), ("native", native, env)]
    if options.rounds < 1:
        parser.error("At least one measured round is required")
    for key, source in CLIENTS.items():
        samples = {name: [] for name, _, _ in trials}
        for i in range(options.rounds + 1):
            for name, command, environment in trials[::1 if i % 2 else -1]:
                with tempfile.TemporaryDirectory(prefix="trocq-cost-") as tmp:
                    (Path(tmp) / "Probe.v").write_text(source)
                    observation = run([*command, "Probe.v"], dict(environment, PROBE_DIR=tmp))
                    if i:
                        samples[name].append(observation)
        report(key, samples)
    if options.dune:
        dune_workload(trials, options.rounds)


if __name__ == "__main__":
    if sys.argv[1:2] == ["--trial"]:
        trial()
    else:
        main()
