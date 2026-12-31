"""Exercise Dune's compiler, dependency scanner and toplevel under -boot.

The flags alone do not suffice. With its default standard library Dune adds
an explicit -R .../theories Corelib even when Rocq is told to use -boot.
"""
import argparse
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]


def client(name, previous, graph):
    source = """From HoTTM.Infra Require Import TrocqBridge.
Fail Require Corelib.Init.Ltac.
Fail Require Corelib.Init.Logic.
Fail Require Corelib.Init.Datatypes.
Fail Require elpi.elpi.
"""
    if previous:
        source += f"Fail Check {previous}_graph.\n"
    source += f"""Trocq Map Definition {name} (C : Category) : QuiverH := Category.quiver C.
Trocq Print Graph {name}.
Definition underlying (c : Category) : QuiverH.
Proof.
  let r := trocq_graph constr:({name}) in
  trocq_relation $r in c as q. exact q.
Defined.
Example computes : underlying = Category.quiver := refl _.
"""
    if graph:
        source += f"""From HoTTM.Infra Require Import TrocqHITTranslation.
Inductive {name}Segment :=
  | west : {name}Segment | east : {name}Segment; seam : west = east.
Check {name}Segment_rect_beta_seam.
"""
    return source + "Trocq Check Isolation.\nPrint LoadPath.\nPrint Libraries.\n"


def check_reload(work, run, args):
    # Exercise a native generator edit in this disposable Dune project only.
    plugin = work / "Infra/plugin"
    plugin.mkdir(parents=True)
    for src in (ROOT / "Infra/plugin").iterdir():
        if src.suffix in {".ml", ".mli", ".mlg"} or src.name == "dune":
            shutil.copyfile(src, plugin / src.name)
    # The project rule makes the plugin archives prerequisites of Findlib metadata.
    rules = (ROOT / "dune").read_text()
    metadata = rules[rules.index("(rule\n (target META.HoTTM.template)"):]
    (work / "dune").write_text(f"""(rocq.theory
 (name Probe)
 (stdlib no)
 (plugins HoTTM.predicates HoTTM.rewrite)
 (rocqdep_flags (:standard {args}))
 (flags (:standard {args})))
{metadata}""")
    generator = plugin / "derive_inductive_predicates.ml"
    original = generator.read_text()
    run("dune", "build", "--root", ".", "HoTTM.install")
    probe = work / "Probe.v"
    for current, absent in (("pred", "reload_probe"), ("reload_probe", "pred")):
        generator.write_text(original.replace('Id.of_string "pred"', f'Id.of_string "{current}"'))
        probe.write_text(f"""From HoTTM.Foundation Require Import BasicTypes.
Prod Inductive ReloadProbe (A : Type) := make witness : A.
Check ReloadProbe.witness.
Check ReloadProbe.{current}.
Fail Check ReloadProbe.{absent}.
""")
        output = run("dune", "rocq", "top", "--root", ".", "Probe.v", "--", "-batch", "-l", str(probe))
        if "Error:" in output or f"ReloadProbe.{current}" not in output:
            raise ValueError(output)
    print("Verified a native predicate generator edit through a fresh Dune toplevel.", flush=True)


def verify(root, graph):
    runtime = {str(Path(subprocess.check_output(["ocamlfind", "query", name], text=True).strip()).parent)
               for name in ("rocq-runtime", "zarith")}
    plugins = root / "_build/install/default/lib"
    paths = ["-boot"]
    for name in ("HoTTM", "Trocq", "Ltac2"):
        paths.extend(["-R", str(root / name), name])
    args = " ".join(json.dumps(s, ensure_ascii=False) for s in [*paths, "-noinit"])
    with tempfile.TemporaryDirectory(prefix="trocq-dune-") as tmp:
        work = Path(tmp)
        build = work / "_build"
        empty = work / "empty-lib"
        empty.mkdir()
        env = dict(os.environ, ROCQLIB=str(empty), ROCQPATH="", COQPATH="", DUNE_CACHE="disabled",
                   DUNE_BUILD_DIR=str(build), OCAMLPATH=os.pathsep.join([str(plugins), *sorted(runtime)]))
        shutil.copyfile(ROOT / "dune-project", work / "dune-project")
        (work / "dune").write_text(f"""(rocq.theory
 (name Probe)
 (stdlib no)
 (rocqdep_flags (:standard {args}))
 (flags (:standard {args})))
""")

        def run(*command):
            result = subprocess.run(command, cwd=work, env=env, text=True, stdout=subprocess.PIPE,
                                    stderr=subprocess.STDOUT)
            if result.returncode:
                raise RuntimeError(result.stdout)
            return result.stdout

        probe = work / "Probe.v"
        previous = None
        for name in ("before_edit", "after_edit"):
            probe.write_text(client(name, previous, graph))
            compiler = run("dune", "build", "--root", ".", "Probe.vo")
            top = run("dune", "rocq", "top", "--root", ".", "Probe.v", "--", "-batch", "-l", str(probe))
            for output in (compiler, top):
                if (re.search(r"(?m)^\s*(?:Corelib|elpi|Trocq\.Elpi)(?:[.\s]|$)", output)
                        or "module-not-found" in output or "Error:" in output
                        or f"Probe.Probe.{name}_graph" not in output
                        or (graph and f"{name}Segment_rect_beta_seam" not in output)):
                    raise ValueError(output)
            run("rocq", "check", "-silent", *paths, "-Q", str(build / "default"), "Probe", "Probe.Probe")
            previous = name
        if graph:
            check_reload(work, run, args)
    print("Verified isolated Dune compile, toplevel, source edit and kernel reload.", flush=True)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path, help="a retained native build")
    parser.add_argument("--graph", action="store_true", help="include HITs after the mathematics stage")
    options = parser.parse_args()
    verify(options.root.resolve(strict=True), options.graph)
