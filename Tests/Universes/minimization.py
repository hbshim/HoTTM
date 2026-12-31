"""Check the public sentence entry, fresh clients and kernel, in isolated files."""
import argparse
import os
from pathlib import Path
import subprocess
import sys
import time
from string import Template
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools/universes"))
from native import build_plugin, environment, native_paths, read_rows
from sharing import compile_source

ARITHMETIC = ("HoTTM.Mathematics.Arithmetic.FormalDifferences.",
              "HoTTM.Mathematics.Arithmetic.IntegerFactorization.",
              "HoTTM.Mathematics.NumberTheory.FundamentalTheoremOfArithmetic.",
              "HoTTM.Mathematics.NumberTheory.FermatLittleTheorem.")


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def fixtures(work, default):
    declarations, controls, uses = [], [], []
    for n in range(1, 33):
        for mode, op in (("free", "divert"), ("strict", "carry"), ("raw", "divert")):
            body = "refl x"
            for _ in range(n):
                body = f"{op} A x ({body})"
            name = f"{mode}{n}"
            group = controls if mode == "raw" else declarations
            group.append(f"Definition {name} (A : Type) (x : A) : x = x := {body}.")
            uses.append(f"Definition twice_{name} (A : Type) (x : A) := "
                        f"Eq.concat ({name} A x) ({name} A x).")
        uses.append(f"Example agree{n} (A : Type) (x : A) : "
                    f"twice_free{n} A x = twice_raw{n} A x := refl _.")
    for name in ("Automatic", "AutomaticUse"):
        source = Template((HERE / (name + ".v.in")).read_text()).substitute(
            GROWTH="\n".join(declarations), CONTROLS="\n".join(controls), CALLERS="\n".join(uses))
        if name == "Automatic" and default == "off":
            source = source.replace("Definition independently", "Local Set HoTTM Minimize Universes.\n"
                                    "Definition independently")
        (work / (name + ".v")).write_text(source)


def reject_collapsed(work, flags, env):
    # Give the common-height theorem exactly the accepted closed contract.
    # A parser error, missing name, timeout or unrelated type error must fail.
    source = (work / "Topology.v").read_text()
    interface = source.split("Definition diverse", 1)[1].split(":=", 1)[0]
    negative = ("From HoTTM.Mathematics.Topology Require Import Interior.\nRequire Import Topology.\n"
                "Definition collapsed" + interface +
                ":= common@{u20 u16 u17 u21 u22 u23 u24 u18 u19 u u12 u13} T A B.\n")
    (work / "Collapsed.v").write_text(negative)
    start = time.monotonic()
    result = subprocess.run(["rocq", "compile", "-q", "-noinit", *flags, "Collapsed.v"],
                            cwd=work, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (work / "Collapsed.log").write_text(result.stdout)
    required = {"u < u6", "u < u9", "u6 < u13", "u = u3", "u = u4", "u = u5",
                "u6 = u9", "u6 = u12"}
    require(result.returncode != 0 and "Universe constraints are not implied" in result.stdout
            and required <= set(result.stdout.splitlines()), result.stdout)
    print(f"Independent topology rejection={time.monotonic()-start:.3f}", flush=True)


def check(work, build, default, arithmetic=True):
    fixtures(work, default)
    roots = ["Automatic.", "AutomaticUse."]
    modules = ["Automatic", "AutomaticUse"]
    if arithmetic:
        modules.extend(["Arithmetic", "Topology"])
        roots.append("Topology.")
        (work / "Topology.v").write_bytes((HERE / "Topology.v.in").read_bytes())
        roots.extend(["Arithmetic.", *ARITHMETIC])
        (work / "Arithmetic.v").write_bytes((HERE / "Arithmetic.v.in").read_bytes())
    for module in modules:
        start = time.monotonic()
        out = compile_source(work, build, module + ".v", roots)
        print(module, f"compile={time.monotonic()-start:.3f}", flush=True)
        (work / (module + ".log")).write_text(out)
        if module == "Automatic":
            for token in ("hidden unchanged: constrained context", "reveal unchanged: constrained context",
                          "blocked unchanged: failed open conversion",
                          "exhausted unchanged: trial budget exhausted", "raw32 unchanged: disabled"):
                require(token in out, token)
        if module == "AutomaticUse":
            require(out.count("Closed under the global context") == 2 and out.count("Axioms:") == 2, out)
        if module == "Arithmetic":
            groups = out.split("Axioms:")[1:]
            require(len(groups) == 5 and len({g.strip() for g in groups}) == 1, out)
            for name in ("ua_counit", "ua", "FreeEqualityGroupoid.mor"):
                require(name + " :" in groups[0], out)
    flags = [*native_paths(), "-R", build, "HoTTM", "-Q", work, ""]
    env = environment(work, roots)
    source = work / "Read.v"
    selected = ["Automatic." + name for name in
                ("default_marker", "independently", "exhausted", "hidden", "reveal", "blocked",
                 "tower", "scripted", "reviewed", "inferred", "explicit", "named", "plain")]
    selected.extend("Automatic." + stem + str(i) for i in range(1, 33)
                    for stem in ("free", "strict", "raw"))
    selected.extend("AutomaticUse.twice_" + n.split(".")[1] for n in selected[-96:])
    if arithmetic:
        selected.extend(["Topology.common", "Topology.diverse", "Topology.unrestricted",
                         "Arithmetic.once", "Arithmetic.twice", "Arithmetic.power_once",
                         "Arithmetic.power_twice", ARITHMETIC[0] + "abs_mul",
                         ARITHMETIC[1] + "abs_product", ARITHMETIC[1] + "normalize_factorization",
                         ARITHMETIC[2] + "fundamental_theorem_of_arithmetic",
                         ARITHMETIC[3] + "fermat_little_theorem"])
    source.write_text("Require " + " ".join(modules) + '.\nDeclare ML Module "hottm-costs.plugin".\n'
                      "Inspect Universe Costs.\nSet Printing Universes.\nSet Printing Width 120.\n"
                      + "".join(f"About {name}.\n" for name in selected))
    contexts = subprocess.run(["rocq", "repl", "-q", "-noinit", "-batch", *flags, "-l", source],
                              cwd=work, env=env, check=True, text=True, stdout=subprocess.PIPE).stdout
    require("not a defined object" not in contexts and contexts.count("is transparent") == len(selected),
            "Missing or opaque declaration in fresh client")
    (work / "ordered.txt").write_text(contexts)
    rows = read_rows(work / "costs.tsv")
    def width(key, n):
        row = rows[key]
        require(row["levels"] == n and row["kind"] == "transparent", (key, row))
    for n in range(1, 33):
        for stem, single, double in (("free", 1, 1), ("raw", n+1, 2*n+1), ("strict", 2, 2)):
            width(f"Automatic.{stem}{n}", single)
            width(f"AutomaticUse.twice_{stem}{n}", double)
    for key, n in {"exhausted": 3, "hidden": 2, "blocked": 1, "plain": 0, "reveal": 2, "independently": 2,
                   "reviewed": 1, "scripted": 2, "inferred": 2, "tower": 3}.items():
        width("Automatic." + key, n)
    width("Automatic.default_marker", 1 if default == "on" else 2)
    if arithmetic:
        reject_collapsed(work, flags, env)
        width("Topology.common", 12)
        width("Topology.unrestricted", 26)
        width("Topology.diverse", 24)
        reviewed = {"abs_mul": 18, "abs_product": 5, "normalize_factorization": 59,
                    "fundamental_theorem_of_arithmetic": 525, "fermat_little_theorem": 1373}
        for name in (*reviewed, "once", "twice", "power_once", "power_twice"):
            key, = [k for k in rows if k.endswith("." + name)]
            row = rows[key]
            if name in reviewed:
                require(row["levels"] <= reviewed[name], (key, row))
            print(name, row["levels"], row["interface"], row["constraints"], row["body_entries"])
    session = subprocess.run(["rocq", "repl", "-q", "-noinit", *flags], cwd=work, env=env,
                             input=(HERE / "Session.v.in").read_text(), stdout=subprocess.PIPE,
                             stderr=subprocess.STDOUT, text=True, check=True).stdout
    (work / "session.log").write_text(session)
    require("Error:" not in session and session.count("chosen validated") == 2
            and session.count("interactive validated") == 2 and "control validated" in session
            and "control unchanged: disabled" in session, session)
    start = time.monotonic()
    result = subprocess.run(["rocq", "check", "-silent", "-o", *flags, *modules],
                            cwd=work, env=env, check=True, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True)
    print(f"kernel={time.monotonic()-start:.3f}")
    (work / "kernel.log").write_text(result.stdout)
    from kernel_context import check_kernel_context
    check_kernel_context(result.stdout, mathematics=arithmetic)
    print("Universe minimization and fresh imports passed, including 33/65 to 1.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--terms-only", action="store_true")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="hottm-minimize-") as tmp:
        work = args.output.resolve() if args.output else Path(tmp)
        if args.output:
            work.mkdir()
        build_plugin(work, "hottm-costs", HERE / "costs.mlg")
        check(work, Path(os.environ["DUNE_BUILD_DIR"]) / "default",
              os.environ.get("HOTTM_UNIVERSES", "on"), not args.terms_only)
