"""Fresh proof, generation, native readout, policy and narrow kernel controls."""
import argparse
import os
from pathlib import Path
from string import Template
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parents[1] / "tools/universes"))
from native import build_plugin, environment, native_paths, read_rows
from policy import baseline, candidate, compare, severity, LIMITS
from sharing import compile_source, prepare


def require(ok, message):
    if not ok:
        raise ValueError(message)


def policy_tests(work, small):
    limits = LIMITS["levels"]
    for a, b, result in [(None, 63, None), (None, 64, "review"), (None, 256, "fail"),
                         (16, 20, None), (64, 80, "review"), (128, 192, "fail"),
                         (10000, 10512, "fail"), (10000, 9950, None)]:
        require(severity(a, b, limits) == result, f"Threshold mismatch at {a} -> {b}")
    old = {f"M.u{i}": dict(small) for i in range(256)}
    new = {n: dict(r, levels=r["levels"] + 8) for n, r in old.items()}
    old["M.shrank"] = dict(small, levels=9000)
    new["M.shrank"] = small
    drift = compare(old, new)["findings"]
    require(drift == [dict(name="*growth*", metric="levels", before=0, after=2048, status="fail")],
            f"Small edits or unrelated savings defeated the drift check: {drift}")
    path = work / "candidate.tsv"
    costs = {"M.small": dict(small, library="M")}
    try:
        candidate(path, " ", ["M"], costs)
    except ValueError:
        pass
    else:
        raise ValueError("Unreasoned baseline accepted")
    candidate(path, "Exercise exact round trip", ["M"], costs)
    require(not compare(baseline(path)[1], costs)["changes"], "Baseline round trip failed")
    try:
        candidate(path, "Cannot replace the baseline", ["M"], costs)
    except FileExistsError:
        pass
    else:
        raise ValueError("Overwrote an existing candidate")
    path.write_bytes(path.read_bytes()[:-1])
    try:
        baseline(path)
    except ValueError:
        pass
    else:
        raise ValueError("Truncated baseline accepted")


def controls(work, build):
    prepare(work, build)
    width = 130
    arg = "(wide@{" + " ".join(["i"] * width) + "} a)"
    text = Template((HERE / "Controls.v.in").read_text()).substitute(
        LEVELS=" ".join(f"u{i}" for i in range(width - 1)),
        NAMES=" ".join(f"x{i}" for i in range(width)), LAST=f"x{width-1}",
        ARGS=" ".join([arg] * width), ARG=arg)
    (work / "Controls.v").write_text(text)
    out = compile_source(work, build, "Controls.v", ("Controls.",))
    require(out.count("Closed under the global context") == 4 and "Axioms:" not in out, out)
    for diagnostic in ("Share 130 copies, saving 16770 universe entries.",
                       "No eligible repeated argument with identical instances.",
                       "The let annotation would consume the saving."):
        require(diagnostic in out, out)
    flags = [*native_paths(), "-R", build, "HoTTM", "-Q", work, ""]
    env = environment(work, ("Controls.",))
    check = subprocess.run(["rocq", "check", "-silent", "-o", *flags, "Controls"], cwd=work, env=env,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True, check=True).stdout
    for marker in ("Axioms: <none>", "type-in-type: <none>", "unsafe (co)fixpoints: <none>",
                   "positivity is assumed: <none>", "Set is predicative", "Rewrite rules are not allowed"):
        require(marker in check, check)
    probe = work / "ReadControls.v"
    probe.write_text('Require Controls.\nDeclare ML Module "hottm-costs.plugin".\nInspect Universe Costs.\n')
    subprocess.run(["rocq", "repl", "-q", "-noinit", "-batch", *flags, "-l", probe],
                   cwd=work, env=env, check=True)
    rows = read_rows(work / "costs.tsv")

    def get(name):
        return rows["Controls." + name]

    def edge(name, head):
        return next(e for e in get(name)["edges"] if e["head"] == "Controls." + head)

    for name in ("Two.Two", "Two.Build_Two", "Two.first", "Two.pred", "Two.first_pred",
                 "Two.Two_rect", "first_completion", "first_computes", "recover"):
        get(name)
    require(get("constraint_only")["constraint_only"] == 1, "Lost a constraint-only parameter")
    require(get("opaque_control")["kind"] == "opaque" and get("opaque_control")["body_entries"] is None,
            "Opaque body incorrectly counted")
    require(get("independent")["levels"] == 3 and get("independent")["strict"] == 2
            and edge("independent", "selected")["distinct"] == 2, "Collapsed independent types")
    require(get("fresh")["levels"] == 259 and edge("fresh", "wide")["distinct"] == 2
            and get("one_choice")["levels"] == 130, "Changed implicit instance behavior")
    require(get("plain")["body_entries"] == 6 and get("automatic")["body_entries"] == 5,
            "Open generated literal did not share its repeated inverse")
    for name in ("equal_cost", "separate"):
        inv = next(e for e in get(name)["edges"] if e["head"].endswith(".Eq.inv"))
        require(inv["uses"] == 2 and inv["distinct"] == 1, f"Unexpected factoring in {name}")
    require(edge("duplicate", "wide")["uses"] == 1, "Generated fields duplicated a witness")
    before, after = get("inflated"), get("repaired")
    require(before["levels"] == after["levels"] == 1 and before["body_entries"] == 16901
            and after["body_entries"] == 131 and edge("inflated", "wide")["distinct"] == 1,
            "Wrong multiplicities or universe arity")
    for name, metric in (("inflated", "body_entries"), ("fresh", "levels")):
        findings = compare({}, {name: get(name)})["findings"]
        require(any(f["metric"] == metric and f["status"] == "fail" for f in findings), str(findings))
    require(not compare({}, {"repaired": after})["findings"], "Repaired client failed")
    policy_tests(work, after)
    print("Controls passed. Gate caught 16,901 entries and 259 parameters. Sharing passed at 131 entries. "
          "Independent orders, generated fields, open higher witnesses and kernel assumptions passed.")


def real_trial(work, build):
    text = (HERE / "RealTrial.v.in").read_text()
    header, proof = text.split("(* REPLAY *)")
    fixed = proof.replace("Definition add_neg ", "Definition specialized ").replace(
        "LocatorSearch.classical_brackets x", "fixed x")
    (work / "RealTrial.v").write_text(header + proof +
        "  Local Monomorphic Definition fixed := LocatorSearch.classical_brackets.\n" + fixed +
        'End Replay.\nPrint Assumptions Replay.add_neg.\nPrint Assumptions Replay.specialized.\n'
        'Declare ML Module "hottm-costs.plugin".\nInspect Universe Costs.\n')
    out = compile_source(work, build, "RealTrial.v", ("RealTrial.",))
    assumptions = out.split("Axioms:")[1:]
    require(len(assumptions) == 2 and assumptions[0].strip() == assumptions[1].strip(), out)
    rows = read_rows(work / "costs.tsv")
    original, fixed, helper = [rows["RealTrial.Replay." + s] for s in ("add_neg", "specialized", "fixed")]
    require(original["levels"] > fixed["levels"] and helper["levels"] == 0
            and all(r["kind"] == "transparent" for r in rows.values()), "Review the real trial")
    print(f"Real trial parameters {original['levels']} -> {fixed['levels']}, "
          f"body entries {original['body_entries']} -> {fixed['body_entries']}, "
          f"fixed helper {helper['body_entries']} entries. Matching assumptions.\n{assumptions[0].strip()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--real-trial", action="store_true", help="also replay the historical cut proof")
    args = parser.parse_args()
    build = Path(os.environ["DUNE_BUILD_DIR"]) / "default"
    with tempfile.TemporaryDirectory(prefix="hottm-cost-controls-") as tmp:
        work = Path(tmp)
        build_plugin(work, "hottm-costs", HERE / "costs.mlg")
        controls(work, build)
        if args.real_trial:
            real_trial(work, build)
