"""Check closure of compiled terms and the universe contexts of the native rules."""
from itertools import product
from pathlib import Path
import runpy
import sys
import tempfile

from audit_contexts import audit_contexts
from native_clients import LEVELS


def audit(root, library, names, **options):
    with tempfile.TemporaryDirectory(prefix="native-contexts-") as work:
        audit_contexts(work, library, names, native_root=root, **options)


def check_terms(root):
    # Include clients declared in separate theories. Load with Require only,
    # so importing a user-facing name cannot conceal a dependency.
    roots = ["Ltac2", "HoTTM", "Trocq", "Demo"]
    if (root / "HoTTMNamespaceTests").is_dir():
        roots.append("HoTTMNamespaceTests")
    paths = ["-boot"]
    modules = []
    for name in roots:
        paths.extend(["-R", root / name, name])
        modules.extend(".".join(p.relative_to(root).with_suffix("").parts)
                       for p in (root / name).rglob("*.vo"))
    owned = tuple(r + "." for r in roots if r != "Ltac2")
    check_references(modules, paths, owned)


def check_references(modules, paths, owned):
    deps = runpy.run_path(str(Path(__file__).resolve().parents[1] /
                              "Integration/mathematical_dependencies.py"))
    rows = deps["inspect_terms"](modules, paths, owned)
    owners = {owner for owner, _, _ in rows}
    for prefix in owned:
        if not any(owner.startswith(prefix) for owner in owners):
            raise ValueError(f"No inspected declarations for {prefix}")
    # No Elpi registry or foreign-equality exception is valid here.
    outside = {(owner, edge) for owner, _, refs in rows for edge in refs.split()
               if edge not in owners}
    if outside:
        raise ValueError(f"External native mathematical dependencies: {sorted(outside)}")
    opaque = sum(kind == "opaque" for _, kind, _ in rows)
    print(f"Checked {len(owners)} native kernel declarations including {opaque} opaque bodies.")


def check(root):
    check_terms(root)
    cases = runpy.run_path(str(Path(__file__).with_name("check-funext.py")))["CASES"]
    high = [f"HighFunctions.transfer_{kind}_44" for kind in ("arrow", "forall")]
    directions = [f"Map{m}_{k}_ext" for k in ("arrow", "forall") for m in ("2b", "3", "4")]
    functions = "HoTTM.Tests.Trocq.FunextExhaustive"
    audit(root, functions, directions + [f"Param{c}_{k}_ext" for k, c in cases]
          + [f"transfer_{k}_{c}" for k, c in cases] + high,
          above={n: {functions + ".FunextExhaustive_lower_bound"} for n in high})

    classes = [m + n for m, n in product(LEVELS, repeat=2)]
    directions = [f"Map{m}_Type{suffix}" for m in LEVELS for suffix in ("44", "_sym44")]
    audit(root, "Demo.SortRules", directions + [f"Param{c}_Type44" for c in classes]
          + [f"type_{c}" for c in classes], imports="Require Import Trocq.TypeWitness.")

    coverage = runpy.run_path(str(Path(__file__).with_name("check-univalence.py")))
    names, _ = coverage["coverage_source"](native=True)
    owners = {"above_core_equality": "UniverseTest", "high_universe_path": "PathTactic",
              "high_universe_hypothesis": "PathTactic", "high_computational_map": "ComputationalTransfer",
              "high_named": "CompanionTransfer", "high_named_equiv": "CompanionTransfer",
              "high_auto": "CompanionTransfer"}
    if set(owners) != coverage["ABOVE_CORE_EQUALITY"]:
        raise ValueError("Check the lower universe of each newly added high instance")
    above = {n: {f"HoTTM.Tests.Trocq.{module}.{module}_lower_bound"} for n, module in owners.items()}
    rules = [f"Param{m}{n}_Type44" if coverage["expected_assumptions"](m, n)
             else f"PParam{m}{n}_Type" for m, n in coverage["CASES"]]
    audit(root, "Demo.UniverseCoverage", [*directions, *rules, *names], above=above,
          imports="Require Import HoTTM.Infra.TrocqBridge HoTTM.Tests.Trocq.UniverseTest "
                  "HoTTM.Tests.Trocq.Frozen.DeMorgan HoTTM.Tests.Trocq.Frozen.LowBit "
                  "HoTTM.Tests.Trocq.NativePathTest HoTTM.Tests.Trocq.PathTactic "
                  "HoTTM.Tests.Trocq.ComputationalTransfer HoTTM.Tests.Trocq.CompanionTransfer.")
    coverage["verify_companion_contexts"](root, "Demo.UniverseCoverage")

    families = ("Forest", "Param_native.One.One", "Param_native.Zero.Zero",
                "Param_native.Nat.Nat", "Param_native.Two.Two", "Param_native.Sum.Sum",
                "Trocq.generic.Param_list.list", "Trocq.generic.Param_option.option",
                "RawTemplate", "TemplatePair")
    binary = ["Forest_R", "fork_R", "leaf_R", "RawTemplate_R", "raw_R", "raw_nil_R",
              "TemplatePair_R", "template_pair_R"]
    uses = ["template_twice", "template_cons_twice", "binary_at_two_levels", "strong_at_two_levels"]
    audit(root, "Demo.NativeTemplates",
          [f"{p}_rel{c}" for p in families for c in classes] + binary + uses,
          imports="Require Import Demo.NativeDerivation.",
          instances=[("template_twice", "RawTemplate_rel44"),
                     ("template_cons_twice", "raw_R")],
          sources={"Forest": ("poly", ""), "TemplatePair": ("mono", "v0,v1"),
                   "RawTemplate": ("mono", "v0"), "Mixed": ("mono", "v0,-")},
          above={n: {"Demo.NativeTemplates.RawTemplate.u0"} for n in uses})


if __name__ == "__main__":
    root = Path(sys.argv[1]).resolve(strict=True)
    if sys.argv[2:3] == ["--project"]:
        output = root / "_build/default"
        paths = ["-boot", "-R", root / "backend/Ltac2", "Ltac2", "-R", root / "backend/Trocq", "Trocq",
                 "-R", output, "HoTTM", "-R", output / "Tests/HIT", "HoTTM.HITTests"]
        owned = ["Trocq.", "HoTTM."]
        modules = sys.argv[3:]
        if any(m.startswith("HoTTMNamespaceTests.") for m in modules):
            paths += ["-R", output / "Tests/StructureNamespaces", "HoTTMNamespaceTests"]
            owned.append("HoTTMNamespaceTests.")
        check_references(modules, paths, tuple(owned))
    else:
        check(root)
