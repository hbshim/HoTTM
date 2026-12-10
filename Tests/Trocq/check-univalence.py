"""Check the actual universe-rule applications and their kernel assumptions."""

from itertools import product
from pathlib import Path
import csv
import gzip
import re
import subprocess
import tempfile

from audit_contexts import HOTTM_LOAD_PATH, REPORTS, ROOT, audit_contexts

CLASSES = ("0", "1", "2a", "2b", "3", "4")
CASES = tuple(product(CLASSES, repeat=2))
UA = {"ua"}
SECTION = UA | {"ua_counit"}
# These terms must retain the supplied graph, including when the compatibility
# proof mentions ua in the statement. Rocq checks their reductions in the fixture.
EXPLICIT_GRAPHS = {
    "forward_pair": set(), "inverse_map": set(), "certified_map": UA, "certified_inverse": UA,
    "split_hypothesis": SECTION, "encode_hypothesis": set(), "decode_hypothesis": set(),
    "nested_map": set(), "high_computational_map": set(),
    "automatic_split": SECTION, "automatic_encode": set(), "automatic_decode": set(),
    "inverse_encode": set(), "inverse_decode": set(), "argument_conversion": set(), "reverse_argument": set(),
    "left_goal": set(), "right_goal": set(), "inverse_goal": set(), "arrow_goal": set(),
    "high_auto": set(), "instance_pair": set(),
}
PRINT_TRANSFERS = {
    "nested_universes", "transfer_sections", "universe_coherence", "weak_universe",
    "hypothesis_pair", "pull_argument", "relation_map", "weak_map", "weak_domain", "dependent_map",
    "fixed_fibers", "forward_section", "map_choices", "map_family", "map_at_two_levels",
    "split_refutation", "split_refutation_equiv", "representation", "representation_equiv",
    "choose_at", "choose_at_equiv",
    *EXPLICIT_GRAPHS,
}
ABOVE_CORE_EQUALITY = {
    "above_core_equality", "high_universe_path", "high_universe_hypothesis", "high_computational_map",
    "high_named", "high_named_equiv", "high_auto",
}
EXAMPLES = {
    "along_path": set(),
    "high_universe_path": set(),
    "hypothesis_pair": set(),
    "high_universe_hypothesis": set(),
    "hypothesis_refutation": SECTION,
    **EXPLICIT_GRAPHS,
    "pull_argument": set(),
    "relation_map": set(),
    "weak_map": set(),
    "weak_domain": set(),
    "dependent_map": set(),
    "fixed_fibers": set(),
    "forward_section": set(),
    "map_choices": set(),
    "map_family": set(),
    "map_at_two_levels": set(),
    "split_refutation_path": SECTION,
    "split_refutation": SECTION, "split_refutation_equiv": SECTION,
    "representation": UA, "representation_equiv": set(),
    "choose_at": UA, "choose_at_equiv": set(), "high_named": UA, "high_named_equiv": set(),
    "path_relation_inverse": SECTION, "equiv_to_param_inverse_graph": SECTION,
    "transfer_refutation": SECTION,
    "refute_denial": SECTION,
    "equiv_to_param": set(),
    "path_relation": set(),
    "relation_path": UA,
    "relation_path_section": UA | {"ua_unit"},
    "path_relation_section": SECTION,
    "relation_path_equiv": SECTION | {"ua_unit"},
    "equiv_to_param_path": SECTION | {"ua_unit"},
    "weak_universe": set(),
    "above_core_equality": SECTION,
    "universe_coherence": SECTION,
    "nested_universes": SECTION,
    "transfer_sections": SECTION,
}


def expected_assumptions(m, n):
    if "4" in (m, n):
        return SECTION
    if {m, n} & {"2b", "3"}:
        return UA
    return set()


def case(m, n):
    c = m + n
    return f"""
Section Case_{c}.
  Universe i j.
  Constraint i < j.
  Context (P Q : Type@{{j}} → Type).
  Context (consume : ∏ (X Y : Type@{{j}}), Param{c}.Rel@{{j}} X Y → Q Y → P X).
  Local Definition observe_{c} X Y (r : Param{c}.Rel@{{j}} X Y) :=
    mkParam01 (consume X Y r).
  Trocq Use observe_{c}.
  Definition type_{c} (target : Q Type@{{i}}) : P Type@{{i}}.
  Proof. ltac1:(trocq to (Q Type@{{i}})). exact target. Defined.
End Case_{c}.
"""


def report_file(work, name, command):
    return (work / f"{name}-{command}.out").read_text()


def verify_companion_contexts():
    with (REPORTS / "UniverseCoverage-contexts.tsv").open() as contexts:
        levels = {r["name"]: r["levels"] for r in csv.DictReader(contexts, delimiter="\t")}
    edges = {}
    with gzip.open(REPORTS / "UniverseCoverage-constraints.tsv.gz", "rt") as constraints:
        for r in csv.DictReader(constraints, delimiter="\t"):
            edges.setdefault(r["name"], set()).add((r["left"], r["comparison"], r["right"]))
    for path in ("split_refutation", "representation", "high_named", "choose_at"):
        companion = path + "_equiv"
        if levels[path] != levels[companion] or edges.get(path, set()) != edges.get(companion, set()):
            raise ValueError(f"{companion} has a different kernel universe context from {path}")


def verify(work, names, log):
    terms = {}
    for name, expected in names.items():
        about = report_file(work, name, "about")
        assumptions = report_file(work, name, "assumptions")
        term = report_file(work, name, "term") if name.startswith("type_") or name in PRINT_TRANSFERS else ""
        log.write(f"\n{name}\n{term}{about}{assumptions}")
        if name not in ABOVE_CORE_EQUALITY and "Logic_lemmas.equality." in about:
            raise ValueError(f"{name} inherited a Corelib equality universe")
        if f"{name} is universe polymorphic" not in about:
            raise ValueError(f"{name} lost universe polymorphism")
        found = {ident.removeprefix("HoTTM.Foundation.Equivalence.").removeprefix("Equivalence.")
                 for ident in re.findall(r"^([\w.]+)\s*:", assumptions, re.M) if ident != "Axioms"}
        if found != expected or (not expected and "Closed under the global context" not in assumptions):
            raise ValueError(f"{name}: expected {expected}, got {assumptions}")
        terms[name] = " ".join(term.split())

    for name in EXPLICIT_GRAPHS:
        if "equiv_to_param" not in terms[name] or re.search(
                r"\b(id_to_param|path_relation|idtoequiv|transport)\b", terms[name]):
            raise ValueError(f"{name} did not retain its computational graph: {terms[name]}")

    for m, n in CASES:
        c = m + n
        body = terms["type_" + c]
        if expected_assumptions(m, n):
            rule = report_file(work, "type_" + c, "rule")
            log.write(rule)
            for direction, suffix in ((m, "44"), (n, "_sym44")):
                args = " code section" if direction == "4" else " code" if direction in {"2b", "3"} else ""
                if f"Map{direction}_Type{suffix}{args}" not in " ".join(rule.split()):
                    raise ValueError(f"Wrong directional constructor in Param{c}_Type44")
            pattern = rf"\(Param{c}_Type44 \(@relation_path\)"
            if "4" in (m, n):
                pattern += r" \(@path_relation_section\)"
            pattern += r"\)"
        else:
            pattern = rf"\(PParam{c}_Type map0 map0\)"
        if not re.search(pattern, body):
            raise ValueError(f"type_{c}: unexpected generated term {body}")

    for name, required in {
        "weak_universe": ["PParam2a2a_Type map0 map0"],
        "universe_coherence": ["Param44_Type44 (@relation_path) (@path_relation_section)"],
        "transfer_sections": ["Param40_forall_ext", "Param04_Type44 (@relation_path) (@path_relation_section)"],
    }.items():
        if any(fragment not in terms[name] for fragment in required):
            raise ValueError(f"{name}: unexpected generated term {terms[name]}")

    # The outer relation sees Type@{j} in k, the inner one Type@{i} in j.
    # Rocq can print an inferred level with a separate equality to i or j.
    term = report_file(work, "nested_universes", "universes")
    log.write(term)
    apps = re.findall(r"Param44_Type44@\{[^}]*\}\s*\(@relation_path@\{(\w+) (\w+)\}\)"
                      r"\s*\(@path_relation_section@\{([^}]*)\}\)", term)
    if len(apps) != 2:
        raise ValueError("Expected two checked Param44_Type44 applications")
    aliases = dict(re.findall(r"^\s*(\w+) = (\w+)\b", term, re.M))
    levels = [(aliases.get(space, space), aliases.get(obj, obj)) for space, obj, _ in apps]
    if levels != [("k", "j"), ("j", "i")] or apps[0][2] == apps[1][2]:
        raise ValueError(f"Unexpected nested path instances: {apps}")
    if not all(re.search(rf"\b{a} < {b}\b", term) for a, b in [("i", "j"), ("j", "k")]):
        raise ValueError("Missing strict universe constraints in the checked declaration")


def main():
    names = {f"type_{m}{n}": expected_assumptions(m, n) for m, n in CASES}
    names.update(EXAMPLES)
    source = """From Trocq Require Import Trocq.
Require Import HoTTM.Foundation.Equivalence HoTTM.Infra.Trocq.Bridge HoTTM.Tests.Trocq.UniverseTest HoTTM.Tests.Trocq.EqualityAudit.
From HoTTM.Tests.Trocq Require Import Frozen.DeMorgan Frozen.LowBit NativePathTest PathTactic ComputationalTransfer CompanionTransfer.
"""
    source += "".join(case(m, n) for m, n in CASES)
    for m, n in CASES:
        if expected_assumptions(m, n):
            rule = f'Param{m}{n}_Type44'
            refs = f'"{rule}" "relation_path"'
            if "4" in (m, n):
                refs += ' "path_relation_section"'
            source += f'Unset Printing Notations. Redirect "type_{m}{n}-rule" Print {rule}. Set Printing Notations.\n'
        else:
            refs = f'"PParam{m}{n}_Type"'
        source += f'Elpi audit_paths "type_{m}{n}" {refs}.\n'
    for name in EXAMPLES:
        source += f'Elpi audit_paths "{name}".\n'
    for name in names:
        source += f'Set Printing Universes. Redirect "{name}-about" About {name}. Unset Printing Universes.\n'
        source += f'Redirect "{name}-assumptions" Print Assumptions {name}.\n'
        if name.startswith("type_") or name in PRINT_TRANSFERS:
            source += f'Redirect "{name}-term" Print {name}.\n'
    source += 'Set Printing Universes.\nRedirect "nested_universes-universes" Print nested_universes.\n'
    log_path = REPORTS / "trocq-univalence.log"
    with tempfile.TemporaryDirectory(prefix="hottm-universe-") as temp, log_path.open("w") as log:
        work = Path(temp)
        test = work / "UniverseCoverage.v"
        test.write_text(source)
        subprocess.run(["rocq", "compile", "-q", "-noinit", *HOTTM_LOAD_PATH, str(test)],
                       cwd=work, stdout=log, stderr=subprocess.STDOUT, check=True)
        verify(work, names, log)
        subprocess.run(["sh", "Tests/Trocq/check-kernel.sh", str(work), "UniverseCoverage"],
                       cwd=ROOT, check=True, stdout=log, stderr=subprocess.STDOUT)
        rules = [f"Param{m}{n}_Type44" if expected_assumptions(m, n) else f"PParam{m}{n}_Type"
                 for m, n in CASES]
        directions = [f"Map{m}_Type{suffix}" for m in CLASSES for suffix in ("44", "_sym44")]
        audit_contexts(work, "UniverseCoverage", [*directions, *rules, *names], above=ABOVE_CORE_EQUALITY,
                       imports="Require Import HoTTM.Infra.Trocq.Bridge HoTTM.Tests.Trocq.UniverseTest "
                               "HoTTM.Tests.Trocq.Frozen.DeMorgan HoTTM.Tests.Trocq.Frozen.LowBit "
                               "HoTTM.Tests.Trocq.NativePathTest HoTTM.Tests.Trocq.PathTactic "
                               "HoTTM.Tests.Trocq.ComputationalTransfer HoTTM.Tests.Trocq.CompanionTransfer.")
        verify_companion_contexts()
    print(f"Verified 27 strong and 9 weak Type rules, both sections and nested universes. Rocq output: {log_path}")


if __name__ == "__main__":
    main()
