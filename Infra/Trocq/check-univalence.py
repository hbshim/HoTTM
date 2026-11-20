"""Check the actual universe-rule applications and their kernel assumptions."""

from itertools import product
from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BUILD = ROOT / "_build-local"
CLASSES = ("0", "1", "2a", "2b", "3", "4")
CASES = tuple(product(CLASSES, repeat=2))
UA = {"ua"}
SECTION = UA | {"ua_counit"}
PRINT_TRANSFERS = {"nested_universes", "transfer_sections", "universe_coherence", "weak_universe"}
EXAMPLES = {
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


def verify(work, names, log):
    terms = {}
    for name, expected in names.items():
        about = report_file(work, name, "about")
        assumptions = report_file(work, name, "assumptions")
        term = report_file(work, name, "term") if name.startswith("type_") or name in PRINT_TRANSFERS else ""
        log.write(f"\n{name}\n{term}{about}{assumptions}")
        if name != "above_core_equality" and "Logic_lemmas.equality." in about:
            raise ValueError(f"{name} inherited a Corelib equality universe")
        if f"{name} is universe polymorphic" not in about:
            raise ValueError(f"{name} lost universe polymorphism")
        found = {ident.removeprefix("HoTTM.Foundation.Equivalence.").removeprefix("Equivalence.")
                 for ident in re.findall(r"^([\w.]+)\s*:", assumptions, re.M) if ident != "Axioms"}
        if found != expected or (not expected and "Closed under the global context" not in assumptions):
            raise ValueError(f"{name}: expected {expected}, got {assumptions}")
        terms[name] = " ".join(term.split())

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
    subprocess.run(["dune", "build", "--build-dir", str(BUILD), "Infra/Trocq/UniverseTest.vo",
                    "Infra/Trocq/EqualityAudit.vo"],
                   cwd=ROOT, check=True)
    names = {f"type_{m}{n}": expected_assumptions(m, n) for m, n in CASES}
    names.update(EXAMPLES)
    source = """From Trocq Require Import Trocq.
Require Import HoTTM.Foundation.Equivalence HoTTM.Infra.Trocq.Bridge HoTTM.Infra.Trocq.UniverseTest HoTTM.Infra.Trocq.EqualityAudit.
"""
    source += "".join(case(m, n) for m, n in CASES)
    for m, n in CASES:
        if expected_assumptions(m, n):
            rule = f'Param{m}{n}_Type44'
            refs = f'"{rule}" "relation_path"'
            if "4" in (m, n):
                refs += ' "path_relation_section"'
            source += f'Redirect "type_{m}{n}-rule" Print {rule}.\n'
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
    log_path = BUILD / "trocq-univalence.log"
    with tempfile.TemporaryDirectory(prefix="hottm-universe-") as temp, log_path.open("w") as log:
        work = Path(temp)
        test = work / "UniverseCoverage.v"
        test.write_text(source)
        subprocess.run(["rocq", "compile", "-q", "-noinit", "-exclude-dir", "Core",
                        "-R", str(BUILD / "default"), "HoTTM", "-Q",
                        str(BUILD / "default/Foundation/Core"), "HoTTM.Foundation", str(test)],
                       cwd=work, stdout=log, stderr=subprocess.STDOUT, check=True)
        verify(work, names, log)
        subprocess.run(["sh", "Infra/Trocq/check-kernel.sh", str(work), "UniverseCoverage"],
                       cwd=ROOT, check=True, stdout=log, stderr=subprocess.STDOUT)
    print(f"Verified 27 strong and 9 weak Type rules, both sections and nested universes. Rocq output: {log_path}")


if __name__ == "__main__":
    main()
