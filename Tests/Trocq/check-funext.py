"""Run the HoTTM regressions and expand their strong-rule fixture to all 54 cases."""

from pathlib import Path
import re

FIXTURE = Path(__file__).with_name("FunextCoverage.v")
CLASSES = ("0", "1", "2a", "2b", "3", "4")
STRONG = {"2b", "3", "4"}
CASES = [
    (kind, m + n)
    for kind in ("arrow", "forall")
    for m in CLASSES
    for n in CLASSES
    if m in STRONG or n in STRONG
]


def exhaustive_source():
    fixture = FIXTURE.read_text()
    preamble = (
        "Monomorphic Universe FunextExhaustive_lower_bound.\n"
        "From HoTTM.Tests.Trocq Require Import EqualityAudit NativePathTest.\n"
        'Trocq Audit refute_denial Trocq.Param_arrow.Param01_arrow.\n'
        'Trocq Audit native_path_transfer Trocq.generic.Param_paths.Param10_paths '
        'Trocq.generic.Param_paths.Param01_paths.\n'
        + fixture.split("  Section Check_", 1)[0]
    )
    sections = []
    names = []
    for kind, relation in CASES:
        name = f"{kind}_{relation}"
        template = f"{kind}_{'44' if relation == '44' else '2b0'}"
        section = re.search(
            rf"  Section Check_{template}\.\n.*?  End Check_{template}\.", fixture, re.S
        ).group()
        sections.append(section.replace(template, name).replace("Param2b0", f"Param{relation}"))
        names.append(f"transfer_{name}")
    # Reuse the same Map4 observations and proof scripts, with an explicit
    # lower bound on all three levels. The ordinary matrix stays unconstrained.
    context = fixture[fixture.index("Section Coverage."):fixture.index("  Section Check_")]
    high = "Module HighFunctions.\n" + context.replace(
        "Constraint i < j, j < k.", "Constraint FunextExhaustive_lower_bound < i, i < j, j < k.")
    for (kind, relation), section in zip(CASES, sections):
        if relation == "44":
            high += section + "\n"
    high += "End Coverage.\nEnd HighFunctions.\n"
    for kind in ("arrow", "forall"):
        name = f"HighFunctions.transfer_{kind}_44"
        high += (f'Trocq Audit {name} Param44_{kind}_ext.\n'
                 f'Redirect "high-{kind}" Print Assumptions {name}.\n')
    checks = []
    for (kind, relation), name in zip(CASES, names):
        refs = f'Param{relation}_{kind}_ext HoTTM.Foundation.Equivalence.eq_of_pt_eq'
        if "4" in relation:
            refs += ' HoTTM.Foundation.Equivalence.happly_funext'
        checks.append(
            f'Trocq Audit {name} {refs}.\nPrint {name}. Print Assumptions {name}.\n'
            f'Set Printing Universes. About {name}. Unset Printing Universes.'
        )
    return (
        preamble + "\n\n".join(sections) + "\nEnd Coverage.\n\n"
        + "\n".join(checks)
        + "\nSet Printing Universes.\nPrint transfer_arrow_44.\nPrint transfer_forall_44.\n"
        + "Unset Printing Universes.\nPrint Assumptions native_path_transfer.\n"
        + "Print Assumptions refute_denial.\n" + high
    )


def verify(log):
    if "Logic_lemmas.equality." in log:
        raise RuntimeError("The function transfers inherited a Corelib equality universe")
    for kind, relation in CASES:
        constructor = f"Param{relation}_{kind}_ext"
        witnesses = r"\(@(?:Equivalence\.)?eq_of_pt_eq\)"
        if "4" in relation:
            witnesses += r"\s*\(@(?:Equivalence\.)?eq_of_pt_eq\)\s*\(@happly_funext\)"
        if not re.search(rf"\({constructor}\s+{witnesses}", log):
            raise RuntimeError(f"Wrong constructor or witnesses for {kind} {relation}")
        name = f"transfer_{kind}_{relation}"
        if f"{name} is universe polymorphic" not in log:
            raise RuntimeError(f"{name} lost universe polymorphism")

    assumptions = re.findall(r"^Axioms:\n(.*?)(?=^transfer_)", log, re.M | re.S)
    if len(assumptions) != len(CASES):
        raise RuntimeError("Missing assumption reports")
    for block in assumptions:
        names = re.findall(r"^([\w.]+)\s*:", block, re.M)
        if set(names) != {"ua", "ua_counit"}:
            raise RuntimeError(f"Unexpected assumptions: {names}")

    for kind in ("arrow", "forall"):
        if not re.search(
            rf"Param44_{kind}_ext@\{{i j k(?: [^}}]*)?\}}\s*"
            r"\(@(?:Equivalence\.)?eq_of_pt_eq@\{i j [^}]+\}\)\s*"
            r"\(@(?:Equivalence\.)?eq_of_pt_eq@\{i k [^}]+\}\)",
            log,
        ):
            raise RuntimeError(f"Missing independent universes for Param44_{kind}_ext")
