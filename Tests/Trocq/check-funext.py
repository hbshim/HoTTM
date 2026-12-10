"""Run the HoTTM regressions and expand their strong-rule fixture to all 54 cases."""

from pathlib import Path
import re
import subprocess
import tempfile

from audit_contexts import HOTTM_LOAD_PATH, REPORTS, ROOT, audit_contexts

FIXTURE = ROOT / "Tests/Trocq/FunextCoverage.v"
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
        "From HoTTM.Tests.Trocq Require Import EqualityAudit NativePathTest.\n"
        'Elpi audit_paths "refute_denial" "Trocq.Param_arrow.Param01_arrow".\n'
        'Elpi audit_paths "native_path_transfer" "Trocq.generic.Param_paths.Param10_paths" '
        '"Trocq.generic.Param_paths.Param01_paths".\n'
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
        "Constraint i < j, j < k.", "Constraint Corelib.Init.Logic.Logic_lemmas.equality.u0 < i, i < j, j < k.")
    for (kind, relation), section in zip(CASES, sections):
        if relation == "44":
            high += section + "\n"
    high += "End Coverage.\nEnd HighFunctions.\n"
    for kind in ("arrow", "forall"):
        name = f"HighFunctions.transfer_{kind}_44"
        high += (f'Elpi audit_paths "{name}" "Param44_{kind}_ext".\n'
                 f'Redirect "high-{kind}" Print Assumptions {name}.\n')
    checks = []
    for (kind, relation), name in zip(CASES, names):
        refs = f'"Param{relation}_{kind}_ext" "HoTTM.Foundation.Equivalence.path_from_homotopy"'
        if "4" in relation:
            refs += ' "HoTTM.Foundation.Equivalence.happly_funext"'
        checks.append(
            f'Elpi audit_paths "{name}" {refs}.\nPrint Assumptions {name}.\n'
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
        witnesses = r"\(@(?:Equivalence\.)?path_from_homotopy\)"
        if "4" in relation:
            witnesses += r"\s*\(@(?:Equivalence\.)?path_from_homotopy\)\s*\(@happly_funext\)"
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
            r"\(@(?:Equivalence\.)?path_from_homotopy@\{i j [^}]+\}\)\s*"
            r"\(@(?:Equivalence\.)?path_from_homotopy@\{i k [^}]+\}\)",
            log,
        ):
            raise RuntimeError(f"Missing independent universes for Param44_{kind}_ext")


def main():
    log_path = REPORTS / "trocq-funext.log"
    with tempfile.TemporaryDirectory(prefix="hottm-trocq-") as temp:
        source = Path(temp) / "FunextExhaustive.v"
        source.write_text(exhaustive_source())
        with log_path.open("w") as log:
            result = subprocess.run(
                [
                    "rocq", "compile", "-q", "-noinit", *HOTTM_LOAD_PATH, str(source),
                ],
                cwd=temp,
                stdout=log,
                stderr=subprocess.STDOUT,
            )
            if result.returncode:
                raise SystemExit(f"Rocq failed. See {log_path}")
            subprocess.run(["sh", "Tests/Trocq/check-kernel.sh", temp, "FunextExhaustive",
                            "HoTTM.Tests.Trocq.NativePathTest",
                            "HoTTM.Tests.Trocq.FunextTest", "HoTTM.Tests.Trocq.FunextCoverage"],
                           cwd=ROOT, check=True, stdout=log, stderr=subprocess.STDOUT)
        high = [f"HighFunctions.transfer_{kind}_44" for kind in ("arrow", "forall")]
        for kind in ("arrow", "forall"):
            assumptions = (Path(temp) / f"high-{kind}.out").read_text()
            if set(re.findall(r"^(?:[\w.]+\.)?(ua[\w]*)\s*:", assumptions, re.M)) != {"ua", "ua_counit"}:
                raise RuntimeError(assumptions)
        directions = [f"Map{m}_{k}_ext" for k in ("arrow", "forall") for m in ("2b", "3", "4")]
        audit_contexts(temp, "FunextExhaustive",
                       directions + [f"Param{c}_{k}_ext" for k, c in CASES]
                       + [f"transfer_{k}_{c}" for k, c in CASES] + high, above=high)
    verify(log_path.read_text())
    print(f"Verified all {len(CASES)} strong rules. Rocq output: {log_path}")


if __name__ == "__main__":
    main()
