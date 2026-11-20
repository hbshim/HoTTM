"""Run the HoTTM regressions and expand their strong-rule fixture to all 54 cases."""

from pathlib import Path
import re
import subprocess
import tempfile

ROOT = Path(__file__).resolve().parents[2]
BUILD = Path("_build-local")
FIXTURE = ROOT / "Infra/Trocq/FunextCoverage.v"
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
        "From HoTTM.Foundation Require Logic.\n"
        "From HoTTM.Infra.Trocq Require Import EqualityAudit NativePathTest.\n"
        'Elpi audit_paths "HoTTM.Foundation.Logic.not_not_decidable".\n'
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
    checks = []
    for (kind, relation), name in zip(CASES, names):
        refs = f'"Param{relation}_{kind}_ext" "HoTTM.Foundation.Equivalence.funext"'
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
        + "Print Assumptions HoTTM.Foundation.Logic.not_not_decidable.\n"
    )


def verify(log):
    if "Logic_lemmas.equality." in log:
        raise RuntimeError("The function transfers inherited a Corelib equality universe")
    for kind, relation in CASES:
        constructor = f"Param{relation}_{kind}_ext"
        witnesses = r"\(@funext\)"
        if "4" in relation:
            witnesses += r"\s*\(@funext\)\s*\(@happly_funext\)"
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
            r"\(@funext@\{i j [^}]+\}\)\s*"
            r"\(@funext@\{i k [^}]+\}\)",
            log,
        ):
            raise RuntimeError(f"Missing independent universes for Param44_{kind}_ext")


def main():
    subprocess.run(
        [
            "dune", "build", "--build-dir", str(BUILD),
            "Foundation/Logic.vo", "Infra/Trocq/NativePathTest.vo",
            "Infra/Trocq/FunextTest.vo", "Infra/Trocq/FunextCoverage.vo", "Infra/Trocq/EqualityAudit.vo",
        ],
        cwd=ROOT,
        check=True,
    )
    log_path = ROOT / BUILD / "trocq-funext.log"
    with tempfile.TemporaryDirectory(prefix="hottm-trocq-") as temp:
        source = Path(temp) / "FunextExhaustive.v"
        source.write_text(exhaustive_source())
        with log_path.open("w") as log:
            result = subprocess.run(
                [
                    "rocq", "compile", "-q", "-noinit", "-exclude-dir", "Core",
                    "-R", str(BUILD / "default"), "HoTTM",
                    "-Q", str(BUILD / "default/Foundation/Core"), "HoTTM.Foundation",
                    str(source),
                ],
                cwd=ROOT,
                stdout=log,
                stderr=subprocess.STDOUT,
            )
            if result.returncode:
                raise SystemExit(f"Rocq failed. See {log_path}")
            subprocess.run(["sh", "Infra/Trocq/check-kernel.sh", temp, "FunextExhaustive",
                            "HoTTM.Foundation.Logic", "HoTTM.Infra.Trocq.NativePathTest",
                            "HoTTM.Infra.Trocq.FunextTest", "HoTTM.Infra.Trocq.FunextCoverage"],
                           cwd=ROOT, check=True, stdout=log, stderr=subprocess.STDOUT)
    verify(log_path.read_text())
    print(f"Verified all {len(CASES)} strong rules. Rocq output: {log_path}")


if __name__ == "__main__":
    main()
