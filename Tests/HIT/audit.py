"""Inspect actual public terms, reduction dependencies, and preview transactions."""
import argparse
import os
from pathlib import Path
import re
import subprocess
import tempfile

SHAPES = {
    "Interval": (["i0", "i1"], ["seg"]),
    "Circle": (["base"], ["loop"]),
    "Suspension": (["north", "south"], ["merid"]),
    "WitnessPaths": (["obj"], ["mor"]),
    "Coequalizer": (["incl"], ["cocone"]),
    "Pushout": (["inl", "inr"], ["cocone"]),
}
PRIMITIVE = "HoTTM.Foundation.FreeEqualityGroupoid.FreeEqualityGroupoid."
MOR = "FreeEqualityGroupoid.mor"
BETA = "FreeEqualityGroupoid_compt1"
UNIVALENCE = {"ua", "ua_unit", "ua_counit", "ua_right_coherence"}

def loadpath():
    root = Path(os.environ.get("DUNE_BUILD_DIR", "_build")).resolve() / "default"
    return ["-R", str(root), "HoTTM", "-Q", str(root / "Tests/HIT"), "HoTTM.HITTests"]


def check_kernel(evidence):
    modules = ["HoTTM.Foundation", "HoTTM.HITTests.InputQuiver",
               "HoTTM.HITTests.Elimination", "HoTTM.HITTests.Protection", "HoTTM.Tests.Integration.HigherInductives",
               "HoTTM.Tests.Integration.FoundationalInterfaces",
               "HoTTM.HITTests.Globular", "HoTTM.HITTests.Recursive",
               "HoTTM.HITTests.Indexed", "HoTTM.HITTests.Polynomial", "HoTTM.HITTests.Walkthrough", "HoTTM.HITTests.Clients"]
    command = ["rocq", "check", "-silent", "-o", *loadpath(), *modules]
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, text=True)
    if result.returncode or "CONTEXT SUMMARY" not in result.stdout:
        raise RuntimeError(result.stdout)
    summary = "CONTEXT SUMMARY" + result.stdout.partition("CONTEXT SUMMARY")[2]
    axiom_lines = summary.partition("* Axioms:")[2].partition("* Constants")[0].splitlines()
    axioms = {line.strip() for line in axiom_lines if line.strip()}
    expected = {"HoTTM.Foundation.Equivalence." + name for name in UNIVALENCE}
    expected.add("HoTTM.Foundation.Logic.lem")
    expected.update(PRIMITIVE + name for name in ("mor", BETA))
    trust = ("Set is predicative", "Rewrite rules are not allowed",
             "Constants/Inductives relying on type-in-type: <none>",
             "Constants/Inductives relying on unsafe (co)fixpoints: <none>",
             "Inductives whose positivity is assumed: <none>")
    if axioms != expected or any(item not in summary for item in trust):
        raise ValueError(summary)
    if evidence:
        evidence.write_text(" ".join(modules) + "\n\n" + summary)
    print("Kernel checked the public client, generated quiver and privacy fixtures with the seven expected axioms.")

def without_locations(output):
    # Alternative layouts change only the line numbers attached to source declarations.
    return re.sub(r"Declared in library [^\n]+(?:\n[^\n]*line [^\n]+)?", "", output)


# Explicit public APIs, including those reloaded from a different library.
PRESENTATIONS = {
    "Walkthrough": {"Family": "pts u v tile", "Detour": "stop onward back agreement",
                    "Seal": "mark line near far filling", "Wheel": "centre turn",
                    "Corridor": "endpt lane join"},
    "Cells": {"Grouped": "elem strand cycle across", "LoopGraph": "dot turn"},
    "Globular": {"Chamber": "x y p q a b front rear",
                 "Galaxy": "site ray side back left right summit"},
    "Recursive": {"Coil": "hub lap", "Rotor": "center twist", "Stair": "zero rise down",
                  "Hide": "entry blur"},
    "Indexed": {"Deck": "pt edge face", "Plain": "origin way step"},
    "Polynomial": {"Tree": "node", "Chain": "stop add", "Each": "zero spin"},
    "Clients": {"Independent.Twig": "sprout", "Independent.Spur": "centre clockwise reverse face seal"},
}


def check_presentations(directory):
    declarations = []
    script = directory / "Presentations.v"
    source = ["From HoTTM Require Import Foundation."]
    for module, examples in PRESENTATIONS.items():
        library = "HoTTM.HITTests." + module
        source.append(f"Require {library}.")
        for carrier, fields in examples.items():
            owner = f"{library}.{carrier}_HIT."
            short = carrier.split(".")[-1]
            constructors = fields.split()
            names = [short, *constructors]
            for kind in ("rec", "rect"):
                rule = f"{short}_{kind}"
                names.extend([rule, *(f"{rule}_beta_{k}" for k in constructors)])
            declarations.extend(owner + name for name in names)
    for n, name in enumerate(declarations):
        source.extend([f"Check @{name}.", f'Redirect "generated{n}" Print Assumptions {name}.'])
    script.write_text("\n".join(source) + "\n")
    subprocess.run(["rocq", "repl", "-q", "-noinit", "-batch", "-output-directory", str(directory),
                    *loadpath(), "-l", script], cwd=directory, check=True, stdout=subprocess.DEVNULL)
    for n, name in enumerate(declarations):
        assumptions = (directory / f"generated{n}.out").read_text()
        observed = set(re.findall(r"^([\w.']+)\s*:", assumptions, re.M)) - {"Axioms"}
        if (observed - {MOR, BETA, "ua", "ua_counit"} or
                (not observed and "Closed under the global context" not in assumptions)):
            raise ValueError(f"{name}: unexpected assumptions {observed}\n{assumptions}")
    print(f"Checked {len(declarations)} reloaded constructors, schemes and computation laws.")


def check_shared_arguments(directory):
    client = Path(__file__).with_name("CheckedArguments.v").resolve()
    output = subprocess.check_output(
        ["rocq", "repl", "-q", "-noinit", "-batch", *loadpath(), "-l", str(client)],
        cwd=directory, text=True, stderr=subprocess.STDOUT)
    rows = [line for line in output.splitlines() if line.startswith("Checked point ")]
    expected = [
        "Checked point Dispatch.putAt [parameters=2, indices=1]; key; payload depends on key; index depends on key",
        "Checked point Dispatch.emptyAt [parameters=2, indices=1]; key; index depends on key",
        "Checked point Bundle.entry [parameters=2, indices=0]; key; value depends on key",
    ]
    if rows != expected:
        raise ValueError(f"Unexpected checked point inventories {rows!r}")
    print("Checked branch predicates, point dependencies, result indices and descent.")


def check_boundaries(directory):
    # Malformed grammar cannot be enclosed in Rocq's Fail command. Each
    # obsolete declaration is deliberately isolated in its own process.
    malformed = [
        "Prod Inductive Old := { key : Type; value : key }.",
        "Prod Inductive Old := make { key : Type }.",
        "Prod Inductive Bad := key : Type;.",
        "Prod Inductive Bad := a : Type | b : Type.",
        "Prod Inductive Bad := a : Type;; b : Type.",
        "Higher Inductive Old := { {| x : Old }; p : x = x; }.",
        "Higher Inductive Old := {| x : Old | y : Old }; p : x = y.",
        "Higher Inductive Bad := | a : Bad |; p : a = a.",
        "Higher Inductive Bad := a : Bad | b : Bad; p : a = b.",
        "Higher Inductive Bad := a : Bad; p : a = a;.",
        "Higher Inductive Bad := a : Bad;; p : a = a.",
        "Higher Inductive Bad := | a : Bad | p : a = a.",
    ]
    script = directory / "Boundary.v"
    command = ["rocq", "repl", "-q", "-noinit", "-batch", *loadpath(), "-l", str(script)]
    prefix = "From HoTTM.Mathematics Require Import HigherCells.\n"
    script.write_text(prefix + "Prod Inductive Box := key : Type; value : key.\n"
                      "Higher Inductive Segment := | x : Segment | y : Segment; p : x = y.\n")
    subprocess.run(command, cwd=directory, check=True, stdout=subprocess.DEVNULL)
    for source in malformed:
        script.write_text(prefix + source + "\n")
        result = subprocess.run(command, cwd=directory, text=True, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT)
        if (not result.returncode or "Error:" not in result.stdout or "Anomaly" in result.stdout
                or "line 2," not in result.stdout):
            raise ValueError(f"Expected a local rejection of {source!r}\n{result.stdout}")
    print(f"Rejected {len(malformed)} malformed declarations at their source.")

def check_path_printing(directory):
    prefix = '''From HoTTM.Foundation Require Import Equality.
Declare Scope other_path_test_scope.
Delimit Scope other_path_test_scope with other.
Section Paths.
Context (A : Type) (x : A) (p q r : x = x)
  (product : (x=x) → (x=x) → (x=x)) (inverse : (x=x) → (x=x))
  (f : ∏ T : Type, T → T).
Local Notation "a '·' b" := (product a b) : other_path_test_scope.
Local Notation "a '⁻¹'" := (inverse a) : other_path_test_scope.
Local Open Scope other_path_test_scope.
Set Printing Width 200.
'''
    terms = [
        ("p⁻¹%_eq", "Eq.inv p"),
        ("(p · q)%_eq", "Eq.concat p q"),
        ("(p⁻¹ · q)%_eq", "Eq.concat (Eq.inv p) q"),
        ("(p · q⁻¹)%_eq", "Eq.concat p (Eq.inv q)"),
        ("(p · q · r)%_eq", "Eq.concat (Eq.concat p q) r"),
        ("(p · q)⁻¹%_eq", "Eq.inv (Eq.concat p q)"),
        ("((p · q)%_other · r⁻¹)%_eq", "Eq.concat (product p q) (Eq.inv r)"),
        ("(p · q⁻¹)%_eq · r", "product (Eq.concat p (Eq.inv q)) r"),
        ("(p · f _ (q⁻¹))%_eq", "Eq.concat p (f _ (inverse q))"),
        ("(p · f _ (q⁻¹))%eq", "Eq.concat p (f _ (Eq.inv q))"),
    ]
    script = directory / "PathPrinting.v"
    command = ["rocq", "repl", "-q", "-noinit", "-batch", "-output-directory", str(directory),
               *loadpath(), "-l", str(script)]
    script.write_text(prefix + "".join(f'Redirect "path{i}" Check {t}.\n'
                                       for i, (t, _) in enumerate(terms)) + "End Paths.\n")
    subprocess.run(command, cwd=directory, check=True, stdout=subprocess.DEVNULL)
    checks = []
    for i, (term, expected) in enumerate(terms):
        output = (directory / f"path{i}.out").read_text()
        printed = re.split(r"\n\s+:\s", output, maxsplit=1)[0].strip()
        if not printed or not any(symbol in printed for symbol in ("·", "⁻¹")):
            raise ValueError(f"Expected path notation when printing {term!r}, got {output!r}")
        checks.append(f"Check (refl _ : ({printed}) = ({expected})).")
    script.write_text(prefix + "\n".join(checks) + "\nEnd Paths.\n")
    subprocess.run(command, cwd=directory, check=True, stdout=subprocess.DEVNULL)
    print(f"Reparsed {len(terms)} Rocq-printed path expressions with competing operations and verified their meanings.")


def compare_spellings(directory):
    name = "SpellingProbe"
    parameters = "(A B : Type) (R : A → B → Type)"
    carrier = name + " A B R"
    fields = f"left : A → {carrier}\n    | right : B → {carrier}"
    edge = "path : ∀ (a : A) (b : B), R a b → left a = right b"
    names = [name, "left", "right", "path"]
    for rule in ("rect", "ind", "rec"):
        eliminator = f"{name}_{rule}"
        names.extend([eliminator, *(f"{eliminator}_beta_{ctor}" for ctor in ("left", "right", "path"))])
    queries = [f"{cmd} {n}." for n in names for cmd in ("About", "Print", "Print Assumptions")]
    script = directory / "Spelling.v"
    reference = None
    for block in (f"| {fields}", "| " + fields.replace("\n    ", " ")):
        for annotation in (" :> " + carrier, ""):
            signature = f"{name} {parameters} :=\n    {block};\n    {edge}{annotation}."
            script.write_text("\n".join(["From HoTTM Require Import Foundation.",
                "Set Printing Universes.", "Higher Inductive? " + signature, f"Fail Check {name}.",
                "Higher Inductive " + signature, *queries]) + "\n")
            result = subprocess.run(["rocq", "repl", "-q", "-noinit", "-batch", *loadpath(), "-l", str(script)],
                                    cwd=directory, check=True, stdout=subprocess.PIPE, text=True)
            snapshot = without_locations(result.stdout)
            if reference is None:
                reference = snapshot
            elif snapshot != reference:
                raise ValueError("Constructor-block layout or ambient spelling changed a generated declaration")
    print("Four spellings of a parameterized HIT have identical previews, terms, universe contexts and assumptions.")

def inspect(directory, evidence):
    # Each public rule and selected mathematical theorem has an exact assumption set.
    generated = {}
    for shape, (points, paths) in SHAPES.items():
        owner = "HoTTM.HITTests.InputQuiver.WitnessPaths_HIT." if shape == "WitnessPaths" else ""
        qualified = shape in ("Coequalizer", "Pushout")
        if qualified:
            owner = shape + "."
        constructor_prefix = "Circle." if shape == "Circle" else ""
        rules = {}
        rules[shape] = set()
        rules.update({constructor_prefix + name: set() for name in points})
        rules.update({constructor_prefix + name: {MOR} for name in paths})
        for kind in ("rect", "rec", "ind"):
            prefix = kind if qualified else f"{shape}_{kind}"
            rules[prefix] = {MOR}
            rules.update({prefix + "_beta_" + name: (set() if kind == "rec" else {MOR}) for name in points})
            rules.update({prefix + "_beta_" + name: {MOR, BETA} for name in paths})
        generated.update({owner + name: deps for name, deps in rules.items()})
    closed = ["Sig.lift", "EqualitySquare", "DependentEqualitySquare", "EqualityCube", "DependentEqualityCube", "EqualitySquare.of_boundary",
              "EqualitySquare.product", "EqualitySquare.fill_left", "EqualitySquare.paste_horizontal_assoc", "DependentEqualitySquare.of_boundary",
              "EqualityCube.fill_left", "EqualityCube.of_boundary", "DependentEqualityCube.fill_back", "PropTrunc",
              "transportconst", "lower_beta", "Sig.base_change", "Sig.ap_pr1_base_change", "Sig.lift_rect", "Sig.eq_of_lift", "Sig.ap_pr1_eq_of_lift"]
    reflected = ["prop_trunc_is_prop", "SetTrunc", "SetTrunc_rect", "set_trunc_is_set", "SetQuotient",
                 "Quotient.rect", "Quotient.rect_beta_cocone", "quotient_effective", "quotient_descend2",
                 "Quotient.rect2", "quotient_factor_embedding", "quotient_map_compose", "quotient_eq_equiv",
                 "rel_comp", "corestrict_surjective", "quotient_surjective"]
    math = dict.fromkeys(closed, frozenset())
    for carrier in ("FreeEqualityGroupoid", "FreeEqualityGroupoidRel"):
        math[carrier] = set()
        math[carrier + ".obj"] = set()
        math[carrier + ".mor"] = {MOR}
        math[carrier + "_comp0"] = set()
        for suffix in ("_rect", "_rec", "_compt0"):
            math[carrier + suffix] = {MOR}
        for suffix in ("_compt1", "_comp1"):
            math[carrier + suffix] = {MOR, BETA}
    math[BETA] = {BETA}
    math["FrEqGrpd.obj"] = set()
    math["FrEqGrpd.mor"] = {MOR}
    math["PropTrunc_rect"] = {MOR}
    math.update(dict.fromkeys(reflected, frozenset({"ua", "ua_counit", MOR})))
    # Importing classical logic leaves the constructive direction and the
    # comparison of the two logical specifications independent of lem.
    ua_beta = {"ua", "ua_counit"}
    math.update({
        "lem": {"lem"},
        "dne": ua_beta | {"lem"},
        "lem_eq_dne": ua_beta,
        "lem_eq_dne_equiv": ua_beta,
        "cotransitivity_implies_negative_transitivity": ua_beta | {MOR},
        "negative_transitivity_implies_cotransitivity": ua_beta | {MOR, "lem"},
    })
    names = generated | math
    decls = ["From HoTTM Require Import Foundation.", "Require HoTTM.HITTests.InputQuiver HoTTM.HITTests.Elimination.",
             "Set Printing Universes."]
    # The two eliminators agree by conversion on a relation carrier. Inspect
    # the constants in the completed proofs to verify presentation selection.
    tactic_rules = {
        "FreeEqualityGroupoid_rect": ("quiver_elim", "quiver_using"),
        "FreeEqualityGroupoidRel_rect": ("relation_elim", "relation_using", "relation_local",
                                         "relation_abbreviation", "set_motive", "prop_motive"),
    }
    for proofs in tactic_rules.values():
        for proof in proofs:
            decls.append(f'Redirect "elim-{proof}" Print HoTTM.HITTests.Elimination.{proof}.')
    for name in names:
        for suffix, command in [("about", "About"), ("term", "Print"), ("assumptions", "Print Assumptions")]:
            decls.append(f'Redirect "{name}-{suffix}" {command} {name}.')
    template = 'PreviewProbe := {block}; line : station = station :> PreviewProbe.'
    for label, block in [("first", "station : PreviewProbe"), ("second", "| station : PreviewProbe")]:
        sig = template.format(block=block)
        decls.extend([f'Redirect "{label}-before" Print Universes.',
                      f'Redirect "{label}-preview" Higher Inductive? {sig}',
                      'Fail Check PreviewProbe.', 'Fail Check PreviewProbe_HIT.hit__Obj.',
                      f'Redirect "{label}-after" Print Universes.'])
    decls.append("Higher Inductive " + template.format(block="station : PreviewProbe"))
    decls.append("Check PreviewProbe_rect_beta_line.")
    script = directory / "Audit.v"
    script.write_text("\n".join(decls) + "\n")
    subprocess.run(["rocq", "repl", "-q", "-noinit", "-batch", "-output-directory", str(directory), *loadpath(), "-l", str(script)],
                   cwd=directory, check=True, stdout=subprocess.DEVNULL)
    read = lambda name: (directory / (name + ".out")).read_text()
    for rule, proofs in tactic_rules.items():
        for proof in proofs:
            if rule + "@{" not in read("elim-" + proof):
                raise ValueError(f"{proof} did not use {rule}")
    for label in ("first", "second"):
        if read(label + "-before") != read(label + "-after"):
            raise ValueError("Preview changed the global universe graph")
    def public_preview(label):
        return without_locations(read(label + "-preview"))
    if public_preview("first") != public_preview("second"):
        raise ValueError("Singleton signature previews differ")
    carrier = PRIMITIVE + "FreeEqualityGroupoid"
    for reference in ("Realization: " + carrier + "\n", "@" + carrier + "@{hit__h hit__h hit__h} hit__quiver",
                      PRIMITIVE + "obj", PRIMITIVE + "mor", carrier + "_rect", PRIMITIVE + BETA,
                      "HoTTM.Foundation.DependentEquality.Sig.lift",
                      "HoTTM.Foundation.Equality.transportconst", "HoTTM.Foundation.DependentEquality.lower_beta"):
        if reference not in public_preview("first"):
            raise ValueError(f"Missing {reference} from the generated quiver or its computation rules")
    report = []
    for name in names:
        about, term, assumptions = (read(name + "-" + k) for k in ("about", "term", "assumptions"))
        if "not a defined object" in about or "not a defined object" in term:
            raise ValueError("Missing public declaration " + name)
        observed = set(re.findall(r"^([\w.']+)\s*:", assumptions, re.M)) - {"Axioms"}
        if observed != names[name] or (not observed and "Closed under the global context" not in assumptions):
            raise ValueError(f"{name}: unexpected assumptions {observed}\n{assumptions}")
        report.append(f"## {name}\n\n{about}\n{term}\n{assumptions}")
    if evidence:
        evidence.write_text("\n".join(report))
    print(f"Inspected {len(generated)} public HIT declarations and {len(math)} mathematical declarations. "
          "Both singleton previews agree and preserve the global universe graph.")

if __name__ == "__main__":
    parser = argparse.ArgumentParser()
    parser.add_argument("--evidence", type=Path)
    parser.add_argument("--kernel-evidence", type=Path)
    args = parser.parse_args()
    with tempfile.TemporaryDirectory() as tmp:
        inspect(Path(tmp), args.evidence)
        compare_spellings(Path(tmp))
        check_path_printing(Path(tmp))
        check_shared_arguments(Path(tmp))
        check_boundaries(Path(tmp))
        check_presentations(Path(tmp))
    check_kernel(args.kernel_evidence)
