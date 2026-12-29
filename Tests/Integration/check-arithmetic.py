"""Check printed normal forms in fresh clients and audit the arithmetic declarations."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

from native_paths import native_paths


BUILD = Path(os.environ["DUNE_BUILD_DIR"]).resolve() / "default"
ARITHMETIC = "HoTTM.Mathematics.Arithmetic."
INTEGRATION = "HoTTM.Tests.Integration."


def compile_client(directory, name, text):
    source = directory / (name + ".v")
    source.write_text(text, encoding="utf-8")
    result = subprocess.run(["rocq", "compile", "-q", "-noinit", *native_paths(), "-R", BUILD, "HoTTM", source],
                            cwd=directory, text=True, stdout=subprocess.PIPE, check=True)
    return result.stdout


def round_trip(directory, name, imports, samples):
    # Check spelling as well as conversion. A printed constructor tree could
    # parse back perfectly while concealing a broken numeral registration.
    render = imports + "Set Printing Width 3000.\n"
    render += "".join(f"Eval cbv in {expr}.\n" for expr, _, _ in samples)
    output = compile_client(directory, name, render)
    printed = re.findall(r"^\s*= (.+)\n\s*: (.+)$", output, re.M)
    read = [imports]
    for i, ((expr, expected, ty), (value, actual_ty)) in enumerate(zip(samples, printed, strict=True)):
        if (value, actual_ty) != (expected, ty):
            raise ValueError(f"{expr} printed as {value} : {actual_ty}, expected {expected} : {ty}")
        read.append(f"Definition read_{i} : {actual_ty} := {value}.")
        read.append(f"Example same_{i} : read_{i} = {expr} := refl _.")
    compile_client(directory, name + "Readback", "\n".join(read) + "\n")
    print(f"{name}: {len(printed)} printed forms parsed and checked by reflexivity.")


def check_rational_printing(directory):
    # Retain the quotient boundary. A complete cbv here would print the
    # quotient constructor and the implementation of its representative.
    imports = ("From HoTTM.Mathematics.Arithmetic Require Import RationalOrder.\n"
               "Local Open Scope rational_scope.\nSet Printing Width 3000.\n")
    expressions = ["2 + (-3) // 4", "(-5) // 2", "0x10 + 1 // 3"]
    output = compile_client(directory, "FractionPrinting", imports + "".join(
        f"Check ({expr}).\n" for expr in expressions))
    printed = re.findall(r"^(.+)\n\s*: ℚ$", output, re.M)
    if printed != ["2 + -3 // 4", "-5 // 2", "16 + 1 // 3"]:
        raise ValueError(f"Unexpected fraction notation: {output}")
    readback = "".join(f"Example value_{i} : ({value}) = ({expr}) := refl _.\n"
                       for i, (value, expr) in enumerate(zip(printed, expressions, strict=True)))
    compile_client(directory, "FractionReadback", imports + readback)
    print(f"Fractions: {len(printed)} printed expressions parsed and checked by reflexivity.")


def check_printing(directory):
    samples = [
        ("(-0)%Z", "0%Z", "ℤ"), ("((-2)^3)%Z", "(-8)%Z", "ℤ"),
        ("((-7)-(-20))%Z", "13%Z", "ℤ"), ("(-0xF)%Z", "(-15)%Z", "ℤ"),
        ("0x00%Z", "0%Z", "ℤ"), ("(-3)%poly", "(-3)%poly", "ℤ[X]"),
        ("((X + 2) * (X - 3))%poly", "⟦ -6; -1; 1 ⟧%poly", "ℤ[X]"),
        ("X%poly", "⟦ 0; 1 ⟧%poly", "ℤ[X]"), ("(-X)%poly", "⟦ 0; -1 ⟧%poly", "ℤ[X]"),
        ("(X + 2)%poly", "⟦ 2; 1 ⟧%poly", "ℤ[X]"), ("(X-X)%poly", "0%poly", "ℤ[X]"),
        ("(X^2 - 1)%poly", "⟦ -1; 0; 1 ⟧%poly", "ℤ[X]"),
        ("((-X)^3 + 3*X - 6)%poly", "⟦ -6; 3; 0; -1 ⟧%poly", "ℤ[X]"),
        ("⟦0;0;2;0⟧%poly", "⟦ 0; 0; 2 ⟧%poly", "ℤ[X]"), ("(2+3)%nat", "0x5%hexnat", "ℕ"),
    ]
    round_trip(directory, "Numerals", f"Require Import {ARITHMETIC}Polynomials.\n", samples)

    components = []
    for a, b in [(-17, 5), (-17, -5), (17, -5), (17, 5), (-15, -5), (-15, 5),
                 (0, -3), (2, -5), (-1, 5), (-17, 1), (-17, -1)]:
        r = a % abs(b)
        pair = f"(Division.divmod ({a}) ({b}) (Division.signed_nonzero _))"
        components.extend([(pair + ".1", str((a-r)//b), "ℤ"), (pair + ".2", f"{r}%nat", "ℕ")])
    round_trip(directory, "DivisionResults", f"Require Import {ARITHMETIC}Division.\n"
               "Local Open Scope nat_scope.\nLocal Open Scope integer_scope.\n", components)


def declarations(library):
    path = BUILD.joinpath(*library.split(".")[1:])
    glob = path.with_suffix(".glob").read_text(encoding="utf-8")
    # Rocq also records the names in negative tests. The structure generator
    # contributes constructors and field predicates without separate locations.
    rejected = set(re.findall(r"Fail Definition (\w+)", path.with_suffix(".v").read_text(encoding="utf-8")))
    generated = {"Counter": ["quotient_pred", "remainder_pred", "pred"],
                 "EuclideanDomainStructure": ["domain_pred", "measure_pred", "nondecrease_pred", "pred"]}
    for kind, scope, name in re.findall(r"^(def|prf|rec|ind|constr|proj|scheme) \d+:\d+ (\S+) (\S+)", glob, re.M):
        if name in rejected:
            continue
        prefix = "" if scope == "<>" else scope + "."
        yield prefix + name
        if kind == "rec":
            yield prefix + "Build_" + name
            for predicate in generated[name]:
                yield prefix + predicate


def expected_assumptions(module, name):
    # The executable modules and polynomial proofs are closed. Natural
    # division uses univalence. Formal differences also use the quotient edge.
    if module in {"Integers", "Polynomials", "Division", "IntegerPolynomials"}:
        return set()
    closed = {
        "IntegerComparison": {
            "Comparison.encode", "Comparison.decode", "Comparison.decode_encode", "Comparison.encode_decode",
            "Comparison.tail_add", "Comparison.accumulate", "Comparison.tail_mul", "Comparison.empty_graph",
            "SignedRing.empty_graph_weakened_to_00"},
        "EuclideanDomain": {
            "Euclidean.partial_block", "Euclidean.whole_blocks", "Euclidean.count_spec", "Euclidean.valid",
            "Euclidean.change_sign", "FormalDivision.signed_result", "FormalDivision.empty_graph_weakened_to_00"},
        "SignedDivision": {
            "neg_pos", "neg_neg", "pos_neg", "pos_pos", "negative_equation", "two_negatives",
            "exact_negative", "exact_both", "exact_positive", "zero_dividend", "negative_zero",
            "unit_divisor", "small_negative", "print_read", "zero_excluded"},
    }
    if name in closed.get(module, ()) or name.startswith("EuclideanDomainStructure."):
        return set()
    if name in {"Euclidean.natural_agreement", "Euclidean.natural_valid", "agrees_on_naturals"}:
        return {"ua", "ua_counit"}
    return {"ua", "ua_counit", "FreeEqualityGroupoid.mor"}


def check_assumptions(directory):
    libraries = [ARITHMETIC + m for m in ("Integers", "Division", "Polynomials", "IntegerComparison",
                                         "EuclideanDomain", "Bezout")]
    libraries += [INTEGRATION + m for m in ("IntegerPolynomials", "SignedDivision")]
    expected = {library + "." + name: expected_assumptions(library.split(".")[-1], name)
                for library in libraries for name in declarations(library)}
    if len(expected) != 332 or sum(key.startswith(ARITHMETIC + "Division.") for key in expected) != 18:
        raise ValueError(f"Check the arithmetic declaration inventory ({len(expected)} names)")
    source = "From HoTTM Require Import Foundation.\nRequire " + " ".join(libraries) + ".\n"
    audit(directory, "Assumptions", source, expected)
    print(f"Checked assumptions of {len(expected)} declarations, including 18 closed division declarations.")


def audit(directory, client_name, source, expected):
    source += "".join(f"Print Assumptions {name}.\n" for name in expected)
    output = compile_client(directory, client_name, source)
    blocks = re.split(r"(?=^Closed under the global context|^Axioms:)", output, flags=re.M)
    if blocks[0].strip():
        raise ValueError(blocks[0])
    for (name, wanted), block in zip(expected.items(), blocks[1:], strict=True):
        if block.strip() == "Closed under the global context":
            actual = set()
        else:
            actual = set(re.findall(r"^([\w.]+)\s*:", block.removeprefix("Axioms:\n"), re.M))
            if not actual:
                raise ValueError(f"Unrecognized assumptions for {name}: {block}")
        if actual != wanted:
            raise ValueError(f"{name}: expected {wanted}, got {actual}")


def check_number_systems(directory):
    source = "From HoTTM.Mathematics Require Import NumberSystems Arithmetic.RationalMaps.\n"
    quotient = {"ua", "ua_counit", "FreeEqualityGroupoid.mor"}
    groups = [
        (quotient, """
            Rational.field RationalOrder.compare rational_extension_unique
            rational_extension_extends RationalMaps.preserves RationalMaps.injective
            SqrtTwo.nested SqrtTwo.squares SqrtTwo.exact_error Dedekind.least Cauchy.upper_bound
            RealComparison.compare RealComparison.embedding RealComparison.strict
            RealComparison.recovers RealComparison.equivalence Locators.rational_locator
            LocatorSearch.refine_before LocatorSearch.brackets SquareRootTwo.locator
            SquareRootTwo.comparison SquareDensity.dense RegularCompletion.dense RegularCompletion.unique
            RealLimits.complete RealLimits.error RealLimits.unique RealLimits.cauchy_complete
            RealOrder.lower_inclusion"""),
        (quotient | {"lem"}, """
            Dedekind.classical_location Locators.classical LocatorSearch.comparison
            LocatorSearch.transported_lower RealLimits.cauchy_limit
            RealRing.ring RealOrder.cone RealOrder.linear RealOrder.weak RealOrder.strict
            RealField.field RealEmbedding.embedding CauchyField.field CauchyField.hom
            CauchyField.embedding CauchyField.compare_mul CauchyField.compare_inverse
            CauchyField.transport_add CauchyField.transport_mul CauchyField.transport_neg
            CauchyField.transport_zero CauchyField.transport_one CauchyField.transport_rational
            CauchyField.transport_le CauchyField.transport_lt RealRoot.square RealRoot.multiplicative
            BisectionValue.identifies BisectionValue.square
            ComplexNorm.squared ComplexNorm.product ComplexNorm.triangle ComplexNorm.definite
            QuaternionNorm.squared QuaternionNorm.product QuaternionNorm.triangle QuaternionNorm.definite
            NumberLine.complex_field NumberLine.inverse_left NumberLine.inverse_right NumberLine.project"""),
        (set(), "ComplexNumbers.field ComplexNumbers.norm_mul Hamilton.norm_mul Hamilton.noncommutative"),
        ({"FreeEqualityGroupoid.mor"}, "Hamilton.inverse_right Hamilton.inverse_left"),
    ]
    expected = {name: axioms for axioms, names in groups for name in names.split()}
    audit(directory, "NumberSystemAssumptions", source, expected)
    print(f"Checked assumptions of {len(expected)} number system declarations.")


if __name__ == "__main__":
    with tempfile.TemporaryDirectory(prefix="hottm-arithmetic-") as tmp:
        check_printing(Path(tmp))
        check_rational_printing(Path(tmp))
        check_assumptions(Path(tmp))
        check_number_systems(Path(tmp))
