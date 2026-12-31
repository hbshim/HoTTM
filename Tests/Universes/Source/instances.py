"""Re-elaborate the reviewed arithmetic examples in a disposable client."""
import argparse
import os
from pathlib import Path
import re
from string import Template
import subprocess
import sys
from tempfile import TemporaryDirectory

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(ROOT / "tools/universes"))
from native import build_plugin, environment, native_paths, read_rows
from sharing import compile_source
from kernel_context import check_kernel_context

ARITH = Path("Mathematics/Arithmetic")
PRELUDE = """From HoTTM.Mathematics.NumberTheory Require Import FundamentalTheoremOfArithmetic.
Local Notation N := Nat.
Local Open Scope nat_scope.
Local Infix "*" := nat_mul : nat_scope.
Local Open Scope formal_difference_scope.
Local Opaque integer_add integer_mul integer_neg of_nat absolute.
"""
STEP = "  Specialize Proof Universes 2000000.\n"


def require(ok, detail):
    if not ok:
        raise ValueError(detail)


def once(text, old, new):
    require(text.count(old) == 1, "Review the source around " + old)
    return text.replace(old, new)


def declaration(text, name, close, keyword="Definition"):
    # Match these specific top-level commands. A generated copy is indented.
    starts = list(re.finditer("^" + keyword + " " + name + r"\b", text, re.M))
    require(len(starts) == 1, name)
    begin = starts[0].start()
    return text[begin:text.index(close, begin) + len(close)]


def choices(build):
    def source(file):
        rel = ARITH / (file + ".v")
        data = (ROOT / rel).read_bytes()
        require(data == (build / rel).read_bytes(), f"Rebuild {rel} first")
        return data.decode()

    fd = source("FormalDifferences")
    ring = declaration(fd, "integer_ring", " |}.")
    signs = declaration(fd, "abs_mul", "\nDefined.")
    # Never turn the nested reading copy into a second trial.
    header, proof = signs.split("\nProof.\n")
    signs = header.partition("\n(* Readable proof")[0] + "\nProof.\n" + proof
    signs = once(signs, "abs_nat_product@{", "FormalDifferences.abs_nat_product@{")
    product = declaration(source("IntegerFactorization"), "abs_product", "\nDefined.")
    # Compare at identical imports. The unreviewed runs must not execute
    # even the explicit command, which is independent of the default.
    pinned = once(signs, STEP, "")
    before = once(once(signs, "abs_nat@{_ _ _ _ 0}", "abs_nat"),
                  "abs_neg_nat@{_ _ _ 0 _ 0 0}", "abs_neg_nat")
    previous = once(before, STEP, "")
    vector, = re.findall(r"abs_nat_product(@\{[^}]*\})", previous)
    high = {10, 11, 32, 40, 48, 54, 55, 65}
    expected = ["_" if i <= 8 else "h" if i in high else "0" for i in range(1, 78)]
    require(vector[2:-1].split() == expected, "Review abs_nat_product positions")
    inferred = once(once(previous, vector, ""), "abs_mul@{h +}", "abs_mul")
    # A tempting extension of the visible pins. Despite the equal width,
    # re-elaboration changes the bounds and leaves fresh rewrite instances.
    extra = pinned
    for head, slots in (("integer_sign_cases", "_ _ 0 _ _ _ _ _ 0 0"),
                        ("neg_mul", "0 _ _ _ _ _ 0 0 _ _ _ _ 0 _ 0 0 0 0 0 0"),
                        ("abs_neg", "_ 0 _ 0 _ 0 _ _ _ 0 0 0 0 0 0 0 0 _ 0 0 0 0 0")):
        extra = once(extra, "(" + head + " ", "(" + head + "@{" + slots + "} ")

    assoc, = re.findall(r"integer_mul_assoc(@\{[^}]*\})", ring)
    slots = ["h" if i in (2, 20) else "0" for i in range(1, 71)]
    require(assoc[2:-1].split() == slots, "Review integer_mul_assoc positions")
    # Inference needs an extensible binder. Also exercise the actual closed
    # specification below, where removing the annotation must fail.
    loose = once(ring, assoc, "")
    raw = once(loose, "h | 0 < h", "h +")
    divert = declaration((HERE.parent / "Automatic.v.in").read_text(), "divert", "One.pt@{u}.")
    parts = [PRELUDE, divert, "Local Unset HoTTM Minimize Universes."]

    def add(text, old, new):
        parts.append(once(text, "Definition " + old, "Definition " + new))

    def singleton(name, op):
        body = "refl x"
        for _ in range(32):
            body = f"{op} A x ({body})"
        parts.append(f"Definition {name} (A : Type) (x : A) : x = x := {body}.")

    singleton("baseline32", "divert")
    singleton("pinned32", "divert@{_ 0}")
    parts.append("Fail " + once(loose, "Definition integer_ring", "Definition too_small"))
    add(raw, "integer_ring", "ring_loose")
    add(ring, "integer_ring", "ring_source")
    for label, text in (("inferred", inferred), ("previous", previous), ("source", pinned),
                        ("extra", extra), ("before", before), ("off", signs)):
        add(text, "abs_mul", "signs_" + label)
    add(once(product, STEP, ""), "abs_product", "product_raw")
    add(product, "abs_product", "product_off")

    # Vary the upstream declaration. Swapping unconstrained proof-only
    # arguments 22 and 23 still typechecks at the same width and bounds.
    levels = [f"v{i}" for i in range(1, 71)]
    swapped = levels.copy()
    swapped[21], swapped[22] = swapped[22], swapped[21]
    for name, binders, args in (("ordinary", levels, levels), ("permuted", levels, swapped),
                                ("wider", levels + ["extra"], levels)):
        parts.append(f"Definition {name}@{{{' '.join(binders)} +}} := "
                     f"integer_mul_assoc@{{{' '.join(args)}}}.")
    for name in ("ordinary", "permuted", "wider"):
        parts.append(("Fail " if name == "wider" else "") +
                     f"Definition use_{name}@{{h | 0 < h}} := {name}{assoc}.")
    parts.append("Definition use_wider_fixed@{h | 0 < h} := wider" + assoc[:-1] + " 0}.")

    parts.append("Local Set HoTTM Minimize Universes.")
    singleton("automatic32", "divert")
    add(ring, "integer_ring", "ring_on")
    add(signs, "abs_mul", "signs_on")
    add(product, "abs_product", "product_on")
    return "\n".join(parts) + "\n", " ".join(slots)


def factorization(work, build):
    # Deliberately try the visible Set choices from the discharged term.
    # Keep all other positions inferred. Never insert printer output as code.
    name = "fundamental_theorem_of_arithmetic"
    rel = Path("Mathematics/NumberTheory/FundamentalTheoremOfArithmetic.v")
    source = (ROOT / rel).read_text()
    require(source == (build / rel).read_text(), f"Rebuild {rel} first")
    original = once(declaration(source, name, "\nDefined.", "Theorem"), STEP, "")
    probe = work / "Observed.v"
    probe.write_text(PRELUDE + f"Set Printing All.\nSet Printing Universes.\nPrint {name}.\n")
    printed = subprocess.check_output(
        ["rocq", "repl", "-q", "-noinit", "-batch", *native_paths(), "-R", build, "HoTTM",
         "-l", probe], cwd=work, env=environment(work, ()), text=True)
    candidate = original
    for head in ("numerical_factorization_from_ufd", "integers_are_a_unique_factorization_domain"):
        vector, = re.findall(r"\b" + head + r"@\{([^}]+)\}", printed)
        args = ["0" if slot == "0" else "_" for slot in vector.split()]
        print(head, len(args), "positions,", args.count("0"), "at Set")
        lines = [" ".join(args[i:i+36]) for i in range(0, len(args), 36)]
        candidate = once(candidate, head, head + "@{" + "\n    ".join(lines) + "}")
    return ("Local Unset HoTTM Minimize Universes.\n" +
            once(original, name, "factorization_raw") + "\n" +
            once(candidate, name, "factorization_visible") + "\n")


# First-use order in the abstract type, then in the body. A width check
# alone accepts both instances of the deliberately permuted example.
ASCENDING = list(range(1, 71))
ORDER = {
    "integer_mul_assoc": ASCENDING,
    "ordinary": ASCENDING,
    "permuted": [*range(1, 22), 23, 22, *range(24, 71)],
    "FormalDifferences.abs_nat_product": [
        1, 8, *range(2, 8), 15, *range(9, 15), 17, 16, 18, 19, 20,
        *range(22, 27), 21, *range(27, 52), 71, *range(52, 71), 74, 72, 73, 75, 76, 77],
    "abs_nat": list(range(1, 6)),
    "abs_neg_nat": list(range(1, 8)),
    "abs_mul": [14, 5, 9, 10, 11, 12, 2, 3, 1, 4, 6, 7, 8, 13, 15, 16, 17, 18],
    "abs_product": [2, 3, 4, 1, 5],
}

# Discharged levels, positions occurring in the type, constraints.
EXPECTED = {
    "baseline32": (33, 1, 0), "pinned32": (1, 1, 0), "automatic32": (1, 1, 0),
    "ordinary": (70, 18, 5), "permuted": (70, 18, 5), "wider": (71, 18, 5),
    "ring_loose": (54, 0, 5), "ring_source": (1, 0, 1),
    "signs_inferred": (120, 8, 40), "signs_previous": (52, 8, 22),
    "signs_source": (48, 8, 22), "signs_extra": (18, 8, 10),
    "signs_before": (18, 8, 16), "signs_off": (18, 8, 16),
    "product_raw": (12, 4, 7), "product_off": (5, 4, 4),
}


def check(work, build, quick):
    src, assoc = choices(build)
    if not quick:
        src += factorization(work, build)
    (work / "Choices.v").write_text(src)
    compile_source(work, build, "Choices.v", ())
    build_plugin(work, "hottm-ordered", HERE / "ordered.mlg")
    build_plugin(work, "hottm-costs", HERE.parent / "costs.mlg")
    probe = work / "Inspect.v"
    probe.write_text(PRELUDE + """Require Import Choices.
Declare ML Module "hottm-ordered.plugin".
Compare Ordered Definitions automatic32 pinned32.
Compare Ordered Definitions integer_ring ring_on.
Compare Ordered Definitions ring_on ring_source.
Compare Ordered Definitions abs_mul signs_on.
Compare Ordered Definitions signs_on signs_off.
Compare Ordered Definitions signs_before signs_off.
Compare Ordered Definitions abs_product product_on.
Compare Ordered Definitions product_on product_off.
Fail Compare Ordered Definitions signs_extra signs_off.
Fail Compare Ordered Definitions ordinary permuted.
Declare ML Module "hottm-costs.plugin".
Inspect Universe Costs.
""" + "".join(f"Inspect Universe Positions {name}.\n" for name in ORDER))
    flags = [*native_paths(), "-R", build, "HoTTM", "-Q", work, ""]
    if not quick:
        with probe.open("a") as f:
            f.write("Fail Compare Ordered Definitions factorization_visible "
                    "fundamental_theorem_of_arithmetic.\n")
    fta = "HoTTM.Mathematics.NumberTheory.FundamentalTheoremOfArithmetic."
    env = environment(work, ("Choices.", fta))
    out = subprocess.check_output(["rocq", "repl", "-q", "-noinit", "-batch", *flags, "-l", probe],
                                  cwd=work, env=env, text=True)
    (work / "positions.log").write_text(out)
    orders = {name: list(map(int, positions.split(",")))
              for name, positions in re.findall(r"^Positions (\S+) ([0-9,]+)$", out, re.M)}
    for name, expected in ORDER.items():
        require(orders.get(name) == expected, ("Review positional use", name, orders.get(name)))
    rows = read_rows(work / "costs.tsv")
    print("declaration levels interface constraints body_entries")
    expected_rows = {"Choices." + name: counts for name, counts in EXPECTED.items()}
    if not quick:
        expected_rows.update({"Choices.factorization_raw": (5271, 44, 1092),
                              "Choices.factorization_visible": (246, 44, 188),
                              fta + "fundamental_theorem_of_arithmetic": (525, 44, 545)})
    for name, expected in expected_rows.items():
        row = rows[name]
        found = row["levels"], row["interface"], row["constraints"]
        print(name, *found, row["body_entries"])
        require(row["kind"] == "transparent" and found == expected, (name, expected, row))
    if quick:
        return
    client = Template((HERE / "Client.v.in").read_text()).substitute(ASSOC=assoc)
    (work / "Client.v").write_text(client)
    out = compile_source(work, build, "Client.v", ())
    (work / "assumptions.log").write_text(out)
    closed, *groups = out.split("Axioms:")
    require(closed.count("Closed under the global context") == 2 and
            len(groups) == client.count("Print Assumptions ") - 2, out)
    require(len({g.strip() for g in groups}) == 1, out)
    require(set(re.findall(r"^(\S+) :", groups[0], re.M)) ==
            {"ua", "ua_counit", "FreeEqualityGroupoid.mor"}, out)
    summary = subprocess.check_output(["rocq", "check", "-silent", "-o", *flags, "Client"],
                                      cwd=work, env=env, stderr=subprocess.STDOUT, text=True)
    (work / "kernel.log").write_text(summary)
    check_kernel_context(summary, mathematics=True)
    print("Fresh client, assumptions and kernel passed.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="retain trials and evidence in a new directory")
    parser.add_argument("--quick", action="store_true", help="positions and definitions only")
    args = parser.parse_args()
    with TemporaryDirectory(prefix="source-instances-") as tmp:
        work = args.output.resolve() if args.output else Path(tmp)
        if args.output:
            work.mkdir()
        check(work, Path(os.environ["DUNE_BUILD_DIR"]) / "default", args.quick)
