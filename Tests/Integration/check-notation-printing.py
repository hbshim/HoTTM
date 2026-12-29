"""Compare both source and printed terms to explicit operations in fresh clients."""
import os
from pathlib import Path
import re
import subprocess
import tempfile

from native_paths import native_paths


BUILD = Path(os.environ["DUNE_BUILD_DIR"]).resolve() / "default"
BASE = """From HoTTM Require Import Foundation.
Set Printing Width 3000.
Section Operations.
Context (A B : Type) (x y : A) (p : x = y) (q : y = x)
  (f g : A → A) (H : f ∼ g) (e : A ≃ A)
  (Q : QuiverH) (u v : QuiverMorphism Q Q)
  (C : Category) (c : C) (a b : Category.Hom C c c)
  (G : Groupoid) (z : G) (s : Groupoid.Hom G z z).
"""
OPERATIONS = [
    ("(x = y)", "@Equality.eq A x y"),
    ("(x = y :> A)", "@Equality.eq A x y"),
    ("(p · q)⁻¹%_eq", "Eq.inv (Eq.concat p q)"),
    ("(p⁻¹ · q⁻¹)%_eq", "Eq.concat (Eq.inv p) (Eq.inv q)"),
    ("pt_eq f g", "PointwiseEquality.pointwise_equality f g"),
    ("H⁻¹%_pteq", "PtEq.inv H"),
    ("(id A)%_function", "fun t : A => t"),
    ("(g ∘ f)%_function", "fun t : A => g (f t)"),
    ("((g ∘ id A) ∼ g)%function", "pointwise_equality (fun t : A => g t) g"),
    ("(A → A)%_function", "forall _ : A, A"),
    ("(Q → Q)%_Quiver", "QuiverMorphism Q Q"),
    ("(id Q)%_Quiver", "QuiverMorphism.identity Q"),
    ("(v ∘ u)%_Quiver", "QuiverMorphism.compose v u"),
    ("(v ∘ id Q)%Quiver", "QuiverMorphism.compose v (QuiverMorphism.identity Q)"),
    ("(id C c)%_cat", "Category.identity C c"),
    ("(id G z)%_grpd", "Groupoid.identity G z"),
    ("(s ∘ s)%_grpd", "Groupoid.compose G s s"),
    ("(a ∘ b)%_cat", "Category.compose C a b"),
    ("(Category.identity C c ∘ b)%_cat", "Category.compose C (Category.identity C c) b"),
    ("s⁻¹%_grpd", "Groupoid.inverse G s"),
    ("Groupoid.compose G (s⁻¹%_grpd) s",
     "Category.compose (Groupoid.category G) (Groupoid.inverse G s) s"),
    ("(e ∘ e⁻¹)%_equiv", "equiv_compose (equiv_inverse e) e"),
    ("(A × B)%_type", "BasicTypes.product A B"),
    ("(A + B)%type", "Sum A B"),
    ("(1 + 2)%nat", "Nat.add 1%nat 2%nat"),
]
ARITHMETIC = """From HoTTM.Mathematics.Arithmetic Require Import FormalDifferences.
From HoTTM.Mathematics.Arithmetic Require Import Polynomials.
Set Printing Width 3000.
Section Operations.
Context (n m : ℕ) (z w : ℤ) (p r : ℤ[X]) (a b : Integer).
"""
SUMS = [
    ("(n + m)%nat", "Nat.add n m"),
    ("(n ≤ m)%nat", "nat_le n m"),
    ("(n ≤ m)%nat_compare", "NaturalNumber.strict_or_equal n m"),
    ("(z + w)%Z", "Integer.add z w"),
    ("(p * r + p)%poly", "Polynomial.add (Polynomial.mul p r) p"),
    ("(p ^ (n + m))%poly", "Polynomial.pow p (Nat.add n m)"),
    ("(a ⊕ b ⊗ a)%diff", "integer_add a (integer_mul b a)"),
]


def compile_client(directory, name, text):
    source = directory / (name + ".v")
    source.write_text(text + "End Operations.\n")
    return subprocess.check_output(
        ["rocq", "compile", "-q", "-noinit", *native_paths(), "-R", BUILD, "HoTTM", source],
        cwd=directory, text=True)


def round_trip(directory, context, samples, scopes):
    for order in ([], scopes, scopes[::-1]):
        prefix = context + "".join(f"Local Open Scope {s}_scope.\n" for s in order)
        output = compile_client(directory, "Render", prefix + "".join(
            f"Check ({term}).\n" for term, _ in samples))
        printed = re.findall(r"^(.+)\n +: .+$", output, re.M)
        read = [prefix]
        for i, ((term, expected), actual) in enumerate(zip(samples, printed, strict=True)):
            if term == "pt_eq f g" and actual != "f ∼ g":
                raise ValueError(f"Pointwise equality printed as {actual!r}")
            read.append(f"Example source_{i} : ({term}) = ({expected}) := refl _.")
            read.append(f"Example printed_{i} : ({actual}) = ({expected}) := refl _.")
        compile_client(directory, "Readback", "\n".join(read) + "\n")
    print(f"Verified {len(samples)} terms in default and two competing scope orders.")


with tempfile.TemporaryDirectory() as tmp:
    goal = compile_client(Path(tmp), "PointwiseGoal", BASE +
                          "Goal pt_eq f g. Proof. Show. exact H. Defined.\n")
    if "H : f ∼ g" not in goal or not re.search(r"^ +=+\s+f ∼ g\s*\Z", goal, re.M):
        raise ValueError(f"Unexpected pointwise equality goal:\n{goal}")
    round_trip(Path(tmp), BASE, OPERATIONS,
               ["function", "eq", "pointwise_equality", "equiv", "groupoid", "category", "quiver"])
    round_trip(Path(tmp), ARITHMETIC, SUMS,
               ["type", "nat", "nat_comparison", "integer", "polynomial", "formal_difference"])
