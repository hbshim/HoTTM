"""Assemble the source-only native transfer clients and generated tests."""
from itertools import product
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
LEVELS = ("0", "1", "2a", "2b", "3", "4")


def checks(head, prefix):
    for m, n in product(LEVELS, repeat=2):
        yield f"Trocq Check Lift {head} {prefix}_rel{m}{n}."


def cases():
    for name in ("EqualityAudit", "Frozen/DeMorgan", "Frozen/LowBit", "PathTactic",
                 "CompanionTransfer", "ComputationalTransfer", "UniverseTest", "NativeBackend",
                 "NativePathTest", "FunextExhaustive"):
        if name == "FunextExhaustive":
            text = runpy.run_path(str(HERE / "check-funext.py"))["exhaustive_source"]()
        else:
            text = (HERE / f"{name}.v").read_text()
        yield f"HoTTM/Tests/Trocq/{name}.v", text
    journal = ["From HoTTM.Infra Require Import TrocqBridge."]
    for m, n in product(LEVELS, repeat=2):
        journal.append(sort_case(m, n))
        journal.append(f"Print Assumptions type_{m}{n}.")
    yield "Demo/SortRules.v", "\n".join(journal)


def sort_case(m, n):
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
  Proof. trocq to (Q Type@{{i}}). exact target. Defined.
End Case_{c}.
"""


def derivation():
    source = (HERE / "NativeDerivation.v.in").read_text()
    for head, prefix in (("Forest", "Forest"), ("BasicTypes.Nat.Nat", "Param_native.Nat.Nat"),
                         ("BasicTypes.List.List", "Trocq.generic.Param_list.list"),
                         ("BasicTypes.Sum.Sum", "Param_native.Sum.Sum"),
                         ("BasicTypes.Zero", "Param_native.Zero.Zero"),
                         ("BasicTypes.Two.Two", "Param_native.Two.Two"),
                         ("BasicTypes.One.One", "Param_native.One.One")):
        source += "\n".join(checks(head, prefix)) + "\n"
    return source


def fixtures(name, count):
    tests = HERE / "NativeFixtures"
    names = (tests / (name + ".txt")).read_text().splitlines()
    if len(set(names)) != count or len(names) != count:
        raise ValueError(f"Unexpected {name} inventory")
    for module in names:
        source = (tests / f"{module}.v.in").read_text()
        if re.search(r"\b(?:[aA]dmit\w*|Axioms?|Elpi)\b", source):
            raise ValueError(f"Unexpected open or legacy fixture in {module}")
        yield f"Demo/{module}.v", source


def inductive_clients():
    return fixtures("inductive_clients", 4)


def unit_clients():
    return fixtures("unit_clients", 24)
