"""Adapt only the backend-specific commands of the existing parity clients.

The legacy suite still checks the historical Corelib universe by name. A client
without that library instead uses a fresh rigid lower bound and also checks the
library cannot be imported. The mathematical declarations are shared.
"""
from itertools import product
from pathlib import Path
import re
import runpy

HERE = Path(__file__).resolve().parent
LEVELS = ("0", "1", "2a", "2b", "3", "4")


def checks(head, prefix):
    for m, n in product(LEVELS, repeat=2):
        yield f"Trocq Check Lift {head} {prefix}_rel{m}{n}."


def adapt(name):
    if name == "FunextExhaustive":
        s = runpy.run_path(str(HERE / "check-funext.py"))["exhaustive_source"]()
    else:
        s = (HERE / f"{name}.v").read_text()
    old = "Constraint Corelib.Init.Logic.Logic_lemmas.equality.u0 < i,"
    if old in s:
        s = ("Monomorphic Universe native_lower_bound.\n" +
             s.replace(old, "Constraint native_lower_bound < i,"))
        # A later import can otherwise capture the freshly declared level.
        s = s.replace("native_lower_bound", name + "_lower_bound")
    s = re.sub(r'Elpi audit_paths ((?:"[\w.\x27]+"\s*)+)\.',
               lambda m: "Trocq Audit " + m[1].replace('"', "") + ".", s)
    if name == "FunextExhaustive":
        s = re.sub(r"Print Assumptions (transfer_(?:arrow|forall)_\w+)\.",
                   r"Print \1. Print Assumptions \1.", s)
    if "Elpi " in s:
        raise ValueError(f"Unmigrated command in {name}")
    return s


def cases():
    for name in ("EqualityAudit", "Frozen/DeMorgan", "Frozen/LowBit", "PathTactic",
                 "CompanionTransfer", "ComputationalTransfer", "UniverseTest", "NativeBackend",
                 "NativePathTest", "FunextExhaustive"):
        yield f"HoTTM/Tests/Trocq/{name}.v", adapt(name)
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
