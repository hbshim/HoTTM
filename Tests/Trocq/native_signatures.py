"""Closed clients for positional universe instances and the public transfer rules."""
import re


def signatures(classes, arrow, dependent):
    # This is a client specification, independent of the OCaml generator.
    # Both argument levels fit in the result level. The dependent
    # rules using 2a reuse that bound when eliminating the weak inverse.
    for m, n in classes:
        cls = f"Param{m}{n}"
        yield (cls + "_sym", "u", "", f"forall (A B : Type@{{u}}), {cls}.Rel@{{u}} A B → Param{n}{m}.Rel@{{u}} B A",
               "(A B)%_type_scope P")
        ext = code = ext_args = code_args = ""
        if "4" in (m, n):
            ext = "(ext : funext_rule@{i j k}) (_ : funext_rule@{i k k}) (_ : funext_beta_rule@{i j k} ext) "
            code = "forall (code : relation_type_eq@{i j}), relation_transport_section@{i j} code → "
            ext_args, code_args = "ext outer beta ", "code section"
        elif {m, n} & {"2b", "3"}:
            ext, code = "(_ : funext_rule@{i j k}) ", "relation_type_eq@{i j} → "
            ext_args, code_args = "ext ", "code"
        suffix = "_ext" if ext else ""
        args = ext_args + "(A A')%_type_scope AR "
        inputs = f"forall {ext}(A A' : Type@{{i}}) "
        bounds = "i <= k, j <= k"
        dom = f"Param{arrow[n]}{arrow[m]}"
        yield (cls + "_arrow" + suffix, "i j k", bounds,
               inputs + f"(_ : {dom}.Rel@{{i}} A A') (B B' : Type@{{j}}), "
               f"{cls}.Rel@{{j}} B B' → {cls}.Rel@{{k}} (A → B) (A' → B')",
               args + "(B B')%_type_scope BR")
        levels = "i j k"
        dom = f"Param{dependent[n]}{dependent[m]}"
        yield (cls + "_forall" + suffix, levels, bounds,
               inputs + f"(AR : {dom}.Rel@{{i}} A A') (B : A → Type@{{j}}) (B' : A' → Type@{{j}}), "
               f"(forall a a', {dom}.R _ _ AR a a' → {cls}.Rel@{{j}} (B a) (B' a')) → "
               f"{cls}.Rel@{{k}} (forall a, B a) (forall a', B' a')",
               args + "(B B' BR)%_function_scope")
        yield (cls + "_Type44", "i j", "i < j", code + f"{cls}.Rel@{{j}} Type@{{i}} Type@{{i}}", code_args)


def source(rules):
    if len({name for name, *_ in rules}) != 144 or len(rules) != 144:
        raise ValueError("Expected 36 converse, 72 function and 36 universe rules")
    yield "From HoTTM.Infra Require Import TrocqBridge."
    yield "From Trocq Require Import Hierarchy Param_arrow Param_forall Param_Type."
    yield "Set Printing Width 10000. Set Printing Universes. Set Printing All."
    for name, levels, bounds, typ, _ in rules:
        yield f"Definition check_{name}@{{{levels} | {bounds}}} : {typ} := @{name}@{{{levels}}}."
        yield f"About {name}. Print Assumptions {name}."
    # Reject a missing level and the obsolete fourth argument.
    yield "Fail Check @Param02a_forall@{_ _}."
    yield "Fail Check @Param02a_forall@{_ _ _ _}."
    yield "Fail Check @Param00_arrow@{_ _ _ _}."


def verify(output, rules):
    lines = set(output.splitlines())
    if output.count("Closed under the global context") != len(rules) or "Axioms:" in output:
        raise ValueError("Expected closed transfer rules")
    # A definition at a closed instance rejects stronger constraints. Check
    # the converse as well, identifying bound names by their positions.
    contexts = re.findall(r"(?m)^(Param\w+)@\{([^}]+)\} : .*\n\(\* [^|]+\|= ([^*]*)\*\)", output)
    if [name for name, *_ in contexts] != [name for name, *_ in rules]:
        raise ValueError("Missing or unrecognized rule contexts")
    modules = {"sym": "Hierarchy", "arrow": "Param_arrow", "forall": "Param_forall", "Type44": "Param_Type"}
    arguments = {s for s in lines if s.startswith("Arguments ")}
    for (name, levels, bounds, _, args), (_, actual, constraints) in zip(rules, contexts, strict=True):
        rename = dict(zip(actual.split(), levels.split(), strict=True))
        found = {" ".join(rename.get(t, t) for t in row.split()) for row in constraints.strip().splitlines()}
        if found != set(filter(None, bounds.split(", "))):
            raise ValueError(f"Changed universe constraints for {name}: {found}")
        module = modules[name.split("_")[1]]
        if f"Expands to: Constant Trocq.{module}.{name}" not in lines:
            raise ValueError(f"Changed declaration owner for {name}")
        if {f"{name} is transparent", f"{name} is universe polymorphic"} - lines:
            raise ValueError(f"Missing transparent polymorphic rule {name}")
        expected = {f"Arguments {name} {args}"} if args else set()
        if {s for s in arguments if s.startswith(f"Arguments {name} ")} != expected:
            raise ValueError(f"Changed argument conventions for {name}")
    print(f"Verified {len(rules)} closed native signatures, positional instances and assumptions.", flush=True)


CLIENT = """From HoTTM.Infra Require Import TrocqHITTranslation.
Set Universe Polymorphism.
Definition go (A B : Type) (r : Param44.Rel A B)
    (H : ∏ (x y : A), x = y → x = y) : ∏ (x y : B), x = y → x = y.
Proof. trocq_relation r in H as moved. exact moved. Defined.
Definition pull (A B : Type) (e : A ≃ B) (y : B) : A.
Proof. trocq_path (ua e). exact y. Defined.
Fail Example pull_reduces (A B : Type) (e : A ≃ B) : pull A B e = Equiv.inverse e := refl _.
Definition realized (A B : Type) (e : A ≃ B) (y : B) : A.
Proof. trocq_path (ua e) using e. exact y. Defined.
Example realized_reduces (A B : Type) (e : A ≃ B) : realized A B e = Equiv.inverse e := refl _.
Higher Inductive Edge := | l : Edge | r : Edge; seam : l = r.
Example edge_dependent (P : Edge → Type) (x : P l) (y : P r) (s : Sig.lift P seam x y) :
    apd (Edge_rect P x y s) seam = s := Edge_rect_beta_seam P x y s.
Example edge_ordinary (B : Type) (x y : B) (s : x = y) :
    ap (Edge_rec B x y s) seam = s := Edge_rec_beta_seam B x y s.
Set Printing Width 10000.
"""
HIT = {"FreeEqualityGroupoid.mor", "FreeEqualityGroupoid_compt1"}
CLIENTS = {"go": set(), "pull": {"ua"}, "realized": set(), "Edge_rect_beta_seam": HIT, "Edge_rec_beta_seam": HIT}


def check_clients(work, compile_one):
    path = "Demo/Interfaces.v"
    (work / path).write_text(CLIENT + "".join(
        f'About {name}. Redirect "{name}-axioms" Print Assumptions {name}.\n' for name in CLIENTS))
    output = compile_one(path)
    for name, expected in CLIENTS.items():
        report = (work / f"{name}-axioms.out").read_text()
        found = set(re.findall(r"^([\w.]+)\s*:", report, re.M)) - {"Axioms"}
        if (found != expected or (not expected and "Closed under the global context" not in report)
                or f"{name} is transparent" not in output or f"{name} is universe polymorphic" not in output):
            raise ValueError(f"Unexpected client interface or assumptions for {name}: {report}\n{output}")
    print("Verified native transfer, transport, specified inverse and both edge computation laws.", flush=True)
