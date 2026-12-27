"""Check each direct dependency and exercise the cumulative exports in fresh Rocq sessions."""
import os
from pathlib import Path
import re
import subprocess
import tempfile


PREDICATES = """Prod Inductive Triple (A B C : Type) := seed : A; tag : B; value : C.
Definition extras (A B C : Type) (x : A) (y : B) (z : C) : Triple.seed_pred A B C x := (y,z).
Definition earlier_fields (A B C : Type) (x : A) (y : B) (z : C) : Triple.pred A B C z := (x,y).
Prod Inductive Single (A : Type) := entry : A.
Derive Completions Single.
Definition empty_completion (A : Type) (x : A) : entry_completion A x := One.pt.
"""
EQUALITY = """Check @transport.
Definition native_identity {A : Type} (x y : A) : (x = y) = Equality.eq x y := refl _.
Goal forall (A : Type) (x0 : A), x0 = x0.
  intros A x0. exact (refl x0).
Qed.
"""
TRANSFER = """Univalence Definition identified {A B : Type} (e : A ≃ B) : A = B.
Proof. ua. exact e. Defined.
Example companion {A B : Type} (e : A ≃ B) : identified e = ua (identified_equiv e) := refl _.
Definition moved {A B : Type} (p : A = B) (x : A) : B.
Proof. trocq_path p in x as y. exact y. Defined.
Section Registered.
  Context (A B : Type) (back : B → A).
  Local Definition via_B := mkParam01 back.
  Trocq RelatedWith via_B via_B.
  Definition moved_back (b : B) : A.
  Proof. trocq to B with via_B. exact b. Defined.
  Example computes (b : B) : moved_back b = back b := refl _.
End Registered.
"""
QUIVER = """Definition on_quiver {D : QuiverM} (P : FreeEqGrpd D → Type)
  (s : ∏ x : D, P (FreeEqGrpd.obj x))
  (t : ∏ a : QuiverM.Mor D, Sig.lift P (FreeEqGrpd.mor a) (s (QuiverM.dom a)) (s (QuiverM.cod a)))
  (z : FreeEqGrpd D) : P z.
Proof. elim z. exact s. exact t. Defined.
"""
HIT = """Higher Inductive Segment :=
  | left_end : Segment
  | right_end : Segment;
  segment_edge : left_end = right_end :> Segment.
Example at_left (A : Type) (a b : A) (p : a = b) : Segment_rec A a b p left_end = a := refl _.
Example at_edge (A : Type) (a b : A) (p : a = b) : ap (Segment_rec A a b p) segment_edge = p :=
  Segment_rec_beta_segment_edge A a b p.
"""

# Each entry extends the client of its predecessor.
STAGES = [
    ("Infra/Tactics/All", "Ltac2 Check TacticEnv.term."),
    ("Foundation/Notations", "Check (∏ A : Type, A)."),
    ("Foundation/BasicTypes", PREDICATES),
    ("Infra/RocqNumberBridge", "Check (10%nat : ℕ). Check (0xA%hexnat : ℕ). Check (0xA%binNat : BinNat). "
                              "Definition optional {A : Type} (x : option A) : RocqNumberBridge.option A := x. "
                              "Check (fun A (a : A) => (Some a : RocqNumberBridge.option A)). "
                              "Check (@None : forall A : Type, RocqNumberBridge.option A). Check @option_rect. "
                              "Check RocqNumberBridge.DecimalDigits.digit_count. "
                              "Check RocqNumberBridge.HexadecimalDigits.digit_count."),
    ("Foundation/Equality", EQUALITY),
    ("Foundation/Homotopy", "Check @homotopy."),
    ("Foundation/Quiver", "Check @unindex_quiver. Check @index_unindex_hom. Check @unindex_index_arrow. Check @induce_quiver_compose."),
    ("Foundation/Categories", "Check @opposite_groupoid. Check @functor_preserves_inverses. Check CategoryCoherence. "
                              "Check @left_inverse_eq_inverse. Check @groupoid_morphism_is_monic. Check @groupoid_morphism_is_epic. "
                              "Check @Functor.preserves_identity. Check @Functor.preserves_composition."),
    ("Foundation/GroupoidAlgebra", "Check @Cell.horizontal. Check @Cell.cube. Check @Transformation.opposite."),
    ("Foundation/BaseChange", "Check @Pullback.fiber. Check @Lift.decomposition."),
    ("Foundation/EqualityAlgebra", "Check EqGrpd. Check @FiberSquare.over. Check @ProjectionLift.compare."),
    ("Foundation/DependentEquality", "Check @Sig.lift. Check @Sig.eq_of_lift. Check @apd."),
    ("Foundation/Equivalence", "Check @funext_equiv. Check QuiverPresentation.equivalence."),
    ("Infra/TrocqBridge", TRANSFER),
    ("Foundation/CubePasting", "Check @CubeBoundary.paste_i. Check @GroupoidHorn.fill."),
    ("Foundation/IsoComma", "Check @IsoComma.compose. Check @IsoCommaFunctor.universal. Check @pullback_universal."),
    ("Foundation/DiagramLifts", "Check @DiagramLift.square. Check @DiagramLift.cube. Check @DisplayedCell.cube_coordinate."),
    ("Foundation/EqualitySquare", "Check @DependentEqualitySquare. Goal forall (A : Type) (x00 : A), x00 = x00.\n"
                            "  intros A x00. exact (refl x00). Qed."),
    ("Foundation/EqualityCube", "Check @DependentEqualityCube. Check @EqualityCube.fill_left."),
    ("Foundation/Logic", "Check HProp.carrier. Check HProp.witness. Check is_prop. Check @prop_valued_pi_is_prop."),
    ("Foundation/Set", "Check @is_set."),
    ("Foundation/NaturalNumber", "Check @nat_add. Check (10%binNat : BinNat)."),
    ("Foundation/Relation", "Check @Relation."),
    ("Foundation/FreeEqGrpd", QUIVER),
    ("Infra/TrocqHITTranslation", HIT),
    ("Foundation/BasicHigherInductiveTypes", """Check Circle.base. Check Circle.loop. Check @Circle_rec_beta_loop. Check @Pushout.cocone.
Goal forall (A : Type) (base loop : A), A × A.
  intros A base loop. exact (base,loop).
Qed."""),
    ("Foundation/TypeSequence", "Check @TypeSequence.colimit."),
    ("Foundation/PropositionalTruncation", "Check @ptr."),
    ("Foundation/SmallImage", "Check @small_image."),
    ("Foundation/Truncation", "Check @SetTrunc_rect."),
    ("Foundation/Quotient", "Check @Quotient.rect."),
    ("Foundation/RelationalComposition", "Check @rel_comp."),
    ("Foundation/Category", "Check @isomorphism_ext. Check @functor_category. Check @terminal_objects_form_prop."),
    ("Foundation", ""),
]

# These implementations compile separately and enter the public environment here.
EARLY_TACTICS = ("refl lhs rhs inverse construct pathelim sig_eq_elim contradiction ua "
                "cancel_concat simplify_concat eq_elim rewrite").split()
SUPPORT = {"Infra/Tactics/All": ["HoTTM.Infra.Tactics." + name for name in EARLY_TACTICS],
           "Foundation/FreeEqGrpd": ["HoTTM.Infra.Tactics.elim"]}


def main():
    source = Path(__file__).resolve().parents[2]
    table = source / "Foundation/Dependencies.md"
    links = re.findall(r"^\| \d+ \| \[[^]]+\]\(([^)]+\.v)\)", table.read_text(), re.M)
    documented = [(table.parent / path).resolve().relative_to(source).with_suffix("").as_posix()
                  for path in links]
    stages = [path for path, _ in STAGES]
    if documented != stages:
        raise ValueError("The dependency table and the tested stages differ")
    files = {f.relative_to(source).with_suffix("").as_posix() for folder in ("Foundation", "Infra")
             for f in (source / folder).rglob("*.v") if not f.is_symlink() and not f.name.startswith(".#")}
    implementations = {"Infra/Tactics/" + name for name in [*EARLY_TACTICS, "TacticEnv", "Concat", "elim"]}
    if files | {"Foundation"} != set(stages) | implementations:
        raise ValueError("The documented stages and their supporting files must cover the source tree")

    infra = source / "Infra"
    inventory = infra / "README.md"
    entries = {link.split("#", 1)[0] for link in re.findall(r"\]\(([^)]+)\)", inventory.read_text())}
    sources = {p.relative_to(infra).as_posix() for p in infra.rglob("*") if p.is_file()
               and (p.suffix in {".v", ".ml", ".mlg", ".el"} or p.name in {"dune", "hottm-pg-dune-top"})}
    if missing := sources - entries:
        raise ValueError(f"Infrastructure files missing from the source map: {sorted(missing)}")

    root = Path(os.environ["DUNE_BUILD_DIR"]).resolve() / "default"
    flags = ["-q", "-noinit", "-R", root, "HoTTM"]
    previous = []
    examples = []
    with tempfile.TemporaryDirectory() as tmp:
        client = Path(tmp) / "Client.v"
        for path, example in STAGES:
            glob = (root / (path + ".glob")).read_text()
            if re.search(r"^R\d+:\d+ Trocq\.HoTTNotations \S+ .* not$", glob, re.M):
                raise ValueError(f"{path} resolved mathematical notation through Trocq")
            requires = re.findall(r"^R\d+:\d+ (HoTTM\.\S+) <> <> lib$", glob, re.M)
            if requires != previous + SUPPORT.get(path, []):
                raise ValueError(f"{path} directly requires {requires}")
            module = "HoTTM." + path.replace("/", ".")
            use = "From HoTTM Require Import Foundation." if path == "Foundation" else f"Require Import {module}."
            examples.append(example)
            boundary = ""
            if path == "Infra/RocqNumberBridge":
                boundary = """Fail Check Equality.eq.
Fail Check Equivalence.ua.
Check (fun P : BinNat -> Type => fun h : P 0xFFFFFFFFFFFFFFFF%binNat =>
  (h : P (BinaryDigits.read (BinaryDigits.write 18446744073709551615%binNat)))).
"""
            client.write_text(use + "\n" + boundary + "\n".join(examples))
            subprocess.run(["rocq", "repl", "-batch", *flags, "-l", client], check=True, stdout=subprocess.DEVNULL)
            previous = [module]
        subprocess.run(["rocq", "c", *flags, client], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
        references = client.with_suffix(".glob").read_text()
        if ("HoTTM.Foundation.Equality <> :::x_'='_x not" not in references or
                re.search(r"^R\d+:\d+ Trocq\.HoTTNotations \S+ .* not$", references, re.M)):
            raise ValueError("The public client's equality must resolve to HoTTM.Foundation.Equality")
    print(f"Verified the direct imports and cumulative interfaces of all {len(STAGES)} stages.")


if __name__ == "__main__":
    main()
