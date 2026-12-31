"""Check each direct dependency and exercise the cumulative exports in fresh Rocq sessions."""
import argparse
import os
from pathlib import Path
import re
import runpy
import subprocess
import tempfile


PREDICATES = """Section EarlySigma.
  Universes i.
  Context (A : Type@{i}) (B : A → Type@{i}) (x : A) (y : B x).
  Let s : Sig@{i} A B := @Sig.literal@{i} A B {| pr2 := y; pr1 := x |}.
  Context (P : Sig@{i} A B → Type) (z : P (@Sig.pair@{i} A B x y)).
  Definition early_literal : P s := z.
  Definition early_pair : P (x, y) := z.
  Definition early_exists : P (exists B x y) := z.
  Definition early_second : B x := s.2.
  Definition early_fiber : Sig.pred A B s.1 := y.
End EarlySigma.
Structure Triple (A B C : Type) := seed : A; tag : B; value : C.
Definition extras (A B C : Type) (x : A) (y : B) (z : C) : Triple.seed_pred A B C x := (y,z).
Definition earlier_fields (A B C : Type) (x : A) (y : B) (z : C) : Triple.pred A B C z := (x,y).
Structure Single (A : Type) := entry : A.
Derive Completions Single.
Definition empty_completion (A : Type) (x : A) : entry_completion A x := One.pt.
"""
EQUALITY = """Check @transport.
Set Printing Universes. Unset Printing Universes.
Definition bundled_path (A : Set) (x y : A) : Prop := x = y.
Definition raw_witness (A : HSet) (x y : A) : is_prop (x = y) := HSet.witness A x y.
Definition proposition@{u} (P : Prop@{u}) : HProp@{u} := P.
Definition small_set@{u} (A : Set@{u}) : HSet@{u} := A.
Structure EarlyStructure := carrier : Set; point : carrier.
Inductive EarlyFamily (A : Type) : Type := | stored : A → EarlyFamily A.
Example early_projection (A : Set) (x : A) :
  EarlyStructure.point (EarlyStructure.Build_EarlyStructure A x) = x := refl _.
Example early_elimination (A : Type) (x : A) :
  EarlyFamily_rect A (λ _ ↦ A) (λ a ↦ a) (stored A x) = x := refl _.
Print Assumptions raw_witness.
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
SQUARE = """Check @DependentEqualitySquare.
Check @EqSq. Check @EqSqD. Check @EqSq.transpose. Check @EqSqD.constant. Fail Check @DepEqSq. Fail Check @DepEqSq.constant.
Check @EqSq_rect. Check @EqSq_rec. Check @EqSq_ind. Check @EqSq_sind.
Goal forall (A : Type) (x00 : A), x00 = x00.
  intros A x00. exact (refl x00).
Qed.
"""
CUBE = """Check @DependentEqualityCube. Check @EqualityCube.fill_left.
Check @EqCube. Check @EqCubeD. Check @EqCube.fill_left. Check @EqCubeD.constant. Check @EqCubeD.fill_left. Fail Check @DepEqCube. Fail Check @DepEqCube.constant.
Check @EqCube_rect. Check @EqCube_rec. Check @EqCube_ind. Check @EqCube_sind.
"""
QUIVER = """Definition on_quiver {D : QuiverM} (P : FreeEqualityGroupoid D → Type)
  (s : ∏ x : D, P (FrEqGrpd.obj x))
  (t : ∏ a : QuiverM.Mor D, Sig.lift P (FrEqGrpd.mor a) (s (QuiverM.dom a)) (s (QuiverM.cod a)))
  (z : FrEqGrpd D) : P z.
Proof. elim z. exact s. exact t. Defined.
"""
HIT = """Inductive Segment :=
  | left_end : Segment
  | right_end : Segment;
  segment_edge : left_end = right_end :> Segment.
Example at_left (A : Type) (a b : A) (p : a = b) : Segment_rec A a b p left_end = a := refl _.
Example at_edge (A : Type) (a b : A) (p : a = b) : ap (Segment_rec A a b p) segment_edge = p :=
  Segment_rec_beta_segment_edge A a b p.
"""

QUIVER_MAPS = """Check @unindex_quiver. Check @index_unindex_hom. Check @unindex_index_arrow.
Check @induce_quiver_compose. Check @Lift.decomposition. Check @canonical_lift.
Section QuiverScope.
  Local Open Scope quiver_scope.
  Context (X Y Z : QuiverH) (f : X → Y) (g : Y → Z).
  Example quiver_composite : g ∘ f = QuiverMorphism.compose g f := refl _.
  Example quiver_identity : id X = QuiverMorphism.identity X := refl _.
End QuiverScope.
"""
CATEGORY = """Check CategoryCoherence. Check @Functor.preserves_identity. Check @Functor.preserves_composition.
Check @Cell.horizontal. Check @Cell.cube. Check @CubeImage.map. Check @Transformation.opposite.
Check @Lift.identity. Check @Lift.compose. Check @inverses_agree. Check @eq_to_iso.
Check @product_category. Check @terminal_isomorphism. Check @univalence_from_iso_lifts.
Check @CategoryEquivalence.representative. Check CategoryStructure.pred.
Check @HoTTM.Foundation.Category.Category.compose.
Check @HoTTM.Foundation.Category.Functor.map1_pred.
Section CategoryScope.
  Local Open Scope category_scope.
  Context (C : Category) (x y z : C) (g : Category.Hom C y z) (f : Category.Hom C x y).
  Example category_quiver : QuiverH := C.
  Example category_composite : g ∘ f = Category.compose C g f := refl _.
  Example category_identity : id C x = Category.identity C x := refl _.
  Example functor_on_objects : Functor.map0 (Functoriality.identity C) x = x := refl _.
  Example iso_refl : Isomorphism.map (eq_to_iso (refl x)) = id C x := refl _.
End CategoryScope.
"""
GROUPOID = """Check @opposite_groupoid. Check @functor_preserves_inverses. Check @left_inverse_eq_inverse.
Check @groupoid_morphism_is_monic. Check @groupoid_morphism_is_epic. Check @Cell.reflect_vertical.
Check @Lift.inverse. Check @InverseCoherence.left. Check @IsoComma.compose. Check @IsoCommaFunctor.comparison.
Check @IsoCommaCone.assemble. Check @IsoComma.groupoid_from_cells. Check GroupoidStructure.pred.
Check @HoTTM.Foundation.Groupoid.Groupoid.inverse.
Check @HoTTM.Foundation.Groupoid.IsoComma.UnitAndAssociativityLaws.pred.
Section GroupoidScope.
  Local Open Scope groupoid_scope.
  Context (G : Groupoid) (x y : G) (f : Groupoid.Hom G x y).
  Example groupoid_category : Category := G.
  Example groupoid_quiver : QuiverH := G.
  Example groupoid_composite : f⁻¹ ∘ f = Category.compose G (Groupoid.inverse G f) f := refl _.
  Example groupoid_identity : id G x = Category.identity G x := refl _.
  Example arrow_inverse : (f⁻¹)%grpd = Groupoid.inverse G f := refl _.
  Example equality_inverse (p : x = y) : (p⁻¹)%eq = Eq.inv p := refl _.
End GroupoidScope.
"""

# Each entry extends the client of its predecessor.
STAGES = [
    ("Infra/Tactics/All", "Ltac2 Check TacticEnv.term."),
    ("Foundation/Notations", "Check (∏ A : Type, A)."),
    ("Foundation/BasicTypes", PREDICATES + "\nCheck Nat.Fin.next.Data. Check Nat.succ.inject."),
    ("Infra/RocqNumberBridge", "Check (10%nat : ℕ). Check (0xA%hexnat : ℕ). Check (0xA%binNat : BinNat). "
                              "Definition optional {A : Type} (x : option A) : RocqNumberBridge.option A := x. "
                              "Check (fun A (a : A) => (Some a : RocqNumberBridge.option A)). "
                              "Check (@None : forall A : Type, RocqNumberBridge.option A). Check @option_rect. "
                              "Check RocqNumberBridge.DecimalDigits.digit_count. "
                              "Check RocqNumberBridge.HexadecimalDigits.digit_count."),
    ("Foundation/Equality", EQUALITY + "\nCheck @Fin.next.pack. Check @eq.refl.pack. Check Branch Obligations."),
    ("Foundation/PointwiseEquality", "Check @pointwise_equality. Check @pt_eq. Check @PtEq.unit. Check @PointwiseEquality.unit. Check @Pullback.fiber. Check @Fiber.projection."),
    ("Foundation/Quiver", QUIVER_MAPS),
    ("Foundation/Category", CATEGORY),
    ("Foundation/Groupoid", GROUPOID),
    ("Foundation/EqualityAlgebra", "Check EqualityQuiver. Check EqualityCategory. Check EqualityGroupoid. "
                                   "Check EqQvr. Check EqCat. Check EqGrpd. Check @equality_functor. "
                                   "Check @FiberSquare.over. Check @ProjectionLift.compare. "
                                   "Check @equality_inverse_coherence. Check @relative_left_inverse. Check @DisplayedCell.cube_fiber."),
    ("Foundation/DependentEquality", "Check @Sig.lift. Check @Sig.eq_of_lift. Check @apd. "
                                     "Check @projection_composition. Check @LiftLaw.assoc. Check @lift_composition."),
    ("Foundation/Equivalence", "Check @funext_equiv. Check QuiverPresentation.equivalence. Check @object_eq_equiv_iso. "
                               "Check @IsoCommaFunctor.universal. Check @IsoCommaCone.universal. Check @pullback_universal. "
                               "Check @equality_pullback_quiver. Check @DiagramLift.square. Check @DiagramLift.cube. "
                               "Check @DisplayedCell.cube_coordinate. Check @coordinate_equiv."),
    ("Infra/TrocqBridge", TRANSFER + """
Example cone_companion (T X Y Z : Type) (f : X → Z) (u : Y → Z) :
  @pullback_cones T X Y Z f u = ua (@pullback_cones_equiv T X Y Z f u) := refl _.
"""),
    ("Foundation/CubePasting", "Check @CubeBoundary.paste_i. Check @GroupoidHorn.fill."),
    ("Foundation/EqualitySquare", SQUARE),
    ("Foundation/EqualityCube", CUBE),
    ("Foundation/Logic", "Check HProp.carrier. Check HProp.witness. Check is_prop. "
                         "Check @prop_valued_pi_is_prop. Check @terminal_objects_form_prop."),
    ("Foundation/Set", "Check @is_set. Check @has_hom_sets. Check @isomorphism_ext. "
                       "Check @functor_category. Check @natural_iso_from_components."),
    ("Foundation/NaturalNumber", "Check @nat_add. Check (10%binNat : BinNat)."),
    ("Foundation/Relation", "Check @Relation."),
    ("Foundation/FreeEqualityGroupoid", QUIVER),
    ("Infra/TrocqHITTranslation", HIT),
    ("Foundation/BasicHigherInductiveTypes", """Check Circle.base. Check Circle.loop. Check @Circle_rec_beta_loop. Check @Pushout.cocone.
Goal forall (A : Type) (base loop : A), A × A.
  intros A base loop. exact (base,loop).
Qed."""),
    ("Foundation/TypeSequence", "Check @TypeSequence.colimit."),
    ("Foundation/PropositionalTruncation", "Check @ptr. Check @essentially_surjective. "
                                            "Check @equivalence_essentially_surjective."),
    ("Foundation/SmallImage", "Check @small_image."),
    ("Foundation/Truncation", "Check @SetTrunc_rect."),
    ("Foundation/Quotient", "Check @Quotient.rect."),
    ("Foundation/RelationalComposition", "Check @rel_comp."),
    ("Foundation", ""),
]

# These implementations compile separately and enter the public environment here.
EARLY_TACTICS = ("refl lhs rhs inverse construct pathelim sig_eq_elim contradiction ua "
                "cancel_concat simplify_concat eq_elim rewrite").split()
SUPPORT = {"Infra/Tactics/All": ["HoTTM.Infra.Tactics." + name for name in EARLY_TACTICS],
           "Foundation/FreeEqualityGroupoid": ["HoTTM.Infra.Tactics.elim"]}


def check_equality_names(client, flags):
    # Conversion alone would also accept a transparent wrapper or a printing notation.
    names = {"EqQvr": "EqualityQuiver", "EqCat": "EqualityCategory", "EqGrpd": "EqualityGroupoid"}
    client.write_text("From HoTTM Require Import Foundation.\n" +
                      "".join(f"About {short}. Check {short}.\n" for short in names))
    output = subprocess.run(["rocq", "repl", "-batch", *flags, "-l", client],
                            check=True, text=True, stdout=subprocess.PIPE).stdout
    lines = output.splitlines()
    for short, full in names.items():
        if (f"Notation {short} := {full}" not in lines or
                f"Expands to: Constant HoTTM.Foundation.EqualityAlgebra.{full}" not in lines):
            raise ValueError(f"Unexpected resolution for {short}:\n{output}")
    printed = re.findall(r"^(\w+)\s+:", output, re.M)
    if printed != list(names.values()):
        raise ValueError(f"Expected canonical equality names, got {printed}")


def main(native_root=None):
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
    implementations.add("Infra/TrocqPointwise")
    # The native backend has its own logical root. Account for its inputs
    # individually so an unlisted file still fails this inventory.
    transfer = runpy.run_path(str(source / "tools/native-transfer.py"))["inputs"]()
    implementations.update("Infra/Transfer/" + n[:-2] for n in transfer if n.endswith(".v"))
    if files | {"Foundation"} != set(stages) | implementations:
        raise ValueError("The documented stages and their supporting files must cover the source tree")

    infra = source / "Infra"
    inventory = infra / "README.md"
    entries = {link.split("#", 1)[0] for link in re.findall(r"\]\(([^)]+)\)", inventory.read_text())}
    sources = {p.relative_to(infra).as_posix() for p in infra.rglob("*") if p.is_file()
               and (p.suffix in {".v", ".ml", ".mlg", ".el"} or p.name in {"dune", "hottm-pg-dune-top"})}
    sources.update("Transfer/" + n for n in transfer)
    if missing := sources - entries:
        raise ValueError(f"Infrastructure files missing from the source map: {sorted(missing)}")

    flags = ["-q", "-noinit"]
    if native_root is None:
        from native_paths import native_paths
        flags += native_paths()
        root = Path(os.environ["DUNE_BUILD_DIR"]).resolve() / "default"
    else:
        native_root = native_root.resolve(strict=True)
        root = native_root / "HoTTM"
        flags += ["-boot", "-R", native_root / "Ltac2", "Ltac2", "-R", native_root / "Trocq", "Trocq"]
    flags += ["-R", root, "HoTTM"]
    previous = []
    examples = []
    with tempfile.TemporaryDirectory() as tmp:
        client = Path(tmp) / "Client.v"
        # Inspect the registration before Import shortens the name to exists.
        client.write_text("Require HoTTM.Foundation.BasicTypes. Print Registered.\n")
        registered = subprocess.run(["rocq", "repl", "-batch", *flags, "-l", client],
                                    check=True, text=True, stdout=subprocess.PIPE).stdout
        if "BasicTypes.Sig.exists registered as trocq.exist" not in registered.splitlines():
            raise ValueError(f"Unexpected dependent-pair registration: {registered}")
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
            boundary = {
                "Foundation/Quiver": "Fail Check Category.",
                "Foundation/Equality": "Fail Check HoTTM.Mathematics.HigherCells. Fail Check @FreeEqualityGroupoid.",
                "Foundation/PointwiseEquality": "Fail Check @FreeEqualityGroupoid. Fail Check @QuiverH.",
                "Foundation/Category": "Fail Check Groupoid. Fail Check Lift.inverse. Fail Check Cell.reflect_vertical.",
                "Foundation/Groupoid": "Fail Check EqualityGroupoid. Fail Check EqGrpd. Fail Check has_hom_sets.",
                "Foundation/EqualityAlgebra": "Fail Check DisplayedCell.cube_coordinate.",
                "Foundation/Equivalence": "Fail Check pullback_cones.",
                "Foundation/Logic": "Fail Check has_hom_sets.",
                "Foundation/TypeSequence": "Fail Check essentially_surjective.",
            }.get(path, "")
            if path == "Infra/RocqNumberBridge":
                boundary = """Fail Check Equality.eq.
Fail Check Equivalence.ua.
Check (fun P : BinNat -> Type => fun h : P 0xFFFFFFFFFFFFFFFF%binNat =>
  (h : P (BinaryDigits.read (BinaryDigits.write 18446744073709551615%binNat)))).
"""
            elif path == "Foundation/EqualitySquare":
                boundary = "Fail Check @EqCube. Fail Check @EqCubeD.\n"
            client.write_text("\n".join([use, boundary, *examples]))
            subprocess.run(["rocq", "repl", "-batch", *flags, "-l", client], check=True, stdout=subprocess.DEVNULL)
            previous = [module]
        subprocess.run(["rocq", "c", *flags, client], cwd=tmp, check=True, stdout=subprocess.DEVNULL)
        references = client.with_suffix(".glob").read_text()
        if ("HoTTM.Foundation.Equality <> ::type_scope:x_'='_x not" not in references or
                re.search(r"^R\d+:\d+ Trocq\.HoTTNotations \S+ .* not$", references, re.M)):
            raise ValueError("The public client's equality must resolve to HoTTM.Foundation.Equality")
        check_equality_names(client, flags)
    print(f"Verified the direct imports and cumulative interfaces of all {len(STAGES)} stages.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--native-root", type=Path)
    main(parser.parse_args().native_root)
