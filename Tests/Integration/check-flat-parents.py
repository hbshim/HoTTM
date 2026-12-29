"""Compare unreduced record output and exercise withdrawal in a fresh Rocq."""
import os
from pathlib import Path
import shutil
import subprocess
import tempfile

from native_paths import native_paths


IMPORTS = """From HoTTM.Foundation Require Import Quiver.
From HoTTMNamespaceTests Require Import FlatParents.
"""
RAW = """Set Printing All.
Set Printing Width 1000.
Print OWNER.Shape.Shape.
Check @OWNER.Shape.pack.
Print OWNER.Shape.Shape_rect.
Print OWNER.Shape.Shape_rec.
Print OWNER.Shape.Shape_ind.
Print OWNER.Shape.Shape_sind.
"""
SESSION = """Declare ML Module "hottm-flat-checks.plugin".
CompareFlatTables Generated.Shape.Shape Control.Shape.Shape.
Module Reference.
  Inductive Flat := { slot : option Flat; tag : One }.
End Reference.
CompareFlatTables Wrapped.Wrapped Reference.Flat.
Print Structure Wrapped.
About Wrapped.base.
Example imported_slot : Slot.slot stem = Some tip := refl _.
Fail Check Wrapped.literal {| slot := None; tag := One.pt; base := Wrapped.base tip |}.
Fail Prod Inductive Negative := base :> Contra Negative; tag : One.
Fail Check NegativeStructure.
Fail Print Structure Negative.
Prod Inductive Negative := base :> Slot Negative; tag : One.
Back.
Fail Check Negative.base.
Fail Check NegativeStructure.
Module Legacy.
  Inductive Legacy := pack {
    Obj : Type; Hom : EndoRelation Obj;
    graph := QuiverH.Build_QuiverH Obj Hom; other := Obj; point : Obj
  }.
  Fail Derive Structure Predicates Legacy.
  RegisterLegacyLiteral Legacy.
End Legacy.
Section OldLabels.
  Context (A : Type) (H : EndoRelation A) (x : A) (Q : QuiverH).
  Check @Legacy.literal {| point := x; Obj := A; Hom := H |}.
  Fail Check Legacy.literal {| graph := Q; Obj := A; Hom := H; point := x |}.
  Fail Check @Legacy.literal {| Obj := A; graph := One.pt; Hom := H; point := x |}.
  Fail Check Legacy.literal {| point := x; Hom := H; Obj := A; other := A |}.
  Fail Check @Legacy.literal {| other := A; Obj := A; Hom := H; point := x |}.
End OldLabels.

Import Generated.
Print Coercion Paths Shape QuiverH.
Print Coercion Paths Forward QuiverH.
Print Structure Scoped.
About Shape.graph.
About Shape.Obj.
Module Via := Shape.
Fail Check Via.literal {| graph := One.pt |}.
Fail Check @Via.literal {| graph := One.pt |}.
Fail Check Via.literal {| bogus := One.pt |}.
Fail Check @Shape.literal {| point := One.pt; graph := One.pt |}.
Fail Check @Shape.literal {| point := One.pt; point := One.pt |}.

Prod Inductive Roll := pack graph :> QuiverH; point : Obj.
Back.
Fail Check Roll.graph.
Fail Check RollStructure.point.
Fail Print Structure Roll.
Fail Prod Inductive Roll := pack pred :> QuiverH; point : Obj.
Fail Check Roll.pred.
Fail Check Roll.point.
Fail Import Roll.
Prod Inductive Roll := pack graph :> QuiverH; point : Obj.
Print Structure Roll.
Print Coercion Paths Roll QuiverH.
Reset Roll.
Fail Check Roll.graph.
Fail Check RollStructure.point.
Quit.
"""


def main():
    build = Path(os.environ["DUNE_BUILD_DIR"]) / "default"
    rocq = ["rocq", "repl", "-q", "-noinit", *native_paths(),
            "-Q", build / "Infra", "HoTTM.Infra",
            "-Q", build / "Foundation", "HoTTM.Foundation",
            "-Q", build / "Tests/StructureNamespaces", "HoTTMNamespaceTests"]

    def raw(owner):
        with tempfile.TemporaryDirectory() as work:
            probe = Path(work) / "Inspect.v"
            probe.write_text(IMPORTS + RAW.replace("OWNER", owner))
            output = subprocess.check_output([*rocq, "-batch", "-l", probe], text=True)
        return " ".join(output.replace(owner + ".Shape.", "Shape.").split())

    generated, control = raw("Generated"), raw("Control")
    if (generated != control or "let " in generated or "graph" in generated
            or "Shape.pack Obj Hom point" not in generated):
        raise ValueError(f"Flat output differs from the control\n{generated}\n{control}")

    with tempfile.TemporaryDirectory() as work:
        plugin = Path(work) / "hottm-flat-checks"
        plugin.mkdir()
        src = Path(__file__).with_name("flat_parent_checks.mlg")
        shutil.copyfile(src, plugin / src.name)
        (plugin / "META").write_text('package "plugin" (directory = "." plugin(native) = "checks.cmxs")\n')
        subprocess.run(["rocq", "preprocess-mlg", src.name], cwd=plugin, check=True)
        subprocess.run(["ocamlfind", "ocamlopt", "-rectypes", "-thread", "-shared", "-package",
                        "HoTTM.predicates", "-o", "checks.cmxs", src.with_suffix(".ml").name],
                       cwd=plugin, check=True)
        env = dict(os.environ, OCAMLPATH=work + os.pathsep + os.environ["OCAMLPATH"])
        output = subprocess.run(rocq, input=IMPORTS + SESSION, text=True, check=True, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT).stdout
    expected = ("[Shape.graph] : Shape >-> QuiverH (reversible)",
                "[Forward.graph] : Forward >-> QuiverH\n",
                "Shape.graph is transparent", "Shape.Obj is a projection of Shape",
                "Wrapped.base is transparent", "Field slot from Slot.slot",
                "Parent base (coercion)", "imported_slot is defined",
                "Unexpected field Wrapped.base. Stored fields: slot, tag.",
                'Non strictly positive occurrence of "Negative"',
                "Unexpected field Via.bogus. Stored fields: Obj, Hom, point.",
                "Unexpected field Shape.graph. Stored fields: Obj, Hom, point.",
                "Repeated field Shape.point. Stored fields: Obj, Hom, point.",
                "pred already exists.", "Field Hom from QuiverH.Hom",
                "[Roll.graph] : Roll >-> QuiverH (reversible)")
    if ("Error:" in output or "Anomaly" in output or "Shape.graph is a projection" in output
            or output.count("Unexpected field Legacy.graph. Stored fields: Obj, Hom, point.") != 2
            or output.count("Unexpected field Legacy.other. Stored fields: Obj, Hom, point.") != 2
            or output.count("Unexpected field Via.graph. Stored fields: Obj, Hom, point.") != 2
            or output.count("Parent graph (coercion)") != 2
            or any(message not in output for message in expected)):
        raise ValueError(f"Parent registration, literal diagnostics or rollback failed\n{output}")
    print("Verified flat constructor, projections, four eliminators, coercions, labels and rollback.")


if __name__ == "__main__":
    main()
