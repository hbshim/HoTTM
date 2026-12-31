(* Foreign inputs exercise rejection by the generator independently of
   rejection by the mathematical grammar. They precede activation. *)
Module ForeignTests.
  Inductive Hidden : Prop := hide (T : Type) (tail : Hidden).
  Inductive StrictTruth : SProp := strict_intro.
  Inductive WithStrict := { strict_evidence : StrictTruth }.
End ForeignTests.
Definition foreign_strict := SProp.
Definition foreign_prop := Prop.
