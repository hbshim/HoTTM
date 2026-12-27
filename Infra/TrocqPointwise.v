(** Private vocabulary for compiling the Trocq sources. Only their compiler
    invocation imports this adapter. No old name enters the public chain. *)
Require HoTTM.Foundation.PointwiseEquality.

Module Homotopy.
  Module LeftInverse := PointwiseEquality.PointwiseEquality.LeftInverse.
  Module RightInverse := PointwiseEquality.PointwiseEquality.RightInverse.
  Export (coercions) LeftInverse RightInverse.
  Notation homotopy := PointwiseEquality.PointwiseEquality.pointwise_equality (only parsing).
  Notation happly := PointwiseEquality.PointwiseEquality.happly (only parsing).
End Homotopy.
