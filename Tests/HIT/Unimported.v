(* Loading is sufficient, even without importing the unqualified names. *)
From HoTTM.Mathematics Require Language.
Set Universe Polymorphism.
Structure Native := payload : Type.
Inductive Plain : Type := p : Plain.
Module LocalSyntax.
  Import Language.
  Structure Tag := raw : Type.
  Section Scoped. Universe u. Definition stored (S : Set@{u}) : Type := S. End Scoped.
End LocalSyntax.
Structure Back := space : Type.
Definition retained (P : Prop) : HoTTM.Foundation.Equality.HProp.HProp := P.
