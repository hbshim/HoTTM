From HoTTM.Mathematics Require Language.
Record Native := make { payload : Type }.
Inductive Plain := p.
Module LocalSyntax.
  Import Language.
  Structure Tag := raw : Type.
  Section Scoped. Universe u. Definition stored (S : Set@{u}) : Type := S. End Scoped.
End LocalSyntax.
Record Back := build { space : Type }.
