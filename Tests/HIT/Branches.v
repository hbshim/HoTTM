From HoTTM Require Import Foundation.
Check Branch Obligations.
Check Nat.Fin.next.Data.
Check Fin.first.at_index.
Check Nat.succ.arg1.
Check Nat.succ.inject.
Check Nat.zero.literal.
Check eq.refl.pack.
Check FreeEqualityGroupoid.obj.Data.
Fail Check Equality.Fin.next.Data.

Definition packs (n : Nat) (i : Fin n) :
  Fin.next.pack (Nat.succ n) (n,(i,refl _)) = @Nat.next n i := refl _.
Definition injected n : Nat.succ.inject (Nat.succ.build n) = Nat.succ n := refl _.

Inductive Ref (I : Type) : I → Type := tag : ∏ i : I, Ref I i.
Derive Branches Deferred Ref.
Fail Check Branch Obligations.
Fail Check Ref.tag.pack.
Fail Derive Decomposition Ref as TooEarly.
Module Later.
  Resolve Branch Obligations.
  Check Branch Obligations.
End Later.
Check Later.Ref.tag.pack.
Fail Resolve Branches Ref.
Module Alias := Later.Ref.
Definition recovered (I : Type) (i : I) :
  Alias.tag.pack I i (i,refl _) = tag I i := refl _.
Check Branch Obligations.
