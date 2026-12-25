From HoTTM.Mathematics Require Import HigherCells.

Prod Inductive Parcel (I : Type) (D : I → Type) : I → Type :=
  | put (key : I) (payload : D key) : Parcel I D key
  | empty (key : I) : Parcel I D key.
Higher Inductive? Dispatch (I : Type) (D : I → Type) : I → Type :=
  | putAt : ∏ (key : I) (payload : D key), Dispatch I D key
  | emptyAt : ∏ key : I, Dispatch I D key.
Fail Check Dispatch.
Fail Check Dispatch_HIT.sf__Data.putAt.
Higher Inductive Dispatch (I : Type) (D : I → Type) : I → Type :=
  | putAt : ∏ (key : I) (payload : D key), Dispatch I D key
  | emptyAt : ∏ key : I, Dispatch I D key.

Higher Inductive? Bundle (I : Type) (D : I → Type) :=
  entry : ∏ (key : I) (value : D key), Bundle I D;
  forget : ∏ (key : I) (a b : D key), entry key a = entry key b.
Fail Check Bundle.
Higher Inductive Bundle (I : Type) (D : I → Type) :=
  entry : ∏ (key : I) (value : D key), Bundle I D;
  forget : ∏ (key : I) (a b : D key), entry key a = entry key b.
Fail Check Bundle.value.
Fail Check Bundle.entry.value.
Check Parcel.put.pred.
Check Parcel.put.pack.
Check Dispatch_rect_beta_putAt.
Check Bundle_rec_beta_forget.
Section SameData.
  Context (I : Type) (D : I → Type) (i : I) (d : D i).
  Example free : Parcel.put.pred I D i = D i := refl _.
  Example same : Parcel.put.pack I D i (i,(d,refl _)) = Parcel.put I D i d := refl _.
  Definition key_method (k : I) (_ : D k) := k.
  Definition compatible (k : I) (_ _ : D k) := refl k.
  Higher Definition key_of : Bundle I D → I := entry => key_method; forget => compatible.
  Example recover : key_of (@entry I D i d) = i := refl _.
  Fail Higher Definition missing : Bundle I D → I := entry => key_method.
End SameData.
