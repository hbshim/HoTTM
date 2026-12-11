From HoTTM.Foundation Require Export Logic.

Definition isSet (A:Type)
  := ∏ (x y: A) (p q: x = y), (p = q).
