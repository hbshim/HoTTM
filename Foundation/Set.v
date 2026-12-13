From HoTTM.Foundation Require Export Logic.

Definition is_set (A:Type)
  := ∏ (x y: A) (p q: x = y), (p = q).
