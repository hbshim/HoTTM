From HoTTM.Foundation Require Import TypeSequence.

(* Recursive equality input without a truncation law. In the intended
   signature the variable ranges over the finished carrier. At one stage
   it ranges only over the preceding approximation. *)
#[qualified] Higher Inductive Bouquet (A : Type) :=
  center : Bouquet A;
  petal : A → center = center.
Definition send {A B : Type} (f : A → B) : Bouquet A → Bouquet B :=
  @Bouquet.rec A (Bouquet B) Bouquet.center (λ x ↦ Bouquet.petal (f x)).
Definition send_center {A B : Type} (f : A → B) :
  send f Bouquet.center = Bouquet.center := refl _.
Definition send_petal {A B : Type} (f : A → B) (x : A) :
  ap (send f) (Bouquet.petal x) = Bouquet.petal (f x) :=
  @Bouquet.rec_beta_petal A (Bouquet B) Bouquet.center (λ t ↦ Bouquet.petal (f t)) x.

Definition back {Y : Type} {u v : Y} (a : u = v) (p : v = v) : u = u :=
  transport (λ t ↦ t = t) a⁻¹%_eq p.
