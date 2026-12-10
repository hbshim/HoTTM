From HoTTM.HIT Require Export Higher.

Higher Inductive Interval := {
    {| i0 : Interval | i1 : Interval };
    seg : i0 = i1 :> Interval;
  }.

Higher Inductive Circle := {
    { base : Circle };
    loop : base = base :> Circle;
  }.

Higher Inductive Suspension (A:Type) := {
    {| north : Suspension A | south : Suspension A };
    merid : A → (north = south) :> Suspension A;
  }.

(** The parallel pair has a cocone leg from B. Each a gives the equality
    between the two composites into the coequalizer. *)
Higher Inductive Coequalizer (A B:Type) (f g: A → B) := {
    {coeq : B → Coequalizer A B f g};
    coequalizer_eq_cocone : ∀ a : A, coeq (f a) = coeq (g a) :> Coequalizer A B f g;
  }.

(** The two legs of the span's canonical cocone agree at every c. *)
Higher Inductive Pushout (A B C:Type) (f: C → A) (g: C → B) := {
    {| pushl : A → Pushout A B C f g | pushr : B → Pushout A B C f g};
    pushout_eq_cocone : ∏ (c:C), pushl (f c) = pushr (g c) :> Pushout A B C f g;
  }.
