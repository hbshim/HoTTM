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

(** [coeq] gives the leg out of B. [coequalizer_cocone] gives its
    compatibility with the parallel maps, evaluated at a point of A. *)
Higher Inductive Coequalizer (A B:Type) (f g: A → B) := {
    {coeq : B → Coequalizer A B f g};
    coequalizer_cocone : ∀ a : A, coeq (f a) = coeq (g a) :> Coequalizer A B f g;
  }.

(** [pushl] and [pushr] give the legs. [pushout_cocone] gives their
    agreement on the common source. Together these form the canonical cocone. *)
Higher Inductive Pushout (A B C:Type) (f: C → A) (g: C → B) := {
    {| pushl : A → Pushout A B C f g | pushr : B → Pushout A B C f g};
    pushout_cocone : ∏ (c:C), pushl (f c) = pushr (g c) :> Pushout A B C f g;
  }.
