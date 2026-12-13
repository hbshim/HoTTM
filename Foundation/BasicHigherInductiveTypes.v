(** The interval, circle, suspension, coequalizer and pushout with their elimination and computation rules. *)
From HoTTM.Infra Require Export TrocqHITTranslation.

Higher Inductive Interval := {
    {| i0 : Interval | i1 : Interval };
    seg : i0 = i1 :> Interval;
  }.

Module CirclePresentation.
  Higher Inductive Circle := {
      { base : Circle };
      loop : base = base :> Circle;
    }.
End CirclePresentation.
Module Circle := CirclePresentation.Circle_HIT.
Export Circle (Circle,
  Circle_rect, Circle_rect_beta_base, Circle_rect_beta_loop,
  Circle_ind, Circle_ind_beta_base, Circle_ind_beta_loop,
  Circle_rec, Circle_rec_beta_base, Circle_rec_beta_loop).

Higher Inductive Suspension (A:Type) := {
    {| north : Suspension A | south : Suspension A };
    merid : A → (north = south) :> Suspension A;
  }.

(** [Coequalizer.incl] is the leg out of B. [Coequalizer.cocone] gives
    its compatibility with the two maps at a point of A. *)
#[qualified] Higher Inductive Coequalizer (A B:Type) (f g: A → B) := {
    {incl : B → Coequalizer A B f g};
    cocone : ∀ a : A, incl (f a) = incl (g a) :> Coequalizer A B f g;
  }.

(** [Pushout.inl] and [Pushout.inr] are the two legs. [Pushout.cocone]
    gives their agreement on the common source. *)
#[qualified] Higher Inductive Pushout (A B C:Type) (f: C → A) (g: C → B) := {
    {| inl : A → Pushout A B C f g | inr : B → Pushout A B C f g};
    cocone : ∏ (c:C), inl (f c) = inr (g c) :> Pushout A B C f g;
  }.
