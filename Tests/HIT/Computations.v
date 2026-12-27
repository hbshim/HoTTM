From HoTTM.Foundation Require Import BasicHigherInductiveTypes.
From HoTTM.Foundation Require TypeSequence.

Section SequentialRules.
  Universe u.
  Context (X : Nat@{u} → Type@{u}) (f : ∏ n, X n → X (Nat.succ n)).
  Local Notation i := (@TypeSequence.incl X f).
  Local Notation e := (@TypeSequence.cocone X f).

  Example transition_pair n (x : X n) :
    TypeSequence.F X f (n,x) = (Nat.succ n,f n x) := refl _.
  Fail Definition transition_by_projections (s : ∑ n, X n) :
    TypeSequence.F X f s = (Nat.succ s.1,f s.1 s.2) := refl _.
  Example transition_components (s : ∑ n, X n) :
    TypeSequence.F X f s = (Nat.succ s.1,f s.1 s.2).
  Proof. destruct s as [n x]. exact (refl _). Defined.

  Context (P : TypeSequence.colimit X f → Type) (φ : ∏ n x, P (i n x))
    (d : ∏ n x, Sig.lift P (e n x) (φ n x) (φ (Nat.succ n) (f n x))).
  Example seq_incl_computes n x : TypeSequence.rect P φ d (i n x) = φ n x := refl _.
  Example seq_cocone_computes n x : apd (TypeSequence.rect P φ d) (e n x) = d n x :=
    TypeSequence.rect_beta_cocone X f P φ d n x.
  Fail Definition seq_cocone_judgmental n x :
    apd (TypeSequence.rect P φ d) (e n x) = d n x := refl _.

  Context (B : Type) (k : ∏ n, X n → B)
    (h : ∏ n x, k n x = k (Nat.succ n) (f n x)).
  Example seq_rec_incl n x : TypeSequence.rec B k h (i n x) = k n x := refl _.
  Example seq_rec_cocone n x : ap (TypeSequence.rec B k h) (e n x) = h n x :=
    TypeSequence.rec_beta_cocone X f B k h n x.
End SequentialRules.

Section PublicRules.
  Context (P : Interval → Type) (a : P i0) (b : P i1).
  Context (s : Sig.lift P seg a b).
  Definition i0_computes : Interval_rect P a b s i0 = a := refl a.
  Definition i1_computes : Interval_rect P a b s i1 = b := refl b.
  Definition seg_computes : apd (Interval_rect P a b s) seg = s :=
    Interval_rect_beta_seg P a b s.
End PublicRules.

Definition circle_rec_computes (C : Type) (a : C) (p : a = a) :
  Circle_rec C a p Circle.base = a := refl a.
Definition circle_loop_beta (C : Type) (a : C) (p : a = a) :
  ap (Circle_rec C a p) Circle.loop = p := Circle_rec_beta_loop C a p.
Definition circle_ind_computes (P : Circle → Prop) (b : P Circle.base)
  (l : Sig.lift P Circle.loop b b) :
  Circle_ind P b l Circle.base = b := refl b.

Section SuspensionRules.
  Context (A : Type) (P : Suspension A → Type) (n : P north) (s : P south)
    (m : forall a, Sig.lift P (merid a) n s).
  Definition north_computes : Suspension_rect P n s m north = n := refl n.
  Definition south_computes : Suspension_rect P n s m south = s := refl s.
  Definition merid_computes (a : A) : apd (Suspension_rect P n s m) (merid a) = m a :=
    Suspension_rect_beta_merid P n s m a.
End SuspensionRules.

Section GraphRules.
  Context (A : Type) (R : A → A → Type) (C : Type) (c : A → C)
    (h : ∏ r : EndoRelatedPair R, c (EndoRelatedPair.dom r) = c (EndoRelatedPair.cod r)).
  Definition obj_computes (a : A) : @FreeEqualityGroupoidRel_rec A R C c h (FreeEqualityGroupoidRel.obj a) = c a := refl (c a).
  Definition mor_computes (r : EndoRelatedPair R) :
    ap (@FreeEqualityGroupoidRel_rec A R C c h) (FreeEqualityGroupoidRel.mor r) = h r :=
    FreeEqualityGroupoidRel_comp1 C c h r.
End GraphRules.

Section CoequalizerRules.
  Context (A B : Type) (f g : A → B) (C : Type) (c : B → C)
    (h : forall a, c (f a) = c (g a)).
  Definition coeq_computes (b : B) :
    @Coequalizer.rec A B f g C c h (Coequalizer.incl b) = c b := refl (c b).
  Definition coequalizer_cocone_computes (a : A) :
    ap (@Coequalizer.rec A B f g C c h) (Coequalizer.cocone a) = h a :=
    @Coequalizer.rec_beta_cocone A B f g C c h a.
End CoequalizerRules.

Section PushoutRules.
  Context (A B C : Type) (f : C → A) (g : C → B) (M : Type)
    (l : A → M) (r : B → M) (h : forall c, l (f c) = r (g c)).
  Local Notation rec := (@Pushout.rec A B C f g M l r h).
  Definition pushl_computes (a : A) : rec (Pushout.inl a) = l a := refl (l a).
  Definition pushr_computes (b : B) : rec (Pushout.inr b) = r b := refl (r b).
  Definition pushout_cocone_computes (c : C) : ap rec (Pushout.cocone c) = h c :=
    @Pushout.rec_beta_cocone A B C f g M l r h c.
End PushoutRules.
