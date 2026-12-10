From HoTTM.HIT Require Import Higher.
From HoTTM.HITTests Require Import Examples.

Section PublicRules.
  Context (P : Interval → Type) (a : P i0) (b : P i1).
  Context (s : Sig.lift P seg a b).
  Definition i0_computes : Interval_rect P a b s i0 = a := refl a.
  Definition i1_computes : Interval_rect P a b s i1 = b := refl b.
  Definition seg_computes : apd (Interval_rect P a b s) seg = s :=
    Interval_rect_beta_seg P a b s.
End PublicRules.

Definition circle_rec_computes (C : Type) (a : C) (p : a = a) :
  Circle_rec C a p base = a := refl a.
Definition circle_loop_beta (C : Type) (a : C) (p : a = a) :
  ap (Circle_rec C a p) loop = p := Circle_rec_beta_loop C a p.
Definition circle_ind_computes (P : Circle → Prop) (b : P base)
  (l : Sig.lift P loop b b) :
  Circle_ind P b l base = b := refl b.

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
    (h : ∏ r : rel R, c (rel.dom r) = c (rel.cod r)).
  Definition obj_computes (a : A) : @FreeEqGrpdRel_rec A R C c h (FreeEqGrpdRel.obj a) = c a := refl (c a).
  Definition mor_computes (r : rel R) :
    ap (@FreeEqGrpdRel_rec A R C c h) (FreeEqGrpdRel.mor r) = h r :=
    FreeEqGrpdRel_comp1 C c h r.
End GraphRules.

Section CoequalizerRules.
  Context (A B : Type) (f g : A → B) (C : Type) (c : B → C)
    (h : forall a, c (f a) = c (g a)).
  Definition coeq_computes (b : B) :
    @Coequalizer_rec A B f g C c h (coeq b) = c b := refl (c b).
  Definition coeq_path_computes (a : A) :
    ap (@Coequalizer_rec A B f g C c h) (coeq_path a) = h a :=
    @Coequalizer_rec_beta_coeq_path A B f g C c h a.
End CoequalizerRules.

Section PushoutRules.
  Context (A B C : Type) (f : C → A) (g : C → B) (M : Type)
    (l : A → M) (r : B → M) (h : forall c, l (f c) = r (g c)).
  Local Notation rec := (@Pushout_rec A B C f g M l r h).
  Definition pushl_computes (a : A) : rec (pushl a) = l a := refl (l a).
  Definition pushr_computes (b : B) : rec (pushr b) = r b := refl (r b).
  Definition push_path_computes (c : C) : ap rec (push_path c) = h c :=
    @Pushout_rec_beta_push_path A B C f g M l r h c.
End PushoutRules.
