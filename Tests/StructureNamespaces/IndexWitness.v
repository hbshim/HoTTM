From HoTTMNamespaceTests Require Import Branches.
From HoTTM.Foundation Require Import Equivalence.

Section Fibers.
  Context {X I : Type} (f : X → I) (B : X → Type).
  Definition unpack : ∏ i, Tab f B i → Tab.tab.at_index f B i :=
    Tab.Tab_rect X I f B (λ i _ ↦ Tab.tab.at_index f B i) (λ x b ↦ (x,(b,refl (f x)))).
  Example open_pack x (b : B x) :
    Tab.tab.pack f B (f x) (x,(b,refl _)) = @Tab.tab X I f B x b := refl _.
  Example literal x (b : B x) :
    @Tab.tab.literal X I f B {| payload := b; x := x |} = @Tab.tab X I f B x b := refl _.
  Example open_unpack x (b : B x) :
    unpack (f x) (@Tab.tab X I f B x b) = (x,(b,refl (f x))) := refl _.
  Example free x (b : B x) : Tab.tab.payload_completion B x b = One@{Set} := refl _.
  Example after_x i x : Tab.tab.x_completion_at f B i x = (∑ _ : B x, f x = i) := refl _.
  Example after_payload i x (b : B x) :
    Tab.tab.payload_completion_at f B i x b = (f x = i) := refl _.
  Definition pack_unpack : ∏ i (v : Tab f B i), Tab.tab.pack f B i (unpack i v) = v :=
    Tab.Tab_rect X I f B (λ i v ↦ Tab.tab.pack f B i (unpack i v) = v) (λ x b ↦ refl _).
  Definition unpack_pack : ∏ i (s : Tab.tab.at_index f B i), unpack i (Tab.tab.pack f B i s) = s.
  Proof.
    intros i s. destruct s as [x t]. destruct t as [b p].
    elim p using eq_dom_rect. exact (refl _).
  Defined.
  Fail Definition arbitrary_loop_beta x (b : B x) (p : f x = f x) :
    Tab.tab.pack f B (f x) (x,(b,p)) = @Tab.tab X I f B x b := refl _.
End Fibers.

Definition flat (_ : Two) := Two.zero.
Definition varied : Two → Type := Two.Two_rect (λ _ ↦ Type) One Two.
Definition first := @Tab.tab Two Two flat varied Two.zero One.pt.
Definition second := @Tab.tab Two Two flat varied Two.one Two.one.
Definition distinct (p : second = first) : Zero :=
  two_one_ne_zero (ap (λ t ↦ (unpack flat varied Two.zero t).1) p).
Definition no_other (v : Tab flat varied Two.one) : Zero :=
  two_one_ne_zero (unpack flat varied Two.one v).2.2⁻¹%_eq.
Definition refute (h : Tab.tab.payload_completion varied Two.zero One.pt → Tab flat varied Two.one) :=
  no_other (h One.pt).
Fail Definition wrong_target : Tab flat varied Two.one := first.

Definition coincide : ∏ i j, Diag i j → i = j :=
  Diag.Diag_rect (λ i j _ ↦ i = j) (λ d _ ↦ refl d).
Definition off_diag (v : Diag Two.one Two.zero) := two_one_ne_zero (coincide _ _ v).
Example repeated d (w : d = d) : Diag.diag.pack (d,d) (d,(w,refl _)) = Diag.diag d w := refl _.
Example diagonal i j d (w : d = d) :
  Diag.diag.w_completion_at (i,j) d w = ((d,d) = (i,j) :> Two × Two) := refl _.
Definition nonzero : Nat → Type := Nat.Nat_rect (λ _ ↦ Type) Zero (λ _ _ ↦ One).
Definition empty_shift : Shift Nat.zero → Zero :=
  Shift.Shift_rect (λ i _ ↦ nonzero i) (λ _ _ ↦ One.pt) Nat.zero.
Definition empty_fixed (v : Fixed Two.one) : Zero :=
  two_one_ne_zero (Fixed.Fixed_rect (λ i _ ↦ i = Two.zero) (refl _) _ v).
Example nullary : Fixed.fixed.pack Two.zero (refl _) = Fixed.fixed := refl _.
Example free_beta k (v : Fin k) : Free.free.pack k (k,(v,refl _)) = Free.free k v := refl _.
Example independent i b : At.at_n.bit_completion_at i b = (∑ n : Nat, n = i) := refl _.
Example dependent {I : Type} (J : I → Type) (i : I) (j : J i) :
  Total.put.pack J (i,j) (i,(j,refl _)) = Total.put J i j := refl _.

(* Hold the two arguments fixed and vary only the remaining witness. *)
Definition constant (_ : Two) : Type := Two.
Definition at_path (p : Two = Two) : Tab constant varied Two :=
  Tab.tab.pack constant varied Two (Two.zero,(One.pt,p)).
Definition recover (v : Tab constant varied Two) : Two = Two := (unpack constant varied Two v).2.2.
Definition recover_path p : recover (at_path p) = p :=
  ap (λ d : Tab.tab.at_index constant varied Two ↦ (d.2.2 : Two = Two))
    (unpack_pack constant varied Two (Two.zero,(One.pt,p))).
Definition detect (p q : Two = Two) (e : at_path p = at_path q) : p = q :=
  ((recover_path p)⁻¹ · ap recover e · recover_path q)%_eq.
Definition swap : Two → Two := Two.Two_rect (λ _ ↦ Two) Two.one Two.zero.
Definition exchange : Equiv Two Two.
Proof.
  refine '{| Equiv.map := swap; Equiv.inverse := swap;
             Equiv.unit := _; Equiv.counit := _; Equiv.right_coherence := _ |}.
  - intros x. destruct x > [exact (refl _) | exact (refl _)].
  - intros x. destruct x > [exact (refl _) | exact (refl _)].
  - intros x. destruct x > [exact (refl _) | exact (refl _)].
Defined.
Definition two_witnesses (e : at_path (ua exchange) = at_path (refl Two)) : Zero.
Proof.
  pose (comparison := detect _ _ e).
  pose (maps := ((ua_counit exchange)⁻¹ · ap idtoequiv comparison)%_eq).
  exact (two_one_ne_zero (ap (λ k : Equiv Two Two ↦ k Two.zero) maps)).
Defined.
Print Assumptions pack_unpack.
Print Assumptions unpack_pack.
Print Assumptions refute.
Print Assumptions distinct.
Print Assumptions off_diag.
Print Assumptions empty_shift.
Print Assumptions empty_fixed.
Print Assumptions dependent.
Print Assumptions detect.
Print Assumptions two_witnesses.
