From HoTTM.Mathematics Require Import Language.
Prod Inductive Tab {X I : Type} (f : X → I) (B : X → Type) : I → Type :=
  | tab {x : X} (payload : B x) : Tab f B (f x).
Prod Inductive Total {I : Type} (J : I → Type) : ∏ i, J i → Type :=
  | put (x : I) (y : J x) : Total J x y.
Prod Inductive Walk : Nat → Type :=
  | leaf : Walk Nat.zero
  | node (k : Nat) (prev : Walk k) : Walk (Nat.succ k).
Inductive Rose (A : Type) := bloom : A → Grove A → Rose A
with Grove (A : Type) := nil : Grove A | cons : Rose A → Grove A → Grove A.
Derive Branches Rose.
Derive Branches Grove.
Derive Decomposition Tab as TableLayer.
Derive Decomposition Total as TotalLayer.
Derive Decomposition Walk as WalkLayer.
Derive Decomposition Grove as GroveLayer.
Derive Decomposition Rose as RoseLayer.
Inductive Void := .
Derive Decomposition Void as EmptyLayer.
Inductive Answer := | no : Answer | yes : Answer.
Derive Branches Answer.
Derive Decomposition Answer as AnswerLayer.
Example nullary : AnswerLayer.unpack yes = (AnswerLayer.tag_yes, Answer.yes.build) := refl _.
Example cross (A : Type) (r : Rose A) (g : Grove A) :
  GroveLayer.unpack A (cons A r g) = (GroveLayer.tag_cons, Grove.cons.build A r g) := refl _.
Example dependent {I : Type} (J : I → Type) (i : I) (j : J i) :
  TotalLayer.unpack I J (i,j) (Total.put J i j) = (TotalLayer.tag_put,(i,(j,refl _))) := refl _.
Fail Derive Decomposition FreeEqualityGroupoid as Unsafe.
Fail Check Unsafe.pack.
Check TableLayer.equality.
Print Assumptions TableLayer.equiv.
Print Assumptions TableLayer.equality.

(** A recursive slot remains the original smaller tree. *)
Example layer k (t : Walk k) :
  WalkLayer.unpack (Nat.succ k) (Walk.node k t) =
    (WalkLayer.tag_node,(k,(t,refl _))) := refl _.
Example reverse k (t : Walk k) :
  WalkLayer.pack (Nat.succ k) (WalkLayer.tag_node,(k,(t,refl _))) = Walk.node k t := refl _.
Example mapped k (t : Walk k) :
  WalkLayer.equiv (Nat.succ k) (Walk.node k t) =
    (WalkLayer.tag_node,(k,(t,refl _))) := refl _.
Example at_refl k (t : Walk k) :
  WalkLayer.counit (Nat.succ k) (WalkLayer.tag_node,(k,(t,refl _))) = refl _ := refl _.

(** Keep both constructor arguments fixed and vary just the index path. *)
Definition constant (_ : Two) : Type := Two.
Definition varied : Two → Type := Two.Two_rect (λ _ ↦ Type) One Two.
Definition entry (p : Two = Two) : TableLayer.D Two Type constant varied Two :=
  (TableLayer.tag_tab,(Two.zero,(One.pt,p))).
Definition at_path p := TableLayer.pack Two Type constant varied Two (entry p).
Definition read_index (d : TableLayer.D Two Type constant varied Two) : Two = Two :=
  TableLayer.Tag_rect (λ t ↦ TableLayer.Payload Two Type constant varied Two t → Two = Two)
    (λ a ↦ a.2.2) d.1 d.2.
Definition recover (x : Tab constant varied Two) : Two = Two :=
  read_index (TableLayer.unpack Two Type constant varied Two x).
Definition recover_path p : recover (at_path p) = p :=
  ap read_index (TableLayer.counit Two Type constant varied Two (entry p)).
Definition detect (p q : Two = Two) (e : at_path p = at_path q) : p = q :=
  ((recover_path p)⁻¹ · ap recover e · recover_path q)%_eq.
Fail Definition erase (p : Two = Two) : at_path p = at_path (refl Two) := refl _.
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
Print Assumptions two_witnesses.

Inductive Arc := | left : Arc | right : Arc; edge : left = right.
Fail Derive Decomposition Arc as Invalid.
Fail Check Invalid.equiv.
CoInductive Stream (A : Type) := tick : A → Stream A → Stream A.
Fail Derive Decomposition Stream as Invalid.
Fail Derive Branches Stream.
Fail Derive Branches Rose.
Fail Derive Branches Walk.
Fail Derive Decomposition Answer as TableLayer.
Check TableLayer.equality.
Check Branch Obligations.
