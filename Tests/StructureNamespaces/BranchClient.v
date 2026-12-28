From HoTTMNamespaceTests Require Import Branches.

Module AnyCase := Forward.D.any.
Module ZeroCase := Reverse.D.zero.
Example any_fwd (x : Two) : Forward.D.any.pred x = (x = x) := refl _.
Example any_rev (x : Two) : Reverse.D.any.pred x = (x = x) := refl _.
Example zero_fwd (x : Two) : Forward.D.zero.pred x = (x = Two.zero) := refl _.
Example zero_rev (x : Two) : Reverse.D.zero.pred x = (x = Two.zero) := refl _.
Example yes : AnyCase.pred Two.one := refl _.
Definition no (p : ZeroCase.pred Two.one) : Zero := two_one_ne_zero p.
Definition inconsistent (h : AnyCase.pred Two.one → ZeroCase.pred Two.one) : Zero := no (h yes).
Example fwd : Forward.D.D Two.one := AnyCase.literal {| law := yes; slot := Two.one |}.
Example rev : Reverse.D.D Two.one := Reverse.D.any.literal {| slot := Two.one; law := yes |}.
Example reordered : fwd = Forward.D.any Two.one yes := refl _.
Fail Check Forward.D.pred.
Fail Check Reverse.D.pred.
Print Structure Forward.D.any.
Print Structure Reverse.D.zero.
Print Assumptions inconsistent.

Example left (n : Nat) : Choice.left.key_pred n = Fin n := refl _.
Example left_rev (n : Nat) : Flipped.left.pred n = Fin n := refl _.
Example right (t : Two) : Choice.right.flag_completion t = (t = t) := refl _.
Example right_rev (t : Two) : Flipped.right.law_admissible t = (t = t) := refl _.
Example payload (n : Nat) (a : Fin n) :
  Choice.left.datum (Choice.left.build n a) = a := refl _.
Example restricted (t : Two) (p : t = t) :
  Flipped.right.inject {| Flipped.right.flag := t; Flipped.right.law := p |} =
    Flipped.right.literal {| law := p; flag := t |} := refl _.
Example absent (g : ∏ _ : Choice, Zero) : Zero := g (Choice.right Two.zero (refl _)).
Fail Check Choice.left.key (Choice.right Two.zero (refl _)).
Fail Check Choice.right.literal {| key := Nat.zero; flag := Two.one; law := refl _ |}.
Module Pick.
  Derive Predicates Selection.zero.
  Derive Admissibilities Selection.zero.
  Derive Completions Selection.zero.
  Example chosen (x : Two) : law_pred x = (x = Two.zero) := refl _.
  Example earlier (x : Two) : Selection.Any.law_admissible x = (x = x) := refl _.
  Example selected (x : Two) : slot_completion x = Selection.ZeroCase.slot_pred x := refl _.
  Fail Derive Predicates Selection.any.
  Fail Check pred.
End Pick.

Example predecessor (k : Nat) : Walk.step.k_completion k = Walk k := refl _.
Example terminal (k : Nat) (w : Walk k) : Walk.step.prev_completion k w = One@{Set} := refl _.
Example constrain (k i : Nat) (w : Walk k) :
  Walk.step.prev_completion_at i k w = (Nat.succ k = i) := refl _.
Example base (t : Two) : Walk.seed.tag_admissible = Two := refl _.
Definition read : ∏ i, Walk i → Two :=
  Walk.Walk_rect (λ _ _ ↦ Two) (λ t ↦ t) (λ _ _ ih ↦ ih).
Definition read_rev : ∏ i, Rev i → Two :=
  Rev.Rev_rect (λ _ _ ↦ Two) (λ _ _ ih ↦ ih) (λ t ↦ t).
Example read_step k (v : Walk k) :
  read _ (Walk.step.pack (Nat.succ k) (k,(v,refl _))) = read k v := refl _.
Example read_reverse k (v : Rev k) :
  read_rev _ (Rev.step.literal {| prev := v; k := k |}) = read_rev k v := refl _.
Example read_seed t : read _ (Walk.seed t) = t := refl _.
Example read_seed_rev t : read_rev _ (Rev.seed t) = t := refl _.
Example recursive_rev k : Rev.step.pred k = Rev k := refl _.
Example seed_rev : Rev.seed.pred = Two := refl _.

Section Sequences.
  Context {A : Type} (P : A → Type) (x : A) (p : P x).
  Example empty : Trace P Nat.zero := @Trace.empty.literal A P.
  Example nil_rev : Backward P Nat.zero := Backward.empty.pack P Nat.zero (refl _).
  Example append k (s : Trace P k) :
    @Trace.extend.literal A P {| valid := p; history := s; item := x; k := k |} =
      Trace.extend.pack P (Nat.succ k) (k,(s,(x,(p,refl _)))) := refl _.
  Example append_rev k (s : Backward P k) :
    @Backward.extend.literal A P {| item := x; history := s; k := k; valid := p |} =
      Backward.extend.pack P (Nat.succ k) (k,(s,(x,(p,refl _)))) := refl _.
  Example missing i :
    Trace.extend.valid_completion_at P i x p = (∑ (k : Nat) (_ : Trace P k), Nat.succ k = i) := refl _.
  Example nullary i : Trace.empty.at_index P i = (Nat.zero = i) := refl _.
  Fail Check Trace.empty.pred.
End Sequences.

Example coerce (x : Two) : (x : Envelope x) = Envelope.wrap x := refl _.
Example coerce_other (u : One) : (u : Other) = Other.put u := refl _.
Example trace_parent (d : Display.shown.Data) : Point.value d = Display.shown.value d := refl _.
Example trace_stored (d : Stored.point.Data) : (d : Point) = Stored.point.parent d := refl _.
Example action (d : Action.run.Data) (t : Two) : d t = Action.run.act d t := refl _.
Example display (X : Type) (x : X) :
  Display.shown.literal {| loop := refl x; obj := X; value := x |} = Display.shown X x (refl x) := refl _.
Fail Check (Display.hidden One.pt : Point).
Fail Check (Action.idle Two.zero).
Fail Check (Stored.absent : Point).
Print Structure Display.shown.
Example explicit_l : Modes.Both.Both Two := Modes.Both.l Two (refl Two.one).
Example explicit_r : Modes.Both.Both Two := Modes.Both.r Two (refl Two.one).
Example modes (t : Two) :
  @Modes.Both.r.literal Two {| bb := refl t; b := t |} = Modes.Both.r Two (refl t) := refl _.

Section Levels.
  Universes i j. Constraint i < j.
  Context (X : Type@{i}) (Y : Type@{j}) (x : X) (y : Y).
  Example low : Levels.Level.low.input_pred@{i j} (X:=X) Y x = Y := refl _.
  Example high : Levels.Level.high.output_pred@{i j} (X:=X) Y y = X := refl _.
  (* A nullary branch has a real constant named literal. *)
  Example empty_levels :
    @Trace.empty.literal@{i j i} X (λ _ ↦ Y) = @Trace.empty@{i j i} X (λ _ ↦ Y) := refl _.
  (* Both forms select the second constructor of Level. *)
  Ltac2 Eval
    let raw := '(@Levels.Level.high@{i j} X Y y x) in
    Control.assert_true (Constr.equal raw
      '(Levels.Level.high.literal@{i j} {| input := x; output := y |}));
    Control.assert_true (Constr.equal raw
      '(@Levels.Level.high.literal@{i j} X Y {| output := y; input := x |})).
  Fail Check Levels.Level.low.literal@{i} {| input := x; output := y |}.
  Fail Check @Levels.Level.high.literal@{j i} X Y {| input := x; output := y |}.
End Levels.
Print Assumptions Walk.step.pack.
Print Assumptions append.
Print Assumptions coerce.
Print Assumptions trace_parent.

Module FixedDisplay := Display.shown.DataStructure.
Example fixed (p : Point) : FixedDisplay.DataStructure p :=
  @FixedDisplay.literal p {| loop := refl _ |}.
Example fixed_open (p : Point) : FixedDisplay.loop (fixed p) = refl (Point.value p) := refl _.
Print Structure Trace.empty.
Print Prod Constructors.

Module Functional.
  Import FunctionFields.
  Example ordinary (d : IndexedUse) : IndexedUse.op d (U:=Two) One = @IndexedUse.op d Two One := refl _.
  Example direct (d : Operations.direct.Data) :
    Operations.direct.op d (U:=Two) One = @Operations.direct.op d Two One := refl _.
  Example inherited (d : Operations.inherited.Data) :
    Operations.inherited.op d (U:=Two) One = IndexedOp.op d (U:=Two) One := refl _.
  Example build {X I : Type} (f : X → I) (B : X → Type) (x : X) (b : B x) :
    Tab.tab.inject (Tab.tab.build f B b) = @Tab.tab X I f B x b := refl _.
  Example pi_implicit (d : Callable.named.Data) :
    Callable.named.run d Two.one = @Callable.named.run d Two Two.one := refl _.
  Example forall_implicit (d : Callable.native.Data) :
    Callable.native.run d Two.one = @Callable.native.run d Two Two.one := refl _.
End Functional.

Module Additional.
  Module DependentTuple.
    Prod Inductive Three {I : Type} (J : I → Type) (K : ∏ i, J i → Type)
        : ∏ i j, K i j → Type :=
      | value (i : I) (j : J i) (k : K i j) : Three J K i j k
      | other (x : I) (y : J x) (k : K x y) : Three J K x y k.
    Example open_tuple {I : Type} (J : I → Type) (K : ∏ i, J i → Type)
        (i : I) (j : J i) (k : K i j) :
      Three.other.pack J K (i,(j,k)) (i,(j,(k,refl _))) = Three.other J K i j k := refl _.
    Print Assumptions open_tuple.
  End DependentTuple.
  Module Coercions.
    Prod Inductive A := a x : Two.
    Prod Inductive B := b x : Two.
    Prod Inductive Both :=
     | left l (x;) :> A; r (x;) :> B; law : x = x
     | right r (x;) :> B; l (x;) :> A; law : x = x.
    Example left (b : Both.left.Data) : A.x b = B.x b := refl _.
    Example right (b : Both.right.Data) : A.x b = B.x b := refl _.
    Fail Check (λ v : Both ↦ A.x v).
    Fail Prod Inductive N := | nil :> N | other.
    (* Both routes from each Data record would lead to Inject. *)
    Fail Prod Inductive Inject := | on_a (a : A) :> Inject | on_b (b : B) :> Inject.
    Prod Inductive Inject := | on_a (a : A) :> Inject | on_b (b : B) : Inject.
    Example a (x : A) : (x : Inject) = Inject.on_a x := refl _.
    Fail Definition ambiguous (x : B) : Inject := x.
    Definition explicit (x : B) : Inject := Inject.on_b x.
    Print Assumptions right.
  End Coercions.
  Module Former.
    Prod Inductive Term := | one (x : Two) | two (x : One).
    Module Alias := Term.two.
    Example check : Alias.literal {| x := One.pt |} = Term.two One.pt := refl _.
  End Former.
  Module Other := Former.
  Example qualified : Other.Term.two.literal {| x := One.pt |} = Former.Term.two One.pt := refl _.
  Module General.
    Reserved Notation "'family_of' x" (at level 10).
    Prod Inductive Family (X : Type) := | choose (x : Two) | none
      where "'family_of' x" := (Family x) : type_scope.
    Import Family.
    Example chosen (X : Type) : family_of X = Family X := refl _.
  End General.
  Module JointCoercions.
    Prod Inductive Multi :=
      | giving field : Two; :> Multi
      | other field : One; :> Multi.
    Prod Inductive Reverse :=
      | other field : One; :> Reverse
      | giving field : Two; :> Reverse.
    Example one (p : One) : (p : Multi) = Multi.other p := refl _.
    Example two (t : Two) : (t : Multi) = Multi.giving t := refl _.
    Example one_rev (p : One) : (p : Reverse) = Reverse.other p := refl _.
    Example two_rev (t : Two) : (t : Reverse) = Reverse.giving t := refl _.
    Print Assumptions one_rev.
  End JointCoercions.
End Additional.
