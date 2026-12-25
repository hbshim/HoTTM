From HoTTM.Foundation Require Export Quiver.

(* A client must distinguish the laws even when both labels coincide. *)
Module Forward.
  Prod Inductive D : Two → Type :=
    | any (slot : Two) (law : slot = slot) : D slot
    | zero (slot : Two) (law : slot = Two.zero) : D slot.
End Forward.
Module Reverse.
  Prod Inductive D : Two → Type :=
    | zero (slot : Two) (law : slot = Two.zero) : D slot
    | any (slot : Two) (law : slot = slot) : D slot.
End Reverse.

Prod Inductive Choice :=
  | left key : Nat; datum : Fin key
  | right flag : Two; law : flag = flag.
Prod Inductive Flipped :=
  | right (flag : Two) (law : flag = flag)
  | left (key : Nat) (datum : Fin key).

Prod Inductive Walk : Nat → Type :=
  | seed (tag : Two) : Walk Nat.zero
  | step k : Nat; prev : Walk k; : Walk (Nat.succ k).
Prod Inductive Rev : Nat → Type :=
  | step (k : Nat) (prev : Rev k) : Rev (Nat.succ k)
  | seed (tag : Two) : Rev Nat.zero.

Prod Inductive Tab {X I : Type} (f : X → I) (B : X → Type) : I → Type :=
  | tab {x : X} (payload : B x) : Tab f B (f x).
Prod Inductive Diag : Two → Two → Type :=
  | diag (d : Two) (w : d = d) : Diag d d.
Prod Inductive Shift : Nat → Type :=
  | up (n : Nat) (a : Fin (Nat.succ n)) : Shift (Nat.succ n).
Prod Inductive Free : Nat → Type := | free (k : Nat) (v : Fin k) : Free k.
Prod Inductive Fixed : Two → Type := | fixed : Fixed Two.zero.
Prod Inductive At : Nat → Type := | at_n (n : Nat) (bit : Two) : At n.
Prod Inductive Total {I : Type} (J : I → Type) : ∏ i, J i → Type :=
  | put (x : I) (y : J x) : Total J x y.

(* The stored predecessor and its dependent certificate are constructor
   arguments. The induction hypothesis is supplied by the eliminator. *)
Prod Inductive Trace {A : Type} (P : A → Type) : Nat → Type :=
  | empty : Trace P Nat.zero
  | extend k : Nat; history : Trace P k; item : A; valid : P item; : Trace P (Nat.succ k).
Prod Inductive Backward {A : Type} (P : A → Type) : Nat → Type :=
  | extend (k : Nat) (history : Backward P k) (item : A) (valid : P item) : Backward P (Nat.succ k)
  | empty : Backward P Nat.zero.

Prod Inductive Point := carrier : Type; value : carrier.
Prod Inductive Display :=
  | shown parent (obj ::= carrier; x := value) :> Point; loop : x = x
  | hidden (value : One).
Prod Inductive Stored :=
  | point #[unflatten] parent :> Point; witness : Point.value parent = Point.value parent
  | absent.
Prod Inductive Action :=
  | run act :> Two → Two; initial : Two
  | idle.
Prod Inductive Envelope : Two → Type :=
  | wrap (bit : Two) :> Envelope bit
  | default : Envelope Two.zero.
Prod Inductive Other :=
  | blank
  | put (payload : One) :> Other.

Module Modes.
  Local Set Implicit Arguments.
  Prod Inductive Both (X : Type) :=
    | l (a : X) (aa : a = a)
    | r (b : X) (bb : b = b).
End Modes.

Module Selection.
  Inductive Either : Two → Type :=
    | any (slot : Two) (law : slot = slot) : Either slot
    | zero (slot : Two) (law : slot = Two.zero) : Either slot.
  Fail Derive Predicates Either.
  Fail Derive Admissibilities Either.
  Fail Derive Completions Either.
  Fail Derive Structure Predicates Either.
  Fail Derive Structure Predicates zero.
  Module Any.
    Derive Predicates any. Derive Admissibilities any. Derive Completions any.
  End Any.
  Module ZeroCase.
    Derive Predicates zero. Derive Admissibilities zero. Derive Completions zero.
  End ZeroCase.
  Section Parameters.
    Context {X : Type}.
    Inductive Alt := | some (data : X) | none.
    Derive Predicates some.
    Fail Derive Completions none.
  End Parameters.
  Example discharged (X : Type) : data_pred X = X := refl _.
End Selection.

Module Levels.
  Polymorphic Prod Inductive Level@{i j | i < j} {X : Type@{i}} (Y : Type@{j}) :=
    | low (input : X) (output : Y)
    | high (output : Y) (input : X).
  Fail Check Level.high.pred@{Set Set}.
  Fail Check Level.low.Data@{Set Set}.
  Monomorphic Prod Inductive Flag := | pos (x : Two) | neg.
  Fail Check Flag.pos.pred@{Set}.
End Levels.

Module Rejections.
  Fail Prod Inductive Retry := | first (x : Two) | last (pred : One).
  Fail Import Retry.
  Fail Check Retry.first.pred.
  Fail Check Retry.first.literal {| x := Two.one |}.
  Fail Prod Inductive Retry := | first (x : Two) | last (data : Two) (data : One).
  Fail Prod Inductive Retry := | first (x : Two) | last (x : Two) (x_completion : One).
  Fail Prod Inductive Retry := | first (x : Two) | last : Two → Retry.
  Fail Prod Inductive Retry := | first (x : Two) | last (f : Retry → One).
  Fail Prod Inductive Retry : Two → Type := | ok : Retry Two.one | bad : One.
  Fail Prod Inductive Retry := | first (x : Two) :> Retry | last (x : Two) :> Retry.
  Fail Check Retry.
  Fail Prod Inductive Retry := | first x :> Two; y :> Two | last.
  Fail Prod Inductive Retry := | first x :> Two; x : Two | last.
  Fail Prod Inductive Retry := | first a : One; alias := a | last.
  Fail Prod Inductive Retry := | first x :> Point; y :> Point | last.
  Fail Check Retry.first.x.
  Inductive Strict : SProp := strict.
  Fail Prod Inductive Retry := | first (x : Two) | last (proof : Strict).
  Fail Prod Inductive Retry := | last (proof : Strict) | first (x : Two).
  Prod Inductive Retry := | last (x : One) | first (x : Two).
  Fail Derive Predicates Retry.
  Fail Print Structure Retry.
  Fail Check Retry.pred.
  Fail Check Retry.literal {| x := One.pt |}.
  Fail Check Retry.first.literal {| x := Two.zero; x := Two.one |}.
  Fail Check Retry.last.literal {| unknown := One.pt |}.
  Fail Check Retry.first.x (Retry.last One.pt).
  Fail Check Retry.last.x (Retry.first Two.one).
  Fail Check Display.shown.literal {| parent := One.pt; obj := Two; value := Two.one; loop := refl _ |}.
  Fail Check Display.shown.literal {| obj := Two; x := Two.one; loop := refl _ |}.
  Fail Check (Display.hidden One.pt : Point).
  Fail Check (Two.one : Envelope Two.zero).
  Fail Check Envelope.wrap.bit (Envelope.wrap Two.zero).
  Fail Check (Walk.seed Two.zero : Walk (Nat.succ Nat.zero)).
  Inductive Wrong := | one (x : Two) | two (y : One) (z : Strict).
  Fail Derive Predicates two.
  Fail Check y_pred.
  Derive Predicates one.
  Fail Check z_pred.
  Module Owner.
    Section Scoped.
      Variable X : Type.
      Fail Prod Inductive Owner := | first (a : X) | last.
    End Scoped.
  End Owner.
End Rejections.

Module Diamonds.
  Prod Inductive > West := wrap bit : Two.
  Prod Inductive > East := wrap bit : Two.
  Fail Prod Inductive Cross := | west (w : West) :> Cross | east (e : East) :> Cross.
  Fail Check Cross.
  Prod Inductive Cross := | west (w : West) :> Cross | east (e : East) : Cross.
  Example westward (x : Two) : (x : Cross) = Cross.west (West.wrap x) := refl _.
  Example eastward (x : Two) : Cross.east x = Cross.east (East.wrap x) := refl _.
  Fail Prod Inductive Missing := | extra (x : Two) (y : One) :> Missing | absent.
End Diamonds.

Module Inference.
  Prod Inductive Palette {X : Type} (V : X → Type) :=
    | pick key : X; content : V key
    | unset.
  Fail Check Palette.pick.literal {| key := Two.one; content := One.pt |}.
  Example explicit :
    @Palette.pick.literal Two (λ _ ↦ One) {| content := One.pt; key := Two.one |} =
      Palette.pick (λ _ : Two ↦ One) Two.one One.pt := refl _.
  Prod Inductive Parent := value : Two.
  Prod Inductive Indexed : Two → Type :=
    | item source :> Parent; proof : value = value; : Indexed value
    | no_item : Indexed Two.zero.
  Example inherited x :
    Indexed.item.pack x (x,(refl x,refl x)) = Indexed.item x (refl x) := refl _.
  Example recovered (d : Indexed.item.Data) : Parent.value d = Indexed.item.value d := refl _.
  Fail Check (Indexed.no_item : Parent).
End Inference.

(* A projection from the entire type would produce an inhabitant of Zero. *)
Prod Inductive Partial :=
  | store (impossible : Zero)
  | other (available : One).
Definition no_projection (get : Partial → Zero) : Zero := get (Partial.other One.pt).
Fail Check Partial.store.impossible (Partial.other One.pt).
Print Assumptions no_projection.

Module FunctionFields.
  Prod Inductive IndexedOp := op {U : Type} (X : Type) : Type.
  Prod Inductive IndexedUse :=
    parent :> IndexedOp;
    use : ∏ X : Type, op (U:=X) X.
  Prod Inductive Operations :=
    | direct op {U : Type} (X : Type) : Type; use : ∏ X : Type, op (U:=X) X
    | inherited parent :> IndexedOp; use : ∏ X : Type, op (U:=X) X.
  Prod Inductive Callable :=
    | named (run : ∏ {A : Type}, A → A)
    | native (run : forall {A : Type}, A → A).
  About IndexedUse.op.
End FunctionFields.
