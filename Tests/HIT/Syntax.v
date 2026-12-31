From HoTTM.Infra Require Import TrocqHITTranslation.

Inductive? Fresh := | z : Fresh; path_z : z = z :> Fresh.
Fail Check Fresh.
Fail Check z.
Fail Check Fresh_rect.
Fail Check Fresh_HIT.hit__Obj.
Inductive Fresh := z : Fresh; path_z : z = z :> Fresh.
Module Alias := Fresh_HIT.
Check Alias.Fresh_rec_beta_path_z.

Module QualifiedNames.
  Definition point := One.pt.
  #[qualified] Inductive? LoopPoint := point : LoopPoint; seam : point = point.
  Fail Check LoopPoint.point.
  #[qualified] Inductive LoopPoint := point : LoopPoint; seam : point = point.
  Check LoopPoint.
  Check LoopPoint.point.
  Check LoopPoint.rec_beta_seam.
  Example outer_point : point = One.pt := refl _.
  Fail Check seam.
End QualifiedNames.

Module NoTrailing.
  Inductive Singleton := | pt : Singleton; l : pt = pt :> Singleton.
End NoTrailing.
Module SpacedBar.
  Inductive Singleton := | pt : Singleton; l : pt = pt :> Singleton.
End SpacedBar.

Module MultilineBars.
  Inductive Interval :=
    | i0 : Interval
    | i1 : Interval;
    seg : i0 = i1.
  Example computes {X : Type} (x y : X) (p : x = y) :
    Interval_rec X x y p i0 = x := refl _.
  Example computes_seg {X : Type} (x y : X) (p : x = y) :
    ap (Interval_rec X x y p) seg = p := Interval_rec_beta_seg X x y p.
End MultilineBars.

Module ImplicitAmbient.
  Inductive Suspension (A : Type) :=
    | north : Suspension A
    | south : Suspension A;
    merid : A → north = south.
  Check Suspension_rect_beta_merid.
End ImplicitAmbient.

(* Dependent external data can appear at either endpoint. *)
Inductive Indexed (A : Type) (B : A → Type) :=
  | intro : ∏ (a : A) (b : B a), Indexed A B;
  line : forall (a : A) (b c : B a), intro a b = intro a c :> Indexed A B.
Definition indexed_computes {A B} (a : A) (b : B a) (P : Type)
  (k : forall x, B x → P) (h : forall x y z, k x y = k x z) :
  @Indexed_rec A B P k h (intro a b) = k a b := refl _.

Fail Inductive Wrong (A B : Type) :=
  w : Wrong A B;
  line_w : w = w :> Wrong B A.
Fail Inductive? MissingParameter (A : Type) :=
  w : MissingParameter A;
  line_w : w = w :> MissingParameter.
Fail Inductive BadImplicit := w : BadImplicit; line_w : w = missing.
Fail Inductive Wrong := w : One; line_w : w = w :> Wrong.
Fail Inductive Rec := mk : Rec → Rec; line_r : mk = mk :> Rec.
Fail Inductive Neg := mk : (Neg → One) → Neg; again : mk = mk :> Neg.
Fail Inductive HigherRec :=
  p : HigherRec;
  h : forall x : HigherRec, p = x :> HigherRec.
Fail Inductive Truncated :=
  p : Truncated;
  g : p = p :> Truncated;
  trunc : ∀ x y : Truncated, ∀ p q : x = y, p = q :> Truncated.
Fail Inductive Square :=
  p : Square;
  a : p = p :> Square; b : p = p :> Square;
  surf : EqualitySquare b a a b :> Square.
Fail Inductive HigherLine :=
  p : HigherLine;
  a : p = p :> HigherLine; cell : a = a :> HigherLine.
Fail Inductive Forward :=
  p : Forward;
  a : later = p :> Forward; later : p = p :> Forward.
Fail Inductive BadArity :=
  p : One → BadArity;
  a : p = p :> BadArity.
Fail Inductive Doubled := | p : Doubled | p : Doubled; a : p = p :> Doubled.
Fail Inductive Capture (hit__P : Type) :=
  p : Capture hit__P;
  a : p = p :> Capture hit__P.
Fail Inductive IllTyped :=
  p : One → IllTyped;
  a : p Type = p Type :> IllTyped.
Fail Check IllTyped_HIT.hit__Obj.
Fail Inductive? NoScope :=
  p : MissingDomain → NoScope;
  l : forall x : MissingDomain, p x = p x :> NoScope.
Fail Check NoScope.
(* A failure late in generation rolls back the entire module. *)
Fail Inductive Retry := Retry_rect : Retry; l : Retry_rect = Retry_rect :> Retry.
Fail Check Retry_HIT.Retry.
Inductive Retry := p : Retry; l : p = p :> Retry.
Inductive Ordinary (A : Type) : Type := normal : A → Ordinary A.
Definition ordinary_match {A} (x : Ordinary A) : A := match x with normal _ a => a end.
Structure OrdinaryRecord := ordinary_field : Type.
Definition record_syntax (T : Type) : OrdinaryRecord := {| OrdinaryRecord.ordinary_field := T |}.
Definition tight_univ_binder@{a |} := @transport@{a}.

Module PathOperations.
  Inductive Oriented (A : Type) (x y : A) :=
    | forward : (x = y) → Oriented A x y
    | backward : (y = x) → Oriented A x y;
    reverse : ∏ (p : x = y), forward p = backward p⁻¹%_eq;
    reverse_paren : ∏ (p : x = y), forward p = backward (p⁻¹)%_eq.
  Example endpoints {A} {x y : A} (p : x = y) :
    forward p = backward (Eq.inv p) := reverse p.
  Example endpoints_paren {A} {x y : A} (p : x = y) :
    forward p = backward (Eq.inv p) := reverse_paren p.
  Fail Inductive? Unscoped (A : Type) (x : A) :=
    point : (x = x) → Unscoped A x;
    ambiguous : ∏ (p : x = x), point p = point p⁻¹.
  Inductive Word (A : Type) (x : A) :=
    word : (x = x) → Word A x;
    compose : ∏ (p q r : x = x), word (p⁻¹ · q · r⁻¹)%_eq = word (p · q)⁻¹%_eq;
    whole : ∏ (p q : x = x), word (p⁻¹ · q)%eq = word (p⁻¹ · q)%_eq.
  Example compose_endpoints {A} {x : A} (p q r : x = x) :
    word (Eq.concat (Eq.concat (Eq.inv p) q) (Eq.inv r)) = word (Eq.inv (Eq.concat p q)) := compose p q r.
  Fail Inductive? BareProduct (A : Type) (x : A) :=
    w : (x = x) → BareProduct A x;
    ambiguous : ∏ (p q : x = x), w (p · q) = w p.
End PathOperations.
