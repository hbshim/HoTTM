(** The two faces have the same composite source. The computation rule
    recovers the supplied lift over their equality, including when there
    are two distinct choices of such a lift. *)
From HoTTM.Mathematics Require Import HigherCells.

Higher Inductive WordBoundary :=
  | x : WordBoundary | y : WordBoundary | z : WordBoundary;
  | p : x = y | q : y = z | r : x = z;
  | α : (p · q)%_eq = r | β : (p · q)%_eq = r;
  γ : α = β.
Section Faces.
  Context (P : WordBoundary → Type) (u : P x) (v : P y) (w : P z)
   (l : Sig.lift P p u v) (m : Sig.lift P q v w) (n : Sig.lift P r u w)
   (a : cell P α (Sig.lift_concat l m) n) (b : cell P β (Sig.lift_concat l m) n).
  Local Notation D := (λ t : (p · q)%_eq = r ↦ cell P t (Sig.lift_concat l m) n).
  Context (h : Sig.lift D γ a b).
  Higher Definition see : ∏ t : WordBoundary, P t :=
    x => u; y => v; z => w; p => l; q => m; r => n; α => a; β => b; γ => h.
  Example face_val : see_image_α = a := see_beta_α.
  Example cell_val : see_image_γ = h := see_beta_γ.
  Example at_edge : apd see q = m := see_beta_q.
  Example at_x : see x = u := refl _.
  Fail Higher Definition wrong : ∏ t : WordBoundary, P t :=
    x => u; y => v; z => w; p => l; q => m; r => n; α => a; β => b; γ => a.
  Fail Higher Definition incomplete : ∏ t : WordBoundary, P t :=
    x => u; y => v; z => w; p => l; q => m; r => n; α => a; β => b.
End Faces.
Section Maps.
  Context (T : Type) (u v w : T) (l : u = v) (m : v = w) (n : u = w)
  (a b : (l · m)%_eq = n) (h : a = b).
  Higher Definition walk : WordBoundary → T :=
    x => u; y => v; z => w; p => l; q => m; r => n; α => a; β => b; γ => h.
  Example result : walk_image_γ = h := walk_beta_γ.
  Example edge : ap walk p = l := walk_beta_p.
End Maps.
Print Assumptions result.
Print Assumptions cell_val.

Module Associativity.
  Higher Inductive Bracket :=
    pt : Bracket;
    | p : pt = pt | q : pt = pt | r : pt = pt;
    | a : (p · (q · r))%_eq = ((p · q) · r)%_eq
    | b : (p · (q · r))%_eq = ((p · q) · r)%_eq;
    witness : a = b.
  Section Methods.
    Context (P : Bracket → Type) (u : P pt)
      (i : Sig.lift P p u u) (j : Sig.lift P q u u) (k : Sig.lift P r u u).
    Local Notation L := (Sig.lift_concat i (Sig.lift_concat j k)).
    Local Notation R := (Sig.lift_concat (Sig.lift_concat i j) k).
    Local Notation D := (λ t : (p · (q · r))%_eq = ((p · q) · r)%_eq ↦ cell P t L R).
    Context (l : D a) (m : D b) (h : Sig.lift D witness l m).
    Higher Definition observe : ∏ z : Bracket, P z :=
      pt => u; p => i; q => j; r => k; a => l; b => m; witness => h.
    Definition exact_bracket : observe_image_witness = h := observe_beta_witness.
  End Methods.
  Section Ordinary.
    Context (T : Type) (x : T) (i j k : x = x).
    Higher Definition associate : Bracket → T :=
      pt => x; p => i; q => j; r => k; a => Eq.assoc i j k; b => Eq.assoc i j k;
      witness => refl (Eq.assoc i j k).
    Definition exact_law : associate_image_witness = refl (Eq.assoc i j k) :=
      associate_beta_witness.
  End Ordinary.
  Fail Higher Inductive MissingComparison :=
    u : MissingComparison;
    | i : u = u | j : u = u | k : u = u;
    | left : (i · (j · k))%_eq = k | right : ((i · j) · k)%_eq = k;
    mismatch : left = right.
End Associativity.

Module Parameterized.
  Higher Inductive Reversal (A : Type) :=
    pt : A → Reversal A;
    p : ∏ i : A, pt i = pt i;
    | l : ∏ i : A, (p i)⁻¹%_eq = p i | r : ∏ i : A, (p i)⁻¹%_eq = p i;
    compare : ∏ i : A, l i = r i.
  Section Review.
    Context (A : Type) (P : Reversal A → Type) (u : ∏ i, P (pt A i))
      (f : ∏ i, Sig.lift P (p A i) (u i) (u i))
      (a : ∏ i, cell P (l A i) (Sig.lift_inv (f i)) (f i))
      (b : ∏ i, cell P (r A i) (Sig.lift_inv (f i)) (f i)).
    Local Notation D i := (λ t : (p A i)⁻¹%_eq = p A i ↦ cell P t (Sig.lift_inv (f i)) (f i)).
    Context (h : ∏ i, Sig.lift (D i) (compare A i) (a i) (b i)).
    Higher Definition read_back : ∏ t : Reversal A, P t :=
      pt => u; p => f; l => a; r => b; compare => h.
    Definition value i : read_back_image_compare i = h i := read_back_beta_compare i.
  End Review.
End Parameterized.

Module Independent.
  Higher Inductive Fresh :=
    | u : Fresh | v : Fresh;
    | a : u = v | b : u = v;
    | l : (a · b⁻¹)%_eq = refl u | r : (a · b⁻¹)%_eq = refl u;
    | fill : l = r | fill' : l = r.
  Section CheckChoices.
    Context (P : Fresh → Type) (x : P u) (y : P v)
        (p : Sig.lift P a x y) (q : Sig.lift P b x y).
    Local Notation D := (λ i : (a · b⁻¹)%_eq = refl u ↦
      cell P i (Sig.lift_concat p (Sig.lift_inv q)) (refl x)).
    Context (m : D l) (n : D r) (h : Sig.lift D fill m n) (k : Sig.lift D fill' m n).
    Higher Definition both : ∏ z : Fresh, P z :=
      u => x; v => y; a => p; b => q; l => m; r => n; fill => h; fill' => k.
    Definition first : both_image_fill = h := both_beta_fill.
    Definition second : both_image_fill' = k := both_beta_fill'.
    Fail Higher Definition swap : ∏ z : Fresh, P z :=
      u => x; v => y; a => p; b => q; l => m; r => n; fill => k; fill' => h.
  End CheckChoices.
End Independent.
