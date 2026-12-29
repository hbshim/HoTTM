From HoTTM Require Import Foundation.

Check lem : LEM.
Check dne : DNE.
Print Assumptions lem_eq_dne.
Print Assumptions cotransitivity_implies_negative_transitivity.
Print Assumptions negative_transitivity_implies_cotransitivity.

Section Substitution.
  Context {A : Type} {x y : A} (p : x = y)
          (B : A → Type) (u : B x) (v : B y).

  Definition carry : B y.
  Proof. rewrite p in u. exact u. Defined.
  Definition join_pairs (q : Sig.lift B p u v) :
    (x, u) = (y, v) :> (∑ a, B a) := Sig.eq_of_lift p q.
  Definition inspect_pairs (z w : ∑ a, B a) (q : z = w) :=
    sigma_eq_equiv z w q.
  Definition carry_back : transport B p⁻¹%_eq (transport B p u) = u.
  Proof. revert u. elim p using eq_rect. intros a t. exact (refl t). Defined.
End Substitution.

Section SubstitutingFunctions.
  Context {A : Type} {B : A → Type} (f g : ∏ a, B a) (h : f ∼ g).
  Definition same_function : f = g.
  Proof. rewrite <- (funext f g). exact h. Defined.
  Definition same_observations : happly same_function = h := happly_funext f h.
  Definition change_goal_type : (f ∼ g) = (f = g) := funext f g.
End SubstitutingFunctions.

Definition extend_section {A B : Type} (e : A ≃ B) (P : B → Type)
  (s : ∏ a, P (e a)) : ∏ b, P b := equiv_rect e P s.
Definition pull_property {A B : Type} (e : A ≃ B) (P : Type → Type) : P A → P B :=
  transport P (ua e).

Module FixedPoints.
Prod Inductive FixedMap (A : Type) := pack
  point : A;
  step : A → A;
  fixed : step point = point.

Definition stationary (A : Type) (a : A) : FixedMap A :=
  FixedMap.pack A a (id A) (refl a).
Definition iterate_twice {A : Type} (m : FixedMap A) :
  FixedMap.step m (FixedMap.step m (FixedMap.point m)) = FixedMap.point m :=
  (ap (FixedMap.step m) (FixedMap.fixed m) · FixedMap.fixed m)%_eq.

Example complete_step (A : Type) (f : A → A) :
  FixedMap.step_pred A f = (∑ x : A, f x = x) := refl _.
Example admissible_law (A : Type) (x : A) (f : A → A) :
  FixedMap.pred A x f = (f x = x) := refl _.

Definition replacement {A : Type} (x : A) (f : A → A) {s t : f x = x} (p : s = t) :
  FixedMap.pack A x f s = FixedMap.pack A x f t := ap (FixedMap.pack A x f) p.

Definition as_pairs (A : Type) : FixedMap A ≃ (∑ f : A → A, ∑ x : A, f x = x).
Proof.
  equiv_from_qinv.
  refine 'QuasiInvertibleMap.literal {| map := λ m ↦ (FixedMap.step m, (FixedMap.point m, FixedMap.fixed m));
             inverse := λ w ↦ FixedMap.pack A w.2.1 w.1 w.2.2;
             unit := _; counit := _ |}.
  - intro m. elim m using FixedMap.FixedMap_rect. intros x f s. exact (refl _).
  - intro w. elim w using Sig.Sig_rect. intros f z.
    elim z using Sig.Sig_rect. intros x s. exact (refl _).
Defined.

Derive Completions FixedMap.FixedMap.
Derive Admissibilities FixedMap.FixedMap.
Check fixed_completion.
Check step_admissible.
End FixedPoints.

Module Branching.
  Prod Inductive Tree := node A : Type; children : A → Tree.
  Definition leaf : Tree@{Set} := Tree.node Zero (Zero_rect (λ _ ↦ Tree)).
  Definition parent : Tree@{Set} :=
    Tree.literal {| A := One; children := λ _ ↦ leaf |}.
  Example descend : Tree.children parent One.pt = leaf := refl _.
  Example branches (X : Type) : Tree.A_pred X = (X → Tree) := refl _.

  Definition copy : Tree → Tree :=
    Tree.Tree_rect (λ _ ↦ Tree) (λ X _ ih ↦ Tree.node X ih).
  Example copy_node (X : Type) (k : X → Tree) :
    copy (Tree.node X k) = Tree.node X (λ i ↦ copy (k i)) := refl _.
End Branching.

Module QuiverImports.
Import HoTTM.Foundation.NaturalNumber.
Section WithNaturalNumberReopened.
  Context (D : QuiverM) (P : FreeEqualityGroupoid D → Type)
          (v : ∏ x : D, P (FreeEqualityGroupoid.obj x))
          (e : ∏ a : QuiverM.Mor D, Sig.lift P (FreeEqualityGroupoid.mor a) (v (QuiverM.dom a)) (v (QuiverM.cod a))).
  Definition interpret (z : FreeEqualityGroupoid D) : P z.
  Proof. Fail elim z. exact (FreeEqualityGroupoid_rect P v e z). Defined.
End WithNaturalNumberReopened.
End QuiverImports.

Module QuiverExamples.
Definition edge_quiver : QuiverM :=
  QuiverM.literal
    {| Obj := Two;
       Mor := One;
       dom := (λ _ ↦ Two.zero);
       cod := (λ _ ↦ Two.one) |}.
Definition endpoint (b : Two) : FrEqGrpd edge_quiver := @FrEqGrpd.obj edge_quiver b.
Definition crossing : endpoint Two.zero = endpoint Two.one :=
  @FrEqGrpd.mor edge_quiver One.pt.

Section Interpret.
  Context (D : QuiverM) (Y : Type) (k : D → Y)
          (w : ∏ a, k (QuiverM.dom a) = k (QuiverM.cod a)).
  Definition realize := FreeEqualityGroupoid_rec (𝒢 := D) Y k w.
  Example on_vertices (x : D) : realize (FreeEqualityGroupoid.obj x) = k x := refl _.
  Example on_edges (a : QuiverM.Mor D) : ap realize (FreeEqualityGroupoid.mor a) = w a :=
    FreeEqualityGroupoid_comp1 (𝒢 := D) Y k w a.
  Definition realize_family (P : FreeEqualityGroupoid D → Type) (s : ∏ x : D, P (FreeEqualityGroupoid.obj x))
    (t : ∏ a : QuiverM.Mor D, Sig.lift P (FreeEqualityGroupoid.mor a) (s (QuiverM.dom a)) (s (QuiverM.cod a)))
    (z : FreeEqualityGroupoid D) : P z.
  Proof. elim z. exact s. exact t. Defined.
End Interpret.
End QuiverExamples.

Definition remember_witness {A : Type} (P : A → Type) (x : A) (w : P x) : ∃ a, P a :=
  exists P x w.
Definition hide_witness {A : Type} (P : A → Type) (w : ∃ a, P a) : exists_merely P :=
  ptr w.
Definition use_hidden {A : Type} {P : A → Type} (H : HProp) (k : ∏ x, P x → H) :
  exists_merely P → H := PropTrunc_rec (HProp.witness H) (λ w ↦ k w.1 w.2).
Definition map_components {A B : Type} (s : is_set B) (f : A → B) :
  SetTrunc A → B := SetTrunc_rec s f.

Module ModTwo.

Definition code (b : Two) : Two → HProp :=
  Two.Two_rect (λ _ ↦ Two → HProp)
    (Two.Two_rect (λ _ ↦ HProp) unit_prop empty_prop)
    (Two.Two_rect (λ _ ↦ HProp) empty_prop unit_prop) b.

Definition diagonal (b : Two) : code b b.
Proof. elim b using Two.Two_rect. exact One.pt. exact One.pt. Defined.

Definition encode {b c : Two} (p : b = c) : code b c :=
  transport (λ t ↦ HProp.carrier (code b t)) p (diagonal b).

Definition decode (b c : Two) : code b c → b = c.
Proof.
  elim b using Two.Two_rect.
  - elim c using Two.Two_rect.
    + exact (λ _ ↦ refl Two.zero).
    + intro z. elim z using Zero_rect.
  - elim c using Two.Two_rect.
    + intro z. elim z using Zero_rect.
    + exact (λ _ ↦ refl Two.one).
Defined.

Definition decode_encode {b c : Two} (p : b = c) : decode b c (encode p) = p.
Proof.
  elim p using eq_rect. intro x. elim x using Two.Two_rect.
  - exact (refl (refl Two.zero)).
  - exact (refl (refl Two.one)).
Defined.

Definition bit_set : is_set Two :=
  λ b c p q ↦ ((decode_encode p)⁻¹ ·
    ap (decode b c) (HProp.witness (code b c) (encode p) (encode q)) ·
    decode_encode q)%_eq.

Definition flip : Two → Two :=
  Two.Two_rect (λ _ ↦ Two) Two.one Two.zero.
Definition bit_add : Two → Two → Two :=
  Two.Two_rect (λ _ ↦ Two → Two) (id Two) flip.
Definition parity : ℕ → Two :=
  Nat.Nat_rect (λ _ ↦ Two) Two.zero (λ _ b ↦ flip b).

Definition add_flip (b c : Two) : bit_add (flip b) c = flip (bit_add b c).
Proof.
  elim b using Two.Two_rect.
  - exact (refl (flip c)).
  - elim c using Two.Two_rect. exact (refl Two.zero). exact (refl Two.one).
Defined.

Definition parity_add (n m : ℕ) : parity (nat_add n m) = bit_add (parity n) (parity m).
Proof.
  elim n using Nat.Nat_rect.
  - exact (refl (parity m)).
  - intros k ih. exact ((ap flip ih · (add_flip (parity k) (parity m))⁻¹)%_eq).
Defined.

Definition same (n m : ℕ) := parity n = parity m.
Definition parity_relation (n m : ℕ) : HProp := HProp.literal {| carrier := same n m; witness := bit_set _ _ |}.
Definition parity_equivalence : EquivalenceRelation.relation_pred same :=
  ((λ n ↦ refl (parity n)), ((λ n m p ↦ p⁻¹%_eq), (λ n m k p q ↦ (p · q)%_eq))).

Definition Q := SetQuotient same.
Definition class_of : ℕ → Q := @quot ℕ same.
Definition one := Nat.succ Nat.zero.
Definition three := Nat.succ (Nat.succ one).
Example three_is_one : class_of three = class_of one :=
  @Quotient.cocone ℕ same three one (refl Two.one).

Definition read_bit : Q → Two :=
  Quotient.rec same Two bit_set parity (λ n m r ↦ r).
Example read_point (n : ℕ) : read_bit (class_of n) = parity n := refl _.
Example read_edge (n m : ℕ) (r : same n m) :
  ap read_bit (@Quotient.cocone ℕ same n m r) = r :=
  Quotient.rec_beta_cocone same Two bit_set parity (λ a b s ↦ s) n m r.

Definition recover (n m : ℕ) (p : class_of n = class_of m) : same n m :=
  (quotient_effective parity_relation parity_equivalence n m).1 p.
Definition distinguish (p : class_of Nat.zero = class_of one) : Zero :=
  encode (recover Nat.zero one p).
Definition class_paths (n m : ℕ) : same n m ≃ (class_of n = class_of m) :=
  quotient_eq_equiv parity_relation parity_equivalence n m.

Definition descend_colors (B : Two → Type) (sets : ∏ b, is_set (B b))
  (k : ∏ n, B (parity n))
  (respect : ∏ n m (r : same n m), Sig.lift B r (k n) (k m)) :
  ∏ x : Q, B (read_bit x) :=
  Quotient.rect same (λ x ↦ B (read_bit x)) (λ x ↦ sets (read_bit x)) k
    (λ n m r ↦ Equiv.inverse (lift_reindex_eq_equiv read_bit B (read_edge n m r)) (respect n m r)).

Definition double_flip (b : Two) : flip (flip b) = b.
Proof. elim b using Two.Two_rect. exact (refl Two.zero). exact (refl Two.one). Defined.
Definition class_period (x : Q) : flip (flip (read_bit x)) = read_bit x :=
  quotient_ind_prop
    (λ z ↦ HProp.literal {| carrier := flip (flip (read_bit z)) = read_bit z; witness := bit_set _ _ |})
    (λ n ↦ double_flip (parity n)) x.

Definition congr_left (n n' : ℕ) (r : same n n') (m : ℕ) :
  same (nat_add n m) (nat_add n' m) :=
  (parity_add n m · ap (λ b ↦ bit_add b (parity m)) r · (parity_add n' m)⁻¹)%_eq.
Definition congr_right (n m m' : ℕ) (r : same m m') :
  same (nat_add n m) (nat_add n m') :=
  (parity_add n m · ap (bit_add (parity n)) r · (parity_add n m')⁻¹)%_eq.

Definition plus : Q → Q → Q :=
  quotient_binary_operation (R := same) nat_add congr_left congr_right.
Example plus_point (n m : ℕ) : plus (class_of n) (class_of m) = class_of (nat_add n m) :=
  refl _.

Definition lift_answer {X : Type} (D : X → Type) {x y : X} (p : x = y)
  {b c : Two} (e : b = c) :
  Sig.lift (λ z ↦ D z → Two) p (λ _ ↦ b) (λ _ ↦ c).
Proof. elim p using eq_rect. intro z. exact (ap (λ t : Two ↦ λ _ : D z ↦ t) e). Defined.

Definition answer (x y : Q) : (read_bit x = read_bit y) → Two :=
  Quotient.rect2 same (λ u v ↦ (read_bit u = read_bit v) → Two)
    (λ u v ↦ forall_is_set (λ _ ↦ bit_set))
    (λ n m _ ↦ parity n)
    (λ n n' m r ↦ lift_answer (λ z ↦ read_bit z = parity m)
      (@Quotient.cocone ℕ same n n' r) r)
    (λ n m m' r ↦ lift_answer (λ z ↦ parity n = read_bit z)
      (@Quotient.cocone ℕ same m m' r) (refl (parity n))) x y.

Example answer_point (n m : ℕ) (p : parity n = parity m) :
  answer (class_of n) (class_of m) p = parity n := refl _.

End ModTwo.

Module Presentations.
Higher Inductive? Line :=
  | left_end : Line
  | right_end : Line;
  along : left_end = right_end :> Line.
Fail Check Line.
Higher Inductive Line :=
  | left_end : Line
  | right_end : Line;
  along : left_end = right_end :> Line.

Definition backwards : Line → Line := Line_rec Line right_end left_end along⁻¹%_eq.
Example starts_at_right : backwards left_end = right_end := refl _.
Example reversed_edge : ap backwards along = along⁻¹%_eq :=
  Line_rec_beta_along Line right_end left_end along⁻¹%_eq.

Definition interpolate (P : Line → Type) (l : P left_end) (r : P right_end)
  (s : Sig.lift P along l r) : ∏ z, P z := Line_rect P l r s.
Example interpolate_edge (P : Line → Type) (l : P left_end) (r : P right_end)
  (s : Sig.lift P along l r) : apd (interpolate P l r s) along = s :=
  Line_rect_beta_along P l r s.
Definition logic_section (P : Line → Prop) (l : P left_end) (r : P right_end)
  (s : Sig.lift P along l r) : ∏ z, P z := Line_HIT.Line_ind P l r s.

Higher Inductive Ring :=
  mark : Ring;
  turn : mark = mark :> Ring.
Definition twice_around : Ring → Ring := Ring_rec Ring mark (turn · turn)%_eq.
Example twice_at_mark : twice_around mark = mark := refl _.
Example winding : ap twice_around turn = (turn · turn)%_eq :=
  Ring_rec_beta_turn Ring mark (turn · turn)%_eq.
Fail Definition winding_by_conversion : ap twice_around turn = (turn · turn)%_eq := refl _.

Higher Inductive Poles (A : Type) :=
  | upper : Poles A
  | lower : Poles A;
  cross : A → (upper = lower) :> Poles A.
Definition label_arcs {A : Type} (label : A → (mark = mark)) : Poles A → Ring :=
  @Poles_rec A Ring mark mark label.
Example upper_label {A : Type} (label : A → (mark = mark)) :
  label_arcs label upper = mark := refl _.
Example labelled_crossing {A : Type} (label : A → (mark = mark)) (a : A) :
  ap (label_arcs label) (cross a) = label a :=
  @Poles_rec_beta_cross A Ring mark mark label a.

Higher Inductive Coeq (A B : Type) (f g : A → B) :=
  image : B → Coeq A B f g;
  identify : ∏ a : A, image (f a) = image (g a) :> Coeq A B f g.
Definition plus_two (n : ℕ) := Nat.succ (Nat.succ n).
Definition periodic (n : ℕ) : ModTwo.parity n = ModTwo.parity (plus_two n).
Proof.
  change (ModTwo.parity n = ModTwo.flip (ModTwo.flip (ModTwo.parity n))).
  generalize (ModTwo.parity n). intro b. elim b using Two.Two_rect.
  - exact (refl Two.zero).
  - exact (refl Two.one).
Defined.
Definition color : Coeq ℕ ℕ (id ℕ) plus_two → Two :=
  @Coeq_rec ℕ ℕ (id ℕ) plus_two Two ModTwo.parity periodic.
Example color_point (n : ℕ) : color (image n) = ModTwo.parity n := refl _.
Example color_edge (n : ℕ) : ap color (identify n) = periodic n :=
  @Coeq_rec_beta_identify ℕ ℕ (id ℕ) plus_two Two ModTwo.parity periodic n.

Higher Inductive JoinSpan (A B C : Type) (f : C → A) (g : C → B) :=
  | incl_l : A → JoinSpan A B C f g
  | incl_r : B → JoinSpan A B C f g;
  seam : ∏ c : C, incl_l (f c) = incl_r (g c) :> JoinSpan A B C f g.
End Presentations.

Module Cones.
Definition mediate {T A B C : Type} {f : A → C} {g : B → C}
  (l : T → A) (r : T → B) (w : ∏ t, f (l t) = g (r t)) : T → Pullback.object g f :=
  @Pullback.assemble T B A C g f (l,(r,w)).
Example cone_edge {T A B C : Type} {f : A → C} {g : B → C}
  (l : T → A) (r : T → B) (w : ∏ t, f (l t) = g (r t)) (t : T) :
  (mediate l r w t).2.2 = w t := refl _.
Definition mapping_in (T : Type) {A B C : Type} (f : A → C) (g : B → C) :=
  @pullback_universal T B A C g f.
End Cones.

Section ADependentSquare.
  Context {A : Type} {B : A → Type} (s t : ∏ a, B a) (h : s ∼ t).
  Example compare_sections {a b : A} (p : a = b) :
    DependentEqualitySquare B (EqualitySquare.horizontal_id p) (h a) (apd s p) (apd t p) (h b) :=
    DependentEqualitySquare.naturality h p.
End ADependentSquare.

Section EqualityStructures.
  Context (A B : Type) (f : A → B) (x y : A) (p : x = y).
  Example forget_inverses : Groupoid.category (EqGrpd A) = EqCat A := refl _.
  Example forget_composition : Category.quiver (EqCat A) = EqQvr A := refl _.
  Example equality_action :
    @QuiverMorphism.map1 (EqQvr A) (EqQvr B) (equality_functor f) x y p = ap f p := refl _.
End EqualityStructures.

Module OrdinaryMaps.
Prod Inductive SetObject := pack carrier :> Type; sethood : is_set carrier.
Definition arrow (X Y : SetObject) := X → Y.
Definition sets : Category :=
  Category.literal
    {| Obj := SetObject;
       Hom := arrow;
       identity := (λ X ↦ id X);
       compose := (λ X Y Z g f ↦ (g ∘ f)%_function);
       left_unit := (λ _ _ f ↦ refl f);
       right_unit := (λ _ _ f ↦ refl f);
       assoc := (λ _ _ _ _ h g f ↦ refl _) |}.
Section Evaluate.
  Context (T : Type) (t : T).
  Definition power (X : SetObject) : SetObject :=
    SetObject.literal {| carrier := T → X; sethood := forall_is_set (λ _ ↦ SetObject.sethood X) |}.
  Definition post {X Y : SetObject} (f : arrow X Y) : arrow (power X) (power Y) :=
    λ u ↦ (f ∘ u)%_function.
  Definition powers : Functor sets sets :=
    @Functor.literal sets sets
      {| map0 := power;
         map1 := (@post);
         preserves_identity := (λ _ ↦ refl _);
         preserves_composition := (λ _ _ _ _ _ ↦ refl _) |}.
  Definition evaluation : NaturalTransformation powers (Functoriality.identity sets) :=
    @NaturalTransformation.literal sets sets powers (Functoriality.identity sets)
      {| component := (λ X u ↦ u t);
         naturality := (λ _ _ _ ↦ refl _) |}.
End Evaluate.
End OrdinaryMaps.

Module ProofChoices.
Definition fixed_source {A : Type} (x y : A) (p : x = y)
  (P : ∏ z, x = z → Type) (d : P x (refl x)) : P y p.
Proof. eq_elim? p. eq_elim p. exact d. Defined.

Definition action_of_id {A : Type} {x y : A} (p : x = y) : ap (id A) p = p.
Proof.
  eq_elim? p. Fail eq_elim p.
  elim p using eq_rect. intro z. refl (refl z).
Defined.

Example expose_midpoint {A : Type} {a b c : A} (p : a = b) (q : b = c) : a = c.
Proof. lhs b. exact p. exact q. Defined.
Example start_on_right {A : Type} {a b c : A} (p : b = a) (q : b = c) : a = c.
Proof. rhs b. exact q. inverse. exact p. Defined.

Example trim {A : Type} {a b c d : A} (p : a = b) (s t : b = c) (q : c = d)
  (h : (p · s · q)%_eq = (p · t · q)%_eq) : s = t.
Proof. cancel_concat? in h. cancel_concat in h. exact h. Defined.
Example add_border {A : Type} {a b c : A} (p : a = b) (q r : b = c) (h : q = r) :
  (p · q)%_eq = (p · r)%_eq.
Proof. cancel_concat?. cancel_concat. exact h. Defined.
Example unwind {A : Type} {a b c : A} (p : a = b) (q : b = c) :
  (p⁻¹ · (p · q))%_eq = q.
Proof. simplify_concat?. simplify_concat. refl. Defined.

Example build_pair {A B : Type} (a : A) (b : B) : A × B.
Proof. construct. exact a. exact b. Defined.
Example pair_eq {A : Type} {B : A → Type} (s t : ∑ a, B a)
  (p : s.1 = t.1) (q : Sig.lift B p s.2 t.2) : s = t.
Proof. sig_eq_elim. exact (p, q). Defined.
Example equivalence_induction {A B : Type} (e : A ≃ B) (x : A) : B.
Proof. pathelim e. intro p. exact (transport (id Type) p x). Defined.
Example exact_endpoint {A : Type} (a : A) : id A a = a.
Proof. Fail refl. refl a. Defined.
Example empty_case (A : Type) (z : Zero) : A.
Proof. contradiction z. Defined.
End ProofChoices.

Module Levels.
Set Printing Universes.
About SetQuotient.
About EqualitySquare.
About Suspension_rect.
Unset Printing Universes.

Definition small_square@{u |} {A : Type@{u}} {a b c d : A}
  (t : a = b) (l : a = c) (r : b = d) (s : c = d) :
  Type@{u} := EqualitySquare t l r s.
Definition square_elimination@{u m |} := @EqualitySquare_rect@{u m}.
Definition closed_suspension@{h a m k | a <= h, h <= k, m <= k} :=
  @Suspension_rect@{h a m k}.
Definition quotient_levels@{u v h +} {A : Type@{u}} (R : A → A → Type@{v}) :
  Type@{h} := SetQuotient R.
Definition extensionality_levels@{i j k h | i <= k, j <= k, k < h} :=
  @funext_equiv@{i j k h}.
Definition large_target@{h m | h < m} := @Interval_rec@{h m m}.
Definition small_target@{h m | m < h} := @Interval_rec@{h m h}.
Fail Definition oversized_edge@{v e | v < e} := @FreeEqualityGroupoid@{v e v}.
Prod Inductive Marked@{u |} (A : Type@{u}) := at_point : A.
Definition marked_level@{u |} (A : Type@{u}) : Type@{u} := Marked@{u} A.

Module TypeLabels.
  Monomorphic Universe label_level.
  Higher Inductive Tagged :=
    tag : Type@{label_level} → Tagged;
    turn_tag : ∏ X : Type@{label_level}, tag X = tag X :> Tagged.
  Fail Definition too_small := Tagged@{label_level}.
End TypeLabels.
End Levels.

Module ResidueAlgebra.
Import ModTwo.

Prod Inductive Monoid (A : Type) := make
  carrier_set : is_set A;
  zero : A;
  op : A → A → A;
  left_unit : ∏ x, op zero x = x;
  right_unit : ∏ x, op x zero = x;
  assoc : ∏ x y z, op (op x y) z = op x (op y z).

Definition add_zero (n : ℕ) : nat_add n Nat.zero = n.
Proof.
  elim n using Nat.Nat_rect. exact (refl Nat.zero).
  intros k ih. exact (ap Nat.succ ih).
Defined.

Definition add_assoc (n m k : ℕ) : nat_add (nat_add n m) k = nat_add n (nat_add m k).
Proof.
  elim n using Nat.Nat_rect. exact (refl _).
  intros a ih. exact (ap Nat.succ ih).
Defined.

Definition equal_classes (x y : Q) : HProp := HProp.literal {| carrier := x = y; witness := quotient_is_set same x y |}.
Definition zero_class := class_of Nat.zero.
Definition residues : Monoid Q :=
  @Monoid.literal Q
    {| carrier_set := quotient_is_set same;
       zero := zero_class;
       op := plus;
       left_unit :=
         quotient_ind_prop (λ x ↦ equal_classes (plus zero_class x) x) (λ n ↦ refl (class_of n));
       right_unit :=
         quotient_ind_prop (λ x ↦ equal_classes (plus x zero_class) x)
           (λ n ↦ ap class_of (add_zero n));
       assoc :=
         quotient_ind_prop3 (λ x y z ↦ equal_classes (plus (plus x y) z) (plus x (plus y z)))
           (λ n m k ↦ ap class_of (add_assoc n m k)) |}.

Example adding_odd_twice : Monoid.op residues (class_of one) (class_of three) = zero_class :=
  @Quotient.cocone ℕ same (nat_add one three) Nat.zero (refl Two.zero).

Definition pick : Two → ℕ := Two.Two_rect (λ _ ↦ ℕ) Nat.zero one.
Definition read_pick (b : Two) : parity (pick b) = b.
Proof. elim b using Two.Two_rect. exact (refl Two.zero). exact (refl Two.one). Defined.
Definition representative : ∏ x : Q, x = class_of (pick (read_bit x)) :=
  quotient_ind_prop (λ x ↦ equal_classes x (class_of (pick (read_bit x))))
    (λ n ↦ @Quotient.cocone ℕ same n (pick (parity n)) (read_pick (parity n))⁻¹%_eq).
Definition classification : Q ≃ Two :=
  quasi_invertible_map_to_equiv QuasiInvertibleMap.literal {| map := read_bit; inverse := λ b ↦ class_of (pick b);
                     unit := representative; counit := read_pick |}.
End ResidueAlgebra.

Module PushoutMaps.
Import Presentations.
Section Span.
  Context {A B C : Type} (f : C → A) (g : C → B) (Y : Type).
  Local Notation Z := (JoinSpan A B C f g).
  Local Notation line := (@seam A B C f g).
  Local Notation target_cocones := (∑ l : A → Y, ∑ r : B → Y, ∏ c, l (f c) = r (g c)).
  Definition restrict (k : Z → Y) : target_cocones :=
    (λ a ↦ k (incl_l a), (λ b ↦ k (incl_r b), λ c ↦ ap k (line c))).
  Definition extend (d : target_cocones) : Z → Y :=
    @JoinSpan_rec A B C f g Y d.1 d.2.1 d.2.2.
  Definition seam_rule (d : target_cocones) (c : C) : ap (extend d) (line c) = d.2.2 c :=
    @JoinSpan_rec_beta_seam A B C f g Y d.1 d.2.1 d.2.2 c.
  Example left_rule (d : target_cocones) (a : A) : extend d (incl_l a) = d.1 a := refl _.
  Example right_rule (d : target_cocones) (b : B) : extend d (incl_r b) = d.2.1 b := refl _.

  Definition restrict_extend (d : target_cocones) : restrict (extend d) = d.
  Proof.
    elim d using Sig.Sig_rect. intros l v. elim v using Sig.Sig_rect. intros r w.
    apply (ap (λ k : ∏ c, l (f c) = r (g c) ↦ ((l, (r, k)) : target_cocones))).
    exact (funext_equiv _ _ (seam_rule (l, (r, w)))).
  Defined.

  Definition extend_restrict (k : Z → Y) : extend (restrict k) = k.
  Proof.
    rewrite <- (funext _ _).
    refine '(@JoinSpan_rect A B C f g (λ z ↦ extend (restrict k) z = k z)
      (λ a ↦ refl (k (incl_l a))) (λ b ↦ refl (k (incl_r b))) _).
    intro c. refine '(lift_eq_maps_equiv (f := extend (restrict k)) (g := k) (line c) _ _ _).
    lhs ((ap k (line c))⁻¹ · refl _ · ap k (line c))%_eq.
    - exact (ap (λ p ↦ (p⁻¹ · refl _ · ap k (line c))%_eq) (seam_rule (restrict k) c)).
    - simplify_concat. exact (refl _).
  Defined.

  Definition mapping_out : (Z → Y) ≃ target_cocones :=
    quasi_invertible_map_to_equiv QuasiInvertibleMap.literal {| map := restrict; inverse := extend;
                       unit := λ k ↦ (extend_restrict k)⁻¹%_eq;
                       counit := restrict_extend |}.
End Span.
End PushoutMaps.

Module Naturality.
Section Composite.
  Context {A B : Type} {f g : A → B} (h : f ∼ g)
          {x y z : A} (p : x = y) (q : y = z).
  Definition stacked :=
    EqualitySquare.paste_vertical (EqualitySquare.naturality h p) (EqualitySquare.naturality h q).
  Definition composite : EqualitySquare (h x) (ap f (p · q)%_eq) (ap g (p · q)%_eq) (h z) :=
    EqualitySquare.change_edges (refl (h x)) (ap_concat f p q)⁻¹%_eq
      (ap_concat g p q)⁻¹%_eq (refl (h z)) stacked.
  Definition commutes :
    (h x · ap g (p · q)%_eq)%_eq = (ap f (p · q)%_eq · h z)%_eq :=
    EqualitySquare.boundary composite.
  Definition rebuilt := EqualitySquare.of_boundary commutes.
  Example same_filling : rebuilt = composite := Equiv.counit EqualitySquare.of_boundary composite.
End Composite.

Definition paste_agrees {A B : Type} {f g : A → B} (h : f ∼ g)
  {x y z : A} (p : x = y) (q : y = z) :
  composite h p q = EqualitySquare.naturality h (p · q)%_eq.
Proof.
  revert z q. elim p using eq_rect. intros a z q.
  elim q using eq_rect. intro b.
  change (EqualitySquare.paste_vertical (EqualitySquare.vertical_id (h b)) (EqualitySquare.vertical_id (h b)) =
          EqualitySquare.vertical_id (h b)).
  generalize (h b). generalize (g b). intros c r.
  elim r using eq_rect. intro d. exact (refl (@refl_sq B d)).
Defined.

Section OnASquare.
  Context {A B : Type} (f g : A → B) (h : f ∼ g)
          {a b c d : A} {t : a = b} {l : a = c} {r : b = d} {s : c = d}.
  Definition twice_transposed (cell : EqualitySquare t l r s) :
    EqualitySquare.transpose (EqualitySquare.transpose cell) = cell.
  Proof. elim cell using (@EqualitySquare_rect A). intro o. exact (refl (@refl_sq A o)). Defined.
  Definition across (cell : EqualitySquare t l r s) :
    EqualityCube (EqualitySquare.map f cell) (EqualitySquare.map g cell)
      (EqualitySquare.naturality h l) (EqualitySquare.naturality h r)
      (EqualitySquare.naturality h t) (EqualitySquare.naturality h s) := EqualityCube.naturality f g h cell.
End OnASquare.
End Naturality.

Module ChangeRepresentation.
Univalence Definition bit_path : ModTwo.Q = Two.
Proof. ua. exact ResidueAlgebra.classification. Defined.
Example uses_classifier : bit_path = ua bit_path_equiv := refl _.

Definition increment (x : ModTwo.Q) := ModTwo.plus x (ModTwo.class_of ModTwo.one).
Definition bit_increment : Two → Two.
Proof.
  pose (op := increment).
  rewrite bit_path in op. exact op.
Defined.
Example lookup (b : Two) :
  bit_increment b = ModTwo.read_bit (increment (ModTwo.class_of (ResidueAlgebra.pick b))) :=
  refl _.
Example zero_goes_to_one : bit_increment Two.zero = Two.one := refl _.
Example one_goes_to_zero : bit_increment Two.one = Two.zero := refl _.

Definition transfer_input {A B C : Type} (e : A ≃ B) (f : A → C) : B → C.
Proof. rewrite (ua e) in f. exact f. Defined.
Example input_rule {A B C : Type} (e : A ≃ B) (f : A → C) :
  transfer_input e f = (λ b ↦ f (Equiv.inverse e b)) := refl _.
End ChangeRepresentation.

Module TransferChoices.
Definition named_path {A B : Type} (e : A ≃ B) : A = B := ua e.
Trocq Derive Equiv named_path.
Check named_path_equiv.

Definition certified {A B : Type} (p : A = B) (e : A ≃ B) (k : p = ua e) (a : A) : B.
Proof. trocq_path p using e by k in a as b. exact b. Defined.
Definition forward_graph {A B : Type} (e : A ≃ B) (a : A) : B.
Proof. trocq_relation (equiv_to_param e) in a as b. exact b. Defined.

Section ChangeGoal.
  Context (A B : Type) (back : B → A).
  Local Definition via_B := mkParam01 back.
  Trocq RelatedWith via_B via_B.
  Definition solve_through (b : B) : A.
  Proof. trocq to B with via_B. exact b. Defined.
  Example target_proof (b : B) : solve_through b = back b := refl _.
  Goal A. Fail trocq to B. Abort.
  Section AlsoDefault.
    Trocq Use via_B.
    Definition dual_use (b : B) : A.
    Proof. trocq to B. exact b. Defined.
    Example dual_computes b : dual_use b = back b := refl _.
  End AlsoDefault.
  Goal A. Fail trocq to B. Abort.
  Local Definition default_back := mkParam01 back.
  Trocq Use default_back.
  Trocq Print Translations A.
  Definition inferred (b : B) : A.
  Proof. trocq. exact b. Defined.
End ChangeGoal.
End TransferChoices.

Module TransferTools.
Inductive Packet@{u} (A : Type@{u}) : Type@{u} := packet (value : A).
Trocq Derive Packet.
Check Packet_R.
Check Packet_rel44.
Trocq Use Packet_rel44.
Trocq Usage.

Section Backwards.
  Context (A B : Type) (back : B → A).
  Local Definition backward_graph := mkParam01 back.
  Trocq Use backward_graph.
  Definition with_target (b : B) : A.
  Proof. trocq to B. exact b. Defined.
End Backwards.
End TransferTools.

Module Boundaries.
Section DeclaringInsideASection.
  Context (A : Type).
  Fail Prod Inductive Pointed := point : A.
  Inductive Plain : Type := mkPlain (point : A).
  Derive Predicates Plain.
  Check point_pred.
End DeclaringInsideASection.

Fail Higher Inductive RecursiveTree :=
  fork : RecursiveTree → RecursiveTree;
  twist : ∏ t : RecursiveTree, fork t = fork t :> RecursiveTree.
Fail Higher Inductive Filled :=
  vertex : Filled;
  edge : vertex = vertex :> Filled;
  face : edge = edge.
End Boundaries.

Module DeskChecks.
Check (3%nat : ℕ).
Check (10%binNat : BinNat).
Check (0xA%hexnat : ℕ).
Check (λ n m : ℕ ↦ (n ≤ m)%nat).
Check (λ n m : ℕ ↦ (n ≤ m)%nat_compare).
Check (λ (A B C : Type) (e : A ≃ B) (d : B ≃ C) ↦ (d ∘ e)%_equiv).
Check @eq_dom_rect.
Check @eq_cod_based_rect.
Check @Quotient.rect_beta_cocone.
Check @Quotient.maps_equiv.
Check @quotient_ind_prop2.
Check @quotient_map_compose.
Check @EqualitySquare.boundary_transpose.
Check @EqualityCube.fill_front.
Check @DependentEqualityCube.
Check @EqSq.transpose.
Check @EqSqD.constant.
Check @EqCube.fill_left.
Check @EqCubeD.constant.
Print Assumptions ModTwo.bit_set.
Print Assumptions ResidueAlgebra.classification.
Print Assumptions PushoutMaps.mapping_out.
Print Assumptions Naturality.commutes.
Print Assumptions ChangeRepresentation.zero_goes_to_one.
End DeskChecks.
