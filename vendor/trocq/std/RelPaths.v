(* HoTTM adaptation of Trocq. Distributed under LGPL-3.0. *)
From Trocq Require Import Hierarchy Param_lemmas NativeEquality TypeWitness.
Require Import HoTTM.Foundation.Equivalence.
Local Notation "x = y" := (Equality.eq x y) : type_scope.

(* A quasi-inverse specifies the map definitionally. HoTTM's adjointification
   supplies the right triangle for the resulting half-adjoint equivalence. *)
Local Definition adjointify {X Y : Type} (f : X → Y) (g : Y → X)
  (s : ∏ x, x = g (f x)) (t : ∏ y, f (g y) = y) : X ≃ Y :=
  (iff_sigma_qinv_equiv.1)
    (f, {| qinv := g; islqinv := s; isrqinv := t |}).

(* Fibres of an equivalence are contractible. Here the fibre evidence has
   Logic.eq because it is precisely the last field of Trocq's Map4.Has. *)
Local Definition fiber_center_path {Y : Type} (x y : Y) (p : Logic.eq x y) :
  (Sig.pair y (Logic.eq_refl y) : ∑ z : Y, Logic.eq z y) = (x, p).
Proof.
  destruct p. exact (refl _).
Defined.

Local Lemma fiber_unique {X Y : Type} (e : X ≃ Y) :
  ∏ y (u v : ∑ x : X, Logic.eq (e x) y), u = v.
Proof.
  pathelim e. intros p. elim p. intro Z. intros y u v.
  destruct u as [x q]. destruct v as [z r].
  exact ((fiber_center_path x y q)⁻¹ · fiber_center_path z y r).
Defined.

Section MapFields.
  Context {A B : Type} (R : A → B → Type).

  (* The first two fields are a map and a dependent elimination out of
     its graph. Evaluation at reflexivity determines that elimination. *)
  Local Definition representation :=
    ∑ f : A → B, ∏ (a : A) (b : B), Logic.eq (f a) b → R a b.
  Local Definition centers (s : representation) : ∏ a, ∑ b, R a b :=
    fun a => (s.1 a, s.2 a (s.1 a) (Logic.eq_refl _)).
  Local Definition extend (c : ∏ a, ∑ b, R a b) : representation :=
    (fun a => (c a).1,
     fun a b p => @Equality.transport B (R a) _ b (from_rocq_eq p) (c a).2).

  Local Lemma extend_centers (s : representation) : extend (centers s) = s.
  Proof.
    destruct s as [f k].
    refine '(ap (fun t => Sig.pair f t) _).
    apply funext. intro a. apply funext. intro b. apply funext. intro p.
    destruct p. exact (refl _).
  Defined.

  Local Definition fields (s : representation) :=
    ∏ (a : A) (b : B) (r : R a b),
      ∑ p : Logic.eq (s.1 a) b, Logic.eq (s.2 a b p) r.
  Local Definition pack (m : Map4.Has R) : ∑ s : representation, fields s :=
    ((Map4.map R m, Map4.map_in_R R m),
     fun a b r => (Map4.R_in_map R m a b r, Map4.R_in_mapK R m a b r)).
  Local Definition unpack (w : ∑ s : representation, fields s) : Map4.Has R :=
    @Map4.BuildHas A B R w.1.1 w.1.2
      (fun a b r => (w.2 a b r).1) (fun a b r => (w.2 a b r).2).

  Local Lemma row_contracts (m : Map4.Has R) (a : A) (z : ∑ b, R a b) :
    centers (pack m).1 a = z.
  Proof.
    destruct z as [b r].
    pose (s := (pack m).1).
    pose (p := Map4.R_in_map R m a b r).
    apply sigma_path_decode. refine '(from_rocq_eq p, _).
    refine '(_ · from_rocq_eq (Map4.R_in_mapK R m a b r)).
    change (@Equality.transport B (R a) _ b (from_rocq_eq p) (centers s a).2
            = s.2 a b p).
    generalize p. clear p. generalize b. intros y q. destruct q. exact (refl _).
  Defined.

  Local Lemma fields_unique (s : representation) (k l : fields s) : k = l.
  Proof.
    apply funext. intro a. apply funext. intro b. apply funext. intro r.
    pose (back := fun x y z => (k x y z).1).
    pose (section := fun x y z => (k x y z).2).
    pose (other := RmmRK A B R s.1 s.2 back section).
    pose (e := adjointify (s.2 a b) (back a b)
      (fun p => (from_rocq_eq (other a b p))⁻¹)
      (fun z => from_rocq_eq (section a b z))).
    exact (fiber_unique e r (k a b r) (l a b r)).
  Defined.

  Lemma map4_unique (m n : Map4.Has R) : m = n.
  Proof.
    pose (p := funext (fun a => row_contracts m a (centers (pack n).1 a))).
    pose (q := (extend_centers (pack m).1)⁻¹ · ap extend p · extend_centers (pack n).1).
    assert (h : pack m = pack n).
    { apply sigma_path_decode. refine '(q, _). apply fields_unique. }
    destruct m. destruct n. exact (ap unpack h).
  Defined.
End MapFields.

(* Equality of full relation records follows from equality of their
   underlying families, because the two Map4 structures are propositions. *)
Lemma param44_ext {A B} (r s : Param44.Rel A B)
  (h : Param44.R A B r = Param44.R A B s) : r = s.
Proof.
  destruct r as [R m n]. destruct s as [Q k l].
  change (R = Q) in h. revert m n k l. elim h. intros T m n k l.
  exact (ap (fun x => @Param44.BuildRel A B T x n) (map4_unique _ m k)
       · ap (fun x => @Param44.BuildRel A B T k x) (map4_unique _ n l)).
Defined.

Definition relation_equivalence {A B} (r : Param44.Rel A B) : A ≃ B :=
  adjointify (map r) (comap r)
    (fun a => (from_rocq_eq (R_in_comap r _ _ (map_in_R r _ _ (Logic.eq_refl _))))⁻¹)
    (fun b => from_rocq_eq (R_in_map r _ _ (comap_in_R r _ _ (Logic.eq_refl _)))).

Definition relation_path {A B} (r : Param44.Rel A B) : A = B :=
  ua (relation_equivalence r).

Lemma relation_path_section {A B : Type} (p : A = B) :
  relation_path (path_relation p) = p.
Proof.
  revert B p. apply (eqBased_rect A). exact ((ua_unit (refl A))⁻¹).
Defined.

(* The relation transported along p is the graph of idtoequiv p. *)
Lemma path_relation_graph {A B : Type} (p : A = B) (a : A) (b : B) :
  @Equality.eq Type (Param44.R A B (path_relation p) a b) (Logic.eq (idtoequiv p a) b).
Proof.
  revert a b. elim p. intros X a b. exact (refl _).
Defined.

Lemma path_relation_section {A B : Type} (r : Param44.Rel A B) :
  path_relation (relation_path r) = r.
Proof.
  apply param44_ext. apply funext. intro a. apply funext. intro b.
  refine '(path_relation_graph (relation_path r) a b · _).
  refine '(ap (fun e : A ≃ B => (Logic.eq (e a) b : Type))
             (ua_counit (relation_equivalence r)) · _).
  refine '(ua (adjointify (map_in_R r a b) (R_in_map r a b) _ _)).
  - intro p. apply Eq.inv. apply from_rocq_eq.
    exact (RmmRK A B _ _ _ _ (R_in_mapK r) a b p).
  - intro z. exact (from_rocq_eq (R_in_mapK r a b z)).
Defined.

Definition relation_path_equiv (A B : Type) : Param44.Rel A B ≃ (A = B) :=
  adjointify relation_path path_relation
    (fun r => (path_relation_section r)⁻¹) relation_path_section.
