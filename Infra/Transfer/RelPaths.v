(* HoTTM adaptation of Trocq. Distributed under LGPL-3.0. *)
From Trocq Require Import Hierarchy Param_lemmas TypeWitness.
Require Import HoTTM.Foundation.Equivalence.
Import HoTTNotations.NativePathNotation.

(* Map4 uses the forward-oriented fibre of its comparison map. *)
Section MapFields.
  Context {A B : Type} (R : A → B → Type).

  (* The first two fields are a map and a dependent elimination out of
     its graph. Evaluation at reflexivity determines that elimination. *)
  Local Definition representation :=
    ∑ f : A → B, ∏ (a : A) (b : B), (f a = b) → R a b.
  Local Definition centers (s : representation) : ∏ a, ∑ b, R a b :=
    fun a => (s.1 a, s.2 a (s.1 a) (refl _)).
  Local Definition extend (c : ∏ a, ∑ b, R a b) : representation :=
    (fun a => (c a).1,
     fun a b p => @Equality.transport B (R a) _ b p (c a).2).

  Local Lemma extend_centers (s : representation) : extend (centers s) = s.
  Proof.
    destruct s as [f k].
    refine '(ap (fun t => Sig.pair f t) _).
    apply (funext_equiv _ _). intro a. apply (funext_equiv _ _). intro b. apply (funext_equiv _ _). intro p.
    revert b p. apply (eq_dom_rect (f a)). exact (refl _).
  Defined.

  Local Definition fields (s : representation) :=
    ∏ (a : A) (b : B) (r : R a b),
      ∑ p : s.1 a = b, s.2 a b p = r.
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
    apply (Equiv.inverse (sigma_eq_equiv _ _)). refine '(p, _).
    refine '(_ · Map4.R_in_mapK R m a b r)%_eq.
    change (@Equality.transport B (R a) _ b p (centers s a).2
            = s.2 a b p).
    generalize p. clear p. generalize b. apply (eq_dom_rect (s.1 a)). exact (refl _).
  Defined.

  Local Lemma fields_unique (s : representation) (k l : fields s) : k = l.
  Proof.
    apply (funext_equiv _ _). intro a. apply (funext_equiv _ _). intro b. apply (funext_equiv _ _). intro r.
    pose (back := fun x y z => (k x y z).1).
    pose (section := fun x y z => (k x y z).2).
    pose (other := RmmRK A B R s.1 s.2 back section).
    pose (e := quasi_invertible_map_to_equiv
      QuasiInvertibleMap.literal {| map := s.2 a b; inverse := back a b;
         unit := λ p ↦ (other a b p)⁻¹%_eq; counit := section a b |}).
    pose (c := contractible_fiber e r).
    exact ((c.2 (k a b r))⁻¹ · c.2 (l a b r))%_eq.
  Defined.

  Lemma map4_unique (m n : Map4.Has R) : m = n.
  Proof.
    pose (p := funext_equiv _ _ (fun a => row_contracts m a (centers (pack n).1 a))).
    pose (q := ((extend_centers (pack m).1)⁻¹ · ap extend p · extend_centers (pack n).1)%_eq).
    assert (h : pack m = pack n).
    { sig_eq_elim. refine '(q, _). apply fields_unique. }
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
       · ap (fun x => @Param44.BuildRel A B T k x) (map4_unique _ n l))%_eq.
Defined.

Definition relation_equivalence {A B} (r : Param44.Rel A B) : A ≃ B :=
  quasi_invertible_map_to_equiv
    QuasiInvertibleMap.literal {| map := map r; inverse := comap r;
       unit := λ a ↦ (R_in_comap r _ _ (map_in_R r _ _ (refl _)))⁻¹%_eq;
       counit := λ b ↦ R_in_map r _ _ (comap_in_R r _ _ (refl _)) |}.

(* Keep the public instance order when the backend changes. The nested
   universe transfer uses relation_path@{k j} and relation_path@{j i}. *)
Definition relation_path@{j i | i < j} {A B : Type@{i}} (r : Param44.Rel@{i} A B) :
  @Equality.eq@{j} Type@{i} A B :=
  ua (relation_equivalence r).

Lemma relation_path_section {A B : Type} (p : A = B) :
  relation_path (eq_relation p) = p.
Proof.
  revert B p. apply (eq_dom_rect A). exact ((ua_unit (refl A))⁻¹%_eq).
Defined.

(* The relation transported along p is the graph of idtoequiv p. *)
Lemma path_relation_graph {A B : Type} (p : A = B) (a : A) (b : B) :
  @Equality.eq Type (Param44.R A B (eq_relation p) a b) (Equality.eq (idtoequiv p a) b).
Proof.
  revert a b. elim p. intros X a b. exact (refl _).
Defined.

Lemma path_relation_section {A B : Type} (r : Param44.Rel A B) :
  eq_relation (relation_path r) = r.
Proof.
  apply param44_ext. apply (funext_equiv _ _). intro a. apply (funext_equiv _ _). intro b.
  refine '(path_relation_graph (relation_path r) a b · _)%_eq.
  refine '(ap (fun e : A ≃ B => (Equality.eq (e a) b : Type))
             (ua_counit (relation_equivalence r)) · _)%_eq.
  apply ua. equiv_from_qinv.
  refine 'QuasiInvertibleMap.literal {| map := map_in_R r a b; inverse := R_in_map r a b;
             unit := _; counit := _ |}.
  - intro p. apply Eq.inv.
    exact (RmmRK A B _ _ _ _ (R_in_mapK r) a b p).
  - intro z. exact (R_in_mapK r a b z).
Defined.

Definition relation_path_equiv@{i j +} (A B : Type@{i}) :
  Param44.Rel@{i} A B ≃ @Equality.eq@{j} Type@{i} A B :=
  quasi_invertible_map_to_equiv
    QuasiInvertibleMap.literal {| map := relation_path; inverse := eq_relation;
       unit := λ r ↦ (path_relation_section r)⁻¹%_eq;
       counit := relation_path_section |}.
