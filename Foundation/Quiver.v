From HoTTM.Foundation Require Export Homotopy.

Definition Relation@{u u0} (A:Type@{u}) (B:Type@{u}) :=
  A → B → Type@{u0}.

Definition EndoRelation@{u u0} (A:Type@{u}) :=
  A → A → Type@{u0}.

(** (x ↦ (f x)) ↦ (x ↦ y ↦ ((f x) = y)) *)
Definition function_graph@{a b |} {A : Type@{a}} {B : Type@{b}} (f : A → B) :=
  λ (x : A) (y : B) ↦ eq@{b} (f x) y.

(** (x ↦ y ↦ (R x y)) ↦ (y ↦ x ↦ (R x y))  *)
Definition relation_converse@{a b r |} {A : Type@{a}} {B : Type@{b}}
  (R : A → B → Type@{r}) := λ (y : B) (x : A) ↦ R x y.

(** (x↦y↦(R x y)) ↦ (y↦z↦(S y z)) ↦ ∏ x z, ∑ y, (R x y)×(S y z)  *)
Definition relation_composite@{a b c r s k t | r <= k, s <= k, b <= t, k <= t}
  {A : Type@{a}} {B : Type@{b}} {C : Type@{c}}
  (R : A → B → Type@{r}) (S : B → C → Type@{s}) (x : A) (z : C) :=
  Sig.Sig@{t} B (λ y ↦ Sig.Sig@{k} (R x y) (λ _ ↦ S y z)).

Prod Inductive RelatedPair@{u u0 | u <= u0}
  {A B:Type@{u}} (R: Relation@{u u} A B): Type@{u0} :=
  make { dom: A;
         cod: B;
         witness: (R dom cod) }.

Arguments RelatedPair.dom {_ _ _} _.
Arguments RelatedPair.cod {_ _ _} _.
Arguments RelatedPair.witness {_ _ _} _.

Prod Inductive EndoRelatedPair@{u u0 | u <= u0}
  {A:Type@{u}} (R: EndoRelation@{u u} A): Type@{u0} :=
  make { dom: A;
         cod: A;
         witness: (R dom cod) }.

Prod Inductive Quiver@{o a |} :=
  make {   obj:>Type@{o};
         arrow: Type@{a};
           dom: arrow → obj;
           cod: arrow → obj }.

Arguments Quiver.dom {_} _.
Arguments Quiver.cod {_} _.

(** A relation presents arrows with fixed endpoints. A total quiver retains
    its two endpoint maps. Endpoint equalities in its indexed presentation
    are data, including when the object type has higher equalities. *)
Prod Inductive IndexedQuiver@{o h |} := {
  obj :> Type@{o};
  hom : EndoRelation@{o h} obj
}.

Definition index_quiver@{o h s | o <= s, h <= s} (D : Quiver@{o h}) : IndexedQuiver@{o s} :=
  {| IndexedQuiver.obj := Quiver.obj D;
     IndexedQuiver.hom := λ a b ↦ Sig.Sig@{s} (Quiver.arrow D) (λ f ↦
       Sig.Sig@{o} (eq@{o} (Quiver.dom f) a) (λ _ ↦ eq@{o} (Quiver.cod f) b)) |}.

Definition total_quiver@{o h s | o <= s, h <= s} (G : IndexedQuiver@{o h}) : Quiver@{o s} :=
  @Quiver.make@{o s} (IndexedQuiver.obj G)
    (Sig.Sig@{s} (IndexedQuiver.obj G) (λ a ↦ Sig.Sig@{s} (IndexedQuiver.obj G) (IndexedQuiver.hom G a)))
    (λ f ↦ f.1) (λ f ↦ f.2.1).

Definition induce_indexed_quiver {B : Type} (G : IndexedQuiver) (u : B → G) : IndexedQuiver :=
  {| IndexedQuiver.obj := B;
    IndexedQuiver.hom := λ x y ↦ IndexedQuiver.hom G (u x) (u y) |}.

Module QuiverMorphism.
  Inductive QuiverMorphism (G H : IndexedQuiver) := {
    obj : G → H;
    hom : ∏ x y : G, IndexedQuiver.hom G x y → IndexedQuiver.hom H (obj x) (obj y)
  }.
  Derive Structure Predicates QuiverMorphism.
  Arguments obj {G H} _ _.
  Arguments hom {G H} _ {x y} _.

  Definition identity (G : IndexedQuiver) : QuiverMorphism G G :=
    @Build_QuiverMorphism G G (id G) (λ _ _ f ↦ f).
  Definition compose {E G H : IndexedQuiver} (g : QuiverMorphism G H) (f : QuiverMorphism E G) : QuiverMorphism E H :=
    @Build_QuiverMorphism E H (obj g ∘ obj f)
      (λ x y k ↦ hom g (hom f k)).

  Definition left_unit {G H : IndexedQuiver} (f : QuiverMorphism G H) : compose (identity H) f = f.
  Proof. destruct f. exact (refl _). Defined.
  Definition right_unit {G H : IndexedQuiver} (f : QuiverMorphism G H) : compose f (identity G) = f.
  Proof. destruct f. exact (refl _). Defined.
  Definition assoc {A B C D : IndexedQuiver} (h : QuiverMorphism C D) (g : QuiverMorphism B C) (f : QuiverMorphism A B) :
    compose (compose h g) f = compose h (compose g f) := refl _.
End QuiverMorphism.
Export QuiverMorphism (QuiverMorphism).

Definition induce_quiver_morphism {B : Type} (G : IndexedQuiver) (u : B → G) : QuiverMorphism (induce_indexed_quiver G u) G :=
  @QuiverMorphism.Build_QuiverMorphism (induce_indexed_quiver G u) G u (λ _ _ f ↦ f).

Definition index_total_hom (G : IndexedQuiver) (a b : G) :
  QuasiInvertibleMap (IndexedQuiver.hom G a b) (IndexedQuiver.hom (index_quiver (total_quiver G)) a b).
Proof.
  refine '{| QuasiInvertibleMap.map := λ f ↦ ((a,(b,f)),(refl a,refl b));
             QuasiInvertibleMap.inverse := _; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [[x [y f]] [p q]]. cbn in p,q.
    exact (transport (λ z ↦ IndexedQuiver.hom G z b) p (transport (IndexedQuiver.hom G x) q f)).
  - intro f. exact (refl f).
  - intros [[x [y f]] [p q]]. cbn in p,q. destruct p. destruct q. exact (refl _).
Defined.

Definition total_index_arrow (D : Quiver) :
  QuasiInvertibleMap (Quiver.arrow D) (Quiver.arrow (total_quiver (index_quiver D))).
Proof.
  refine '{| QuasiInvertibleMap.map := λ f ↦ (Quiver.dom f,(Quiver.cod f,(f,(refl _,refl _))));
             QuasiInvertibleMap.inverse := λ s ↦ s.2.2.1;
             QuasiInvertibleMap.unit := λ f ↦ refl f; QuasiInvertibleMap.counit := _ |}.
  intros [a [b [f [p q]]]]. cbn in p,q. elim p using eq_dom_rect. elim q using eq_dom_rect. exact (refl _).
Defined.

Definition opposite_quiver (G : IndexedQuiver) : IndexedQuiver :=
  {| IndexedQuiver.obj := G; IndexedQuiver.hom := relation_converse (IndexedQuiver.hom G) |}.
Definition opposite_quiver_morphism {G H : IndexedQuiver} (f : QuiverMorphism G H) : QuiverMorphism (opposite_quiver G) (opposite_quiver H) :=
  @QuiverMorphism.Build_QuiverMorphism (opposite_quiver G) (opposite_quiver H) (QuiverMorphism.obj f)
    (λ a b k ↦ @QuiverMorphism.hom G H f b a k).

Definition induce_indexed_quiver_compose {A B : Type} (G : IndexedQuiver) (u : B → G) (v : A → B) :
  induce_indexed_quiver (induce_indexed_quiver G u) v = induce_indexed_quiver G (u ∘ v) := refl _.
Definition induce_indexed_quiver_identity (G : IndexedQuiver) : induce_indexed_quiver G (id G) = G.
Proof. destruct G. exact (refl _). Defined.

(* Giving a morphism to an induced quiver amounts to giving its object map into
   B and its arrow assignment over the composite with u. *)
Definition morphism_into_induced_quiver {B : Type} (G H : IndexedQuiver) (u : B → H) :
  QuasiInvertibleMap (QuiverMorphism G (induce_indexed_quiver H u))
    (∑ v : G → B, ∏ x y : G, IndexedQuiver.hom G x y → IndexedQuiver.hom H (u (v x)) (u (v y))).
Proof.
  refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _ (λ m ↦ (QuiverMorphism.obj m,@QuiverMorphism.hom _ _ m))
    (λ p ↦ @QuiverMorphism.Build_QuiverMorphism G (induce_indexed_quiver H u) p.1 p.2) _ _).
  - intros [v m]. exact (refl _).
  - intros [v m]. exact (refl _).
Defined.

Definition relation_arrows {A : Type} (R : EndoRelation A) :
  QuasiInvertibleMap (EndoRelatedPair R) (∑ x : A, ∑ y : A, EndoRelatedPair.pred A R x y).
Proof.
  refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
    (λ f ↦ (EndoRelatedPair.dom f,(EndoRelatedPair.cod f,EndoRelatedPair.witness f)))
    (λ s ↦ @EndoRelatedPair.make _ R s.1 s.2.1 s.2.2) _ _).
  - intros [a b r]. exact (refl _).
  - intros [a [b r]]. exact (refl _).
Defined.
