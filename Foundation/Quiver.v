From HoTTM.Foundation Require Export Homotopy.

(** * Relations *)

Definition Relation (A:Type) (B:Type) :=
  A → B → Type.

Definition EndoRelation (A:Type) :=
  A → A → Type.

(** (x ↦ y ↦ (R x y)) ↦ (y ↦ x ↦ (R x y))  *)
Definition relation_converse {A : Type} {B : Type}
  (R : A → B → Type) := λ (y : B) (x : A) ↦ R x y.

(** A witness of the composite at x and z records an intermediate vertex y
    and witnesses of R x y and S y z. *)
Definition relation_composite
  {A : Type} {B : Type} {C : Type}
  (R : A → B → Type) (S : B → C → Type) (x : A) (z : C) :=
  ∑ (y:B), (R x y) × (S y z).

(** * Related pairs and graphs *)

Prod Inductive RelatedPair
  {A B:Type} (R: Relation A B): Type :=
  make { dom: A;
         cod: B;
         witness: (R dom cod) }.

(** (x ↦ (f x)) ↦ (x ↦ y ↦ ((f x) = y)) *)
Definition function_relation {A B : Type} (f : A → B) :=
  λ (x : A) (y : B) ↦ ((f x) = y).

(** The total graph stores an argument, a value and their equality witness. *)
Definition FunctionGraph {A B : Type} (f : A → B) :=
  RelatedPair (function_relation f).

Prod Inductive EndoRelatedPair
  {A:Type} (R: EndoRelation A): Type :=
  make { dom: A;
         cod: A;
         witness: (R dom cod) }.

Local Notation "A ≃ B" := (QuasiInvertibleMap A B).

Definition relation_arrows {A : Type} (R : EndoRelation A) :
  (EndoRelatedPair R) ≃ (∑ (x:A) (y:A), (EndoRelatedPair.pred R x y)).
Proof.
  refine
    '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
        (λ f ↦
           (EndoRelatedPair.dom f,
             (EndoRelatedPair.cod f, EndoRelatedPair.witness f)))
        (λ s ↦ @EndoRelatedPair.make _ R s.1 s.2.1 s.2.2) _ _).
  - intros [a b r]. exact (refl _).
  - intros [a [b r]]. exact (refl _).
Defined.

(** * Quivers *)

Prod Inductive Quiver :=
  make {   obj:>Type;
         arrow: Type;
           dom: arrow → obj;
           cod: arrow → obj }.

Arguments Quiver.dom {_} _.
Arguments Quiver.cod {_} _.

(** An indexed quiver groups arrows by their two endpoints. *)
Prod Inductive IndexedQuiver := {
  obj :> Type;
  hom : EndoRelation obj
}.

(** Indexing an arrow records the equalities of its endpoints with a and b. *)
Definition index_quiver (D : Quiver) : IndexedQuiver :=
  IndexedQuiver.literal
    {| obj := Quiver.obj D;
      hom :=
        λ a b
          ↦ ∑ (f:Quiver.arrow D), ((Quiver.dom f)=a) × ((Quiver.cod f)=b) |}.

(** The total arrow type is the sum of the hom-types over both endpoints. *)
Definition unindex_quiver (G : IndexedQuiver) : Quiver :=
  Quiver.literal
    {| obj := (IndexedQuiver.obj G);
      arrow := ∑ (a b:IndexedQuiver.obj G), (IndexedQuiver.hom G a b);
      dom := (λ f ↦ f.1);
      cod := (λ f ↦ f.2.1)
    |}.

(** * The two presentations *)

Local Notation hom := IndexedQuiver.hom.
Local Notation index := index_quiver.
Local Notation unindex := unindex_quiver.

(** Unindexing and then indexing gives a quasi-invertible map from each
    original hom-type to the corresponding new hom-type. *)
Definition index_unindex_hom (G : IndexedQuiver) (a b : G) :
  (hom G a b) ≃ (hom (index (unindex G)) a b).
Proof.
  refine 'QuasiInvertibleMap.literal
           {| map    := λ f ↦ ((a,(b,f)),(refl a,refl b));
             inverse := _;
             unit    := _;
             counit  := _ |}.
  - intros H.
    destruct H as [f H0].
    destruct f as [x [y f]].
    destruct H0 as [p q]. simpl in p, q.
    rewrite <- p. rewrite <- q. exact f.
  - cbv. intros f. exact (refl f).
  - cbv. intros [H H0]. destruct H as [x [y f]]. destruct H0 as [p q].
    destruct p as [a], q as [b].
    exact (refl (a, (b, f), (refl a, refl b))).
Defined.

Local Notation arrow := Quiver.arrow.
Local Notation dom := Quiver.dom.
Local Notation cod := Quiver.cod.

(** Indexing and then unindexing gives a quasi-invertible map from the
    original total arrow type to the new one. *)
Definition unindex_index_arrow (D : Quiver) :
  (arrow D) ≃ (arrow (unindex_quiver (index_quiver D))).
Proof.
  refine 'QuasiInvertibleMap.literal
           {| map := λ f ↦ (dom f,(cod f,(f,(refl _,refl _))));
             inverse := λ s ↦ s.2.2.1;
             unit := λ f ↦ refl f;
             counit := _ |}.
  intros [a [b [f [p q]]]]. simpl.
  destruct p using eq_dom_rect.
  destruct q using eq_dom_rect.
  exact (refl (dom f, (cod f, (f, (refl (dom f), refl (cod f)))))).
Defined.

(** * Quiver morphisms *)

Declare Scope quiver_scope.
Delimit Scope quiver_scope with Quiver.

Module QuiverMorphism.
  Prod Inductive QuiverMorphism (G H : IndexedQuiver) :=
    { map0 : G → H;
      map1 {x y:G} : (IndexedQuiver.hom G x y) →
                       (IndexedQuiver.hom H (map0 x) (map0 y)) }.

  Notation "G → H" := (QuiverMorphism G H) : quiver_scope.

  Definition identity (G : IndexedQuiver) : (G → G)%Quiver :=
    {| map0 := (id G);
      map1 := (λ _ _ f ↦ f); |}.

  Notation "'id' G" := (QuiverMorphism.identity G) : quiver_scope.

  Definition compose {E G H : IndexedQuiver}
    (g : (G → H)%Quiver) (f : (E → G)%Quiver): (E → H)%Quiver :=
    {| map0 := ((map0 g) ∘ (map0 f));
      map1 := (λ x y k ↦ map1 g (map1 f k)); |}.

  Notation "g ∘ f" := (QuiverMorphism.compose g f) : quiver_scope.

  Definition left_unit {G H : IndexedQuiver}
    (f : (G → H)%Quiver): ((id H) ∘ f = f)%Quiver.
  Proof.
    destruct f as [obj0 hom0].
    unfold compose. simpl.
    lhs ({| map0 := obj0; map1 := hom0 |}). (* judgmental *)
    exact (refl _).
  Defined.

  Definition right_unit {G H : IndexedQuiver} (f : (G→H)%Quiver):
    (f ∘ (id G) = f)%Quiver.
  Proof. destruct f. exact (refl _). Defined.

  Definition assoc {A B C D : IndexedQuiver}
    (h : (C→D)%Quiver) (g : (B→C)%Quiver) (f : (A→B)%Quiver) :
    ((h ∘ g) ∘ f = h ∘ (g ∘ f))%Quiver :=
    refl _.

End QuiverMorphism.
Export QuiverMorphism (QuiverMorphism).

Notation "G → H" := (QuiverMorphism G H) : quiver_scope.
Notation "'id' G" := (QuiverMorphism.identity G) : quiver_scope.
Notation "g ∘ f" := (QuiverMorphism.compose g f) : quiver_scope.

(** * Opposite quivers *)

Local Notation map0 := QuiverMorphism.map0.
Local Notation map1 := QuiverMorphism.map1.

Definition opposite_quiver (G : IndexedQuiver) : IndexedQuiver :=
  IndexedQuiver.literal
    {| obj := G;
      hom := relation_converse (hom G) |}.

Definition opposite_quiver_morphism {G H : IndexedQuiver} (f : (G → H)%Quiver):
  ((opposite_quiver G) → (opposite_quiver H))%Quiver :=
  @QuiverMorphism.literal
    (opposite_quiver G) (opposite_quiver H)
    {| map0 := (map0 f) ;
      map1 := (λ a b k ↦ @QuiverMorphism.map1 G H f b a k) |}.

(** * Induced quivers *)

(** Changing the vertex type along u : B → G gives a quiver on B.
    Its arrows from x to y are the arrows from u x to u y in G. *)
Definition induce_indexed_quiver {B : Type} (G : IndexedQuiver) (u : B → G) : IndexedQuiver :=
  IndexedQuiver.literal
    {| obj := B;
      hom := λ x y ↦ IndexedQuiver.hom G (u x) (u y) |}.

(** The canonical morphism acts by u on vertices and by the identity on arrows. *)
Definition induce_quiver_morphism {B : Type} (G : IndexedQuiver) (u : B → G) :
  ((induce_indexed_quiver G u)→ G)%Quiver :=
  @QuiverMorphism.literal (induce_indexed_quiver G u) G
    {| map0 := u;
       map1 := (λ _ _ f ↦ f); |}.

Definition induce_indexed_quiver_compose {A B : Type} (G : IndexedQuiver)
  (u : B → G) (v : A → B) :
  induce_indexed_quiver (induce_indexed_quiver G u) v
  = induce_indexed_quiver G (u ∘ v).
Proof.
  unfold induce_indexed_quiver. simpl.
  exact (refl {| IndexedQuiver.obj:=A;
                IndexedQuiver.hom :=
                  (λ x y : A ↦ hom G (u (v x)) (u (v y))); |}).
Defined.

Definition induce_indexed_quiver_identity (G : IndexedQuiver) :
  (induce_indexed_quiver G (id G)%type) = G :> IndexedQuiver.
Proof.
  destruct G as [obj0 hom0]. cbv.
  lhs ({| IndexedQuiver.obj := obj0; IndexedQuiver.hom := hom0 |}).
  exact (refl _).
Defined.

(** A morphism into the quiver induced along u : B → H amounts to a vertex
    map v : G → B and an arrow assignment over the composite u ∘ v. *)
Definition morphism_into_induced_quiver {B : Type} (G H : IndexedQuiver) (u : B → H) :
  (QuiverMorphism G (induce_indexed_quiver H u)) ≃
    (∑ (v: G → B), ∏ (x y:G), (hom G x y) → (hom H (u (v x)) (u (v y)))).
Proof.
  refine
    'QuasiInvertibleMap.literal
      {| map := (λ m ↦ ((map0 m), (@QuiverMorphism.map1 _ _ m)));
        inverse :=
          (λ p ↦
             @QuiverMorphism.literal G (induce_indexed_quiver H u)
                   {| map0 := p.1; map1 := p.2 |});
        unit := _;
        counit := _ |}.
  - intros [v m]. simpl.
    exact (refl {| map0 := v; map1 := m |}).
  - intros [v m]. simpl.
    exact (refl (v, m)).
Defined.
