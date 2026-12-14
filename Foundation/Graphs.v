From HoTTM.Foundation Require Export Homotopy.

Definition Relation@{u u0} (A:Type@{u}) (B:Type@{u}) :=
  A → B → Type@{u0}.

(** The graph of a map and the converse and composite of type-valued
    relations. A composite retains the middle object and both witnesses. *)
Definition function_graph@{a b |} {A : Type@{a}} {B : Type@{b}} (f : A → B) :=
  λ (x : A) (y : B) ↦ eq@{b} (f x) y.

Definition relation_converse@{a b r |} {A : Type@{a}} {B : Type@{b}}
  (R : A → B → Type@{r}) := λ (y : B) (x : A) ↦ R x y.

Definition relation_composite@{a b c r s k t | r <= k, s <= k, b <= t, k <= t}
  {A : Type@{a}} {B : Type@{b}} {C : Type@{c}}
  (R : A → B → Type@{r}) (S : B → C → Type@{s}) (x : A) (z : C) :=
  Sig.Sig@{t} B (λ y ↦ Sig.Sig@{k} (R x y) (λ _ ↦ S y z)).

Prod Inductive RelationPair@{u u0 | u <= u0}
  {A B:Type@{u}} (R: Relation@{u u} A B): Type@{u0} :=
  make { dom: A;
         cod: B;
         witness: (R dom cod) }.

Arguments RelationPair.dom {_ _ _} _.
Arguments RelationPair.cod {_ _ _} _.
Arguments RelationPair.witness {_ _ _} _.

Definition rel_hom@{u u0 | u <= u0}
  {A:Type@{u}} (R: Relation@{u u} A A): Type@{u0} :=
  @RelationPair@{u u0} A A R.

Prod Inductive Graph@{o a |} :=
  make {   obj:>Type@{o};
         arrow: Type@{a};
           dom: arrow → obj;
           cod: arrow → obj }.

Arguments Graph.dom {_} _.
Arguments Graph.cod {_} _.

(** A relation presents arrows with fixed endpoints. A total graph retains
    its two endpoint maps. Endpoint equalities in its indexed presentation
    are data, including when the object type has higher equalities. *)
Prod Inductive IndexedGraph@{o h |} := {
  obj :> Type@{o};
  hom : Relation@{o h} obj obj
}.

Definition indexed_graph@{o h s | o <= s, h <= s} (D : Graph@{o h}) : IndexedGraph@{o s} :=
  {| IndexedGraph.obj := Graph.obj D;
     IndexedGraph.hom := λ a b ↦ Sig.Sig@{s} (Graph.arrow D) (λ f ↦
       Sig.Sig@{o} (eq@{o} (Graph.dom f) a) (λ _ ↦ eq@{o} (Graph.cod f) b)) |}.

Definition total_graph@{o h s | o <= s, h <= s} (G : IndexedGraph@{o h}) : Graph@{o s} :=
  @Graph.make@{o s} (IndexedGraph.obj G)
    (Sig.Sig@{s} (IndexedGraph.obj G) (λ a ↦ Sig.Sig@{s} (IndexedGraph.obj G) (IndexedGraph.hom G a)))
    (λ f ↦ f.1) (λ f ↦ f.2.1).

Definition graph_reindex {B : Type} (G : IndexedGraph) (u : B → G) : IndexedGraph :=
  {| IndexedGraph.obj := B; IndexedGraph.hom := λ x y ↦ IndexedGraph.hom G (u x) (u y) |}.

Prod Inductive GraphMap (G H : IndexedGraph) := {
  obj : G → H;
  hom : ∏ x y : G, IndexedGraph.hom G x y → IndexedGraph.hom H (obj x) (obj y)
}.
Arguments GraphMap.obj {G H} _ _.
Arguments GraphMap.hom {G H} _ {x y} _.

Definition reindex_map {B : Type} (G : IndexedGraph) (u : B → G) : GraphMap (graph_reindex G u) G :=
  @GraphMap.Build_GraphMap (graph_reindex G u) G u (λ _ _ f ↦ f).

Definition indexed_roundtrip (G : IndexedGraph) (a b : G) :
  QuasiInvertibleMap (IndexedGraph.hom G a b) (IndexedGraph.hom (indexed_graph (total_graph G)) a b).
Proof.
  refine '{| QuasiInvertibleMap.map := λ f ↦ ((a,(b,f)),(refl a,refl b));
             QuasiInvertibleMap.inverse := _; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [[x [y f]] [p q]]. cbn in p,q.
    exact (transport (λ z ↦ IndexedGraph.hom G z b) p (transport (IndexedGraph.hom G x) q f)).
  - intro f. exact (refl f).
  - intros [[x [y f]] [p q]]. cbn in p,q. destruct p. destruct q. exact (refl _).
Defined.

Definition total_roundtrip (D : Graph) :
  QuasiInvertibleMap (Graph.arrow D) (Graph.arrow (total_graph (indexed_graph D))).
Proof.
  refine '{| QuasiInvertibleMap.map := λ f ↦ (Graph.dom f,(Graph.cod f,(f,(refl _,refl _))));
             QuasiInvertibleMap.inverse := λ s ↦ s.2.2.1;
             QuasiInvertibleMap.unit := λ f ↦ refl f; QuasiInvertibleMap.counit := _ |}.
  intros [a [b [f [p q]]]]. cbn in p,q. elim p using eq_dom_rect. elim q using eq_dom_rect. exact (refl _).
Defined.

Module GraphMorphism.
  Definition identity (G : IndexedGraph) : GraphMap G G :=
    @GraphMap.Build_GraphMap G G (id G) (λ _ _ f ↦ f).
  Definition compose {E G H : IndexedGraph} (g : GraphMap G H) (f : GraphMap E G) : GraphMap E H :=
    @GraphMap.Build_GraphMap E H (GraphMap.obj g ∘ GraphMap.obj f)
      (λ x y k ↦ GraphMap.hom g (GraphMap.hom f k)).

  Definition left_unit {G H : IndexedGraph} (f : GraphMap G H) : compose (identity H) f = f.
  Proof. destruct f. exact (refl _). Defined.
  Definition right_unit {G H : IndexedGraph} (f : GraphMap G H) : compose f (identity G) = f.
  Proof. destruct f. exact (refl _). Defined.
  Definition assoc {A B C D : IndexedGraph} (h : GraphMap C D) (g : GraphMap B C) (f : GraphMap A B) :
    compose (compose h g) f = compose h (compose g f) := refl _.
End GraphMorphism.

Definition opposite_graph (G : IndexedGraph) : IndexedGraph :=
  {| IndexedGraph.obj := G; IndexedGraph.hom := relation_converse (IndexedGraph.hom G) |}.
Definition opposite_graph_map {G H : IndexedGraph} (f : GraphMap G H) : GraphMap (opposite_graph G) (opposite_graph H) :=
  @GraphMap.Build_GraphMap (opposite_graph G) (opposite_graph H) (GraphMap.obj f)
    (λ a b k ↦ @GraphMap.hom G H f b a k).

Definition graph_reindex_compose {A B : Type} (G : IndexedGraph) (u : B → G) (v : A → B) :
  graph_reindex (graph_reindex G u) v = graph_reindex G (u ∘ v) := refl _.
Definition graph_reindex_identity (G : IndexedGraph) : graph_reindex G (id G) = G.
Proof. destruct G. exact (refl _). Defined.

(* Giving a map to a reindexed graph amounts to giving its object map into
   B and its arrow assignment over the composite with u. *)
Definition map_into_reindex {B : Type} (G H : IndexedGraph) (u : B → H) :
  QuasiInvertibleMap (GraphMap G (graph_reindex H u))
    (∑ v : G → B, ∏ x y : G, IndexedGraph.hom G x y → IndexedGraph.hom H (u (v x)) (u (v y))).
Proof.
  refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _ (λ m ↦ (GraphMap.obj m,@GraphMap.hom _ _ m))
    (λ p ↦ @GraphMap.Build_GraphMap G (graph_reindex H u) p.1 p.2) _ _).
  - intros [v m]. exact (refl _).
  - intros [v m]. exact (refl _).
Defined.

Definition relation_arrows {A : Type} (R : Relation A A) :
  QuasiInvertibleMap (rel_hom R) (∑ x : A, ∑ y : A, R x y).
Proof.
  refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
    (λ f ↦ (RelationPair.dom f,(RelationPair.cod f,RelationPair.witness f)))
    (λ s ↦ @RelationPair.make _ _ R s.1 s.2.1 s.2.2) _ _).
  - intros [a b r]. exact (refl _).
  - intros [a [b r]]. exact (refl _).
Defined.
