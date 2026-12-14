From HoTTM.Foundation Require Export GroupoidAlgebra.
Local Open Scope eq_scope.

(* The constructions on maps and individual arrows use no square algebra. *)
Module Fiber.
  Inductive Fiber {A B:Type} (f:A→B) (y:B) :=
    { point: A;
      eq: (f point) = y
    }.
  Arguments point {A B f y} _.
  Arguments eq {A B f y} _.

  Definition decomposition {X Y : Type} (f : X → Y) : QuasiInvertibleMap X (∑ y, Fiber f y).
  Proof.
    refine '{| QuasiInvertibleMap.map := λ x ↦ (f x,{| point := x; eq := refl (f x) |});
               QuasiInvertibleMap.inverse := λ s ↦ point s.2;
               QuasiInvertibleMap.unit := λ x ↦ refl x; QuasiInvertibleMap.counit := _ |}.
    intros [y [x e]]. elim e using eq_dom_rect. exact (refl _).
  Defined.

  Definition projection {A : Type} (P : A → Type) (a : A) :
    QuasiInvertibleMap (P a) (Fiber (@Sig.pr1 A P) a).
  Proof.
    refine '{| QuasiInvertibleMap.map := λ s ↦ @Build_Fiber _ _ (@Sig.pr1 A P) a (a,s) (refl a);
               QuasiInvertibleMap.inverse := λ v ↦ transport P (eq v) (point v).2;
               QuasiInvertibleMap.unit := λ s ↦ refl s; QuasiInvertibleMap.counit := _ |}.
    intros [[b s] e]. cbn in e. elim e using eq_dom_rect. exact (refl _).
  Defined.
  (** A lift through g ∘ f is a lift through g together with a lift
      through f to its chosen point. No existence condition is needed. *)
  Definition composite {X Y Z : Type} (f : X → Y) (g : Y → Z) (z : Z) :
    QuasiInvertibleMap (Fiber (g ∘ f)%_function z) (∑ t : Fiber g z, Fiber f (point t)).
  Proof.
    refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
      (λ s ↦ (@Build_Fiber _ _ g z (f (point s)) (eq s),
               @Build_Fiber _ _ f _ (point s) (refl _))) _ _ _).
    - intros [[y β] [x α]]. exact (@Build_Fiber _ _ (g ∘ f)%_function z x
        (transport (λ t ↦ g t = z) α⁻¹ β)).
    - intros [x p]. exact (refl _).
    - intros [[y β] [x α]]. cbn in α. revert β. elim α using eq_dom_rect. intro β. exact (refl _).
  Defined.
End Fiber.

Module Pullback.
  Definition object {X Y Z : Type} (f : X → Z) (u : Y → Z) := ∑ y : Y, ∑ x : X, u y = f x.
  Definition cone {T X Y Z : Type} (f : X → Z) (u : Y → Z) :=
    ∑ g : T → Y, ∑ h : T → X, ∏ t, u (g t) = f (h t).

  Definition evaluate {T X Y Z : Type} {f : X → Z} {u : Y → Z} (m : T → object f u) : @cone T X Y Z f u :=
    (λ t ↦ (m t).1,(λ t ↦ (m t).2.1, λ t ↦ (m t).2.2)).
  Definition assemble {T X Y Z : Type} {f : X → Z} {u : Y → Z} (c : @cone T X Y Z f u) : T → object f u :=
    λ t ↦ (c.1 t,(c.2.1 t,c.2.2 t)).

  Definition reindex {T X Y Z : Type} (f : X → Z) (u : Y → Z) (v : T → Y) :
    object f (u ∘ v)%_function → object f u := λ s ↦ (v s.1,s.2).

  Definition reindex_identity {X Y Z : Type} (f : X → Z) (u : Y → Z) (s : object f u) :
    reindex f u (id Y) s = s.
  Proof. destruct s. exact (refl _). Defined.

  Definition reindex_compose {S T X Y Z : Type} (f : X → Z) (u : Y → Z) (v : T → Y) (w : S → T)
    (s : object f (u ∘ (v ∘ w))%_function) :
    reindex f u v (reindex f (u ∘ v)%_function w s) = reindex f u (v ∘ w)%_function s := refl _.

  Definition fiber {X Y Z : Type} (f : X → Z) (u : Y → Z) (y : Y) :
    QuasiInvertibleMap (Fiber.Fiber (@Sig.pr1 Y (λ b ↦ ∑ x, u b = f x)) y) (Fiber.Fiber f (u y)).
  Proof.
    pose (P := λ b : Y ↦ ∑ x : X, u b = f x).
    refine '{| QuasiInvertibleMap.map := λ v ↦ let z := QuasiInvertibleMap.inverse (Fiber.projection P y) v in
                {| Fiber.point := z.1; Fiber.eq := (z.2)⁻¹ |};
               QuasiInvertibleMap.inverse := λ v ↦ QuasiInvertibleMap.map (Fiber.projection P y) (Fiber.point v,(Fiber.eq v)⁻¹);
               QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
    - intros [[b [x p]] q]. cbn in q. elim q using eq_dom_rect.
      exact (ap (λ t ↦ QuasiInvertibleMap.map (Fiber.projection P b) (x,t)) (Eq.invol p)⁻¹).
    - intros [x p]. exact (ap (λ t ↦ {| Fiber.point := x; Fiber.eq := t |}) (Eq.invol p)).
  Defined.

  Definition paste {T X Y Z : Type} (f : X → Z) (u : Y → Z) (v : T → Y) :
    QuasiInvertibleMap (object (@Sig.pr1 Y (λ y ↦ ∑ x, u y = f x)) v) (object f (u ∘ v)%_function).
  Proof.
    refine '{| QuasiInvertibleMap.map := λ s : object (@Sig.pr1 Y (λ y ↦ ∑ x, u y = f x)) v ↦
      (s.1,(s.2.1.2.1, transport (λ y ↦ u y = f s.2.1.2.1) (s.2.2)⁻¹ s.2.1.2.2));
      QuasiInvertibleMap.inverse := λ s : object f (u ∘ v)%_function ↦
        ((s.1,((v s.1,s.2),refl (v s.1))) : object (@Sig.pr1 Y (λ y ↦ ∑ x, u y = f x)) v);
      QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
    - intros [t [[y [x p]] q]]. cbn in q. revert p. elim q using eq_dom_rect. intro p. exact (refl _).
    - intros [t [x p]]. exact (refl _).
  Defined.
  Definition point {X Y : Type} (f : X → Y) (a : Y) :
  QuasiInvertibleMap (Fiber.Fiber f a) (Pullback.object f (λ _ : One ↦ a)).
Proof.
  refine '(@QuasiInvertibleMap.Build_QuasiInvertibleMap _ _
    (λ v : Fiber.Fiber f a ↦ (One.pt,(Fiber.point v,(Fiber.eq v)⁻¹)))
    (λ t : Pullback.object f (λ _ : One ↦ a) ↦ @Fiber.Build_Fiber _ _ f a t.2.1 (t.2.2)⁻¹) _ _).
  - intros [x e]. exact (ap (λ r ↦ @Fiber.Build_Fiber _ _ f a x r) (Eq.invol e)⁻¹).
  - intros [[] [x e]]. exact (ap (λ r ↦ (One.pt,(x,r))) (Eq.invol e)).
Defined.

End Pullback.

Module Lift.
  Definition arrow {E G : IndexedQuiver} (F : QuiverMorphism E G) {x y : E}
    (p : IndexedQuiver.hom G (QuiverMorphism.obj F x) (QuiverMorphism.obj F y)) :=
    Fiber.Fiber (@QuiverMorphism.hom E G F x y) p.

  Definition family {E G : IndexedQuiver} (F : QuiverMorphism E G) (x y : E) {T : Type}
    (u : T → IndexedQuiver.hom G (QuiverMorphism.obj F x) (QuiverMorphism.obj F y)) :=
    ∑ t : T, arrow F (u t).
  Definition family_fiber {E G : IndexedQuiver} (F : QuiverMorphism E G) (x y : E) {T : Type}
    (u : T → IndexedQuiver.hom G (QuiverMorphism.obj F x) (QuiverMorphism.obj F y)) (t : T) :=
    Fiber.projection (λ s ↦ @arrow E G F x y (u s)) t.
  Definition decomposition {E G : IndexedQuiver} (F : QuiverMorphism E G) (x y : E) :=
    Fiber.decomposition (@QuiverMorphism.hom E G F x y).

  Definition composite {E G H : IndexedQuiver} (V : QuiverMorphism G H) (F : QuiverMorphism E G) (x y : E)
    (p : IndexedQuiver.hom H (QuiverMorphism.obj V (QuiverMorphism.obj F x)) (QuiverMorphism.obj V (QuiverMorphism.obj F y))) :=
    Fiber.composite (@QuiverMorphism.hom E G F x y) (@QuiverMorphism.hom G H V (QuiverMorphism.obj F x) (QuiverMorphism.obj F y)) p.

  Definition identity {E G : Category} (F : Functor E G) (x : E) :
    @arrow E G F x x (Category.identity G (QuiverMorphism.obj F x)) :=
    {| Fiber.point := Category.identity E x; Fiber.eq := Functor.identity F x |}.

  Definition compose {E G : Category} (F : Functor E G) {x y z : E}
    {p : IndexedQuiver.hom G (QuiverMorphism.obj F x) (QuiverMorphism.obj F y)}
    {r : IndexedQuiver.hom G (QuiverMorphism.obj F y) (QuiverMorphism.obj F z)}
    (b : @arrow E G F y z r) (a : @arrow E G F x y p) : @arrow E G F x z (Category.compose G r p) :=
    {| Fiber.point := Category.compose E (Fiber.point b) (Fiber.point a);
       Fiber.eq := Functor.compose F _ _ · ap (λ t ↦ Category.compose G t _) (Fiber.eq b) ·
                      ap (Category.compose G r) (Fiber.eq a) |}.

  Definition inverse {E G : Groupoid} (F : Functor E G) {x y : E}
    {p : IndexedQuiver.hom G (QuiverMorphism.obj F x) (QuiverMorphism.obj F y)}
    (a : @arrow E G F x y p) : @arrow E G F y x (Groupoid.inverse G p) :=
    {| Fiber.point := Groupoid.inverse E (Fiber.point a);
       Fiber.eq := functor_inverse F _ · ap (Groupoid.inverse G) (Fiber.eq a) |}.
End Lift.
