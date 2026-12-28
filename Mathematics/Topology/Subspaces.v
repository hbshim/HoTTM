(** * Relative opens, neighborhoods, closure, and pasting *)
From HoTTM.Mathematics.Topology Require Export Maps Neighborhoods.
Local Open Scope subset_scope.

Definition continuous_closure {X Y} {T : Topology X} {S : Topology Y}
  {f : X → Y} (c : continuous T S f) (A : Subset X) :
  closure T A ⊆ preimage f (closure S (direct_image f A)) :=
  λ x h V v s ↦ h (preimage f V) (closed_preimages c V v) ((image_preimage f A V).1 s).

Definition closure_image {X Y} {T : Topology X} {S : Topology Y}
  {f : X → Y} (c : continuous T S f) (A : Subset X) :
  direct_image f (closure T A) ⊆ closure S (direct_image f A) :=
  (image_preimage f _ _).2 (continuous_closure c A).

Definition continuous_of_closure_image {X Y} (T : Topology X) (S : Topology Y) (f : X → Y)
  (h : ∏ A, direct_image f (closure T A) ⊆ closure S (direct_image f A)) : continuous T S f.
Proof.
  apply continuous_of_closed_preimages. intros V v. apply ((closure_fixed T _).2).
  intros x a. apply (closure_least S v ((image_preimage f (preimage f V) V).2 (subset_refl _)) (f x)).
  exact (h _ _ (image_intro f _ x a)).
Defined.

Definition closure_of_closure_image {X Y} {T : Topology X} {S : Topology Y}
  {f : X → Y} (c : continuous T S f) (A : Subset X) :
  closure S (direct_image f (closure T A)) = closure S (direct_image f A) :=
  subset_ext _ _ (λ y w ↦ mem_eq (closure_idempotent S _) y (closure_monotone S (closure_image c A) y w))
    (closure_monotone S (image_monotone f (closure_above T A))).

Definition dense_image {X Y} {T : Topology X} {S : Topology Y}
  {f : X → Y} (c : continuous T S f) {A B : Subset X} (dense : B ⊆ closure T A) :
  direct_image f B ⊆ closure S (direct_image f A) :=
  λ y w ↦ closure_image c A y (image_monotone f dense y w).

Definition continuous_into_subspace {X Y} (T : Topology X) (S : Topology Y) (A : Subset Y)
  (f : X → ∑ y, A y) : continuous T (subspace S A) f ↔ continuous T S (Sig.pr1 ∘ f) :=
  induced_universal T S Sig.pr1 f.

Section Relative.
  Context {X : Type} (T : Topology X) (A : Subset X).
  Let Z := ∑ x, A x.
  Let inc := @Sig.pr1 X (λ x ↦ HProp.carrier (A x)).
  Let S := subspace T A.

  Definition relative_extension (U : Subset Z) : Subset X :=
    λ x ↦ forall_hprop (λ a : A x ↦ U (@Sig.pair _ _ x a)).

  Definition extension_trace (U : Subset Z) : preimage inc (relative_extension U) = U.
  Proof.
    apply subset_ext.
    - intros [x a] m. exact (m a).
    - intros [x a] u b. exact (transport (λ w ↦ HProp.carrier (U (x,w))) (HProp.witness (A x) a b) u).
  Defined.

  Definition relative_open_trace (I : InteriorOn T) (U : Subset Z) :
    is_open S U ↔ PropTrunc (∑ V : Subset X, is_open T V × (preimage inc V = U)).
  Proof.
    refine '(_, _).
    - intro o. pose (V := small_interior I (relative_extension U)). apply ptr.
      refine '(@Sig.pair _ _ V (interior_open I _, _)). apply subset_ext.
      + intros [x a] v. exact (small_interior_below I _ x v a).
      + intros [x a] u. refine '(PropTrunc_rec (HProp.witness (V x)) _ (o (x,a) u)).
        intros [[G g] [b s]]. exact (small_interior_greatest I (A := relative_extension U) g
          (λ y t h ↦ s (y,h) t) x b).
    - intro w. refine '(PropTrunc_rec (HProp.witness (is_open S U)) _ w). intros [V [v p]].
      exact (transport (λ W ↦ HProp.carrier (is_open S W)) p (induced_continuous T inc V v)).
  Defined.

  Definition relative_closed_trace (I : InteriorOn T) (U : Subset Z) :
    closed S U ↔ PropTrunc (∑ V : Subset X, closed T V × (preimage inc V = U)).
  Proof.
    refine '(_, _).
    - intro c. refine '(PropTrunc_rec prop_trunc_is_prop _ ((relative_open_trace I (complement U)).1 c)).
      intros [G [g p]]. apply ptr. refine '(@Sig.pair _ _ (complement G) (closed_complement T g, _)).
      exact (ap complement p · complement_involution U)%_eq.
    - intro w. refine '(PropTrunc_rec (HProp.witness (closed S U)) _ w). intros [V [v p]].
      exact (transport (λ W ↦ HProp.carrier (closed S W)) p (closed_preimages (induced_continuous T inc) V v)).
  Defined.

  Definition relative_neighborhood (z : Z) (U : Subset Z) :
    neighborhood S z U ↔ neighborhood T (inc z) (relative_extension U).
  Proof.
    refine '(_, _).
    - intro n. refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [V [v [a s]]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (v z a)). intros [[G g] [b t]].
      exact (local_intro (U := relative_extension U) g b (λ y h e ↦ s (y,e) (t (y,e) h))).
    - intro n. exact (transport (λ W ↦ HProp.carrier (neighborhood S z W)) (extension_trace U)
        ((continuity_at_points S T inc).1 (induced_continuous T inc) z _ n)).
  Defined.

  Definition relative_closure (U : Subset Z) :
    closure S U = preimage inc (closure T (direct_image inc U)).
  Proof.
    apply subset_ext.
    - exact (continuous_closure (induced_continuous T inc) U).
    - intros z c. apply ((closure_negative S U z).2). intro n.
      apply ((closure_negative T _ (inc z)).1 c).
      refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [V [v [a s]]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ (v z a)). intros [[G g] [b t]].
      refine '(local_intro (U := complement (direct_image inc U)) g b _).
      intros y h e. refine '(PropTrunc_rec (HProp.witness empty_prop) _ e). intro w.
      exact (s (Fiber.point w).1 (t (Fiber.point w).1
        (transport (λ r ↦ HProp.carrier (G r)) (Fiber.eq w)⁻¹%_eq h)) (Fiber.point w).2).
  Defined.

  Definition relative_basis {J} (B : J → Subset X) (base : is_basis T B) :
    is_basis S (λ j ↦ preimage inc (B j)).
  Proof.
    intro U. refine '(_, _).
    - intros o z a. refine '(PropTrunc_rec prop_trunc_is_prop _ (o z a)). intros [[G g] [b s]].
      refine '(PropTrunc_rec prop_trunc_is_prop _ ((base G).1 g (inc z) b)). intros [j [e t]].
      exact (basic_intro (λ j ↦ preimage inc (B j)) j e (λ w h ↦ s w (t (inc w) h))).
    - intro o. apply (open_local S). intros z a.
      refine '(PropTrunc_rec prop_trunc_is_prop _ (o z a)). intros [j [b s]].
      exact (local_intro (induced_continuous T inc _ (basis_member_open base j)) b s).
  Defined.

  Definition relative_local_base {J} (z : Z) (B : J → Subset X)
    (base : ∏ V, neighborhood T (inc z) V ↔ basic_neighborhood B (inc z) V) (U : Subset Z) :
    neighborhood S z U ↔ basic_neighborhood (λ j ↦ preimage inc (B j)) z U.
  Proof.
    refine '(_, _).
    - intro n. refine '(PropTrunc_rec prop_trunc_is_prop _ ((base _).1 ((relative_neighborhood z U).1 n))).
      intros [j [a s]]. exact (basic_intro (λ j ↦ preimage inc (B j)) j a (λ w b ↦
        mem_eq (extension_trace U) w (s (inc w) b))).
    - intro n. apply ((relative_neighborhood z U).2). apply ((base _).2).
      refine '(PropTrunc_rec prop_trunc_is_prop _ n). intros [j [a s]].
      exact (basic_intro B (U := relative_extension U) j a (λ y b h ↦ s (y,h) b)).
  Defined.
  Definition relative_neighborhood_base {J} (z : Z) {B : J → Subset X}
    (b : is_neighborhood_base T (inc z) B) : is_neighborhood_base S z (λ j ↦ preimage inc (B j)) :=
    (b.1, relative_local_base z B b.2).
End Relative.

Definition open_in_open_subspace {X} {T : Topology X} {A U : Subset X} (a : is_open T A)
  (o : is_open (subspace T A) (preimage Sig.pr1 U)) : is_open T (A ∩ U).
Proof.
  apply (open_local T). intros x w.
  refine '(PropTrunc_rec prop_trunc_is_prop _ (o (x,w.1) w.2)). intros [[G g] [b s]].
  exact (local_intro (U := A ∩ U) (open_meet T a g) (w.1,b) (λ y t ↦ (t.1,s (y,t.1) t.2))).
Defined.

Definition cover_join {X} (A B U : Subset X) (cover : ∏ x, (A ∪ B) x) :
  (A ∩ U) ∪ (B ∩ U) = U.
Proof.
  apply subset_ext.
  - intros x w. refine '(PropTrunc_rec (HProp.witness (U x)) _ w). intros [a|b]. exact a.2. exact b.2.
  - intros x u. refine '(PropTrunc_rec prop_trunc_is_prop _ (cover x)). intros [a|b].
    + exact (ptr (Sum.inl (a,u))).
    + exact (ptr (Sum.inr (b,u))).
Defined.

Definition paste_open {X Y} {T : Topology X} {S : Topology Y} (f : X → Y) {A B : Subset X}
  (a : is_open T A) (b : is_open T B) (cover : ∏ x, (A ∪ B) x)
  (c : continuous (subspace T A) S (λ z ↦ f z.1)) (k : continuous (subspace T B) S (λ z ↦ f z.1)) :
  continuous T S f := λ U o ↦ transport (λ V ↦ HProp.carrier (is_open T V)) (cover_join A B _ cover)
    (open_join T (open_in_open_subspace a (c U o)) (open_in_open_subspace b (k U o))).


Definition closed_in_closed_subspace {X} {T : Topology X} {A U : Subset X}
  (a : closed T A) (c : closed (subspace T A) (preimage Sig.pr1 U)) : closed T (A ∩ U).
Proof.
  apply (open_local T). intros x n. elim (lem (A x)) using Sum.Sum_rect.
  - intro t. refine '(PropTrunc_rec prop_trunc_is_prop _ (c (x,t) (λ u ↦ n (t,u)))).
    intros [[G g] [b s]]. exact (local_intro (U := complement (A ∩ U)) g b
      (λ y h w ↦ s (y,w.1) h w.2)).
  - intro m. exact (local_intro (B := is_open T) (V := complement A) (U := complement (A ∩ U)) a m (λ y k w ↦ k w.1)).
Defined.

Definition paste_closed {X Y} {T : Topology X} {S : Topology Y} (f : X → Y)
  {A B : Subset X} (a : closed T A) (b : closed T B) (cover : ∏ x, (A ∪ B) x)
  (c : continuous (subspace T A) S (λ z ↦ f z.1)) (k : continuous (subspace T B) S (λ z ↦ f z.1)) :
  continuous T S f.
Proof.
  apply continuous_of_closed_preimages. intros V v.
  exact (transport (λ W ↦ HProp.carrier (closed T W)) (cover_join A B _ cover)
    (closed_join T (closed_in_closed_subspace a (closed_preimages c V v))
      (closed_in_closed_subspace b (closed_preimages k V v)))).
Defined.

