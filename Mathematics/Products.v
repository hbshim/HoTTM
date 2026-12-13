(** * Products, equivalences and decidability *)
(* Mathematical references and adapted proofs: Coq-HoTT, theories/Types/Prod.v.
    Copyright (c) 2012, the HoTT development team. BSD-2-Clause.
    See docs/licenses/Coq-HoTT.txt and docs/licenses/Coq-HoTT-credits.txt. *)
From HoTTM.Mathematics Require Import Decidability.

Definition pair_paths {A B : Type} (u v : A × B) (pq : (u.1 = v.1) × (u.2 = v.2)) : u = v :=
  eqvInv (equiv_sig_eq u v) (pq.1, Sig.lift_const (p:=pq.1) pq.2).

Definition pair_path {A B : Type} {x x' : A} {y y' : B} (p : x=x') (q : y=y') :
  (x,y) = (x',y') :> (A × B) := Sig.path (P:=λ _ ↦ B) p (Sig.lift_const (p:=p) q).

Definition ap_pr1_pair_path {A B} {x x' : A} {y y' : B} (p : x=x') (q : y=y') :
  ap (@Sig.pr1 A (λ _ ↦ B)) (pair_path p q) = p.
Proof.
  revert q.
  destruct p as [x]. intro q.
  destruct q as [y].
  exact (refl _).
Defined.

Definition ap_pr2_pair_path {A B} {x x' : A} {y y' : B} (p : x=x') (q : y=y') :
  ap (@Sig.pr2 A (λ _ ↦ B)) (pair_path p q) = q.
Proof.
  revert q.
  destruct p as [x]. intro q.
  destruct q as [y].
  exact (refl _).
Defined.

Definition pair_path_eta {A B} {s t : A × B} (p : s=t) :
  pair_paths s t (ap Sig.pr1 p,ap (@Sig.pr2 A (λ _ ↦ B)) p) = p.
Proof.
  elim p using eq_rect. clear s t p. intros s. elim s using Sig.Sig_rect. intros a b. exact (refl _).
Defined.

Definition ap_pair_path {A B C} (f : A → B → C) {x x' : A} {y y' : B} (p : x=x') (q : y=y') :
  ap (λ s : A × B ↦ f s.1 s.2) (pair_path p q) = ap_binary f p q.
Proof.
  revert q.
  elim p using eq_rect.
  clear x x' p.
  intros x q.
  elim q using eq_rect.
  clear y y' q.
  intros x0.
  exact (refl _).
Defined.

Definition transport_path_prod_uncurried {A B} (P : A × B → Type) {s t : A × B}
  (pq : (s.1=t.1) × (s.2=t.2)) (d : P s) :
  transport P (sigma_eta t) (transport P (pair_paths s t pq) d) =
  transport (λ x ↦ P (x,t.2)) pq.1 (transport (λ y ↦ P (s.1,y)) pq.2 (transport P (sigma_eta s) d)).
Proof.
  revert s t pq d. intros [a b] [c e] [p q] d. cbn in p, q.
  revert q d.
  elim p using eq_rect.
  clear a c p.
  intros x q d.
  revert d.
  elim q using eq_rect.
  clear b e q.
  intros x0 d.
  exact (refl _).
Defined.

Definition pair_path_equiv {A B : Type} (u v : A × B) : ((u.1=v.1) × (u.2=v.2)) ≃ (u=v) :=
  equiv_compose (sigma_fiber_equiv (λ p : u.1 = v.1 ↦ @lift_const_equiv A B u.1 v.1 p u.2 v.2))
    (equiv_inverse (equiv_sig_eq u v)).

Definition pair_path_concat {A B} {a b c : A} {x y z : B} (p : a=b) (r : b=c) (q : x=y) (s : y=z) :
  pair_path (p · r)%_eq (q · s)%_eq = (pair_path p q · pair_path r s)%_eq.
Proof.
  revert r q s.
  elim p using eq_rect.
  clear a b p.
  intros x0 r q s.
  revert q s.
  elim r using eq_rect.
  clear x0 c r.
  intros x0 q s.
  revert s.
  elim q using eq_rect.
  clear x y q.
  intros x s.
  elim s using eq_rect.
  clear x z s.
  intros x.
  exact (refl _).
Defined.

Definition pair_path_assoc {A B} {a b c d : A} {i j k l : B}
  (p : a=b) (q : b=c) (r : c=d) (s : i=j) (t : j=k) (u : k=l) :
  (pair_path_concat (p · q)%_eq r (s · t)%_eq u · rwhisker (pair_path_concat p q s t) (pair_path r u) ·
    (Eq.assoc (pair_path p s) (pair_path q t) (pair_path r u))⁻¹)%_eq =
  (ap_binary (@pair_path A B a d i l) (Eq.assoc p q r)⁻¹%_eq (Eq.assoc s t u)⁻¹%_eq ·
    pair_path_concat p (q · r)%_eq s (t · u)%_eq · lwhisker (pair_path p s) (pair_path_concat q r t u))%_eq.
Proof.
  revert q r s t u.
  elim p using eq_rect.
  clear a b p.
  intros x q r s t u.
  revert r s t u.
  elim q using eq_rect.
  clear x c q.
  intros x r s t u.
  revert s t u.
  elim r using eq_rect.
  clear x d r.
  intros x s t u.
  revert t u.
  elim s using eq_rect.
  clear i j s.
  intros x0 t u.
  revert u.
  elim t using eq_rect.
  clear x0 k t.
  intros x0 u.
  elim u using eq_rect.
  clear x0 l u.
  intros x0.
  exact (refl _).
Defined.

Definition pair_path_inv {A B} {a b : A} {x y : B} (p : a=b) (q : x=y) :
  pair_path p⁻¹%_eq q⁻¹%_eq = (pair_path p q)⁻¹%_eq.
Proof.
  revert q.
  elim p using eq_rect.
  clear a b p.
  intros x0 q.
  elim q using eq_rect.
  clear x y q.
  intros x.
  exact (refl _).
Defined.

Definition transport_prod {A} {P Q : A → Type} {a b} (p : a=b) (s : P a × Q a) :
  transport (λ t ↦ P t × Q t) p s = (transport P p s.1,transport Q p s.2).
Proof.
  revert s. elim p using eq_rect. clear a b p. intros x s. exact (sigma_eta _).
Defined.

Definition product_map {A B C D} (f : A → C) (g : B → D) (s : A × B) : C × D := (f s.1,g s.2).

Definition ap_product_map {A B C D} (f : A → C) (g : B → D) {a b : A} {c d : B}
  (p : a=b) (q : c=d) : ap (product_map f g) (pair_path p q) = pair_path (ap f p) (ap g q).
Proof.
  revert q.
  elim p using eq_rect.
  clear a b p.
  intros x q.
  elim q using eq_rect.
  clear c d q.
  intros x0.
  exact (refl _).
Defined.

(** The equivalence acts componentwise in both directions. *)
Definition product_map_equiv {A B C D : Type} (e : A ≃ C) (d : B ≃ D) : (A × B) ≃ (C × D).
Proof.
  equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ s ↦ (e s.1, d s.2); QuasiInvertibleMap.inv := λ s ↦ (eqvInv e s.1, eqvInv d s.2);
             QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intro s.
    elim s using Sig.Sig_rect.
    intros x y.
    exact (pair_path (eqvUnit e x) (eqvUnit d y)).
  - intro s.
    elim s using Sig.Sig_rect.
    intros x y.
    exact (pair_path (eqvCounit e x) (eqvCounit d y)).
Defined.

Definition product_map_iff {A B C D} (d : A ↔ C) (e : B ↔ D) :
  (A × B) ↔ (C × D) := (product_map d.1 e.1,product_map d.2 e.2).

Definition prod_swap_equiv (A B : Type) : (A × B) ≃ (B × A).
Proof.
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := λ s : A × B ↦ @Sig.pair B (λ _ ↦ A) s.2 s.1; QuasiInvertibleMap.inv := λ t : B × A ↦ @Sig.pair A (λ _ ↦ B) t.2 t.1;
  QuasiInvertibleMap.unit := sigma_eta; QuasiInvertibleMap.counit := λ s ↦ (sigma_eta s)⁻¹%_eq |}.
Defined.

Definition prod_empty_r (A : Type) : (A × 0) ≃ 0.
Proof.
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := @Sig.pr2 A (λ _ ↦ 0);
  QuasiInvertibleMap.inv := λ z ↦ match z with end; QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [a z]. elim z using Zero_rect.
  - intro z. elim z using Zero_rect.
Defined.

Definition prod_empty_l (A : Type) : (0 × A) ≃ 0 := equiv_compose (prod_swap_equiv _ _) (prod_empty_r A).

Definition prod_unit_r (A : Type) : (A × 1) ≃ A.
Proof.
  equiv_from_qinv. refine '{| QuasiInvertibleMap.map := Sig.pr1; QuasiInvertibleMap.inv := λ a ↦ (a,One.pt);
  QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := λ a ↦ refl a |}. intros [a u]. elim u using One.One_rect. exact (refl _).
Defined.

Definition prod_unit_l (A : Type) : (1 × A) ≃ A := equiv_compose (prod_swap_equiv _ _) (prod_unit_r A).

Fixpoint truncated_product (n : trunc_index@{Set}) : ∏ A B, truncated n A → truncated n B → truncated n (A × B) :=
  match n with
  | minus_two => λ A B (x : contr_pred A) (y : contr_pred B) ↦
    @Sig.pair _ (λ z : A × B ↦ ∏ w, z=w) (x.1,y.1)
      (λ w ↦ (pair_path (x.2 w.1) (y.2 w.2) · (sigma_eta w)⁻¹)%_eq)
  | trunc_index_S m => λ A B h k (u v : A × B) ↦ truncated_equiv m (pair_path_equiv u v)
      (truncated_product m (u.1=v.1) (u.2=v.2) (h _ _) (k _ _))
  end.

Definition decidable_prod {A B} (a : decidable A) (b : decidable B) : decidable (A × B).
Proof.
  elim a using Sum.Sum_rect.
  - intro x. elim b using Sum.Sum_rect.
    + intro y. exact (Sum.inl (x,y)).
    + intro r. exact (Sum.inr (λ s ↦ r s.2)).
  - intro l. exact (Sum.inr (λ s ↦ l s.1)).
Defined.

Definition fiber_product_map {A B C D} (f : A → C) (g : B → D) (y : C × D) :
  Fiber.Fiber (product_map f g) y ≃ (Fiber.Fiber f y.1 × Fiber.Fiber g y.2).
Proof.
  elim y using Sig.Sig_rect. intros c d. equiv_from_qinv.
  refine '{| QuasiInvertibleMap.map := λ s : Fiber.Fiber (product_map f g) (c,d) ↦
    ({| Fiber.pt := (Fiber.pt s).1; Fiber.eq := ap Sig.pr1 (Fiber.eq s) |},
     {| Fiber.pt := (Fiber.pt s).2; Fiber.eq := ap (@Sig.pr2 C (λ _ ↦ D)) (Fiber.eq s) |});
    QuasiInvertibleMap.inv := λ s : Fiber.Fiber f c × Fiber.Fiber g d ↦
      {| Fiber.pt := (Fiber.pt s.1, Fiber.pt s.2); Fiber.eq := pair_path (Fiber.eq s.1) (Fiber.eq s.2) |};
    QuasiInvertibleMap.unit := _; QuasiInvertibleMap.counit := _ |}.
  - intros [[a b] p]. cbn in p. apply (eqvInv (Fiber.equiv_path _ _)).
    refine '(@Sig.pair _ _ (refl _) _). cbn.
    exact (Eq.unit _ · pair_path_eta p)%_eq.
  - intros [[a p] [b q]]. exact (pair_path
      (ap (λ r : f a=c ↦ {| Fiber.pt := a; Fiber.eq := r |} : Fiber.Fiber f c) (ap_pr1_pair_path p q))
      (ap (λ r : g b=d ↦ {| Fiber.pt := b; Fiber.eq := r |} : Fiber.Fiber g d) (ap_pr2_pair_path p q))).
Defined.

Definition truncated_product_map {A B C D} (n : trunc_index@{Set}) (f : A → C) (g : B → D)
  (h : truncated_map n f) (k : truncated_map n g) : truncated_map n (product_map f g) :=
  λ y ↦ truncated_equiv n (equiv_inverse (fiber_product_map f g y)) (truncated_product n _ _ (h y.1) (k y.2)).
