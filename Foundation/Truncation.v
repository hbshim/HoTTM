From HoTTM.Foundation Require Export SmallImage.

Fixpoint truncated@{u |} (n : trunc_index@{Set}) (A : Type@{u}) : Type@{u} :=
  match n with
  | minus_two => is_contractible A
  | trunc_index_S k => ∏ x y : A, truncated k (x = y)
  end.

(* The contraction lives at j even when the source lives higher. Eliminate
   the source path directly into the equality of its images at j. *)
Local Definition truncated_equiv_base@{i j k | i <= k, j <= k}
  {A : Type@{i}} {B : Type@{j}} (e : Equiv@{i j k} A B)
  (c : is_contractible A) : is_contractible B :=
  (e c.1, λ y ↦
    (@eq_rect@{i j} A (λ x x' _ ↦ @eq@{j} B (e x) (e x'))
       (λ x ↦ refl (e x)) c.1 (Equiv.inverse e y) (c.2 (Equiv.inverse e y)) · Equiv.counit e y)%_eq).

Fixpoint truncated_equiv@{i j k | i <= k, j <= k} (n : trunc_index@{Set}) :
  ∏ {A : Type@{i}} {B : Type@{j}}, Equiv@{i j k} A B → truncated@{i} n A → truncated@{j} n B :=
  match n with
  | minus_two => @truncated_equiv_base@{i j k}
  | trunc_index_S m => λ (A : Type@{i}) (B : Type@{j}) (e : Equiv@{i j k} A B) t (x y : B) ↦
      @truncated_equiv m (@eq@{i} A (Equiv.inverse e x) (Equiv.inverse e y)) (@eq@{j} B x y)
        (equiv_inverse@{j i k} (equiv_ap_equiv@{j i k} (equiv_inverse@{i j k} e) x y))
        (t (Equiv.inverse e x) (Equiv.inverse e y))
  end.

Definition equality_is_contractible_of_prop {A : Type} (h : ∏ x y : A, x = y) :
  truncated (trunc_index_S minus_two) A := λ x y ↦
  let c := @equality_in_contractible_type (Build_ContractibleType A x (h x)) x y in (ContractibleType.center c, ContractibleType.contraction c).

Definition truncated_forall (n : trunc_index@{Set}) {A : Type} {B : A → Type} :
  (∏ x, truncated n (B x)) → truncated n (∏ x, B x).
Proof.
  revert A B. elim n using trunc_index_rect.
  - intros A B h. refine '(funext_weak (B := λ x ↦
      {| ContractibleType.carrier := B x; ContractibleType.center := (h x).1; ContractibleType.contraction := (h x).2 |})).
  - intros k ih A B h f g.
    apply (truncated_equiv k (funext_equiv f g)).
    exact (ih A (λ x ↦ f x = g x) (λ x ↦ h x (f x) (g x))).
Defined.

Definition truncated_lift {A} {P : A → Type} {n : trunc_index@{Set}}
  {a0 a1} {p : a0 = a1} {b0 : P a0} {b1 : P a1}
  (h : truncated (trunc_index_S n) (P a1)) : truncated n (Sig.lift P p b0 b1) :=
  h (transport P p b0) b1.

Definition truncated_square@{u |} (n : trunc_index@{Set}) {A : Type@{u}}
  (h : truncated (trunc_index_S@{Set} (trunc_index_S@{Set} n)) A) {a a0 a1 a2 : A}
  {p : a = a0} {p' : a = a1} {p0 : a0 = a2} {p1 : a1 = a2} : truncated n (EqualitySquare p p' p0 p1) :=
  truncated_equiv n EqualitySquare.of_boundary (h a a2 (p · p0)%_eq (p' · p1)%_eq).

Definition merely@{i j k | i <= j, i < k} (A : Type@{i}) : HProp@{j} :=
  {| HProp.carrier := PropTrunc@{i} A; HProp.witness := @prop_trunc_is_prop@{i k} A |}.

Definition hprop_ext (P Q : HProp) (e : P ↔ Q) : P = Q.
Proof.
  revert e. elim P using HProp.HProp_rect. intros X h.
  elim Q using HProp.HProp_rect. intros Y k e. cbn in e.
  assert (p : X = Y).
  { exact (iff_hprop_eq {| HProp.carrier := X; HProp.witness := h |} {| HProp.carrier := Y; HProp.witness := k |} e). }
  clear e.
  revert h k. elim p. intros Z h k.
  exact (ap (λ w ↦ {| HProp.carrier := Z; HProp.witness := w |}) (HProp.witness (propositionality_prop Z) h k)).
Defined.

Section SetReflection.
  Universe u.
  Context (A : Type@{u}).
  Local Notation Y := (A → HProp@{u}).
  Local Definition class_of (a : A) : Y := λ b ↦ merely (a = b).
  Local Definition code (P Q : Y) : Type@{u} := ∏ b, P b ↔ Q b.
  Local Definition realize (P Q : Y) (e : code P Q) : P = Q :=
    funext_equiv _ _ (λ b ↦ hprop_ext (P b) (Q b) (e b)).
  Local Definition crefl (P : Y) : code P P := λ b ↦ (id (P b), id (P b)).
  Local Definition csym (P Q : Y) (e : code P Q) : code Q P := λ b ↦ ((e b).2,(e b).1).
  Local Definition ctrans (P Q R : Y) (e : code P Q) (d : code Q R) : code P R :=
    λ b ↦ ((d b).1 ∘ (e b).1, (e b).2 ∘ (d b).2).
  Local Definition cprop (P Q : Y) (r s : code P Q) : r = s.
  Proof.
    rewrite <- (funext _ _). intro b.
    apply (Equiv.inverse (sigma_eq_equiv (r b) (s b))).
    refine '(@Sig.pair _ _ (funext_equiv _ _ (λ x ↦ HProp.witness (Q b) _ _)) _).
    rewrite <- (funext _ _). intro y. exact (HProp.witness (P b) _ _).
  Defined.

  Definition SetTrunc : Type@{u} := small_image class_of code realize.
  Definition str : A → SetTrunc := image_point class_of code realize.
  Definition set_trunc_is_set : is_set SetTrunc :=
    image_is_set class_of code realize crefl csym ctrans cprop.
  Local Definition simple_ind := image_rect_prop class_of code realize.
  Definition mere_eq_of_set_trunc_eq (a b : A) (p : str a = str b) : PropTrunc (a = b) :=
    transport (λ z ↦ HProp.carrier (classify class_of code realize z b)) p⁻¹%_eq (ptr (refl b)).
  Local Definition covered@{t +} (z : SetTrunc) : PropTrunc@{t} (∑ a, str a = z) :=
    simple_ind (λ z ↦ PropTrunc@{t} (∑ a, str a = z)) (λ _ ↦ prop_trunc_is_prop)
      (λ a ↦ ptr (@Sig.pair _ (λ t ↦ str t = str a) a (refl _))) z.

  Section Elimination.
    Context (P : SetTrunc → Type) (sets : ∏ z, is_set (P z)) (f : ∏ a, P (str a)).
    Local Definition represents z (v : P z) :=
      ∑ a : A, ∑ p : str a = z, transport P p (f a) = v.
    Local Definition candidate z := ∑ v : P z, PropTrunc (represents z v).
    Local Definition coherent a b (r : str a = str b) : transport P r (f a) = f b.
    Proof.
      refine '(PropTrunc_rec (sets _ _ _) _ (mere_eq_of_set_trunc_eq a b r)).
      intro p.
      revert r. elim p. intros x q.
      exact (ap (λ t ↦ transport P t (f x)) (set_trunc_is_set _ _ q (refl (str x)))).
    Defined.
    Local Definition rep_agree z (u v : P z) (r : represents z u) (s : represents z v) : u = v.
    Proof.
      elim r using Sig.Sig_rect. intros a ra.
      elim ra using Sig.Sig_rect. intros p e.
      elim s using Sig.Sig_rect. intros b sb.
      elim sb using Sig.Sig_rect. intros q d.
      clear r s ra sb.
      revert u v e d. revert b q. revert z p.
      refine '(eq_dom_rect (str a) (λ z p ↦ ∏ b (q : str b = z) (u v : P z),
        transport P p (f a) = u → transport P q (f b) = v → u = v) _).
      intros b q u v e d. exact (e⁻¹ · (coherent b a q)⁻¹ · d)%_eq.
    Defined.
    Local Definition candidate_prop z (s t : candidate z) : s = t.
    Proof.
      apply (Equiv.inverse (sigma_eq_equiv s t)). refine '(@Sig.pair _ _ _ _).
      - refine '(PropTrunc_rec (sets _ _ _) (λ a ↦ PropTrunc_rec (sets _ _ _) (rep_agree z _ _ a) t.2) s.2).
      - apply prop_trunc_is_prop.
    Defined.
    Definition SetTrunc_rect (z : SetTrunc) : P z :=
      (PropTrunc_rec (candidate_prop z)
        (λ w : ∑ a, str a = z ↦
          @Sig.pair _ (λ v ↦ PropTrunc (represents z v)) (transport P w.2 (f w.1))
            (ptr (@Sig.pair _ _ w.1 (@Sig.pair _ _ w.2 (refl _)))))
        (covered z)).1.
    Definition SetTrunc_rect_beta (a : A) : SetTrunc_rect (str a) = f a := refl _.
  End Elimination.
End SetReflection.
Arguments str {A} a.
Arguments set_trunc_is_set {A} x y p q.
Arguments SetTrunc_rect {A} P sets f z.
Definition SetTrunc_rec@{a b t +} {A : Type@{a}} {B : Type@{b}} (h : is_set B) (f : A → B) :
  SetTrunc@{t _ _} A → B :=
  SetTrunc_rect (λ _ ↦ B) (λ _ ↦ h) f.
