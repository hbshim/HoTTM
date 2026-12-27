From HoTTM.Infra Require Export TrocqBridge.
Local Open Scope eq_scope.

Definition change_ends {T : Type} {a b c d : T} (l : a = b) (r : c = d) :
  (b = c) ≃ (a = d).
Proof.
  refine '(quasi_invertible_map_to_equiv (@QuasiInvertibleMap.literal _ _
    {| map := (λ p ↦ l · p · r);
       inverse := (λ t ↦ l⁻¹ · t · r⁻¹);
       unit := _;
       counit := _ |})).
  - intro p. revert a d l r. destruct p as [b]. intros a d l r. destruct l. destruct r. exact (refl _).
  - intro t. revert b c l r. destruct t as [a]. intros b c l r. destruct l. destruct r. exact (refl _).
Defined.
Definition prefix {T : Type} {a b c : T} (l : a=b) : (b=c) ≃ (a=c).
Proof.
  refine '(quasi_invertible_map_to_equiv (@QuasiInvertibleMap.literal _ _
    {| map := (Eq.concat l);
       inverse := (Eq.concat l⁻¹);
       unit := _;
       counit := _ |})).
  - intro q. revert a l. destruct q. intros a l. destruct l. exact (refl _).
  - intro q. revert b l. destruct q. intros b l. destruct l. exact (refl _).
Defined.

Module SquareFiller.
 Section Sides.
 Context (C : Groupoid) {a b c d : C}.
 Local Notation H := (QuiverH.Hom C).
 Definition left (f : H a b) (h : H b d) (k : H c d) :
   is_contractible (∑ g : H a c, Cell.square C f g h k) :=
   contractible_equiv_fiber (quasi_invertible_map_to_equiv (postcomposition C k)) (Category.compose C h f).
 Definition right (f : H a b) (g : H a c) (k : H c d) :
   is_contractible (∑ h : H b d, Cell.square C f g h k) :=
   contractible_fiber (quasi_invertible_map_to_equiv (precomposition C f)) (Category.compose C k g).
 Definition top (g : H a c) (h : H b d) (k : H c d) :
   is_contractible (∑ f : H a b, Cell.square C f g h k) :=
   contractible_fiber (quasi_invertible_map_to_equiv (postcomposition C h)) (Category.compose C k g).
 Definition bottom (f : H a b) (g : H a c) (h : H b d) :
   is_contractible (∑ k : H c d, Cell.square C f g h k) :=
   contractible_equiv_fiber (quasi_invertible_map_to_equiv (precomposition C g)) (Category.compose C h f).
 End Sides.
End SquareFiller.

Module GroupoidHorn.
Section Horn.
  Context (C : Groupoid).
  Local Notation H := (QuiverH.Hom C).
  Definition whisker_before {a b c d e : C} (u : H e a)
    {f : H a b} {g : H a c} {h : H b d} {k : H c d} :
    Cell.square C f g h k ≃ (Category.compose C h (Category.compose C f u)
                          = Category.compose C k (Category.compose C g u)) :=
    equiv_compose (equiv_ap_equiv (quasi_invertible_map_to_equiv (precomposition C u)) _ _)
      (change_ends (Category.assoc C h f u)⁻¹ (Category.assoc C k g u)).

  Context {a b c d e f g h : C}
    {i00 : H a b} {i10 : H c d} {i01 : H e f} {i11 : H g h}
    {j00 : H a c} {j10 : H b d} {j01 : H e g} {j11 : H f h}
    {k00 : H a e} {k10 : H b f} {k01 : H c g} {k11 : H d h}
    (ij0 : Cell.square C i00 j00 j10 i10)
    (ik0 : Cell.square C i00 k00 k10 i01) (ik1 : Cell.square C i10 k01 k11 i11)
    (jk0 : Cell.square C j00 k00 k01 j01) (jk1 : Cell.square C j10 k10 k11 j11).

  Definition fill : is_contractible (∑ ij1 : Cell.square C i01 j01 j11 i11, Cell.cube C ij0 ij1 ik0 ik1 jk0 jk1) :=
    contractible_equiv_fiber
      (equiv_compose (whisker_before k00)
        (prefix (Cell.whisker_before C i00 jk1 · Cell.whisker_after C j11 ik0))) (Cell.via_213 C ij0 ik1 jk0).
End Horn.
End GroupoidHorn.

Module CubeBoundary.
  Definition from_routes {B T R : Type} (b : B ≃ R) (t : T ≃ R) := equiv_compose b (equiv_inverse t).
  Definition compare {B T R : Type} (b : B ≃ R) (t : T ≃ R) (x : B) (y : T) :
    (from_routes b t x = y) ≃ (b x = t y) :=
    equiv_compose (equiv_ap_equiv t _ _) (eq_translation_equiv (Equiv.counit t (b x)) (refl (t y))).

  (** Two cubes identify the transported starting face with the middle face
      and then with the far face. Subdivision compares the two transports. *)
  Definition compose {X Y Z : Type} (first : X → Y) (second : Y → Z) (outer : X → Z)
    {x : X} {y : Y} {z : Z} (law : outer x = second (first x)) (p : first x = y) (q : second y = z) :
    outer x = z := law · ap second p · q.

  Section Fillers.
    Context {X Y : Type} (t : X ≃ Y) {C : X → Y → Type} (cmp : ∏ x y, (t x = y) ≃ C x y).
    Definition fill_far (x : X) : ∑ y : Y, C x y := (t x,cmp x (t x) (refl _)).
    Definition fill_near (y : Y) : ∑ x : X, C x y :=
      (Equiv.inverse t y,cmp (Equiv.inverse t y) y (Equiv.counit t y)).
    Definition near_coordinate (x : X) (y : Y) : ((fill_near y).1 = x) ≃ C x y :=
      equiv_compose (equiv_ap_equiv t (Equiv.inverse t y) x)
        (equiv_compose (eq_translation_equiv (Equiv.counit t y) (refl (t x)))
          (equiv_compose (eq_inversion_equiv y (t x)) (cmp x y))).
  End Fillers.

  Section Boundary.
    Context (C : Groupoid).
    Local Notation H := (QuiverH.Hom C).
    Local Notation mul := (Category.compose C).
    Context {a b c d e f g h : C}
      {i00 : H a b} {i10 : H c d} {i01 : H e f} {i11 : H g h}
      {j00 : H a c} {j10 : H b d} {j01 : H e g} {j11 : H f h}
      {k00 : H a e} {k10 : H b f} {k01 : H c g} {k11 : H d h}
      (ik0 : Cell.square C i00 k00 k10 i01) (ik1 : Cell.square C i10 k01 k11 i11)
      (jk0 : Cell.square C j00 k00 k01 j01) (jk1 : Cell.square C j10 k10 k11 j11).

    Definition suffix {T : Type} {x y z : T} (r : y=z) : (x=y) ≃ (x=z).
    Proof.
      equiv_from_qinv. refine '(@QuasiInvertibleMap.literal _ _
        {| map := (λ p ↦ p · r);
           inverse := (λ q ↦ q · r⁻¹);
           unit := _;
           counit := _ |}).
      - intro p. revert z r. destruct p. intros z r. destruct r. exact (refl _).
      - intro p. revert y r. destruct p. intros y r. destruct r. exact (refl _).
    Defined.

    Definition first_route : Cell.square C i00 j00 j10 i10 ≃
      (mul k11 (mul j10 i00) = mul i11 (mul j01 k00)) :=
      equiv_compose (equiv_ap_equiv (quasi_invertible_map_to_equiv (postcomposition C k11)) _ _)
        (equiv_compose (suffix (Cell.whisker_before C j00 ik1)) (suffix (Cell.whisker_after C i11 jk0))).
    Definition last_route : Cell.square C i01 j01 j11 i11 ≃
      (mul k11 (mul j10 i00) = mul i11 (mul j01 k00)) :=
      equiv_compose (GroupoidHorn.whisker_before C k00)
        (prefix (Cell.whisker_before C i00 jk1 · Cell.whisker_after C j11 ik0)).
    Definition along_k : Cell.square C i00 j00 j10 i10 ≃ Cell.square C i01 j01 j11 i11 :=
      from_routes first_route last_route.
    Definition cube_k (l : Cell.square C i00 j00 j10 i10) (r : Cell.square C i01 j01 j11 i11) :
      (along_k l = r) ≃ Cell.cube C l r ik0 ik1 jk0 jk1 :=
      compare first_route last_route l r.
  End Boundary.

  Section Pasting.
    Context (C : Groupoid).
    Local Notation H := (QuiverH.Hom C).
    Context {a b c d e f g h w x y z : C}
      {i0 : H a b} {i1 : H c d} {i2 : H e f} {i3 : H g h} {i4 : H w x} {i5 : H y z}
      {j0 : H a c} {j1 : H b d} {j2 : H e g} {j3 : H f h} {j4 : H w y} {j5 : H x z}
      {k0 : H a e} {k1 : H b f} {k2 : H c g} {k3 : H d h}
      {l0 : H e w} {l1 : H f x} {l2 : H g y} {l3 : H h z}
      (p : Cell.square C i0 k0 k1 i2) (q : Cell.square C i1 k2 k3 i3)
      (r : Cell.square C j0 k0 k2 j2) (s : Cell.square C j1 k1 k3 j3)
      (p' : Cell.square C i2 l0 l1 i4) (q' : Cell.square C i3 l2 l3 i5)
      (r' : Cell.square C j2 l0 l2 j4) (s' : Cell.square C j3 l1 l3 j5).
    Local Notation outer := (along_k C (Cell.vertical C p p') (Cell.vertical C q q')
      (Cell.vertical C r r') (Cell.vertical C s s')).
    Local Notation first := (along_k C p q r s).
    Local Notation second := (along_k C p' q' r' s').

    (** The extra cell is the action of pasting the four lateral faces on the
        bottom face. It depends on the two frames and the starting face only. *)
    Definition subdivision_k (bottom : Cell.square C i0 j0 j1 i1) := outer bottom = second (first bottom).

    Definition paste_k {bottom : Cell.square C i0 j0 j1 i1} {mid : Cell.square C i2 j2 j3 i3}
      {top : Cell.square C i4 j4 j5 i5} (law : subdivision_k bottom)
      (left : Cell.cube C bottom mid p q r s) (right : Cell.cube C mid top p' q' r' s') :
      Cell.cube C bottom top (Cell.vertical C p p') (Cell.vertical C q q') (Cell.vertical C r r') (Cell.vertical C s s') :=
      cube_k C _ _ _ _ bottom top
        (compose (Equiv.map first) (Equiv.map second) (Equiv.map outer) law
          (Equiv.inverse (cube_k C p q r s bottom mid) left) (Equiv.inverse (cube_k C p' q' r' s' mid top) right)).
  End Pasting.
  Section Axes.
    Context (C : Groupoid).
    Local Notation H := (QuiverH.Hom C).
    Local Notation mul := (Category.compose C).
    Context {a b c d e f g h : C}
      {i00 : H a b} {i10 : H c d} {i01 : H e f} {i11 : H g h}
      {j00 : H a c} {j10 : H b d} {j01 : H e g} {j11 : H f h}
      {k00 : H a e} {k10 : H b f} {k01 : H c g} {k11 : H d h}.
    Local Notation R := (mul k11 (mul j10 i00) = mul i11 (mul j01 k00)).

    Section FirstAxis.
      Context (ij0 : Cell.square C i00 j00 j10 i10) (ij1 : Cell.square C i01 j01 j11 i11)
        (ik0 : Cell.square C i00 k00 k10 i01) (ik1 : Cell.square C i10 k01 k11 i11).
      Definition near_i : Cell.square C j00 k00 k01 j01 ≃ R :=
        equiv_compose (equiv_ap_equiv (quasi_invertible_map_to_equiv (postcomposition C i11)) _ _)
          (prefix (Cell.whisker_after C k11 ij0 · Cell.whisker_before C j00 ik1)).
      Definition far_i : Cell.square C j10 k10 k11 j11 ≃ R :=
        equiv_compose (GroupoidHorn.whisker_before C i00)
          (equiv_compose (suffix (Cell.whisker_after C j11 ik0))
                         (suffix (Cell.whisker_before C k00 ij1))).
      Definition along_i := from_routes near_i far_i.
      Definition cube_i (x : Cell.square C j00 k00 k01 j01) (y : Cell.square C j10 k10 k11 j11) :
        (along_i x = y) ≃ Cell.cube C ij0 ij1 ik0 ik1 x y := compare near_i far_i x y.
    End FirstAxis.

    Section MiddleAxis.
      Context (ij0 : Cell.square C i00 j00 j10 i10) (ij1 : Cell.square C i01 j01 j11 i11)
        (jk0 : Cell.square C j00 k00 k01 j01) (jk1 : Cell.square C j10 k10 k11 j11).
      Definition near_j : Cell.square C i00 k00 k10 i01 ≃ R :=
        equiv_compose (equiv_ap_equiv (quasi_invertible_map_to_equiv (postcomposition C j11)) _ _)
          (equiv_compose (prefix (Cell.whisker_before C i00 jk1))
                         (suffix (Cell.whisker_before C k00 ij1))).
      Definition far_j : Cell.square C i10 k01 k11 i11 ≃ R :=
        equiv_compose (GroupoidHorn.whisker_before C j00)
          (equiv_compose (prefix (Cell.whisker_after C k11 ij0))
                         (suffix (Cell.whisker_after C i11 jk0))).
      Definition along_j := from_routes near_j far_j.
      Definition cube_j (x : Cell.square C i00 k00 k10 i01) (y : Cell.square C i10 k01 k11 i11) :
        (along_j x = y) ≃ Cell.cube C ij0 ij1 x y jk0 jk1 :=
        equiv_compose (compare near_j far_j x y) (eq_inversion_equiv _ _).
    End MiddleAxis.
  End Axes.
  Section Pasting_i.
    Context (C : Groupoid).
    Local Notation H := (QuiverH.Hom C).
    Context {a b c d e f g h w x y z : C}
      {u0 : H a b} {u1 : H c d} {u2 : H e f} {u3 : H g h} {u4 : H w x} {u5 : H y z}
      {v0 : H a c} {v1 : H b d} {v2 : H e g} {v3 : H f h} {v4 : H w y} {v5 : H x z}
      {m0 : H a e} {m1 : H b f} {m2 : H c g} {m3 : H d h}
      {n0 : H e w} {n1 : H f x} {n2 : H g y} {n3 : H h z}
      (p : Cell.square C m0 u0 u2 m1) (q : Cell.square C m2 u1 u3 m3)
      (r : Cell.square C m0 v0 v2 m2) (s : Cell.square C m1 v1 v3 m3)
      (p' : Cell.square C n0 u2 u4 n1) (q' : Cell.square C n2 u3 u5 n3)
      (r' : Cell.square C n0 v2 v4 n2) (s' : Cell.square C n1 v3 v5 n3).
    Local Notation first := (along_i C p q r s).
    Local Notation second := (along_i C p' q' r' s').
    Local Notation outer := (along_i C (Cell.horizontal C p p') (Cell.horizontal C q q') (Cell.horizontal C r r') (Cell.horizontal C s s')).
    Definition subdivision_i (bottom : Cell.square C u0 v0 v1 u1) := outer bottom = second (first bottom).
    Definition paste_i {bottom : Cell.square C u0 v0 v1 u1} {mid : Cell.square C u2 v2 v3 u3}
      {top : Cell.square C u4 v4 v5 u5} (law : subdivision_i bottom)
      (one : Cell.cube C p q r s bottom mid) (two : Cell.cube C p' q' r' s' mid top) :
      Cell.cube C (Cell.horizontal C p p') (Cell.horizontal C q q') (Cell.horizontal C r r') (Cell.horizontal C s s') bottom top :=
      cube_i C (Cell.horizontal C p p') (Cell.horizontal C q q') (Cell.horizontal C r r') (Cell.horizontal C s s') bottom top
        (compose (Equiv.map first) (Equiv.map second) (Equiv.map outer) law
          (Equiv.inverse (cube_i C p q r s bottom mid) one) (Equiv.inverse (cube_i C p' q' r' s' mid top) two)).
  End Pasting_i.

  Section Pasting_j.
    Context (C : Groupoid).
    Local Notation H := (QuiverH.Hom C).
    Context {a b c d e f g h w x y z : C}
      {u0 : H a b} {u1 : H c d} {u2 : H e f} {u3 : H g h} {u4 : H w x} {u5 : H y z}
      {v0 : H a c} {v1 : H b d} {v2 : H e g} {v3 : H f h} {v4 : H w y} {v5 : H x z}
      {m0 : H a e} {m1 : H b f} {m2 : H c g} {m3 : H d h}
      {n0 : H e w} {n1 : H f x} {n2 : H g y} {n3 : H h z}
      (p : Cell.square C u0 m0 m1 u2) (q : Cell.square C u1 m2 m3 u3)
      (r : Cell.square C m0 v0 v2 m2) (s : Cell.square C m1 v1 v3 m3)
      (p' : Cell.square C u2 n0 n1 u4) (q' : Cell.square C u3 n2 n3 u5)
      (r' : Cell.square C n0 v2 v4 n2) (s' : Cell.square C n1 v3 v5 n3).
    Local Notation first := (along_j C p q r s).
    Local Notation second := (along_j C p' q' r' s').
    Local Notation outer := (along_j C (Cell.vertical C p p') (Cell.vertical C q q') (Cell.horizontal C r r') (Cell.horizontal C s s')).
    Definition subdivision_j (bottom : Cell.square C u0 v0 v1 u1) := outer bottom = second (first bottom).
    Definition paste_j {bottom : Cell.square C u0 v0 v1 u1} {mid : Cell.square C u2 v2 v3 u3}
      {top : Cell.square C u4 v4 v5 u5} (law : subdivision_j bottom)
      (one : Cell.cube C p q bottom mid r s) (two : Cell.cube C p' q' mid top r' s') :
      Cell.cube C (Cell.vertical C p p') (Cell.vertical C q q') bottom top (Cell.horizontal C r r') (Cell.horizontal C s s') :=
      cube_j C (Cell.vertical C p p') (Cell.vertical C q q') (Cell.horizontal C r r') (Cell.horizontal C s s') bottom top
        (compose (Equiv.map first) (Equiv.map second) (Equiv.map outer) law
          (Equiv.inverse (cube_j C p q r s bottom mid) one) (Equiv.inverse (cube_j C p' q' r' s' mid top) two)).
  End Pasting_j.
End CubeBoundary.
