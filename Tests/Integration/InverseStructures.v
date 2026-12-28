From HoTTM.Foundation Require Import Equivalence.

Check SplitMono_rect.
Check SplitEpi_rect.

Section Fields.
  Context (A B : Type) (f : A → B) (g : B → A) (eta : unit f g) (eps : counit f g).

  Example qim_map_pred_computes :
    QuasiInvertibleMap.map_pred A B f = (∑ k : B → A, unit f k × counit f k) := refl _.
  Example qim_inv_pred_computes :
    QuasiInvertibleMap.inverse_pred A B g = (∑ h : A → B, unit h g × counit h g) := refl _.
  Example qim_unit_pred_computes : QuasiInvertibleMap.unit_pred A B f g eta = counit f g := refl _.
  Example qim_final_completion : QuasiInvertibleMap.pred A B f g eps = unit f g := refl _.

  Example smono_map_pred_computes : SplitMono.map_pred A B f = (∑ k : B → A, unit f k) := refl _.
  Example smono_inv_pred_computes : SplitMono.inverse_pred A B g = (∑ h : A → B, unit h g) := refl _.
  Example smono_final_condition : SplitMono.pred A B f g = unit f g := refl _.
  Example sepi_map_pred_computes : SplitEpi.map_pred A B f = (∑ k : B → A, counit f k) := refl _.
  Example sepi_inv_pred_computes : SplitEpi.inverse_pred A B g = (∑ h : A → B, counit h g) := refl _.
  Example sepi_final_condition : SplitEpi.pred A B f g = counit f g := refl _.

  Example linv_pred_computes : LeftInverse.inverse_pred A B f g = unit f g := refl _.
  Example islinv_pred_computes : LeftInverse.unit_pred A B f g = unit f g := refl _.
  Example rinv_pred_computes : RightInverse.inverse_pred A B f g = counit f g := refl _.
  Example isrinv_pred_computes : RightInverse.counit_pred A B f g = counit f g := refl _.
  Example qinv_pred_computes : QuasiInverse.inverse_pred A B f g = unit f g × counit f g := refl _.
  Example islqinv_pred_computes : QuasiInverse.unit_pred A B f g eta = counit f g := refl _.
  Example isrqinv_pred_computes : QuasiInverse.counit_pred A B f g eps = unit f g := refl _.

  Let q := QuasiInvertibleMap.Build_QuasiInvertibleMap A B f g eta eps.
  Let m := Build_SplitMono A B f g eta.
  Let e := Build_SplitEpi A B f g eps.
  Example qim_map_computes : QuasiInvertibleMap.map q = f := refl _.
  Example qim_inv_computes : QuasiInvertibleMap.inverse q = g := refl _.
  Example qim_unit_computes : QuasiInvertibleMap.unit q = eta := refl _.
  Example qim_counit_computes : QuasiInvertibleMap.counit q = eps := refl _.
  Example smono_map_computes : SplitMono.map m = f := refl _.
  Example smono_inv_computes : SplitMono.inverse m = g := refl _.
  Example smono_unit_computes : SplitMono.unit m = eta := refl _.
  Example sepi_map_computes : SplitEpi.map e = f := refl _.
  Example sepi_inv_computes : SplitEpi.inverse e = g := refl _.
  Example sepi_counit_computes : SplitEpi.counit e = eps := refl _.
  Example quasi_inverse_computes :
    quasi_invertible_map_quasi_inverse q = @Build_QuasiInverse A B f g eta eps := refl _.
  Example sigma_to_flat_computes :
    sigma_to_quasi_invertible_map (f, @Build_QuasiInverse A B f g eta eps) = q := refl _.
  Example flat_to_sigma_computes :
    quasi_invertible_map_to_sigma q = (f, @Build_QuasiInverse A B f g eta eps) := refl _.
  Example left_inverse_computes : split_mono_left_inverse m = @Build_LeftInverse A B f g eta := refl _.
  Example right_inverse_computes : split_epi_right_inverse e = @Build_RightInverse A B f g eps := refl _.
  Example dual_counit_computes (a : A) : SplitEpi.counit (split_mono_to_epi m) a = (eta a)⁻¹%_eq := refl _.
  Example dual_unit_computes (b : B) : SplitMono.unit (split_epi_to_mono e) b = (eps b)⁻¹%_eq := refl _.
End Fields.

Section FixedMapArguments.
  Context {A B : Type} (f : A → B) (g : B → A) (eta : unit f g) (eps : counit f g).
  Let l := Build_LeftInverse A B f g eta.
  Let r := Build_RightInverse A B f g eps.
  Let q := Build_QuasiInverse A B f g eta eps.
  Let b := Build_BiInverse A B f l r.

  Example left_literal : @LeftInverse.literal A B f {| unit := eta; inverse := g |} = l := refl _.
  Example right_literal : @RightInverse.literal A B f {| inverse := g; counit := eps |} = r := refl _.
  Example quasi_literal :
    @QuasiInverse.literal A B f {| unit := eta; counit := eps; inverse := g |} = q := refl _.
  Example bi_literal : @BiInverse.literal A B f {| right := r; left := l |} = b := refl _.
  Example left_condition : LeftInverse.pred f g = LeftInverse.unit_pred A B f g := refl _.
  Example right_condition : RightInverse.pred f g = RightInverse.counit_pred A B f g := refl _.
  Example quasi_condition : QuasiInverse.pred f g eps = QuasiInverse.counit_pred A B f g eps := refl _.
  Example left_completion : BiInverse.left_pred f l = RightInverse f := refl _.
  Example right_completion : BiInverse.pred f r = LeftInverse f := refl _.
  Example left_projection : LeftInverse.unit f (BiInverse.left f b) = eta := refl _.
  Example right_projection : RightInverse.counit f (BiInverse.right f b) = eps := refl _.
  Example quasi_unit : QuasiInverse.unit f q = eta := refl _.
  Example quasi_counit : QuasiInverse.counit f q = eps := refl _.

  Context (u : LeftInverse f) (v : RightInverse f) (w : QuasiInverse f) (y : B).
  Example left_receiver : LeftInverse.inverse f (l:=u) y = u y := refl _.
  Example right_receiver : RightInverse.inverse f (r:=v) y = v y := refl _.
  Example quasi_receiver : QuasiInverse.inverse f (q:=w) y = w y := refl _.
  Example bi_elimination (P : BiInverse f → Type) (d : ∏ i j, P (Build_BiInverse A B f i j)) :
    BiInverse_rect A B f P d b = d l r := refl _.
End FixedMapArguments.

Section CoherenceAndEquivalence.
  Context {A B : Type} (f : A → B) (x : A) (y : B) (p : f x = y).
  Let v := @Fiber.literal A B f y {| eq := p; point := x |}.
  Example fiber_constructor : v = Fiber.Build_Fiber A B f y x p := refl _.
  Example fiber_condition : Fiber.pred f y x = (f x = y) := refl _.
  Example fiber_projection : Fiber.eq v = p := refl _.
  Example fiber_elimination (P : Fiber.Fiber f y → Type)
    (d : ∏ a q, P (Fiber.Build_Fiber A B f y a q)) :
    Fiber.Fiber_rect A B f y P d v = d x p := refl _.

  Context (g : B → A) (eps : (f ∘ g) ∼ id B) (eta : id A ∼ (g ∘ f))
    (c : ∏ a, ap f (eta a) = (eps (f a))⁻¹%_eq).
  Let r := @RightCoherence.literal A B f g eps {| witness := c; unit := eta |}.
  Let h := @HalfAdjointEquivalence.literal A B f
    {| inverse := g; counit := eps; right_coherence := r |}.
  Example coherence_constructor : r = Build_RightCoherence eps eta c := refl _.
  Example coherence_projection : RightCoherence.witness eps r = c := refl _.
  Example adjoint_constructor : h = Build_HalfAdjointEquivalence A B f g eps r := refl _.
  Example adjoint_coercion : h y = g y := refl _.
  Example adjoint_projection : HalfAdjointEquivalence.right_coherence f h = r := refl _.
  Example coherence_elimination (P : @RightCoherence A B f g eps → Type)
    (d : ∏ u w, P (@Build_RightCoherence A B f g eps u w)) :
    @RightCoherence_rect A B f g eps P d r = d eta c := refl _.
  Example adjoint_elimination (P : HalfAdjointEquivalence f → Type)
    (d : ∏ k e t, P (Build_HalfAdjointEquivalence A B f k e t)) :
    HalfAdjointEquivalence_rect A B f P d h = d g eps r := refl _.
  Example adjoint_inverse : HalfAdjointEquivalence.inverse f h = g := refl _.
  Example adjoint_counit : HalfAdjointEquivalence.counit f h = eps := refl _.
  Example right_unit : RightCoherence.unit eps r = eta := refl _.
  Example right_triangle_condition : RightCoherence.pred eps eta = (∏ a, ap f (eta a) = (eps (f a))⁻¹%_eq) := refl _.
  Example right_to_left_counit : LeftCoherence.counit eta (right_to_left_coherence r) = eps := refl _.

  Context (d : ∏ b, ap g (eps b) = (eta (g b))⁻¹%_eq).
  Let l := @LeftCoherence.literal A B f g eta {| witness := d; counit := eps |}.
  Example left_constructor : l = Build_LeftCoherence eta eps d := refl _.
  Example left_witness : LeftCoherence.witness eta l = d := refl _.
  Example left_triangle_condition : LeftCoherence.pred eta eps = (∏ b, ap g (eps b) = (eta (g b))⁻¹%_eq) := refl _.
  Example left_to_right_unit : RightCoherence.unit eps (left_to_right_coherence l) = eta := refl _.
  Example left_elimination (P : @LeftCoherence A B f g eta → Type)
    (k : ∏ e w, P (@Build_LeftCoherence A B f g eta e w)) :
    LeftCoherence_rect eta P k l = k eps d := refl _.

  Let e := @Equiv.literal A B
    {| map := f; inverse := g; unit := eta; counit := eps; right_coherence := c |}.
  Example equiv_constructor : e = Build_Equiv A B f g eta eps c := refl _.
  Example equiv_coercion : e x = f x := refl _.
  Example equiv_inverse : Equiv.inverse e = g := refl _.
  Example equiv_unit : Equiv.unit e = eta := refl _.
  Example equiv_counit : Equiv.counit e = eps := refl _.
  Example equiv_triangle : Equiv.right_coherence e = c := refl _.
  Example equiv_condition : Equiv.pred A B f g eta eps = RightCoherence.pred eps eta := refl _.
  Example equiv_elimination (P : A ≃ B → Type)
    (k : ∏ m n u v w, P (@Build_Equiv A B m n u v w)) :
    Equiv_rect A B P k e = k f g eta eps c := refl _.
End CoherenceAndEquivalence.

Section Conversions.
  Context {A B : Type}.
  Fail Definition sigma_as_qinvmap (s : ∑ f : A → B, QuasiInverse f) : QuasiInvertibleMap A B := s.
  Example sigma_roundtrip (s : ∑ f : A → B, QuasiInverse f) :
    quasi_invertible_map_to_sigma (sigma_to_quasi_invertible_map s) = s := sigma_quasi_invertible_map_roundtrip s.
  Example flat_roundtrip (q : QuasiInvertibleMap A B) :
    sigma_to_quasi_invertible_map (quasi_invertible_map_to_sigma q) = q := quasi_invertible_map_sigma_roundtrip q.
  Example fixed_quasi_inverse (f : A → B) (q : QuasiInverse f) :
    quasi_invertible_map_quasi_inverse (quasi_invertible_map_of_quasi_inverse f q) = q.
  Proof. elim q using QuasiInverse_rect. intros g eta eps. exact (refl _). Defined.
  Example fixed_left_inverse (f : A → B) (l : LeftInverse f) :
    split_mono_left_inverse (split_mono_of_left_inverse f l) = l.
  Proof. elim l using LeftInverse_rect. intros g eta. exact (refl _). Defined.
  Example fixed_right_inverse (f : A → B) (r : RightInverse f) :
    split_epi_right_inverse (split_epi_of_right_inverse f r) = r.
  Proof. elim r using RightInverse_rect. intros g eps. exact (refl _). Defined.

  Example adjointified_forward_computes (q : QuasiInvertibleMap A B) : Equiv.map (quasi_invertible_map_to_equiv q) = QuasiInvertibleMap.map q := refl _.
  Example adjointified_inverse_computes (q : QuasiInvertibleMap A B) : Equiv.inverse (quasi_invertible_map_to_equiv q) = QuasiInvertibleMap.inverse q := refl _.
  Example forgotten_unit_computes (e : A ≃ B) : QuasiInvertibleMap.unit (equiv_to_quasi_invertible_map e) = Equiv.unit e := refl _.
  Example forgotten_counit_computes (e : A ≃ B) : QuasiInvertibleMap.counit (equiv_to_quasi_invertible_map e) = Equiv.counit e := refl _.

  Let dual : SplitMono A B ≃ SplitEpi B A := split_mono_epi_equiv.
  Example dual_forward_computes (m : SplitMono A B) : Equiv.map dual m = split_mono_to_epi m := refl _.
  Example dual_inverse_computes (e : SplitEpi B A) : Equiv.inverse dual e = split_epi_to_mono e := refl _.
  Example dual_mono_roundtrip (m : SplitMono A B) : Equiv.inverse dual (Equiv.map dual m) = m :=
    split_mono_roundtrip m.
  Example dual_epi_roundtrip (e : SplitEpi B A) : Equiv.map dual (Equiv.inverse dual e) = e :=
    split_epi_roundtrip e.
End Conversions.

Example idtoequiv_open@{u h | u < h} {A B : Type@{u}}
  (p : @Equality.eq@{h} Type@{u} A B) :
  idtoequiv@{u u h} p =
  eq_rect@{h u} Type@{u} (fun X Y _ => X ≃ Y) id_equiv A B p := refl _.

Example weak_funext_universes@{i j k c t | i <= k, j <= k, k <= c, k < t}
  {A : Type@{i}} {B : A → ContractibleType@{j}} : is_contractible@{k} (∏ x : A, B x) :=
  @funext_weak@{i j k c t} A B.
