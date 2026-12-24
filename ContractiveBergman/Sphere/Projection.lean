/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.OneVar
public import TauCeti.MeasureTheory.Constructions.HaarToSphere

/-!
# Lemma 7: the projection of the sphere measure to the disc
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

namespace Projection

variable {m : ℕ} {h : ℂ → ℝ≥0∞}

/-- The indicator of `(-∞, 1)`. -/
noncomputable def chi (t : ℝ) : ℝ≥0∞ := (Iio 1).indicator 1 t

theorem measurable_chi : Measurable chi := measurable_one.indicator measurableSet_Iio

/-- The two first coordinates as a complex number. -/
noncomputable def proj (x : EuclideanSpace ℝ (Fin (m + 2))) : ℂ :=
  (x 0 : ℝ) + (x 1 : ℝ) * Complex.I

theorem measurable_proj : Measurable (proj (m := m)) := by
  unfold proj
  fun_prop

/-- Polar coordinates in `ℝ^N`: the integral over the sphere as an integral over the space. -/
theorem lintegral_toSphere_eq (hh : Measurable h) :
    ∫⁻ x : EuclideanSpace ℝ (Fin (m + 2)), h (‖x‖⁻¹ • proj x) * chi (‖x‖ ^ 2) =
      (∫⁻ θ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, h (proj θ.val)
          ∂(volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m + 1)) * chi (r ^ 2) := by
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin (m + 2)) ↦
      h (‖x‖⁻¹ • proj x) * chi (‖x‖ ^ 2) :=
    (hh.comp (measurable_norm.inv.smul measurable_proj)).mul
      (measurable_chi.comp (measurable_norm.pow_const 2))
  have hr : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (m + 1)) * chi (r ^ 2) :=
    (measurable_id.pow_const _).ennreal_ofReal.mul
      (measurable_chi.comp (measurable_id.pow_const 2))
  rw [TauCeti.lintegral_eq_lintegral_toSphere_lintegral_Ioi hm,
    ← lintegral_mul_const _ (by exact hh.comp (measurable_proj.comp measurable_subtypeVal))]
  refine lintegral_congr fun θ ↦ ?_
  rw [← lintegral_const_mul _ hr]
  refine setLIntegral_congr_fun measurableSet_Ioi fun r hr0 ↦ ?_
  have hθ : ‖θ.val‖ = 1 := norm_eq_of_mem_sphere θ
  have hn : ‖r • θ.val‖ = r := by
    rw [norm_smul, hθ, mul_one, Real.norm_of_nonneg (le_of_lt hr0)]
  have hp : proj (r • θ.val) = r • proj θ.val := by
    simp only [proj, PiLp.smul_apply, smul_eq_mul, Complex.real_smul]
    push_cast
    ring
  have hr' : r ≠ 0 := ne_of_gt hr0
  simp only [finrank_euclideanSpace_fin, hn, hp, inv_smul_smul₀ hr',
    show m + 2 - 1 = m + 1 by omega]
  ring

/-- Polar coordinates in `ℂ`. -/
theorem lintegral_polar (F : ℂ → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ w, F w = ∫⁻ θ in Ioo (-Real.pi) Real.pi, ∫⁻ r in Ioi (0 : ℝ),
      ENNReal.ofReal r * F (r * Complex.exp (θ * Complex.I)) := by
  rw [← Complex.lintegral_comp_polarCoord_symm, polarCoord_target,
    Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod_symm]
  · refine lintegral_congr fun θ ↦ lintegral_congr fun r ↦ ?_
    rw [Complex.polarCoord_symm_apply, Complex.exp_mul_I, smul_eq_mul]
    push_cast
    rfl
  · refine Measurable.aemeasurable ?_
    refine (measurable_fst.ennreal_ofReal).smul (hF.comp ?_)
    have : Measurable fun p : ℝ × ℝ ↦ Complex.polarCoord.symm p := by
      simp only [Complex.polarCoord_symm_apply]
      fun_prop
    exact this

/-- The normalized measure of the circle as an integral over the angle. -/
theorem lintegral_circleMeasure (hh : Measurable h) :
    ∫⁻ w, h w ∂circleMeasure = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioo (-Real.pi) Real.pi, h (Complex.exp (θ * Complex.I)) := by
  have hc : Measurable fun θ : UnitAddCircle ↦ (AddCircle.toCircle θ : ℂ) :=
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable
  have hvol : (AddCircle.haarAddCircle (T := 1)) = (volume : Measure UnitAddCircle) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  rw [circleMeasure, lintegral_map hh hc, hvol,
    ← AddCircle.lintegral_preimage 1 (-(1 / 2)), show -(1 / 2 : ℝ) + 1 = 1 / 2 by norm_num,
    ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  have himg : (fun t : ℝ ↦ 2 * Real.pi * t) '' Ioo (-(1 / 2)) (1 / 2) =
      Ioo (-Real.pi) Real.pi := by
    rw [image_mul_left_Ioo (by positivity)]
    congr 1 <;> ring
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (-(1 / 2) : ℝ) (1 / 2))
    measurableSet_Ioo (f := fun t : ℝ ↦ 2 * Real.pi * t) (f' := fun _ ↦ 2 * Real.pi)
    (fun t _ ↦ by simpa using ((hasDerivAt_id t).const_mul (2 * Real.pi)).hasDerivWithinAt)
    ((mul_right_injective₀ (by positivity)).injOn) (fun θ ↦ h (Complex.exp (θ * Complex.I)))
  rw [himg] at hcv
  rw [hcv, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    abs_of_pos (by positivity),
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne' ENNReal.ofReal_ne_top,
    one_mul]
  refine lintegral_congr fun t ↦ ?_
  rw [AddCircle.toCircle_apply_mk, Circle.coe_exp]
  congr 3
  push_cast
  ring

/-- The substitution `r = s ρ / √(1 - ρ²)`. -/
theorem lintegral_Ioi_subst {s : ℝ} (hs : 0 < s) (F : ℝ → ℝ≥0∞) :
    ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * F r =
      ∫⁻ ρ in Ioo (0 : ℝ) 1, ENNReal.ofReal ρ *
        (ENNReal.ofReal (s ^ 2 * ((1 - ρ ^ 2) ^ 2)⁻¹) * F (s * ρ / √(1 - ρ ^ 2))) := by
  set φ : ℝ → ℝ := fun ρ ↦ s * ρ / √(1 - ρ ^ 2) with hφ
  have hpos : ∀ ρ ∈ Ioo (0 : ℝ) 1, 0 < 1 - ρ ^ 2 := fun ρ hρ ↦ by
    nlinarith [hρ.1, hρ.2]
  have hd : ∀ ρ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt φ (s / (√(1 - ρ ^ 2) * (1 - ρ ^ 2))) ρ := fun ρ hρ ↦ by
    have h1 := hpos ρ hρ
    have h2 : (0 : ℝ) < √(1 - ρ ^ 2) := Real.sqrt_pos.2 h1
    have h3 : HasDerivAt (fun t : ℝ ↦ √(1 - t ^ 2)) (-(2 * ρ) / (2 * √(1 - ρ ^ 2))) ρ := by
      have := ((hasDerivAt_pow 2 ρ).const_sub 1).sqrt h1.ne'
      simpa using this
    refine (((hasDerivAt_id ρ).const_mul s).div h3 h2.ne').congr_deriv ?_
    have h4 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
    rw [id, mul_one]
    field_simp
    rw [h4]
    ring
  have hmono : StrictMonoOn φ (Ioo 0 1) := by
    intro a ha b hb hab
    have h1 := Real.sqrt_pos.2 (hpos a ha)
    have h2 := Real.sqrt_pos.2 (hpos b hb)
    have h3 : √(1 - b ^ 2) ≤ √(1 - a ^ 2) := Real.sqrt_le_sqrt (by nlinarith [ha.1])
    simp only [hφ]
    rw [div_lt_div_iff₀ h1 h2]
    calc s * a * √(1 - b ^ 2) ≤ s * a * √(1 - a ^ 2) := by
          have := ha.1
          gcongr
      _ < s * b * √(1 - a ^ 2) := by gcongr
  have himg : φ '' Ioo 0 1 = Ioi 0 := by
    refine subset_antisymm ?_ fun r hr ↦ ?_
    · rintro _ ⟨ρ, hρ, rfl⟩
      exact div_pos (mul_pos hs hρ.1) (Real.sqrt_pos.2 (hpos ρ hρ))
    · have hr0 : 0 < r := hr
      set q := √(r ^ 2 + s ^ 2) with hq
      have hq0 : 0 < q := Real.sqrt_pos.2 (by positivity)
      have hq2 : q ^ 2 = r ^ 2 + s ^ 2 := Real.sq_sqrt (by positivity)
      have hrq : r < q := by
        rw [hq]
        exact Real.lt_sqrt_of_sq_lt (by nlinarith)
      refine ⟨r / q, ⟨div_pos hr0 hq0, (div_lt_one hq0).2 hrq⟩, ?_⟩
      have h1 : 1 - (r / q) ^ 2 = (s / q) ^ 2 := by
        rw [div_pow, div_pow]
        field_simp
        linear_combination hq2
      simp only [hφ]
      rw [h1, Real.sqrt_sq (div_pos hs hq0).le]
      field_simp
  have hcv := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioo (0 : ℝ) 1) measurableSet_Ioo
    (f := φ) (f' := fun ρ ↦ s / (√(1 - ρ ^ 2) * (1 - ρ ^ 2)))
    (fun ρ hρ ↦ (hd ρ hρ).hasDerivWithinAt) hmono.injOn (fun r ↦ ENNReal.ofReal r * F r)
  rw [himg] at hcv
  rw [hcv]
  refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
  have h1 := hpos ρ hρ
  have h3 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  have h4 : (0 : ℝ) < s / (√(1 - ρ ^ 2) * (1 - ρ ^ 2)) := by positivity
  simp only [hφ]
  rw [abs_of_pos h4, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul h4.le,
    ← ENNReal.ofReal_mul hρ.1.le]
  congr 2
  field_simp
  rw [h3]

/-- The substitution `w = s u / √(1 - |u|²)` of the disc onto the plane. -/
theorem lintegral_plane_eq_disc {s : ℝ} (hs : 0 < s) (hh : Measurable h) :
    ∫⁻ w : ℂ, h ((√(‖w‖ ^ 2 + s ^ 2))⁻¹ • w) * chi (‖w‖ ^ 2 + s ^ 2) =
      ∫⁻ u in ball (0 : ℂ) 1, h u *
        (ENNReal.ofReal (s ^ 2 * ((1 - ‖u‖ ^ 2) ^ 2)⁻¹) * chi (s ^ 2 / (1 - ‖u‖ ^ 2))) := by
  set G : ℂ → ℝ≥0∞ := fun u ↦ h u *
    (ENNReal.ofReal (s ^ 2 * ((1 - ‖u‖ ^ 2) ^ 2)⁻¹) * chi (s ^ 2 / (1 - ‖u‖ ^ 2))) with hG
  have hGm : Measurable G := by
    refine hh.mul (Measurable.mul ?_ (measurable_chi.comp ?_))
    · exact (by fun_prop : Measurable fun u : ℂ ↦ s ^ 2 * ((1 - ‖u‖ ^ 2) ^ 2)⁻¹).ennreal_ofReal
    · fun_prop
  have hF : Measurable fun w : ℂ ↦ h ((√(‖w‖ ^ 2 + s ^ 2))⁻¹ • w) * chi (‖w‖ ^ 2 + s ^ 2) :=
    (hh.comp (by fun_prop)).mul (measurable_chi.comp (by fun_prop))
  rw [← lintegral_indicator measurableSet_ball, lintegral_polar _ hF,
    lintegral_polar _ (hGm.indicator measurableSet_ball)]
  refine lintegral_congr fun θ ↦ ?_
  have hn : ∀ r : ℝ, 0 ≤ r → ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := fun r hr ↦ by
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr]
  have hR : ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r *
        (ball (0 : ℂ) 1).indicator G (r * Complex.exp (θ * Complex.I)) =
      ∫⁻ r in Ioo (0 : ℝ) 1, ENNReal.ofReal r * G (r * Complex.exp (θ * Complex.I)) := by
    rw [← Ioi_inter_Iio, inter_comm, ← setLIntegral_indicator measurableSet_Iio]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : (0 : ℝ) ≤ r := le_of_lt hr
    by_cases h1 : r < 1
    · rw [indicator_of_mem (show r ∈ Iio (1 : ℝ) from h1), indicator_of_mem]
      rwa [mem_ball_zero_iff, hn r hr0]
    · rw [indicator_of_notMem (show r ∉ Iio (1 : ℝ) from h1), indicator_of_notMem, mul_zero]
      rwa [mem_ball_zero_iff, hn r hr0]
  rw [hR, lintegral_Ioi_subst hs]
  refine setLIntegral_congr_fun measurableSet_Ioo fun ρ hρ ↦ ?_
  have h1 : 0 < 1 - ρ ^ 2 := by nlinarith [hρ.1, hρ.2]
  have h2 : (0 : ℝ) < √(1 - ρ ^ 2) := Real.sqrt_pos.2 h1
  have h3 : √(1 - ρ ^ 2) ^ 2 = 1 - ρ ^ 2 := Real.sq_sqrt h1.le
  set r := s * ρ / √(1 - ρ ^ 2) with hr
  have hr0 : 0 ≤ r := div_nonneg (mul_nonneg hs.le hρ.1.le) h2.le
  have hsum : r ^ 2 + s ^ 2 = s ^ 2 / (1 - ρ ^ 2) := by
    rw [hr, div_pow, mul_pow, h3]
    field_simp
    ring
  have hsq : √(r ^ 2 + s ^ 2) = s / √(1 - ρ ^ 2) := by
    rw [hsum, Real.sqrt_div' _ h1.le, Real.sqrt_sq hs.le]
  have hu : (√(r ^ 2 + s ^ 2))⁻¹ • ((r : ℂ) * Complex.exp (θ * Complex.I)) =
      (ρ : ℂ) * Complex.exp (θ * Complex.I) := by
    rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul]
    congr 2
    rw [hsq, hr]
    field_simp
  simp only [hG, hn ρ hρ.1.le, hn r hr0]
  rw [hu, hsum]
  ring

/-- The splitting `ℝ^(m+2) = ℂ × ℝ^m`. -/
theorem lintegral_split (F : ℂ × EuclideanSpace ℝ (Fin m) → ℝ≥0∞) (hF : Measurable F) :
    ∫⁻ x : EuclideanSpace ℝ (Fin (m + 2)),
        F (proj x, WithLp.toLp 2 fun i ↦ x i.succ.succ) =
      ∫⁻ z, F z := by
  have h1 := PiLp.volume_preserving_ofLp (Fin (m + 2))
  have h2 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 2) ↦ ℝ) 0
  have h3 := volume_preserving_piFinSuccAbove (fun _ : Fin (m + 1) ↦ ℝ) 0
  have h4 := (MeasurePreserving.id (volume : Measure ℝ)).prod h3
  have h5 := (volume_preserving_prodAssoc (α₁ := ℝ) (β₁ := ℝ) (γ₁ := Fin m → ℝ)).symm
    MeasurableEquiv.prodAssoc
  have h6 := (Complex.volume_preserving_equiv_real_prod.symm
    Complex.measurableEquivRealProd).prod (PiLp.volume_preserving_toLp (Fin m))
  have h := h6.comp (h5.comp (h4.comp (h2.comp h1)))
  refine Eq.trans ?_ (h.lintegral_comp hF)
  refine lintegral_congr fun x ↦ congrArg F ?_
  refine Prod.ext ?_ ?_
  · apply Complex.ext <;> simp [proj, Fin.tail, Complex.measurableEquivRealProd,
      MeasurableEquiv.prodAssoc]
  · ext i
    simp [Fin.tail, MeasurableEquiv.prodAssoc]

theorem norm_sq_split (x : EuclideanSpace ℝ (Fin (m + 2))) :
    ‖x‖ ^ 2 = ‖proj x‖ ^ 2 + ‖(WithLp.toLp 2 fun i ↦ x i.succ.succ :
      EuclideanSpace ℝ (Fin m))‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, Complex.sq_norm,
    proj, Complex.normSq_add_mul_I]
  simp only [Fin.sum_univ_succ, add_assoc]
  rfl

/-- The dilation which computes the integral in the last `m` variables. -/
theorem lintegral_dilation {c : ℝ} (hc : 0 < c) :
    ∫⁻ y : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (‖y‖ ^ 2) * chi (‖y‖ ^ 2 / c ^ 2) =
      ENNReal.ofReal (c ^ (m + 2)) *
        ∫⁻ v : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (‖v‖ ^ 2) * chi (‖v‖ ^ 2) := by
  set g : EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun y ↦
    ENNReal.ofReal (‖y‖ ^ 2) * chi (‖y‖ ^ 2 / c ^ 2) with hg
  have hgm : Measurable g :=
    (measurable_norm.pow_const 2).ennreal_ofReal.mul
      (measurable_chi.comp ((measurable_norm.pow_const 2).div_const _))
  have h1 : ∫⁻ v, g (c • v) = ENNReal.ofReal ((c ^ m)⁻¹) * ∫⁻ y, g y := by
    rw [← lintegral_map hgm (measurable_const_smul c),
      Measure.map_addHaar_smul volume hc.ne', lintegral_smul_measure,
      finrank_euclideanSpace_fin, abs_of_pos (by positivity), smul_eq_mul]
  have h2 : ∫⁻ y, g y = ENNReal.ofReal (c ^ m) * ∫⁻ v, g (c • v) := by
    rw [h1, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      mul_inv_cancel₀ (pow_ne_zero _ hc.ne'), ENNReal.ofReal_one, one_mul]
  have h3 : ∀ v : EuclideanSpace ℝ (Fin m),
      g (c • v) = ENNReal.ofReal (c ^ 2) * (ENNReal.ofReal (‖v‖ ^ 2) * chi (‖v‖ ^ 2)) := by
    intro v
    simp only [hg]
    rw [norm_smul, Real.norm_of_nonneg hc.le, mul_pow,
      mul_div_cancel_left₀ _ (pow_ne_zero 2 hc.ne'), ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [h2, lintegral_congr h3, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), pow_add]

/-- Lemma 7 for `m ≥ 1`, for the Lebesgue measure of `ℝ^(m+2)`. -/
theorem lintegral_space_eq (hm : 0 < m) (hh : Measurable h) :
    ∫⁻ x : EuclideanSpace ℝ (Fin (m + 2)), h (‖x‖⁻¹ • proj x) * chi (‖x‖ ^ 2) =
      (∫⁻ u in ball (0 : ℂ) 1, h u * ENNReal.ofReal ((1 - ‖u‖ ^ 2) ^ ((m : ℝ) / 2 - 1))) *
        ∫⁻ v : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (‖v‖ ^ 2) * chi (‖v‖ ^ 2) := by
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  set F : ℂ × EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun z ↦
    h ((√(‖z.1‖ ^ 2 + ‖z.2‖ ^ 2))⁻¹ • z.1) * chi (‖z.1‖ ^ 2 + ‖z.2‖ ^ 2) with hF
  have hFm : Measurable F :=
    (hh.comp (by fun_prop)).mul (measurable_chi.comp (by fun_prop))
  set G : ℂ → EuclideanSpace ℝ (Fin m) → ℝ≥0∞ := fun u y ↦ h u *
    (ENNReal.ofReal (‖y‖ ^ 2 * ((1 - ‖u‖ ^ 2) ^ 2)⁻¹) * chi (‖y‖ ^ 2 / (1 - ‖u‖ ^ 2))) with hG
  have hGm : Measurable (Function.uncurry G) := by
    refine (hh.comp measurable_fst).mul (Measurable.mul ?_ (measurable_chi.comp ?_))
    · exact (by fun_prop : Measurable fun z : ℂ × EuclideanSpace ℝ (Fin m) ↦
        ‖z.2‖ ^ 2 * ((1 - ‖z.1‖ ^ 2) ^ 2)⁻¹).ennreal_ofReal
    · fun_prop
  have h1 : ∫⁻ x : EuclideanSpace ℝ (Fin (m + 2)), h (‖x‖⁻¹ • proj x) * chi (‖x‖ ^ 2) =
      ∫⁻ z, F z := by
    rw [← lintegral_split F hFm]
    refine lintegral_congr fun x ↦ ?_
    simp only [hF, ← norm_sq_split, Real.sqrt_sq (norm_nonneg _)]
  have h2 : ∫⁻ z, F z = ∫⁻ y : EuclideanSpace ℝ (Fin m), ∫⁻ u in ball (0 : ℂ) 1, G u y := by
    rw [Measure.volume_eq_prod, lintegral_prod_symm _ hFm.aemeasurable]
    refine lintegral_congr_ae ?_
    filter_upwards [Measure.ae_ne volume (0 : EuclideanSpace ℝ (Fin m))] with y hy
    exact lintegral_plane_eq_disc (norm_pos_iff.2 hy) hh
  rw [h1, h2, lintegral_lintegral_swap (f := fun y u ↦ G u y)
    (by exact (hGm.comp measurable_swap).aemeasurable),
    ← lintegral_mul_const _ (by exact hh.mul (by fun_prop))]
  refine setLIntegral_congr_fun measurableSet_ball fun u hu ↦ ?_
  have hu' : ‖u‖ < 1 := by simpa using hu
  have h3 : 0 < 1 - ‖u‖ ^ 2 := by nlinarith [norm_nonneg u]
  set c := √(1 - ‖u‖ ^ 2) with hc
  have hc0 : 0 < c := Real.sqrt_pos.2 h3
  have hc2 : c ^ 2 = 1 - ‖u‖ ^ 2 := Real.sq_sqrt h3.le
  have h4 : ∀ y : EuclideanSpace ℝ (Fin m), G u y =
      h u * ENNReal.ofReal (((1 - ‖u‖ ^ 2) ^ 2)⁻¹) *
        (ENNReal.ofReal (‖y‖ ^ 2) * chi (‖y‖ ^ 2 / c ^ 2)) := by
    intro y
    simp only [hG, hc2]
    rw [ENNReal.ofReal_mul (by positivity)]
    ring
  have h5 : c ^ (m + 2) = (1 - ‖u‖ ^ 2) ^ ((m : ℝ) / 2 + 1) := by
    rw [hc, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast h3.le]
    congr 1
    push_cast
    ring
  have h6 : ((1 - ‖u‖ ^ 2) ^ 2)⁻¹ * c ^ (m + 2) = (1 - ‖u‖ ^ 2) ^ ((m : ℝ) / 2 - 1) := by
    rw [h5, show (m : ℝ) / 2 - 1 = (m : ℝ) / 2 + 1 - (2 : ℕ) by push_cast; ring,
      Real.rpow_sub_natCast h3.ne', inv_mul_eq_div]
  rw [lintegral_congr h4, lintegral_const_mul _ (by
      exact (measurable_norm.pow_const 2).ennreal_ofReal.mul
        (measurable_chi.comp ((measurable_norm.pow_const 2).div_const _))),
    lintegral_dilation hc0, ← h6, ENNReal.ofReal_mul (by positivity)]
  ring

/-- Lemma 7 for `m = 0`, for the Lebesgue measure of `ℝ²`. -/
theorem lintegral_space_zero (hh : Measurable h) :
    ∫⁻ x : EuclideanSpace ℝ (Fin 2), h (‖x‖⁻¹ • proj x) * chi (‖x‖ ^ 2) =
      (∫⁻ w, h w ∂circleMeasure) *
        (ENNReal.ofReal (2 * Real.pi) * ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * chi (r ^ 2)) := by
  set F : ℂ → ℝ≥0∞ := fun w ↦ h (‖w‖⁻¹ • w) * chi (‖w‖ ^ 2) with hF
  have hFm : Measurable F :=
    (hh.comp (by fun_prop)).mul (measurable_chi.comp (by fun_prop))
  have h1 : ∫⁻ x : EuclideanSpace ℝ (Fin 2), h (‖x‖⁻¹ • proj x) * chi (‖x‖ ^ 2) =
      ∫⁻ w, F w := by
    have hmp := Complex.orthonormalBasisOneI.repr.symm.measurePreserving
    rw [← hmp.lintegral_comp hFm]
    refine lintegral_congr fun x ↦ ?_
    have hx : Complex.orthonormalBasisOneI.repr.symm x = proj x := by
      rw [← Complex.orthonormalBasisOneI.sum_repr_symm]
      simp [Fin.sum_univ_two, proj]
    have hn : ‖proj x‖ = ‖x‖ := by
      rw [← hx, LinearIsometryEquiv.norm_map]
    simp only [hF, hx, hn]
  have h2 : ∀ θ : ℝ, ∫⁻ r in Ioi (0 : ℝ),
        ENNReal.ofReal r * F (r * Complex.exp (θ * Complex.I)) =
      h (Complex.exp (θ * Complex.I)) *
        ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * chi (r ^ 2) := by
    intro θ
    have hcm : Measurable fun r : ℝ ↦ ENNReal.ofReal r * chi (r ^ 2) :=
      measurable_id.ennreal_ofReal.mul (measurable_chi.comp (measurable_id.pow_const 2))
    rw [← lintegral_const_mul _ hcm]
    refine setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ ?_
    have hr0 : (0 : ℝ) < r := hr
    have hn : ‖(r : ℂ) * Complex.exp (θ * Complex.I)‖ = r := by
      rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_of_nonneg hr0.le]
    have hu : r⁻¹ • ((r : ℂ) * Complex.exp (θ * Complex.I)) = Complex.exp (θ * Complex.I) := by
      rw [← Complex.real_smul, inv_smul_smul₀ hr0.ne']
    simp only [hF, hn, hu]
    ring
  rw [h1, lintegral_polar F hFm, lintegral_congr h2, lintegral_circleMeasure hh,
    lintegral_mul_const _ (by exact hh.comp (by fun_prop))]
  rw [mul_mul_mul_comm, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.2 (by positivity)).ne'
    ENNReal.ofReal_ne_top, one_mul]

/-- **Lemma 7**. -/
theorem map_sphereMeasure (m : ℕ) :
    (sphereMeasure (m + 1)).map (fun x ↦ ((x.val 0 : ℝ) + (x.val 1 : ℝ) * Complex.I : ℂ)) =
      bergmanMeasure ((m + 2) / 2) := by
  have hpm : Measurable fun x : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦ proj x.val :=
    measurable_proj.comp measurable_subtypeVal
  change (sphereMeasure (m + 1)).map (fun x ↦ proj x.val) = _
  set ν := (volume : Measure (EuclideanSpace ℝ (Fin (m + 2)))).toSphere with hν
  have : IsProbabilityMeasure (sphereMeasure (m + 1)) := by
    have : NeZero ν := ⟨Measure.toSphere_ne_zero _⟩
    refine ⟨?_⟩
    rw [sphereMeasure, smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel (Measure.measure_univ_ne_zero.2 this.out) (measure_ne_top _ _)]
  have : IsProbabilityMeasure ((sphereMeasure (m + 1)).map fun x ↦ proj x.val) :=
    (Measure.isProbabilityMeasure_map_iff hpm.aemeasurable).2 this
  have := isProbabilityMeasure_bergmanMeasure ((m + 2) / 2)
  -- it is enough to prove that the two measures are proportional
  suffices ∃ c C : ℝ≥0∞, c ≠ 0 ∧ c ≠ ∞ ∧ ∀ h : ℂ → ℝ≥0∞, Measurable h →
      c * ∫⁻ w, h w ∂(sphereMeasure (m + 1)).map (fun x ↦ proj x.val) =
        C * ∫⁻ w, h w ∂bergmanMeasure ((m + 2) / 2) by
    obtain ⟨c, C, hc0, hct, H⟩ := this
    have hcC : c = C := by simpa using H 1 measurable_one
    refine Measure.ext_of_lintegral _ fun h hh ↦ ?_
    have := H h hh
    rwa [← hcC, ENNReal.mul_right_inj hc0 hct] at this
  set R := ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal (r ^ (m + 1)) * chi (r ^ 2) with hR
  have hRm : Measurable fun r : ℝ ↦ ENNReal.ofReal (r ^ (m + 1)) * chi (r ^ 2) :=
    (measurable_id.pow_const _).ennreal_ofReal.mul
      (measurable_chi.comp (measurable_id.pow_const 2))
  have hchi : ∀ r ∈ Ioo (0 : ℝ) 1, chi (r ^ 2) = 1 := fun r hr ↦ by
    rw [chi, indicator_of_mem (show r ^ 2 ∈ Iio (1 : ℝ) by
      rw [mem_Iio]; nlinarith [hr.1, hr.2])]
    rfl
  have hR0 : R ≠ 0 := by
    refine (lt_of_lt_of_le ?_ (lintegral_mono_set
      (show Ioo (0 : ℝ) 1 ⊆ Ioi 0 from Ioo_subset_Ioi_self))).ne'
    rw [setLIntegral_pos_iff hRm]
    refine lt_of_lt_of_le ?_ (measure_mono (show Ioo (0 : ℝ) 1 ⊆ _ from fun r hr ↦
      ⟨?_, hr⟩))
    · simp
    · rw [Function.mem_support, hchi r hr, mul_one]
      exact (ENNReal.ofReal_pos.2 (pow_pos hr.1 _)).ne'
  have hRt : R ≠ ∞ := by
    have hle : R ≤ ∫⁻ r in Ioi (0 : ℝ), (Iio (1 : ℝ)).indicator 1 r := by
      refine setLIntegral_mono (measurable_one.indicator measurableSet_Iio) fun r hr ↦ ?_
      have hr0 : (0 : ℝ) < r := hr
      by_cases h1 : r < 1
      · rw [indicator_of_mem (show r ∈ Iio (1 : ℝ) from h1), hchi r ⟨hr0, h1⟩, mul_one]
        exact ENNReal.ofReal_le_one.2 (pow_le_one₀ hr0.le h1.le)
      · rw [chi, indicator_of_notMem (show r ^ 2 ∉ Iio (1 : ℝ) by
          rw [mem_Iio]; nlinarith), mul_zero]
        exact zero_le
    refine ne_top_of_le_ne_top ?_ hle
    rw [setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio]
    simp
  have hν0 : ν univ ≠ 0 := by
    have : NeZero ν := ⟨Measure.toSphere_ne_zero _⟩
    exact Measure.measure_univ_ne_zero.2 this.out
  have hνt : ν univ ≠ ∞ := measure_ne_top _ _
  have key : ∀ h : ℂ → ℝ≥0∞, Measurable h →
      ν univ * R * ∫⁻ w, h w ∂(sphereMeasure (m + 1)).map (fun x ↦ proj x.val) =
        ∫⁻ x : EuclideanSpace ℝ (Fin (m + 2)), h (‖x‖⁻¹ • proj x) * chi (‖x‖ ^ 2) := by
    intro h hh
    rw [lintegral_toSphere_eq hh, lintegral_map hh hpm, sphereMeasure, lintegral_smul_measure,
      ← hν, ← hR, smul_eq_mul, mul_mul_mul_comm, ENNReal.mul_inv_cancel hν0 hνt, one_mul,
      mul_comm]
  have hc0 : ν univ * R ≠ 0 := mul_ne_zero hν0 hR0
  have hct : ν univ * R ≠ ∞ := ENNReal.mul_ne_top hνt hRt
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · refine ⟨ν univ * R, ENNReal.ofReal (2 * Real.pi) *
      ∫⁻ r in Ioi (0 : ℝ), ENNReal.ofReal r * chi (r ^ 2), hc0, hct, fun h hh ↦ ?_⟩
    have h1 : bergmanMeasure ((((0 : ℕ) : ℝ) + 2) / 2) = circleMeasure := by
      rw [bergmanMeasure, ite_eq_left (by norm_num)]
    rw [key h hh, h1, lintegral_space_zero hh, mul_comm]
  · have hm' : (0 : ℝ) < m := by exact_mod_cast hm
    set a : ℝ := ((m : ℝ) + 2) / 2 with ha
    set I := ∫⁻ v : EuclideanSpace ℝ (Fin m), ENNReal.ofReal (‖v‖ ^ 2) * chi (‖v‖ ^ 2) with hI
    have hk : (0 : ℝ) < (a - 1) / Real.pi := div_pos (by rw [ha]; linarith) Real.pi_pos
    refine ⟨ν univ * R, I * ENNReal.ofReal (((a - 1) / Real.pi)⁻¹), hc0, hct, fun h hh ↦ ?_⟩
    have h1 : bergmanMeasure a = discMeasure a := by
      rw [bergmanMeasure, ite_eq_right (by rw [ha]; linarith)]
    have h2 : ∫⁻ w, h w ∂discMeasure a = ENNReal.ofReal ((a - 1) / Real.pi) *
        ∫⁻ u in ball (0 : ℂ) 1, h u * ENNReal.ofReal ((1 - ‖u‖ ^ 2) ^ ((m : ℝ) / 2 - 1)) := by
      rw [discMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) hh,
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine lintegral_congr fun u ↦ ?_
      rw [Pi.mul_apply, ENNReal.ofReal_mul hk.le,
        show a - 2 = (m : ℝ) / 2 - 1 by rw [ha]; ring]
      ring
    have hk1 : ENNReal.ofReal (((a - 1) / Real.pi)⁻¹) * ENNReal.ofReal ((a - 1) / Real.pi) =
        1 := by
      rw [← ENNReal.ofReal_mul (inv_nonneg.2 hk.le), inv_mul_cancel₀ hk.ne', ENNReal.ofReal_one]
    rw [key h hh, lintegral_space_eq hm hh, h1, h2, ← hI, mul_assoc,
      ← mul_assoc (ENNReal.ofReal (((a - 1) / Real.pi)⁻¹)), hk1, one_mul, mul_comm]

end Projection

end ContractiveBergman
