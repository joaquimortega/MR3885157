/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Defs

/-!
# The Cayley change of variables

The conformal map `𝒯(z) = 1/2 + (1 - z)/(1 + z)` carries the disc onto the half-plane
`ℂ_{1/2} = {Re s > 1/2}`, and the measure `m_α` onto the measure of the norm of `A^p_{α,i}(ℂ_{1/2})`
(Section 4 of Bayart, Brevig, Haimi, Ortega-Cerdà and Perfekt, *Contractive inequalities for Bergman
spaces and multiplicative Hankel forms*). The proof is the change of variables formula, with
`|𝒯'(z)|² = 4/|1 + z|⁴`, `Re 𝒯(z) - 1/2 = (1 - |z|²)/|1 + z|²` and `𝒯(z) + 1/2 = 2/(1 + z)`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

private theorem one_add_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) : 1 + z ≠ 0 := by
  intro h
  rw [mem_ball_zero_iff, eq_neg_of_add_eq_zero_right h, norm_neg, norm_one] at hz
  exact lt_irrefl 1 hz

private theorem cayley_add_half {z : ℂ} (hz : 1 + z ≠ 0) : cayley z + 1 / 2 = 2 / (1 + z) := by
  rw [cayley, eq_div_iff hz, add_mul, add_mul, div_mul_cancel₀ _ hz]
  ring

private theorem cayley_re_sub_half (z : ℂ) :
    (cayley z).re - 1 / 2 = (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 := by
  have h : (cayley z).re - 1 / 2 = ((1 - z) / (1 + z)).re := by
    simp [cayley]
  rw [h, Complex.div_re, ← add_div, ← Complex.normSq_eq_norm_sq, Complex.sq_norm]
  congr 1
  simp only [Complex.sub_re, Complex.one_re, Complex.add_re, Complex.sub_im, Complex.one_im,
    Complex.add_im, Complex.normSq_apply]
  ring

private theorem hasDerivAt_cayley {z : ℂ} (hz : 1 + z ≠ 0) :
    HasDerivAt cayley (-2 / (1 + z) ^ 2) z := by
  have h := (((hasDerivAt_id z).const_sub 1).div ((hasDerivAt_id z).const_add 1) hz).const_add
    (1 / 2 : ℂ)
  refine h.congr_deriv ?_
  simp only [id_eq]
  ring

private theorem image_cayley_ball : cayley '' ball (0 : ℂ) 1 = {s | 1 / 2 < s.re} := by
  ext s
  constructor
  · rintro ⟨z, hz, rfl⟩
    have hz0 := one_add_ne_zero_of_mem_ball hz
    have h1 := cayley_re_sub_half z
    have h2 : 0 < (1 - ‖z‖ ^ 2) / ‖1 + z‖ ^ 2 := by
      rw [mem_ball_zero_iff] at hz
      have : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
      exact div_pos (by linarith) (pow_pos (norm_pos_iff.2 hz0) 2)
    rw [mem_ofPred_eq]
    linarith
  · intro hs
    rw [mem_ofPred_eq] at hs
    have hs0 : s + 1 / 2 ≠ 0 := by
      intro h
      have h1 : s.re + 1 / 2 = 0 := by simpa using congrArg Complex.re h
      linarith
    obtain ⟨u, hu⟩ : ∃ u, u = s + 1 / 2 := ⟨_, rfl⟩
    have hs' : s = u - 1 / 2 := by rw [hu, add_sub_cancel_right]
    rw [← hu] at hs0
    refine ⟨(2 - u) / u, ?_, ?_⟩
    · rw [mem_ball_zero_iff, norm_div, div_lt_one (norm_pos_iff.2 hs0)]
      refine lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) ?_
      have hre : u.re = s.re + 1 / 2 := by rw [hu]; simp
      rw [Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
      simp only [Complex.sub_re, Complex.sub_im, Complex.re_ofNat, Complex.im_ofNat]
      nlinarith
    · have h1 : 1 + (2 - u) / u = 2 / u := by
        field_simp
        ring
      have h2 : 1 - (2 - u) / u = (2 * u - 2) / u := by
        field_simp
        ring
      rw [cayley, h1, h2, div_div_div_cancel_right₀ hs0, hs']
      ring

private theorem injOn_cayley : InjOn cayley (ball (0 : ℂ) 1) := by
  intro z hz w hw h
  have h1 : cayley z + 1 / 2 = cayley w + 1 / 2 := by rw [h]
  rw [cayley_add_half (one_add_ne_zero_of_mem_ball hz),
    cayley_add_half (one_add_ne_zero_of_mem_ball hw), div_eq_mul_inv, div_eq_mul_inv] at h1
  exact add_left_cancel (inv_injective (mul_left_cancel₀ two_ne_zero h1))

private theorem measurable_cayley : Measurable cayley := by
  unfold cayley
  fun_prop

/-- The determinant of the multiplication by `c`, as a real linear map of `ℂ`, is `‖c‖²`. -/
private theorem det_restrictScalars_toSpanSingleton (c : ℂ) :
    ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ).det = ‖c‖ ^ 2 := by
  have h : ((ContinuousLinearMap.toSpanSingleton ℂ c).restrictScalars ℝ : ℂ →ₗ[ℝ] ℂ) =
      (LinearMap.toSpanSingleton ℂ ℂ c).restrictScalars ℝ := rfl
  rw [ContinuousLinearMap.det, h, LinearMap.det_restrictScalars, LinearMap.det_ring,
    LinearMap.toSpanSingleton_apply, one_smul, Algebra.norm_complex_apply, Complex.sq_norm]

/-- The formula for the norm of `A^p_{α,i}(ℂ_{1/2})`: the image of `m_α` under the conformal map
`𝒯`. -/
theorem map_cayley_discMeasure (α : ℝ) :
    (discMeasure α).map cayley = halfPlaneMeasure α := by
  ext t ht
  have hpre := measurable_cayley ht
  rw [Measure.map_apply measurable_cayley ht, discMeasure, halfPlaneMeasure,
    withDensity_apply _ hpre, withDensity_apply _ ht, Measure.restrict_restrict hpre,
    Measure.restrict_restrict ht]
  have himg : t ∩ {s | 1 / 2 < s.re} = cayley '' (cayley ⁻¹' t ∩ ball 0 1) := by
    rw [inter_comm (cayley ⁻¹' t), image_inter_preimage, image_cayley_ball, inter_comm]
  have hmeas : MeasurableSet (cayley ⁻¹' t ∩ ball (0 : ℂ) 1) := hpre.inter measurableSet_ball
  rw [himg, lintegral_image_eq_lintegral_abs_det_fderiv_mul volume hmeas
    (fun z hz ↦ ((hasDerivAt_cayley
      (one_add_ne_zero_of_mem_ball hz.2)).hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt)
    (injOn_cayley.mono inter_subset_right)]
  refine setLIntegral_congr_fun hmeas fun z hz ↦ ?_
  have hz0 := one_add_ne_zero_of_mem_ball hz.2
  have hr : 0 < 1 - ‖z‖ ^ 2 := by
    have := mem_ball_zero_iff.1 hz.2
    nlinarith [norm_nonneg z]
  have hn : 0 < ‖1 + z‖ := norm_pos_iff.2 hz0
  rw [det_restrictScalars_toSpanSingleton, abs_of_nonneg (by positivity),
    ← ENNReal.ofReal_mul (by positivity),
    cayley_add_half hz0, cayley_re_sub_half z]
  congr 1
  have e1 : ‖-2 / (1 + z) ^ 2‖ = 2 / ‖1 + z‖ ^ 2 := by
    rw [norm_div, norm_neg, norm_pow, Complex.norm_two]
  have e2 : ‖(2 : ℂ) / (1 + z)‖ = 2 / ‖1 + z‖ := by rw [norm_div, Complex.norm_two]
  rw [e1, e2]
  set N := ‖1 + z‖
  set R := 1 - ‖z‖ ^ 2
  have key : (2 / N ^ 2) ^ 2 * ((R / N ^ 2) ^ (α - 2) * (4 ^ (α - 1) / (2 / N) ^ (2 * α))) =
      R ^ (α - 2) := by
    have hR' : 0 < R ^ (α - 2) := Real.rpow_pos_of_pos hr _
    refine Real.log_injOn_pos (mem_Ioi.2 ?_) (mem_Ioi.2 hR') ?_
    · have := Real.rpow_pos_of_pos (div_pos hr (pow_pos hn 2)) (α - 2)
      positivity
    have a1 : (R / N ^ 2) ^ (α - 2) ≠ 0 := (Real.rpow_pos_of_pos (div_pos hr (pow_pos hn 2)) _).ne'
    have a2 : (4 : ℝ) ^ (α - 1) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
    have a3 : (2 / N) ^ (2 * α) ≠ 0 := (Real.rpow_pos_of_pos (by positivity) _).ne'
    have l4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow, Nat.cast_ofNat]
    rw [Real.log_mul (by positivity) (mul_ne_zero a1 (div_ne_zero a2 a3)),
      Real.log_mul a1 (div_ne_zero a2 a3), Real.log_div a2 a3, Real.log_pow,
      Real.log_rpow (div_pos hr (pow_pos hn 2)), Real.log_rpow (by norm_num),
      Real.log_rpow (by positivity), Real.log_rpow hr, Real.log_div (by positivity) (by positivity),
      Real.log_div hr.ne' (by positivity), Real.log_div two_ne_zero hn.ne', Real.log_pow, l4]
    push_cast
    ring
  linear_combination -((α - 1) / Real.pi) * key

end ContractiveBergman
