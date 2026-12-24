/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
import TauCeti.Analysis.Calculus.DerivativeTest

/-!
# Comparison of the Beta law `(α + 1, α + 1)` with the weight of the radial inequality

If `h` is the density of the Beta law with parameters
`(α + 1, α + 1)` and `y` is its distribution function, then
`x (1 - x) h(x)² ≤ 4 α (α + 1) y² (y^{-1/α} - 1)` (`betaDensity_sq_le`).

The proof is a maximum argument for the quotient `W` of the two sides. It tends to `0` at both ends,
so it has an interior maximum, and there the first and second derivative tests for `log W`, written
in the variable `τ = y^{1/α}`, give `W ≤ 2 α (2 α + 1)`.

This is the comparison step in the proof of Lemma 5 of O. F. Brevig, J. Ortega-Cerdà, K. Seip and
J. Zhao, *Contractive inequalities for Hardy spaces* (MR3885157).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace ContractiveBergman

variable {α x : ℝ}

/-- The normalising constant of the Beta law with parameters `(α + 1, α + 1)`. -/
def betaConst (α : ℝ) : ℝ := (∫ t in (0 : ℝ)..1, t ^ α * (1 - t) ^ α)⁻¹

/-- The density of the Beta law with parameters `(α + 1, α + 1)`. -/
def betaDensity (α x : ℝ) : ℝ := betaConst α * (x ^ α * (1 - x) ^ α)

/-- The distribution function of the Beta law with parameters `(α + 1, α + 1)`. -/
def betaCDF (α x : ℝ) : ℝ := ∫ t in (0 : ℝ)..x, betaDensity α t

/-- The Beta density is continuous. -/
lemma continuous_betaDensity (hα : 0 ≤ α) : Continuous (betaDensity α) :=
  continuous_const.mul ((Real.continuous_rpow_const hα).mul
    ((Real.continuous_rpow_const hα).comp (continuous_const.sub continuous_id)))

/-- The normalising constant of the Beta law is positive. -/
lemma betaConst_pos (hα : 0 ≤ α) : 0 < betaConst α := by
  refine inv_pos.2 (intervalIntegral.intervalIntegral_pos_of_pos_on ?_ (fun t ht ↦ ?_) one_pos)
  · exact ((Real.continuous_rpow_const hα).mul
      ((Real.continuous_rpow_const hα).comp
        (continuous_const.sub continuous_id))).intervalIntegrable _ _
  · exact mul_pos (Real.rpow_pos_of_pos ht.1 _) (Real.rpow_pos_of_pos (by linarith [ht.2]) _)

/-- The Beta density is positive on `(0, 1)`. -/
lemma betaDensity_pos (hα : 0 ≤ α) (hx : x ∈ Ioo 0 1) : 0 < betaDensity α x :=
  mul_pos (betaConst_pos hα)
    (mul_pos (Real.rpow_pos_of_pos hx.1 _) (Real.rpow_pos_of_pos (by linarith [hx.2]) _))

/-- The derivative of the distribution function is the density. -/
lemma hasDerivAt_betaCDF (hα : 0 ≤ α) (x : ℝ) :
    HasDerivAt (betaCDF α) (betaDensity α x) x :=
  ((continuous_betaDensity hα).integral_hasStrictDerivAt 0 x).hasDerivAt

/-- The Beta distribution function is continuous. -/
lemma continuous_betaCDF (hα : 0 ≤ α) : Continuous (betaCDF α) :=
  continuous_iff_continuousAt.2 fun x ↦ (hasDerivAt_betaCDF hα x).continuousAt

/-- The Beta distribution function vanishes at `0`. -/
lemma betaCDF_zero : betaCDF α 0 = 0 := intervalIntegral.integral_same

/-- The Beta distribution function is `1` at `1`. -/
lemma betaCDF_one (hα : 0 ≤ α) : betaCDF α 1 = 1 := by
  have h := inv_pos.1 (betaConst_pos hα)
  simp only [betaCDF, betaDensity, intervalIntegral.integral_const_mul]
  exact inv_mul_cancel₀ h.ne'

/-- The Beta distribution function is strictly increasing on `[0, 1]`. -/
lemma strictMonoOn_betaCDF (hα : 0 ≤ α) : StrictMonoOn (betaCDF α) (Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) (continuous_betaCDF hα).continuousOn ?_
  intro x hx
  rw [interior_Icc] at hx
  rw [(hasDerivAt_betaCDF hα x).deriv]
  exact betaDensity_pos hα hx

/-- The Beta distribution function maps `(0, 1)` into `(0, 1)`. -/
lemma betaCDF_mem_Ioo (hα : 0 ≤ α) (hx : x ∈ Ioo 0 1) : betaCDF α x ∈ Ioo 0 1 := by
  have h0 := strictMonoOn_betaCDF hα (left_mem_Icc.2 zero_le_one) (Ioo_subset_Icc_self hx) hx.1
  have h1 := strictMonoOn_betaCDF hα (Ioo_subset_Icc_self hx) (right_mem_Icc.2 zero_le_one) hx.2
  rw [betaCDF_zero] at h0
  rw [betaCDF_one hα] at h1
  exact ⟨h0, h1⟩

/-- Lower bound of the distribution function near `0`. -/
lemma le_betaCDF (hα : 0 ≤ α) (hx : x ∈ Ioo 0 1) :
    betaConst α * (1 - x) ^ α * (x ^ (α + 1) / (α + 1)) ≤ betaCDF α x := by
  have hI : ∫ t in (0 : ℝ)..x, betaConst α * (1 - x) ^ α * t ^ α =
      betaConst α * (1 - x) ^ α * (x ^ (α + 1) / (α + 1)) := by
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith)),
      Real.zero_rpow (by positivity), sub_zero]
  rw [← hI]
  refine intervalIntegral.integral_mono_on hx.1.le
    ((continuous_const.mul (Real.continuous_rpow_const hα)).intervalIntegrable _ _)
    ((continuous_betaDensity hα).intervalIntegrable _ _) fun t ht ↦ ?_
  have h1 : (1 - x) ^ α ≤ (1 - t) ^ α :=
    Real.rpow_le_rpow (by linarith [hx.2]) (by linarith [ht.2]) hα
  have h2 : 0 ≤ t ^ α := Real.rpow_nonneg ht.1 _
  have h3 := (betaConst_pos hα).le
  calc betaConst α * (1 - x) ^ α * t ^ α = betaConst α * (t ^ α * (1 - x) ^ α) := by ring
    _ ≤ betaDensity α t := by unfold betaDensity; gcongr

/-- Lower bound of the tail of the distribution function near `1`. -/
lemma le_one_sub_betaCDF (hα : 0 ≤ α) (hx : x ∈ Ioo 0 1) :
    betaConst α * x ^ α * ((1 - x) ^ (α + 1) / (α + 1)) ≤ 1 - betaCDF α x := by
  have hi := fun a b ↦ (continuous_betaDensity hα).intervalIntegrable (μ := volume) a b
  have hsub : 1 - betaCDF α x = ∫ t in x..1, betaDensity α t := by
    rw [show 1 - betaCDF α x = betaCDF α 1 - betaCDF α x by rw [betaCDF_one hα]]
    exact intervalIntegral.integral_interval_sub_left (hi _ _) (hi _ _)
  have hI : ∫ t in x..1, betaConst α * x ^ α * (1 - t) ^ α =
      betaConst α * x ^ α * ((1 - x) ^ (α + 1) / (α + 1)) := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun t ↦ t ^ α), sub_self,
      integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by positivity), sub_zero]
  rw [hsub, ← hI]
  refine intervalIntegral.integral_mono_on hx.2.le
    ((continuous_const.mul ((Real.continuous_rpow_const hα).comp
      (continuous_const.sub continuous_id))).intervalIntegrable _ _)
    (hi _ _) fun t ht ↦ ?_
  have h1 : x ^ α ≤ t ^ α := Real.rpow_le_rpow hx.1.le ht.1 hα
  have h2 : 0 ≤ (1 - t) ^ α := Real.rpow_nonneg (by linarith [ht.2]) _
  have h3 := (betaConst_pos hα).le
  calc betaConst α * x ^ α * (1 - t) ^ α = betaConst α * (x ^ α * (1 - t) ^ α) := by ring
    _ ≤ betaDensity α t := by unfold betaDensity; gcongr

/-- The variable `τ = y^{1/α}`. -/
def betaRoot (α x : ℝ) : ℝ := betaCDF α x ^ (1 / α)

/-- `τ = y^{1/α}` lies in `(0, 1)`. -/
lemma betaRoot_mem_Ioo (hα : 0 < α) (hx : x ∈ Ioo 0 1) : betaRoot α x ∈ Ioo 0 1 :=
  have h := betaCDF_mem_Ioo hα.le hx
  ⟨Real.rpow_pos_of_pos h.1 _, Real.rpow_lt_one h.1.le h.2 (one_div_pos.2 hα)⟩

/-- `τ^α = y`. -/
lemma betaRoot_rpow (hα : 0 < α) (hx : x ∈ Ioo 0 1) : betaRoot α x ^ α = betaCDF α x := by
  rw [betaRoot, one_div, Real.rpow_inv_rpow (betaCDF_mem_Ioo hα.le hx).1.le hα.ne']

/-- The derivative of `τ = y^{1/α}`. -/
lemma hasDerivAt_betaRoot (hα : 0 < α) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (betaRoot α)
      (betaDensity α x * betaRoot α x / (α * betaCDF α x)) x := by
  have hy := (betaCDF_mem_Ioo hα.le hx).1
  refine ((hasDerivAt_betaCDF hα.le x).rpow_const (p := 1 / α) (Or.inl hy.ne')).congr_deriv ?_
  rw [betaRoot, Real.rpow_sub_one hy.ne']
  field_simp

/-- The quotient whose supremum is estimated. -/
private def quot (α x : ℝ) : ℝ :=
  x * (1 - x) * betaDensity α x ^ 2 / (betaCDF α x ^ 2 * (betaCDF α x ^ (-(1 / α)) - 1))

private lemma den_eq (hα : 0 < α) (hx : x ∈ Ioo 0 1) :
    betaCDF α x ^ 2 * (betaCDF α x ^ (-(1 / α)) - 1) =
      betaCDF α x ^ 2 * ((1 - betaRoot α x) / betaRoot α x) := by
  have h := betaRoot_mem_Ioo hα hx
  rw [Real.rpow_neg (betaCDF_mem_Ioo hα.le hx).1.le, ← betaRoot]
  field_simp [h.1.ne']

private lemma den_pos (hα : 0 < α) (hx : x ∈ Ioo 0 1) :
    0 < betaCDF α x ^ 2 * (betaCDF α x ^ (-(1 / α)) - 1) := by
  have h := betaRoot_mem_Ioo hα hx
  rw [den_eq hα hx]
  exact mul_pos (pow_pos (betaCDF_mem_Ioo hα.le hx).1 _) (div_pos (sub_pos.2 h.2) h.1)

private lemma quot_pos (hα : 0 < α) (hx : x ∈ Ioo 0 1) : 0 < quot α x :=
  div_pos (mul_pos (mul_pos hx.1 (by linarith [hx.2])) (pow_pos (betaDensity_pos hα.le hx) 2))
    (den_pos hα hx)

/-- The logarithm of `quot`, up to the expression of the density. -/
private def logQuot (α x : ℝ) : ℝ :=
  2 * Real.log (betaConst α) + (2 * α + 1) * (Real.log x + Real.log (1 - x)) -
    (2 * α - 1) * Real.log (betaRoot α x) - Real.log (1 - betaRoot α x)

private lemma log_quot (hα : 0 < α) (hx : x ∈ Ioo 0 1) : Real.log (quot α x) = logQuot α x := by
  have h := betaRoot_mem_Ioo hα hx
  have h1x : (0 : ℝ) < 1 - x := by linarith [hx.2]
  have h1t : (0 : ℝ) < 1 - betaRoot α x := by linarith [h.2]
  have hc := betaConst_pos hα.le
  have hy := (betaCDF_mem_Ioo hα.le hx).1
  have hly : Real.log (betaCDF α x) = α * Real.log (betaRoot α x) := by
    rw [← betaRoot_rpow hα hx, Real.log_rpow h.1]
  rw [quot, den_eq hα hx, Real.log_div, Real.log_mul, Real.log_mul, Real.log_pow,
    Real.log_mul, Real.log_pow, Real.log_div, betaDensity, Real.log_mul, Real.log_mul,
    Real.log_rpow hx.1, Real.log_rpow h1x, hly, logQuot]
  · push_cast
    ring
  all_goals
    have := betaDensity_pos hα.le hx
    have := hx.1
    have := h.1
    positivity

private lemma hasDerivAt_logQuot (hα : 0 < α) (hx : x ∈ Ioo 0 1) {τ' : ℝ}
    (hτ : HasDerivAt (betaRoot α) τ' x) :
    HasDerivAt (logQuot α) ((2 * α + 1) * (x⁻¹ - (1 - x)⁻¹) -
      ((2 * α - 1) / betaRoot α x - 1 / (1 - betaRoot α x)) * τ') x := by
  have h := betaRoot_mem_Ioo hα hx
  have h1x : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
  have h1t : (1 : ℝ) - betaRoot α x ≠ 0 := by linarith [h.2]
  have d1 := (Real.hasDerivAt_log hx.1.ne')
  have d2 := ((hasDerivAt_id x).const_sub 1).log h1x
  have d3 := hτ.log h.1.ne'
  have d4 := (hτ.const_sub 1).log h1t
  refine (((((d1.add d2).const_mul (2 * α + 1)).const_add (2 * Real.log (betaConst α))).sub
    (d3.const_mul (2 * α - 1))).sub d4).congr_deriv ?_
  simp only [id_eq]
  field_simp
  ring

private lemma hasDerivAt_betaDensity (hx : x ∈ Ioo 0 1) :
    HasDerivAt (betaDensity α) (betaDensity α x * (α * (x⁻¹ - (1 - x)⁻¹))) x := by
  have h1x : (0 : ℝ) < 1 - x := by linarith [hx.2]
  have d1 : HasDerivAt (fun z : ℝ ↦ z ^ α) (α * x ^ (α - 1)) x :=
    Real.hasDerivAt_rpow_const (Or.inl hx.1.ne')
  have d2 := ((hasDerivAt_id x).const_sub 1).rpow_const (p := α) (Or.inl h1x.ne')
  refine ((d1.mul d2).const_mul (betaConst α)).congr_deriv ?_
  simp only [id_eq, betaDensity]
  rw [Real.rpow_sub_one hx.1.ne', Real.rpow_sub_one h1x.ne']
  field_simp
  ring

/-- The derivative `τ'` of `τ = y^{1/α}`, as a function of `x`. -/
private def betaRootDeriv (α x : ℝ) : ℝ := betaDensity α x * betaRoot α x / (α * betaCDF α x)

/-- The second derivative of `τ`: `τ'' = τ' (α (1/x - 1/(1 - x))) + (1 - α) τ'² / τ`. -/
private lemma hasDerivAt_betaRootDeriv (hα : 0 < α) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (betaRootDeriv α)
      (betaRootDeriv α x * (α * (x⁻¹ - (1 - x)⁻¹)) +
        (1 - α) * betaRootDeriv α x ^ 2 / betaRoot α x) x := by
  have h := betaRoot_mem_Ioo hα hx
  have hy := (betaCDF_mem_Ioo hα.le hx).1
  refine (((hasDerivAt_betaDensity hx).mul (hasDerivAt_betaRoot hα hx)).div
    ((hasDerivAt_betaCDF hα.le x).const_mul α) (mul_ne_zero hα.ne' hy.ne')).congr_deriv ?_
  simp only [Pi.mul_apply, betaRootDeriv]
  field_simp [hα.ne', hy.ne', h.1.ne']
  ring

/-- The coefficient of `τ'` in the derivative of `logQuot`. -/
private def logCoeff (α τ : ℝ) : ℝ := (2 * α - 1) / τ - 1 / (1 - τ)

/-- The derivative of `logCoeff` in `τ`. -/
private def logCoeffDeriv (α τ : ℝ) : ℝ := -(2 * α - 1) / τ ^ 2 - 1 / (1 - τ) ^ 2

/-- The derivative of `logQuot`, as a function of `x`. -/
private def logQuotDeriv (α x : ℝ) : ℝ :=
  (2 * α + 1) * (x⁻¹ - (1 - x)⁻¹) - logCoeff α (betaRoot α x) * betaRootDeriv α x

private lemma deriv_logQuot_eventuallyEq (hα : 0 < α) (hx : x ∈ Ioo 0 1) :
    deriv (logQuot α) =ᶠ[𝓝 x] logQuotDeriv α := by
  filter_upwards [Ioo_mem_nhds hx.1 hx.2] with z hz
  exact (hasDerivAt_logQuot hα hz (hasDerivAt_betaRoot hα hz)).deriv

private lemma hasDerivAt_logQuotDeriv (hα : 0 < α) (hx : x ∈ Ioo 0 1) :
    HasDerivAt (logQuotDeriv α)
      ((2 * α + 1) * (-(x ^ 2)⁻¹ - ((1 - x) ^ 2)⁻¹) -
        (logCoeffDeriv α (betaRoot α x) * betaRootDeriv α x * betaRootDeriv α x +
          logCoeff α (betaRoot α x) *
            (betaRootDeriv α x * (α * (x⁻¹ - (1 - x)⁻¹)) +
              (1 - α) * betaRootDeriv α x ^ 2 / betaRoot α x))) x := by
  have h := betaRoot_mem_Ioo hα hx
  have h1x : (1 : ℝ) - x ≠ 0 := by linarith [hx.2]
  have h1t : (1 : ℝ) - betaRoot α x ≠ 0 := by linarith [h.2]
  have hτx : HasDerivAt (betaRoot α) (betaRootDeriv α x) x := hasDerivAt_betaRoot hα hx
  have d1 := hasDerivAt_inv hx.1.ne'
  have d2 := ((hasDerivAt_id x).const_sub 1).inv h1x
  have d3 := (hasDerivAt_const x (2 * α - 1)).div hτx h.1.ne'
  have d4 := (hasDerivAt_const x (1 : ℝ)).div (hτx.const_sub 1) h1t
  refine (((d1.sub d2).const_mul (2 * α + 1)).sub
    ((d3.sub d4).mul (hasDerivAt_betaRootDeriv hα hx))).congr_deriv ?_
  simp only [id_eq, logCoeff, logCoeffDeriv, Pi.sub_apply, Pi.div_apply]
  ring

/-- The bracket of the second derivative test, multiplied by `τ (1 - τ)`, is at least `α`. -/
private lemma le_mul_bracket (hα : 1 < α) {τ : ℝ} (hτ : τ ∈ Ioo 0 1) :
    α ≤ τ * (1 - τ) * (-logCoeffDeriv α τ - (1 - α) * logCoeff α τ / τ -
      (1 + α) * logCoeff α τ ^ 2 / (2 * α + 1)) := by
  have h2a : (0 : ℝ) < 2 * α + 1 := by linarith
  have h1t : (0 : ℝ) < 1 - τ := sub_pos.2 hτ.2
  have e : τ * (1 - τ) * (-logCoeffDeriv α τ - (1 - α) * logCoeff α τ / τ -
      (1 + α) * logCoeff α τ ^ 2 / (2 * α + 1)) =
      α + ((2 * α - 1) * (1 + (1 - τ) / τ) + α * τ / (1 - τ)) / (2 * α + 1) := by
    rw [logCoeff, logCoeffDeriv]
    field_simp [h2a.ne', hτ.1.ne', h1t.ne']
    ring
  rw [e, le_add_iff_nonneg_right]
  have h6 : 0 ≤ 2 * α - 1 := by linarith
  have := hτ.1
  positivity

/-- The two derivative tests combined: at a critical point of `logQuot` where its second derivative
is nonpositive, `τ'²` times the bracket is bounded by `2 (2α + 1) / (x (1 - x))`. -/
private lemma sq_mul_bracket_le {u t' τ q q' : ℝ} (hα : 0 < α) (hx : x ∈ Ioo 0 1) (hτ : τ ≠ 0)
    (hcrit : (2 * α + 1) * u - q * t' = 0) (hu : u = x⁻¹ - (1 - x)⁻¹)
    (h2 : (2 * α + 1) * (-(x ^ 2)⁻¹ - ((1 - x) ^ 2)⁻¹) -
      (q' * t' * t' + q * (t' * (α * u) + (1 - α) * t' ^ 2 / τ)) ≤ 0) :
    t' ^ 2 * (-q' - (1 - α) * q / τ - (1 + α) * q ^ 2 / (2 * α + 1)) ≤
      2 * (2 * α + 1) / (x * (1 - x)) := by
  have h2a : (0 : ℝ) < 2 * α + 1 := by linarith
  have h1x : (0 : ℝ) < 1 - x := by linarith [hx.2]
  have hu' : u = q * t' / (2 * α + 1) := by
    rw [eq_div_iff h2a.ne']
    linear_combination hcrit
  have hsum : (x ^ 2)⁻¹ + ((1 - x) ^ 2)⁻¹ = u ^ 2 + 2 / (x * (1 - x)) := by
    rw [hu]
    field_simp [hx.1.ne', h1x.ne']
    ring
  have e : (2 * α + 1) * (-(x ^ 2)⁻¹ - ((1 - x) ^ 2)⁻¹) -
      (q' * t' * t' + q * (t' * (α * u) + (1 - α) * t' ^ 2 / τ)) =
      t' ^ 2 * (-q' - (1 - α) * q / τ - (1 + α) * q ^ 2 / (2 * α + 1)) -
        2 * (2 * α + 1) / (x * (1 - x)) := by
    have e' : -(x ^ 2)⁻¹ - ((1 - x) ^ 2)⁻¹ =
        -((q * t' / (2 * α + 1)) ^ 2 + 2 / (x * (1 - x))) := by
      rw [← hu', ← hsum]; ring
    rw [e', hu']
    field_simp [h2a.ne', hτ, hx.1.ne', h1x.ne']
    ring
  rw [e] at h2
  linarith

/-- At a local maximum of `quot` it is at most `2α(2α+1)`. -/
private lemma quot_le_of_isLocalMax (hα : 1 < α) (hx : x ∈ Ioo 0 1)
    (hmax : IsLocalMax (quot α) x) : quot α x ≤ 2 * α * (2 * α + 1) := by
  have hα0 : 0 < α := by linarith
  have h := betaRoot_mem_Ioo hα0 hx
  have h1x : (0 : ℝ) < 1 - x := by linarith [hx.2]
  have h1t : (0 : ℝ) < 1 - betaRoot α x := by linarith [h.2]
  have hy := (betaCDF_mem_Ioo hα0.le hx).1
  -- the logarithm has a local maximum
  have hlmax : IsLocalMax (logQuot α) x := by
    filter_upwards [hmax, Ioo_mem_nhds hx.1 hx.2] with z hz hzI
    rw [← log_quot hα0 hzI, ← log_quot hα0 hx]
    exact Real.log_le_log (quot_pos hα0 hzI) hz
  have hd1 := hasDerivAt_logQuot hα0 hx (hasDerivAt_betaRoot hα0 hx)
  have hcrit := hlmax.hasDerivAt_eq_zero hd1
  have h2 := TauCeti.deriv_deriv_nonpos_of_isLocalMax hd1.continuousAt hlmax
  rw [(deriv_logQuot_eventuallyEq hα0 hx).deriv_eq, (hasDerivAt_logQuotDeriv hα0 hx).deriv] at h2
  have h3 := sq_mul_bracket_le hα0 hx h.1.ne' hcrit rfl h2
  -- the relation between `τ'` and `quot`
  have hsq : betaRootDeriv α x ^ 2 * (α ^ 2 * (x * (1 - x))) =
      quot α x * (betaRoot α x * (1 - betaRoot α x)) := by
    rw [quot, den_eq hα0 hx, betaRootDeriv]
    field_simp [hα0.ne', hy.ne', h.1.ne', h1t.ne']
  have h5 := le_mul_bracket hα h
  set τ := betaRoot α x
  set B := -logCoeffDeriv α τ - (1 - α) * logCoeff α τ / τ -
    (1 + α) * logCoeff α τ ^ 2 / (2 * α + 1)
  have hP : 0 < x * (1 - x) := mul_pos hx.1 h1x
  have h4 : quot α x * (τ * (1 - τ) * B) ≤ 2 * α ^ 2 * (2 * α + 1) := by
    have := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sq_nonneg α) hP.le)
    calc quot α x * (τ * (1 - τ) * B)
        = α ^ 2 * (x * (1 - x)) * (betaRootDeriv α x ^ 2 * B) := by
          linear_combination -B * hsq
      _ ≤ α ^ 2 * (x * (1 - x)) * (2 * (2 * α + 1) / (x * (1 - x))) := this
      _ = 2 * α ^ 2 * (2 * α + 1) := by
          field_simp [hx.1.ne', h1x.ne']
  have h6 := (mul_le_mul_of_nonneg_left h5 (quot_pos hα0 hx).le).trans h4
  refine le_of_mul_le_mul_right (h6.trans_eq ?_) hα0
  ring

private lemma tendsto_quot_zero (hα : 1 < α) : Tendsto (quot α) (𝓝[>] 0) (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  set c := betaConst α with hc
  have hc0 : 0 < c := betaConst_pos hα0.le
  -- an upper bound which tends to zero
  set U : ℝ → ℝ := fun x ↦ c ^ 2 * x ^ (1 / α) * (1 - x) ^ (1 + α⁻¹ * α) *
    (α + 1) ^ (2 - 1 / α) * c ^ (-(2 - 1 / α)) / (1 - betaRoot α x) with hU
  have hr : Tendsto (betaRoot α) (𝓝 0) (𝓝 0) := by
    have := ((continuous_betaCDF hα0.le).rpow_const (p := 1 / α)
      fun _ ↦ Or.inr (one_div_nonneg.2 hα0.le)).tendsto 0
    rwa [betaCDF_zero, Real.zero_rpow (one_div_ne_zero hα0.ne')] at this
  have hUt : Tendsto U (𝓝 0) (𝓝 0) := by
    have d1 : Tendsto (fun x : ℝ ↦ x ^ (1 / α)) (𝓝 0) (𝓝 0) := by
      have := (Real.continuous_rpow_const (one_div_nonneg.2 hα0.le)).tendsto 0
      rwa [Real.zero_rpow (one_div_ne_zero hα0.ne')] at this
    have d2 : Tendsto (fun x : ℝ ↦ (1 - x) ^ (1 + α⁻¹ * α)) (𝓝 0) (𝓝 1) :=
      (Continuous.rpow_const (continuous_const.sub continuous_id)
        fun _ ↦ Or.inr (by positivity)).tendsto' 0 1 (by simp)
    have d3 : Tendsto (fun x ↦ 1 - betaRoot α x) (𝓝 0) (𝓝 1) := by
      simpa using hr.const_sub 1
    have := Tendsto.div ((((d1.const_mul (c ^ 2)).mul d2).mul_const
      ((α + 1) ^ (2 - 1 / α))).mul_const (c ^ (-(2 - 1 / α)))) d3 one_ne_zero
    rw [mul_zero, zero_mul, zero_mul, zero_mul, zero_div] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hUt.mono_left nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx using (quot_pos hα0 hx).le
  filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with x hx
  have h := betaRoot_mem_Ioo hα0 hx
  have h1x : (0 : ℝ) < 1 - x := by linarith [hx.2]
  have h1t : (0 : ℝ) < 1 - betaRoot α x := by linarith [h.2]
  have hy := betaCDF_mem_Ioo hα0.le hx
  have hx0 := hx.1
  set L := c * (1 - x) ^ α * (x ^ (α + 1) / (α + 1)) with hL
  have hL0 : 0 < L := by positivity
  have hLy : L ≤ betaCDF α x := le_betaCDF hα0.le hx
  have hp : (0 : ℝ) ≤ 2 - 1 / α := by
    have : 1 / α ≤ 1 := (div_le_one hα0).2 hα.le
    linarith
  have hden : betaCDF α x ^ 2 * (betaCDF α x ^ (-(1 / α)) - 1) =
      betaCDF α x ^ (2 - 1 / α) * (1 - betaRoot α x) := by
    rw [den_eq hα0 hx, Real.rpow_sub hy.1, Real.rpow_two, ← betaRoot]
    field_simp
  have hle : quot α x ≤
      x * (1 - x) * betaDensity α x ^ 2 / (L ^ (2 - 1 / α) * (1 - betaRoot α x)) := by
    rw [quot, hden]
    have := hy.1
    gcongr
  refine hle.trans_eq ?_
  have key : x * (1 - x) * betaDensity α x ^ 2 = c ^ 2 * x ^ (1 / α) *
      (1 - x) ^ (1 + α⁻¹ * α) * (α + 1) ^ (2 - 1 / α) * c ^ (-(2 - 1 / α)) *
        L ^ (2 - 1 / α) := by
    have : (0 : ℝ) < α + 1 := by linarith
    have hl : Real.log (x * (1 - x) * betaDensity α x ^ 2) = Real.log (c ^ 2 * x ^ (1 / α) *
        (1 - x) ^ (1 + α⁻¹ * α) * (α + 1) ^ (2 - 1 / α) * c ^ (-(2 - 1 / α)) *
          L ^ (2 - 1 / α)) := by
      rw [betaDensity, ← hc]
      have lL : Real.log L = Real.log c + α * Real.log (1 - x) +
          ((α + 1) * Real.log x - Real.log (α + 1)) := by
        rw [hL, Real.log_mul (by positivity) (by positivity),
          Real.log_mul (by positivity) (by positivity),
          Real.log_div (by positivity) (by positivity), Real.log_rpow h1x, Real.log_rpow hx0]
      simp (disch := positivity) only [Real.log_mul, Real.log_pow, Real.log_rpow, lL]
      field_simp
      push_cast
      ring
    have := betaDensity_pos hα0.le hx
    exact Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity)) hl
  rw [hU, key]
  have := Real.rpow_pos_of_pos hL0 (2 - 1 / α)
  field_simp

private lemma tendsto_quot_one (hα : 1 < α) : Tendsto (quot α) (𝓝[<] 1) (𝓝 0) := by
  have hα0 : 0 < α := by linarith
  set c := betaConst α with hc
  have hc0 : 0 < c := betaConst_pos hα0.le
  set U : ℝ → ℝ := fun x ↦ α * (α + 1) * c * x ^ (α + 1) * (1 - x) ^ α *
    betaRoot α x / betaCDF α x ^ 2 with hU
  have hUt : Tendsto U (𝓝 1) (𝓝 0) := by
    have d1 : Tendsto (fun x : ℝ ↦ x ^ (α + 1)) (𝓝 1) (𝓝 1) := by
      have := (Real.continuous_rpow_const (q := α + 1) (by linarith)).tendsto 1
      simpa using this
    have d2 : Tendsto (fun x : ℝ ↦ (1 - x) ^ α) (𝓝 1) (𝓝 0) :=
      (Continuous.rpow_const (continuous_const.sub continuous_id)
        fun _ ↦ Or.inr hα0.le).tendsto' 1 0 (by simp [Real.zero_rpow hα0.ne'])
    have d3 : Tendsto (betaRoot α) (𝓝 1) (𝓝 1) := by
      have := ((continuous_betaCDF hα0.le).rpow_const (p := 1 / α)
        fun _ ↦ Or.inr (one_div_nonneg.2 hα0.le)).tendsto 1
      rwa [betaCDF_one hα0.le, Real.one_rpow] at this
    have d4 : Tendsto (fun x ↦ betaCDF α x ^ 2) (𝓝 1) (𝓝 1) :=
      ((continuous_betaCDF hα0.le).pow 2).tendsto' 1 1 (by simp [betaCDF_one hα0.le])
    have := Tendsto.div (((d1.const_mul (α * (α + 1) * c)).mul d2).mul d3) d4 one_ne_zero
    rw [mul_zero, zero_mul, zero_div] at this
    exact this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (hUt.mono_left nhdsWithin_le_nhds) ?_ ?_
  · filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx using (quot_pos hα0 hx).le
  filter_upwards [Ioo_mem_nhdsLT zero_lt_one] with x hx
  have h := betaRoot_mem_Ioo hα0 hx
  have h1x : (0 : ℝ) < 1 - x := by linarith [hx.2]
  have hy := betaCDF_mem_Ioo hα0.le hx
  have hx0 := hx.1
  set L := c * x ^ α * ((1 - x) ^ (α + 1) / (α + 1)) with hL
  have : 0 < L := by positivity
  have hLy : L ≤ 1 - betaCDF α x := le_one_sub_betaCDF hα0.le hx
  -- Bernoulli
  have hB : 1 - betaCDF α x ≤ α * (1 - betaRoot α x) := by
    have := one_add_mul_self_le_rpow_one_add (s := betaRoot α x - 1) (by linarith [h.1]) hα.le
    rw [add_sub_cancel, betaRoot_rpow hα0 hx] at this
    linarith
  have hle : quot α x ≤
      x * (1 - x) * betaDensity α x ^ 2 / (betaCDF α x ^ 2 * (L / α / betaRoot α x)) := by
    rw [quot, den_eq hα0 hx]
    have := hy.1
    have := h.1
    have : L / α ≤ 1 - betaRoot α x := by
      rw [div_le_iff₀' hα0]
      exact hLy.trans hB
    gcongr
  refine hle.trans_eq ?_
  have e1 : (1 - x) ^ (α + 1) = (1 - x) ^ α * (1 - x) := Real.rpow_add_one h1x.ne' _
  have e2 : x ^ (α + 1) = x ^ α * x := Real.rpow_add_one hx0.ne' _
  have := Real.rpow_pos_of_pos h1x α
  have := Real.rpow_pos_of_pos hx0 α
  have := hy.1
  have := h.1
  simp only [hU, hL, betaDensity, ← hc, e1, e2]
  field_simp

/-- The comparison of the Beta density with the weight of the radial inequality:
`x (1 - x) h(x)² ≤ 4 α (α + 1) y² (y^{-1/α} - 1)`. -/
theorem betaDensity_sq_le (hα : 1 < α) (hx : x ∈ Ioo 0 1) :
    x * (1 - x) * betaDensity α x ^ 2 ≤
      4 * α * (α + 1) * (betaCDF α x ^ 2 * (betaCDF α x ^ (-(1 / α)) - 1)) := by
  have hα0 : 0 < α := by linarith
  suffices quot α x ≤ 2 * α * (2 * α + 1) by
    rw [quot, div_le_iff₀ (den_pos hα0 hx)] at this
    refine this.trans (mul_le_mul_of_nonneg_right ?_ (den_pos hα0 hx).le)
    nlinarith
  by_contra! hlt
  have hq0 := quot_pos hα0 hx
  obtain ⟨a, ha, haI⟩ := (((tendsto_quot_zero hα).eventually_lt_const hq0).and
    (Ioo_mem_nhdsGT hx.1)).exists
  obtain ⟨b, hb, hbI⟩ := (((tendsto_quot_one hα).eventually_lt_const hq0).and
    (Ioo_mem_nhdsLT hx.2)).exists
  have hsub : Icc a b ⊆ Ioo 0 1 := Icc_subset_Ioo haI.1 hbI.2
  have hxab : x ∈ Icc a b := ⟨haI.2.le, hbI.1.le⟩
  have hcont : ContinuousOn (quot α) (Icc a b) := by
    intro z hz
    have hzI := hsub hz
    have hy := (betaCDF_mem_Ioo hα0.le hzI).1
    have c1 := (continuous_betaDensity hα0.le).continuousAt (x := z)
    have c2 := (continuous_betaCDF hα0.le).continuousAt (x := z)
    exact (ContinuousAt.div (by fun_prop)
      ((c2.pow 2).mul ((c2.rpow_const (Or.inl hy.ne')).sub continuousAt_const))
      (den_pos hα0 hzI).ne').continuousWithinAt
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hxab⟩ hcont
  have hxm : quot α x ≤ quot α m := hmax hxab
  have hma : m ≠ a := fun e ↦ (hxm.trans_eq (congrArg _ e)).not_gt ha
  have hmb : m ≠ b := fun e ↦ (hxm.trans_eq (congrArg _ e)).not_gt hb
  have hmI : m ∈ Ioo a b := ⟨lt_of_le_of_ne hm.1 hma.symm, lt_of_le_of_ne hm.2 hmb⟩
  have := quot_le_of_isLocalMax hα (hsub hm) (hmax.isLocalMax (Icc_mem_nhds hmI.1 hmI.2))
  linarith

end ContractiveBergman
