/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Defs
public import Monotonicity.Applications.SU11

/-!
# Bergman spaces of the disc: basic facts
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {α β p r : ℝ} {f : ℂ → ℂ}

/-- `m_α` is a probability measure. -/
instance isProbabilityMeasure_bergmanMeasure (α : ℝ) : IsProbabilityMeasure (bergmanMeasure α) := by
  sorry

/-- `m_α` lives on the closed unit disc. -/
theorem ae_norm_le_one_bergmanMeasure (α : ℝ) : ∀ᵐ z ∂bergmanMeasure α, ‖z‖ ≤ 1 := by
  sorry

/-- For `α > 1`, `m_α` is the law of `√(1 - x^{1/(α-1)}) ζ`, where `x` is uniform in `[0, 1]` and
`ζ` is uniform in the circle. -/
theorem bergmanMeasure_eq_map (hα : 1 < α) :
    bergmanMeasure α = ((volume.restrict (Icc (0 : ℝ) 1)).prod circleMeasure).map
      fun y ↦ (√(1 - y.1 ^ (1 / (α - 1))) : ℂ) * y.2 := by
  sorry

/-- For `α > 1` the norm of `A^p_α(𝔻)` is the norm of `L^p(m_α)`. -/
theorem bergmanNorm_eq_eLpNorm (hα : 1 < α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm α p f = eLpNorm f (ENNReal.ofReal p) (discMeasure α) := by
  sorry

/-- For a function which is continuous in the closed disc the norm of `A^p_α(𝔻)`, `α ≥ 1`, is the
norm of `L^p(m_α)`. -/
theorem bergmanNorm_eq_of_continuousOn (hα : 1 ≤ α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hc : ContinuousOn f (closedBall 0 1)) :
    bergmanNorm α p f = eLpNorm f (ENNReal.ofReal p) (bergmanMeasure α) := by
  sorry

/-- The norm of a function which is continuous in the closed disc is a continuous function of the
parameter `α ∈ [1, ∞)`. -/
theorem continuousOn_bergmanNorm (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hc : ContinuousOn f (closedBall 0 1)) :
    ContinuousOn (fun α ↦ bergmanNorm α p f) (Ici 1) := by
  sorry

/-- The dilations are contractions. -/
theorem bergmanNorm_dilate_le (hα : 1 ≤ α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hr : r ∈ Icc (0 : ℝ) 1) : bergmanNorm α p (fun w ↦ f (r * w)) ≤ bergmanNorm α p f := by
  sorry

/-- The norm in terms of the invariant measure. -/
theorem bergmanNorm_rpow_eq_lintegral (hα : 1 < α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm α p f ^ p =
      ∫⁻ z, ENNReal.ofReal ((α - 1) * Monotonicity.discDensity α p f z)
        ∂Monotonicity.discMeasure := by
  sorry

/-- The norm decreases with the parameter. -/
theorem bergmanNorm_antitone (hp : 0 < p) (hα : 1 ≤ α) (hαβ : α ≤ β)
    (hf : DifferentiableOn ℂ f (ball 0 1)) : bergmanNorm β p f ≤ bergmanNorm α p f := by
  sorry

/-- The coefficients of the binomial series are positive. -/
theorem binomCoeff_pos (hα : 0 < α) (j : ℕ) : 0 < binomCoeff α j := by
  sorry

/-- `H^p(𝔻)` is the limit of `A^p_α(𝔻)` when `α → 1⁺`. -/
theorem tendsto_bergmanNorm_one (hp : 0 < p) (P : Polynomial ℂ) :
    Tendsto (fun α ↦ bergmanNorm α p P.eval) (𝓝[>] 1) (𝓝 (bergmanNorm 1 p P.eval)) := by
  sorry

/-- The binomial series (3). -/
theorem hasSum_binomCoeff (α : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun j ↦ (binomCoeff α j : ℂ) * w ^ j) ((1 - w) ^ (-α : ℂ)) := by
  sorry

/-- Formula (4). -/
theorem sum_antidiagonal_binomCoeff (α β : ℝ) (l : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal l, binomCoeff α x.1 * binomCoeff β x.2 =
      binomCoeff (α + β) l := by
  sorry

/-- For an integer `k`, `c_k(j)` is the number of ways to write `j` as a sum of `k` nonnegative
integers. -/
theorem binomCoeff_natCast (k j : ℕ) :
    binomCoeff k j = Nat.card {x : Fin k → ℕ // ∑ i, x i = j} := by
  sorry

/-- The norm of `A²_α(𝔻)` in terms of the coefficients, (5). -/
theorem bergmanNorm_two_sq (hα : 1 ≤ α) {a : ℕ → ℂ}
    (hf : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun j ↦ a j * w ^ j) (f w)) :
    bergmanNorm α 2 f ^ 2 = ∑' j, ‖a j‖ₑ ^ 2 / ENNReal.ofReal (binomCoeff α j) := by
  sorry

/-- The pointwise estimate (6). -/
theorem enorm_apply_le_bergmanNorm (hα : 1 ≤ α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    {w : ℂ} (hw : ‖w‖ < 1) :
    ‖f w‖ₑ ≤ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-(α / p))) * bergmanNorm α p f := by
  sorry

/-- The pointwise estimate (6) is sharp at every point. -/
theorem exists_enorm_apply_eq_bergmanNorm (hα : 1 ≤ α) (hp : 0 < p) {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ f : ℂ → ℂ, MemBergman α p f ∧ f w ≠ 0 ∧
      ‖f w‖ₑ = ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-(α / p))) * bergmanNorm α p f := by
  sorry

end ContractiveBergman
