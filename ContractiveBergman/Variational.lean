/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Inclusion
public import ContractiveBergman.Variational.Radial

/-!
# The variational problem of Section 2: Lemma 5
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ContDiff Topology

namespace ContractiveBergman

variable {α : ℝ}

/-- `u` belongs to the Sobolev space `W^{1,2}(𝔻)` of the hyperbolic plane, with gradient `G`: it is
the limit of smooth functions with compact support in the disc, in the norm
`(∫ |u|² dμ + ∫ |∇_H u|² dμ)^{1/2}`. -/
def IsSobolevPair (u : ℂ → ℝ) (G : ℂ → ℂ →L[ℝ] ℝ) : Prop :=
  ∃ U : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (U n) ∧ HasCompactSupport (U n) ∧ tsupport (U n) ⊆ ball 0 1) ∧
    Tendsto (fun n ↦ eLpNorm (U n - u) 2 moebiusMeasure) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ eLpNorm (fderiv ℝ (U n) - G) 2 (volume.restrict (ball 0 1))) atTop (𝓝 0)

/-- The functional (11), `(α-2)/(α-1) ∫ |u|² dμ + 4/(α(α-1)) ∫ |∇_H u|² dμ`, for a function `u` with
gradient `G`. -/
def sobolevEnergy (α : ℝ) (u : ℂ → ℝ) (G : ℂ → ℂ →L[ℝ] ℝ) : ℝ :=
  (α - 2) / (α - 1) * ∫ w, u w ^ 2 ∂moebiusMeasure +
    4 / (α * (α - 1)) * ∫ w, ((1 - ‖w‖ ^ 2) / 2 * ‖G w‖) ^ 2 ∂moebiusMeasure

/-- The constraint (12), `α ∫ |u|^{2q/p} dμ = 1`, where `2q/p = 2(α+1)/α`. -/
def IsNormalizedSobolev (α : ℝ) (u : ℂ → ℝ) : Prop :=
  ENNReal.ofReal α * ∫⁻ w, ‖u w‖ₑ ^ (2 * (α + 1) / α) ∂moebiusMeasure = 1

/-- The sharp Sobolev inequality behind Lemma 5: the functional (11) is at least `1 / (α - 1)` times
the power `2/s` of `α ∫ |u|^s dμ`, `s = 2(α+1)/α`. -/
theorem sobolev_inequality (hα : 1 < α) {u : ℂ → ℝ} {G : ℂ → ℂ →L[ℝ] ℝ} (h : IsSobolevPair u G) :
    (ENNReal.ofReal α * ∫⁻ w, ‖u w‖ₑ ^ (2 * (α + 1) / α) ∂moebiusMeasure) ^ (α / (α + 1)) ≤
      ENNReal.ofReal ((α - 1) * sobolevEnergy α u G) := by
  sorry

/-- **Lemma 5**: the constrained variational problem given by (11) and (12) has a minimizer that is
smooth in `𝔻`. -/
theorem lemma5 (hα : 1 < α) :
    ∃ u : ℂ → ℝ, ContDiffOn ℝ ∞ u (ball 0 1) ∧ IsSobolevPair u (fderiv ℝ u) ∧
      IsNormalizedSobolev α u ∧ ∀ (v : ℂ → ℝ) (G : ℂ → ℂ →L[ℝ] ℝ), IsSobolevPair v G →
        IsNormalizedSobolev α v → sobolevEnergy α u (fderiv ℝ u) ≤ sobolevEnergy α v G := by
  sorry

end ContractiveBergman
