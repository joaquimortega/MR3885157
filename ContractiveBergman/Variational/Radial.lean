/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# A sharp one-dimensional Sobolev inequality
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ContractiveBergman

variable {α : ℝ}

/-- The sharp inequality (S) of the hyperbolic plane for radial decreasing functions, in the
variable `σ = |w|² / (1 - |w|²)`. There is equality for `v = (1 + σ)^{-α/2}`. -/
theorem radial_sobolev (hα : 1 < α) {v : ℝ → ℝ} {M C : ℝ} (hv : AntitoneOn v (Ioi 0))
    (h0 : ∀ σ > 0, 0 ≤ v σ) (hC : ∀ σ > 0, v σ ≤ C) (hM : ∀ σ ≥ M, v σ = 0)
    (hL : ∀ ε > 0, ∃ K : ℝ≥0, LipschitzOnWith K v (Ici ε))
    (hD : ∫⁻ σ in Ioi 0, ENNReal.ofReal (σ * (1 + σ) * deriv v σ ^ 2) ≠ ∞) :
    α / 4 * (α * ∫ σ in Ioi 0, v σ ^ (2 * (α + 1) / α)) ^ (α / (α + 1)) ≤
      (∫⁻ σ in Ioi 0, ENNReal.ofReal (σ * (1 + σ) * deriv v σ ^ 2)).toReal +
        α * (α - 2) / 4 * ∫ σ in Ioi 0, v σ ^ 2 := by
  sorry

end ContractiveBergman
