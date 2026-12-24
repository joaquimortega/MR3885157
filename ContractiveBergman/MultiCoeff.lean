/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.OneVar

/-!
# The coefficients `c_α(κ)` in several variables
-/

@[expose] public section

namespace ContractiveBergman

variable {ι : Type*} {α : ℝ}

/-- The coefficients `c_α(κ)` are positive. -/
theorem multiCoeff_pos (hα : 0 < α) (κ : ι →₀ ℕ) : 0 < multiCoeff α κ := by
  sorry

/-- On the torus all the coefficients are `1`. -/
theorem multiCoeff_one (κ : ι →₀ ℕ) : multiCoeff 1 κ = 1 := by
  sorry

/-- Formula (4) in several variables: `c_α * c_β = c_{α+β}`. -/
theorem sum_antidiagonal_multiCoeff [DecidableEq ι] (α β : ℝ) (μ : ι →₀ ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ, multiCoeff α x.1 * multiCoeff β x.2 =
      multiCoeff (α + β) μ := by
  sorry

/-- `c_4 ≤ c_2³`. -/
theorem multiCoeff_four_le (κ : ι →₀ ℕ) : multiCoeff 4 κ ≤ multiCoeff 2 κ ^ 3 := by
  sorry

end ContractiveBergman
