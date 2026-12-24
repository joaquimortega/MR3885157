/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.OneVar
public import Monotonicity.Applications.SU11

/-!
# Contractive inclusions of Bergman spaces: Theorem 1 and Corollaries 2 and 3
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {α β p q : ℝ} {f : ℂ → ℂ}

/-- **Theorem 1**, the inequality, for every `α > 1` (in the paper `α ≥ α₀`). -/
theorem bergmanNorm_add_one_le (hα : 1 < α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm (α + 1) (p * (α + 1) / α) f ≤ bergmanNorm α p f := by
  sorry

/-- **Theorem 1**, the case of equality, for every `α > 1` (in the paper `α > α₀`). -/
theorem bergmanNorm_add_one_eq_iff (hα : 1 < α) (hp : 0 < p) (hf : MemBergman α p f) :
    bergmanNorm (α + 1) (p * (α + 1) / α) f = bergmanNorm α p f ↔
      ∃ C ξ : ℂ, ‖ξ‖ < 1 ∧ ∀ w ∈ ball (0 : ℂ) 1,
        f w = C / (1 - conj ξ * w) ^ ((2 * α / p : ℝ) : ℂ) := by
  sorry

/-- The number `α₀` of the paper is greater than `1`. -/
theorem one_lt_alphaZero : 1 < alphaZero := by
  sorry

/-- The answer to the **Question** after Theorem 1: the inclusion of `A^p_α(𝔻)` in `A^q_β(𝔻)` is
contractive whenever it exists. -/
theorem bergmanNorm_le_bergmanNorm (hp : 0 < p) (hpq : p ≤ q) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (h : q / β ≤ p / α) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm β q f ≤ bergmanNorm α p f := by
  sorry

/-- Carleman's inequality (7). -/
theorem carleman (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm 2 2 f ≤ bergmanNorm 1 1 f := by
  sorry

/-- Burbea's inequality (8). -/
theorem burbea (hp : 0 < p) (n : ℕ) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm (1 + n) (p * (1 + n)) f ≤ bergmanNorm 1 p f := by
  sorry

/-- **Corollary 2**: the norms `‖f‖_{A^k_k(𝔻)}`, `k = 1, 2, …`, decrease. -/
theorem corollary2 (hf : DifferentiableOn ℂ f (ball 0 1)) :
    Antitone fun k : ℕ ↦ bergmanNorm (k + 1) (k + 1) f := by
  sorry

/-- **Corollary 3**. -/
theorem corollary3 (n : ℕ) {a : ℕ → ℂ}
    (hf : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun j ↦ a j * w ^ j) (f w)) :
    bergmanNorm (n + 2) 2 f = (∑' j, ‖a j‖ₑ ^ 2 / ENNReal.ofReal (binomCoeff (n + 2) j)) ^
        (1 / 2 : ℝ) ∧
      bergmanNorm (n + 2) 2 f ≤ bergmanNorm 2 (2 / (1 + n / 2)) f := by
  sorry

end ContractiveBergman
