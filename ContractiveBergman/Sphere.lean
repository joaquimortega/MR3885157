/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.OneVar

/-!
# Hypercontractivity of the dilations: Theorem 6 and Lemma 7
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

/-- **Lemma 7**: the image of the surface measure of `𝕊^n`, `n = m + 1 ≥ 1`, under the map
`x ↦ x₁ + i x₂` is `m_{(n+1)/2}`. -/
theorem map_sphereMeasure (m : ℕ) :
    (sphereMeasure (m + 1)).map (fun x ↦ ((x.val 0 : ℝ) + (x.val 1 : ℝ) * Complex.I : ℂ)) =
      bergmanMeasure ((m + 2) / 2) := by
  sorry

/-- **Theorem 6**: for `α = (n + 1)/2`, `n = 1, 2, …`, the operator `P_r` is a contraction from
`A^p_α(𝔻)` to `A^q_α(𝔻)` if and only if `r ≤ √(p/q)`. -/
theorem weissler_iff {n : ℕ} (hn : 1 ≤ n) {p q r : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    (∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      bergmanNorm ((n + 1) / 2) q (fun w ↦ f (r * w)) ≤ bergmanNorm ((n + 1) / 2) p f) ↔
      r ≤ √(p / q) := by
  sorry

/-- The condition of Theorem 6 is necessary for every `α ≥ 1`. -/
theorem le_sqrt_of_contractive {α p q r : ℝ} (hα : 1 ≤ α) (hp : 0 < p) (hpq : p ≤ q)
    (hr : r ∈ Icc (0 : ℝ) 1)
    (h : ∀ P : Polynomial ℂ, bergmanNorm α q (fun w ↦ P.eval (r * w)) ≤ bergmanNorm α p P.eval) :
    r ≤ √(p / q) := by
  sorry

end ContractiveBergman
