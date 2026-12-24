/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Sphere
public import ContractiveBergman.Inclusion

/-!
# The remark after Theorem 6
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

/-- The remark after Theorem 6, with the correct condition `r² ≤ α/(α + 1)`, for all `α ≥ 1`. -/
theorem dilation_two_iff {α r : ℝ} (hα : 1 ≤ α) (hr : r ∈ Icc (0 : ℝ) 1) :
    (∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      bergmanNorm α 2 (fun w ↦ f (r * w)) ≤ bergmanNorm α (2 * α / (α + 1)) f) ↔
      r ^ 2 ≤ α / (α + 1) := by
  sorry

end ContractiveBergman
