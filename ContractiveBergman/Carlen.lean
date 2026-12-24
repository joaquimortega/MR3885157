/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.OneVar

/-!
# The integral identity of Lemma 4
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

/-- **Lemma 4**. -/
theorem integral_hypGradNorm_sq {p β : ℝ} (hp : 0 < p) (hβ : 1 / 2 < β) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    Integrable (fun w ↦ hypGradNorm (fun z ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ β) w ^ 2)
        moebiusMeasure ∧
      Integrable (fun w ↦ (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ β) ^ 2) moebiusMeasure ∧
      ∫ w, hypGradNorm (fun z ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ β) w ^ 2 ∂moebiusMeasure =
        β / 2 * ∫ w, (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ β) ^ 2 ∂moebiusMeasure := by
  sorry

end ContractiveBergman
