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
# Tensorization
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {ι : Type*}

/-- **Tensorization** by Minkowski's inequality: inequalities `‖f(r_i ·)‖_{L^q(μ_i)} ≤ K_i
‖f‖_{L^p(ν_i)}` for the polynomials of one variable give the inequality for polynomials of several
variables with the product of the constants. -/
theorem eLpNorm_dilate_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (μ ν : ι → Measure ℂ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (hμ : ∀ i, ∀ᵐ z ∂μ i, ‖z‖ ≤ 1) (hν : ∀ i, ∀ᵐ z ∂ν i, ‖z‖ ≤ 1) (r : ι → ℝ) (K : ι → ℝ≥0∞)
    (s : Finset ι) (hK : ∀ i ∉ s, K i = 1)
    (h : ∀ (i : ι) (P : Polynomial ℂ),
      eLpNorm (fun z ↦ P.eval ((r i : ℂ) * z)) (ENNReal.ofReal q) (μ i) ≤
        K i * eLpNorm P.eval (ENNReal.ofReal p) (ν i))
    (P : MvPolynomial ι ℂ) :
    eLpNorm (dilate r (polyFun P)) (ENNReal.ofReal q) (Measure.infinitePi μ) ≤
      (∏ i ∈ s, K i) * eLpNorm (polyFun P) (ENNReal.ofReal p) (Measure.infinitePi ν) := by
  sorry

end ContractiveBergman
