/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Polydisc

/-!
# The diagonal operator and singular numbers: Lemmas 18 and 19 and Theorem 20
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {ι : Type*}

/-- **Lemma 18** (`ι` with one element) and its tensorization: `D` is a contraction from `H²` to
`A²`. -/
theorem polyNorm_diagonal_le (P : MvPolynomial (ι × Fin 2) ℂ) :
    polyNorm 2 2 (polyFun (diagonal P)) ≤ polyNorm 1 2 (polyFun P) := by
  sorry

/-- `D f(w) = f(w, w)`. -/
theorem polyFun_diagonal (P : MvPolynomial (ι × Fin 2) ℂ) (w : ι → ℂ) :
    polyFun (diagonal P) w = polyFun P fun x ↦ w x.1 := by
  sorry

/-- **Theorem 20 (a)**: `ℰ` is an isometry from `A²(𝔻^ι)` into `H²(𝔻^{ι × 2})`. -/
theorem IsPowerSeries.exists_extend {F : (ι → ℂ) → ℂ} {a : (ι →₀ ℕ) → ℂ}
    (h : IsPowerSeries 2 2 F a) :
    ∃ G, IsPowerSeries 1 2 G (extendCoeff a) ∧ polyNorm 1 2 G = polyNorm 2 2 F := by
  sorry

/-- The integral formula for `ℰ`, at the points `ξ` with finitely many nonzero coordinates. -/
theorem integral_extensionKernel {F : (ι → ℂ) → ℂ} {a : (ι →₀ ℕ) → ℂ} (h : IsPowerSeries 2 2 F a)
    (s : Finset ι) {ξ : ι × Fin 2 → ℂ} (hξ : ∀ x, ‖ξ x‖ < 1) (hs : ∀ x, x.1 ∉ s → ξ x = 0) :
    ∑' l, extendCoeff a l * monomialFun l ξ =
      ∫ z, F z * ∏ i ∈ s, (1 - ξ (i, 0) * conj (z i))⁻¹ * (1 - ξ (i, 1) * conj (z i))⁻¹
        ∂polyMeasure ι 2 := by
  sorry

/-- `D` is the adjoint of `ℰ`: `⟨f, ℰφ⟩ = ⟨D f, φ⟩`. -/
theorem symbolPairing_extendCoeff (ρ : (ι →₀ ℕ) → ℂ) (P : MvPolynomial (ι × Fin 2) ℂ) :
    symbolPairing 1 (extendCoeff ρ) P = symbolPairing 2 ρ (diagonal P) := by
  sorry

/-- The singular number `s_0` is the norm. -/
theorem singularNumber_zero (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) :
    singularNumber 0 α ρ = hankelNorm α ρ := by
  sorry

/-- **Lemma 19** (`ι` with one element) and **Theorem 20 (b)**: the forms `H_φ` on `A²(𝔻^ι)` and
`H_{ℰφ}` on `H²(𝔻^{ι × 2})` have the same singular numbers. -/
theorem singularNumber_extendCoeff (n : ℕ) (ρ : (ι →₀ ℕ) → ℂ) :
    singularNumber n 1 (extendCoeff ρ) = singularNumber n 2 ρ := by
  sorry

/-- **Theorem 20 (b)**: equality of the norms. -/
theorem hankelNorm_extendCoeff (ρ : (ι →₀ ℕ) → ℂ) :
    hankelNorm 1 (extendCoeff ρ) = hankelNorm 2 ρ := by
  sorry

/-- **Theorem 20 (b)**: equality of the Schatten norms. -/
theorem schattenPow_extendCoeff (p : ℝ) (ρ : (ι →₀ ℕ) → ℂ) :
    schattenPow p 1 (extendCoeff ρ) = schattenPow p 2 ρ := by
  sorry

end ContractiveBergman
