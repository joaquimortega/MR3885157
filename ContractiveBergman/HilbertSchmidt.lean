/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Polydisc
public import ContractiveBergman.DivisorFun

/-!
# Hilbert–Schmidt forms: Theorem 17
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {ι : Type*}

/-- The Hilbert–Schmidt norm on `A²(𝔻^ι)`. -/
theorem hilbertSchmidtSq_two (ρ : (ι →₀ ℕ) → ℂ) :
    hilbertSchmidtSq 2 ρ =
      ∑' κ, ‖ρ κ‖ₑ ^ 2 * ENNReal.ofReal (multiCoeff 4 κ / multiCoeff 2 κ ^ 2) := by
  sorry

/-- The Hilbert–Schmidt norm on `H²(𝔻^ι)`. -/
theorem hilbertSchmidtSq_one (ρ : (ι →₀ ℕ) → ℂ) :
    hilbertSchmidtSq 1 ρ = ∑' κ, ‖ρ κ‖ₑ ^ 2 * ENNReal.ofReal (multiCoeff 2 κ) := by
  sorry

/-- **Theorem 17**: the symbol of a Hilbert–Schmidt form on `A²` defines a bounded functional on
`A¹`, with the norm bounded by the Hilbert–Schmidt norm. -/
theorem functionalNorm_sq_le_hilbertSchmidtSq (ρ : (ι →₀ ℕ) → ℂ) :
    functionalNorm 1 ρ ^ 2 ≤ hilbertSchmidtSq 2 ρ := by
  sorry

/-- **Theorem 17**: a Hilbert–Schmidt form on `H²` is Hilbert–Schmidt on `A²`. -/
theorem hilbertSchmidtSq_two_le_one (ρ : (ι →₀ ℕ) → ℂ) :
    hilbertSchmidtSq 2 ρ ≤ hilbertSchmidtSq 1 ρ := by
  sorry

/-- **Theorem 17**: the converse does not hold in infinitely many variables. -/
theorem exists_hilbertSchmidt_two_not_one :
    ∃ ρ : (ℕ →₀ ℕ) → ℂ, hilbertSchmidtSq 2 ρ < ∞ ∧ hilbertSchmidtSq 1 ρ = ∞ := by
  sorry

end ContractiveBergman
