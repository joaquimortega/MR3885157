/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Polydisc

/-!
# Weak products: Lemma 14 and Theorem 15
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {ι : Type*}

/-- `‖f‖_{A¹} ≤ ‖f‖_{A² ⊙ A²}`. -/
theorem polyNorm_one_le_weakNorm (f : (ι → ℂ) → ℂ) :
    polyNorm 2 1 f ≤ weakNorm f := by
  sorry

/-- A symbol that defines a bounded functional on `A¹` generates a bounded Hankel form. -/
theorem hankelNorm_le_functionalNorm (ρ : (ι →₀ ℕ) → ℂ) :
    hankelNorm 2 ρ ≤ functionalNorm 1 ρ := by
  sorry

/-- The coefficients with finitely supported symbol: the easy half of Lemma 14 for all functions. -/
theorem enorm_sum_le_hankelNorm_mul_weakNorm {f : (ι → ℂ) → ℂ} {a : (ι →₀ ℕ) → ℂ}
    (hf : IsPowerSeries 2 1 f a) (ρ : (ι →₀ ℕ) →₀ ℂ) :
    ‖∑ κ ∈ ρ.support, a κ * ρ κ / multiCoeff 2 κ‖ₑ ≤ hankelNorm 2 (fun κ ↦ ρ κ) * weakNorm f := by
  sorry

/-- **Lemma 14**, first part: `‖H_φ‖` is the norm of `φ` in the dual of `A² ⊙ A²`. -/
theorem hankelNorm_eq_iSup_weakNorm (ρ : (ι →₀ ℕ) → ℂ) :
    hankelNorm 2 ρ =
      ⨆ (P : MvPolynomial ι ℂ) (_ : weakNorm (polyFun P) ≤ 1), ‖symbolPairing 2 ρ P‖ₑ := by
  sorry

/-- **Lemma 14**, second part. -/
theorem forall_functionalNorm_lt_top_iff :
    (∀ ρ : (ι →₀ ℕ) → ℂ, hankelNorm 2 ρ < ∞ → functionalNorm 1 ρ < ∞) ↔ weakFactConst ι < ∞ := by
  sorry

/-- **Theorem 15**: `C_d ≥ (9/8)^{d/2}`. -/
theorem le_weakFactConst (d : ℕ) :
    ENNReal.ofReal ((9 / 8) ^ (d / 2 : ℝ)) ≤ weakFactConst (Fin d) := by
  sorry

/-- **Theorem 15**: `C_∞ = ∞`. -/
theorem weakFactConst_nat : weakFactConst ℕ = ∞ := by
  sorry

/-- **Theorem 15**: the factorization `A¹(𝔻) = A²(𝔻) · A²(𝔻)` is not norm-preserving. -/
theorem factorization_not_norm_preserving :
    ∃ f : (Unit → ℂ) → ℂ, MemBergmanPoly 2 1 f ∧ ∀ g h : (Unit → ℂ) → ℂ, MemBergmanPoly 2 2 g →
      MemBergmanPoly 2 2 h → f =ᵐ[polyMeasure Unit 2] g * h →
        polyNorm 2 1 f < polyNorm 2 2 g * polyNorm 2 2 h := by
  sorry

/-- **Theorem 15**: the weak factorization `A¹(𝔻^∞) = A²(𝔻^∞) ⊙ A²(𝔻^∞)` does not hold. -/
theorem exists_weakNorm_eq_top :
    ∃ f : (ℕ → ℂ) → ℂ, MemBergmanPoly 2 1 f ∧ weakNorm f = ∞ := by
  sorry

end ContractiveBergman
