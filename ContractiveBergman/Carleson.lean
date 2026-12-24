/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Diagonal
public import ContractiveBergman.Dirichlet

/-!
# Carleson measures on the infinite polydisc: Section 5
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {ι : Type*}

/-- The Poisson extension is given by the Poisson kernel. -/
theorem trigFun_eq_integral (c : (ι →₀ ℤ) →₀ ℂ) (s : Finset ι) (hs : ∀ κ ∈ c.support, κ.support ⊆ s)
    {w : ι → ℂ} (hw : ∀ i ∈ s, ‖w i‖ < 1) :
    trigFun c w = ∫ z, trigFun c z *
      ((∏ i ∈ s, (1 - ‖w i‖ ^ 2) / ‖1 - conj (z i) * w i‖ ^ 2 : ℝ) : ℂ) ∂polyMeasure ι 1 := by
  sorry

/-- The monomials are orthonormal on the torus. -/
theorem polyNorm_trigFun_sq (c : (ι →₀ ℤ) →₀ ℂ) :
    polyNorm 1 2 (trigFun c) ^ 2 = ∑ κ ∈ c.support, ‖c κ‖ₑ ^ 2 := by
  sorry

/-- The measure of Theorem 22 is carried by the open polydisc. -/
theorem ae_norm_lt_one_diagonalMeasure : ∀ᵐ z ∂diagonalMeasure, ∀ j, ‖z j‖ < 1 := by
  sorry

/-- The measure of Theorem 24 is carried by the open polydisc. -/
theorem ae_norm_lt_one_segmentMeasure : ∀ᵐ z ∂segmentMeasure, ∀ p, ‖z p‖ < 1 := by
  sorry

/-- **Lemma 21**: `D` is not a contraction from `H^p(𝔻²)` to `A^p(𝔻)` for `0 < p < 2`. -/
theorem lemma21 {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    ∃ P : MvPolynomial (Unit × Fin 2) ℂ,
      polyNorm 1 p (polyFun P) < polyNorm 2 p (polyFun (diagonal P)) := by
  sorry

/-- The remark after Lemma 21: `D` is a contraction if `p` is an even integer. -/
theorem polyNorm_diagonal_even_le {k : ℕ} (hk : 1 ≤ k) (P : MvPolynomial (ι × Fin 2) ℂ) :
    polyNorm 2 (2 * k) (polyFun (diagonal P)) ≤ polyNorm 1 (2 * k) (polyFun P) := by
  sorry

/-- **Theorem 22**: `μ_∞` is an `H^p`-Carleson measure if `p` is an even integer. -/
theorem isHardyCarleson_diagonalMeasure {k : ℕ} (hk : 1 ≤ k) :
    IsHardyCarleson (2 * k) diagonalMeasure := by
  sorry

/-- **Theorem 22**: `μ_∞` is not an `H^p`-Carleson measure if `0 < p < 2`. -/
theorem not_isHardyCarleson_diagonalMeasure {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    ¬ IsHardyCarleson p diagonalMeasure := by
  sorry

/-- **Lemma 23**: `D ∘ 𝒫` is not a contraction from `L²(𝕋²)` to `L²(𝔻)`. -/
theorem lemma23 :
    ∃ c : (Unit × Fin 2 →₀ ℤ) →₀ ℂ, polyNorm 1 2 (trigFun c) = 1 ∧
      polyNorm 2 2 (fun w : Unit → ℂ ↦ trigFun c fun x ↦ w x.1) ^ 2 = 43 / 36 := by
  sorry

/-- The measure of Theorem 22 is not an `L²`-Carleson measure. -/
theorem not_isLebesgueCarleson_diagonalMeasure : ¬ IsLebesgueCarleson 2 diagonalMeasure := by
  sorry

/-- **Theorem 24**: `μ_∞` is an `H²`-Carleson measure. -/
theorem isHardyCarleson_segmentMeasure : IsHardyCarleson 2 segmentMeasure := by
  sorry

/-- **Theorem 24**: `μ_∞` is not an `L²`-Carleson measure. -/
theorem not_isLebesgueCarleson_segmentMeasure : ¬ IsLebesgueCarleson 2 segmentMeasure := by
  sorry

end ContractiveBergman
