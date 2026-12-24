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

For `α ≥ 1`, `f ↦ f(r ·)` is a contraction from `A^{2α/(α+1)}_α(𝔻)` to `A²_α(𝔻)` if and only if
`r² ≤ α / (α + 1)` (`dilation_two_iff`); remark after Theorem 6 of Bayart, Brevig, Haimi,
Ortega-Cerdà and Perfekt, Trans. Amer. Math. Soc. 371 (2019). The paper prints the inverse
condition (see item 1.7 of `NOTEBOOK.md`). The proof does not use Theorem 6 in the direction of
sufficiency: it is the inclusion `A^{2α/(α+1)}_α ⊂ A²_{α+1}` and a comparison of coefficients.
See `blueprint/M04_Sphere.md`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

/-- `(α/(α+1))^k (α+k)/α ≤ 1`, in the form `x^k c_{α+1}(k) ≤ c_α(k)` for
`x ≤ α/(α+1)`. -/
private lemma pow_mul_binomCoeff_le {α x : ℝ} (hα : 1 ≤ α) (hx0 : 0 ≤ x)
    (hx : x ≤ α / (α + 1)) (k : ℕ) : x ^ k * binomCoeff (α + 1) k ≤ binomCoeff α k := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hratio : ∀ k : ℕ, binomCoeff (α + 1) k = binomCoeff α k * ((α + k) / α) := by
    intro k
    induction k with
    | zero => simp [binomCoeff, hα0.ne']
    | succ k ih =>
      have h1 : binomCoeff (α + 1) (k + 1) =
          binomCoeff (α + 1) k * ((α + 1 + k) / (k + 1)) := Finset.prod_range_succ _ _
      have h2 : binomCoeff α (k + 1) = binomCoeff α k * ((α + k) / (k + 1)) :=
        Finset.prod_range_succ _ _
      rw [h1, h2, ih]
      push_cast
      field_simp
      ring
  have hbern : x ^ k * ((α + k) / α) ≤ 1 := by
    have h1 : 1 + (k : ℝ) * (1 / α) ≤ (1 + 1 / α) ^ k :=
      one_add_mul_le_pow (by
        have : (0 : ℝ) ≤ 1 / α := by positivity
        linarith) k
    have h2 : (α + k) / α = 1 + (k : ℝ) * (1 / α) := by
      field_simp
    have h3 : x * (1 + 1 / α) ≤ 1 := by
      rw [le_div_iff₀ (by positivity)] at hx
      rw [show x * (1 + 1 / α) = x * (α + 1) / α by field_simp, div_le_one hα0]
      exact hx
    calc x ^ k * ((α + k) / α) ≤ x ^ k * (1 + 1 / α) ^ k := by
          rw [h2]
          exact mul_le_mul_of_nonneg_left h1 (pow_nonneg hx0 k)
      _ = (x * (1 + 1 / α)) ^ k := (mul_pow _ _ _).symm
      _ ≤ 1 := pow_le_one₀ (mul_nonneg hx0 (by positivity)) h3
  rw [hratio, mul_left_comm]
  exact mul_le_of_le_one_right (binomCoeff_pos hα0 k).le hbern

/-- The remark after Theorem 6, with the correct condition `r² ≤ α/(α + 1)`, for all `α ≥ 1`. -/
theorem dilation_two_iff {α r : ℝ} (hα : 1 ≤ α) (hr : r ∈ Icc (0 : ℝ) 1) :
    (∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      bergmanNorm α 2 (fun w ↦ f (r * w)) ≤ bergmanNorm α (2 * α / (α + 1)) f) ↔
      r ^ 2 ≤ α / (α + 1) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  have hp : 0 < 2 * α / (α + 1) := by positivity
  have hp2 : 2 * α / (α + 1) ≤ 2 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  have hsq : 2 * α / (α + 1) / 2 = α / (α + 1) := by ring
  constructor
  · intro h
    have h1 := le_sqrt_of_contractive hα hp hp2 hr fun P ↦ h _ P.differentiable.differentiableOn
    rw [hsq] at h1
    exact (Real.le_sqrt hr.1 (by positivity)).1 h1
  · intro h f hf
    -- the general inclusion
    have hinc : bergmanNorm (α + 1) 2 f ≤ bergmanNorm α (2 * α / (α + 1)) f := by
      refine bergmanNorm_le_bergmanNorm hp hp2 hα (by linarith) (le_of_eq ?_) hf
      field_simp
    refine le_trans ?_ hinc
    obtain ⟨a, ha⟩ : ∃ a : ℕ → ℂ, ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun j ↦ a j * w ^ j) (f w) := by
      refine ⟨fun j ↦ (j.factorial : ℂ)⁻¹ * iteratedDeriv j f 0, fun w hw ↦ ?_⟩
      have h := Complex.hasSum_taylorSeries_on_ball (c := 0) (r := 1) hf hw
      simpa only [sub_zero, smul_eq_mul, mul_assoc, mul_comm (w ^ _)] using h
    have har : ∀ w ∈ ball (0 : ℂ) 1,
        HasSum (fun j ↦ (a j * (r : ℂ) ^ j) * w ^ j) (f (r * w)) := fun w hw ↦ by
      have hrw : (r : ℂ) * w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hr.1]
        exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt (mem_ball_zero_iff.1 hw)
      simpa only [mul_pow, mul_assoc] using ha _ hrw
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [bergmanNorm_two_sq hα har, bergmanNorm_two_sq (by linarith : 1 ≤ α + 1) ha]
    refine CompleteLattice.summable.tsum_le_tsum (fun k ↦ ?_) CompleteLattice.summable
    have h1 := binomCoeff_pos hα0 k
    have h2 := binomCoeff_pos (show 0 < α + 1 by linarith) k
    rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_div_of_pos h1,
      ← ENNReal.ofReal_div_of_pos h2]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr.1, mul_pow, ← pow_mul, mul_comm k 2,
      pow_mul, div_le_div_iff₀ h1 h2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (pow_mul_binomCoeff_le hα (sq_nonneg r) h k) (sq_nonneg _)

end ContractiveBergman
