/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.OneVar

/-!
# The coefficients `c_α(κ)` in several variables

`c_α(κ) = ∏ᵢ c_α(κᵢ)` for a finitely supported multi-index `κ` (Bayart, Brevig, Haimi,
Ortega-Cerdà and Perfekt, Trans. Amer. Math. Soc. 371 (2019), §3): positivity, the case `α = 1`,
the convolution formula `c_α * c_β = c_{α+β}` and the inequality `c_4 ≤ c_2³`.
-/

@[expose] public section

namespace ContractiveBergman

variable {ι : Type*} {α : ℝ}

/-- The coefficients `c_α(κ)` are positive. -/
theorem multiCoeff_pos (hα : 0 < α) (κ : ι →₀ ℕ) : 0 < multiCoeff α κ :=
  Finset.prod_pos fun _ _ ↦ binomCoeff_pos hα _

/-- On the torus all the coefficients are `1`. -/
theorem multiCoeff_one (κ : ι →₀ ℕ) : multiCoeff 1 κ = 1 :=
  Finset.prod_eq_one fun _ _ ↦ Finset.prod_eq_one fun j _ ↦ by
    rw [add_comm]
    exact div_self (by positivity)

/-- Formula (4) in several variables: `c_α * c_β = c_{α+β}`. -/
theorem sum_antidiagonal_multiCoeff [DecidableEq ι] (α β : ℝ) (μ : ι →₀ ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal μ, multiCoeff α x.1 * multiCoeff β x.2 =
      multiCoeff (α + β) μ := by
  have hsub : ∀ (γ : ℝ) (ν : ι →₀ ℕ), ν ≤ μ →
      multiCoeff γ ν = ∏ i ∈ μ.support, binomCoeff γ (ν i) := fun γ ν hν ↦
    Finsupp.prod_of_support_subset ν (Finsupp.support_mono hν) _ fun _ _ ↦ by simp [binomCoeff]
  have hR : multiCoeff (α + β) μ =
      ∏ i ∈ μ.support, ∑ x ∈ Finset.HasAntidiagonal.antidiagonal (μ i),
        binomCoeff α x.1 * binomCoeff β x.2 := by
    rw [hsub _ μ le_rfl]
    exact Finset.prod_congr rfl fun i _ ↦ (sum_antidiagonal_binomCoeff α β (μ i)).symm
  rw [hR, Finset.prod_sum]
  refine Finset.sum_bij' (fun x _ i _ ↦ (x.1 i, x.2 i))
    (fun q _ ↦ (Finsupp.indicator μ.support fun i h ↦ (q i h).1,
      Finsupp.indicator μ.support fun i h ↦ (q i h).2)) ?_ ?_ ?_ ?_ ?_
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    refine Finset.mem_pi.2 fun i _ ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal, ← hx, Finsupp.add_apply]
  · intro q hq
    rw [Finset.mem_pi] at hq
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    ext i
    by_cases hi : i ∈ μ.support
    · simpa [Finsupp.indicator_of_mem hi] using hq i hi
    · have h0 : μ i = 0 := Finsupp.notMem_support_iff.1 hi
      simp [Finsupp.indicator_of_notMem hi, h0]
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    have h0 : ∀ i ∉ μ.support, x.1 i = 0 ∧ x.2 i = 0 := fun i hi ↦ by
      have := DFunLike.congr_fun hx i
      rw [Finsupp.add_apply, Finsupp.notMem_support_iff.1 hi] at this
      omega
    refine Prod.ext (Finsupp.ext fun i ↦ ?_) (Finsupp.ext fun i ↦ ?_)
    all_goals
      by_cases hi : i ∈ μ.support
      · simp [Finsupp.indicator_of_mem hi]
      · simp [Finsupp.indicator_of_notMem hi, h0 i hi]
  · intro q _
    funext i hi
    simp [Finsupp.indicator_of_mem hi]
  · intro x hx
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [hsub α x.1 (hx ▸ le_self_add), hsub β x.2 (hx ▸ le_add_self), ← Finset.prod_mul_distrib]
    exact (Finset.prod_attach μ.support fun i ↦ binomCoeff α (x.1 i) * binomCoeff β (x.2 i)).symm

/-- `c_4 ≤ c_2³`. -/
theorem multiCoeff_four_le (κ : ι →₀ ℕ) : multiCoeff 4 κ ≤ multiCoeff 2 κ ^ 3 := by
  have h2 : ∀ k : ℕ, binomCoeff 2 k = k + 1 := fun k ↦ by
    induction k with
    | zero => simp [binomCoeff]
    | succ k ih =>
      rw [binomCoeff, Finset.prod_range_succ, ← binomCoeff, ih]
      push_cast
      field_simp
      ring
  have h4 : ∀ k : ℕ, binomCoeff 4 k ≤ binomCoeff 2 k ^ 3 := fun k ↦ by
    induction k with
    | zero => simp [binomCoeff]
    | succ k ih =>
      have hk : (0 : ℝ) ≤ k := k.cast_nonneg
      rw [h2] at ih ⊢
      rw [binomCoeff, Finset.prod_range_succ, ← binomCoeff]
      calc binomCoeff 4 k * ((4 + k) / (k + 1))
          ≤ (k + 1) ^ 3 * ((4 + k) / (k + 1)) := by gcongr
        _ = (k + 1) ^ 2 * (4 + k) := by field_simp
        _ ≤ (((k + 1 : ℕ) : ℝ) + 1) ^ 3 := by push_cast; nlinarith
  unfold multiCoeff Finsupp.prod
  rw [← Finset.prod_pow]
  exact Finset.prod_le_prod₀ (fun _ _ ↦ (binomCoeff_pos four_pos _).le) fun _ _ ↦ h4 _

end ContractiveBergman
