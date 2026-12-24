/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.OneVar

/-!
# General divisor functions
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {α β : ℝ}

/-- `κ ↦ ∏ p^{κ_p}` is a bijection onto the positive integers. -/
theorem bijOn_primeProd : BijOn primeProd univ {n | n ≠ 0} := by
  sorry

/-- `c_α(κ(n)) = d_α(n)`. -/
theorem divisorFun_primeProd (α : ℝ) (κ : Nat.Primes →₀ ℕ) :
    divisorFun α (primeProd κ) = multiCoeff α κ := by
  sorry

/-- Formula (19), for real `s > 1`. -/
theorem hasSum_divisorFun (hα : 0 ≤ α) {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ ↦ divisorFun α (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-s))
      ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)) ^ α) := by
  sorry

/-- Formula (20); in the paper `d_{αβ}` is a misprint for `d_{α+β}`. -/
theorem sum_divisorsAntidiagonal_divisorFun (α β : ℝ) {l : ℕ} (hl : l ≠ 0) :
    ∑ x ∈ l.divisorsAntidiagonal, divisorFun α x.1 * divisorFun β x.2 = divisorFun (α + β) l := by
  sorry

/-- `d_2` is the usual divisor function. -/
theorem divisorFun_two {n : ℕ} (hn : n ≠ 0) : divisorFun 2 n = n.divisors.card := by
  sorry

/-- For an integer `k`, `d_k(n)` is the number of ways to write `n` as a product of `k` positive
integers. -/
theorem divisorFun_natCast (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    divisorFun k n = Nat.card {x : Fin k → ℕ // ∏ i, x i = n} := by
  sorry

/-- `d_α(n) = α^{Ω(n)}` when `n` is square-free. -/
theorem divisorFun_of_squarefree {n : ℕ} (hn : Squarefree n) :
    divisorFun α n = α ^ ArithmeticFunction.cardFactors n := by
  sorry

/-- `d_4 ≤ d³`, used in Theorem 17. -/
theorem divisorFun_four_le (n : ℕ) : divisorFun 4 n ≤ divisorFun 2 n ^ 3 := by
  sorry

/-- An elementary bound that replaces the asymptotic formula (26). -/
theorem sum_divisorFun_div_le (hα : 0 ≤ α) {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, divisorFun α n / n ≤ Real.exp 1 * (1 + Real.log x) ^ α := by
  sorry

/-- The sums of `d_{α+1}`. -/
theorem sum_divisorFun_add_one_le (hα : 0 ≤ α) {x : ℝ} (hx : 2 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, divisorFun (α + 1) n ≤ Real.exp 1 * x * (1 + Real.log x) ^ α := by
  sorry

/-- The sum of `d_α(n) / n` over the blocks `2^j ≤ 1 + log n < 2^{j+1}`. -/
theorem sum_divisorFun_block_le (hα : 0 ≤ α) (j : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ≠ 0 ∧ 1 + Real.log n < 2 ^ (j + 1)) :
    ∑ n ∈ s, divisorFun α n / n ≤ Real.exp 1 * (2 ^ (j + 1)) ^ α := by
  sorry

/-- An elementary Schur test for sums over the integers. -/
theorem sum_sum_mul_le_of_schur {κ : Type*} (s : Finset κ) (K : κ → κ → ℝ) (hK : ∀ i j, 0 ≤ K i j)
    (hsymm : ∀ i j, K i j = K j i) (g : κ → ℝ) (hg : ∀ i, 0 < g i) (C : ℝ)
    (h : ∀ i ∈ s, ∑ j ∈ s, K i j * g i / g j ≤ C) (x y : κ → ℝ) (hx : ∀ i, 0 ≤ x i)
    (hy : ∀ i, 0 ≤ y i) :
    ∑ i ∈ s, ∑ j ∈ s, K i j * x i * y j ≤ C * √(∑ i ∈ s, x i ^ 2) * √(∑ i ∈ s, y i ^ 2) := by
  sorry

/-- The remark after Theorem 12: `∑ |μ(n)| n^{-s} = ζ(s) / ζ(2s)`. -/
theorem hasSum_abs_moebius {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ ((|ArithmeticFunction.moebius n| : ℤ) : ℂ) * (n : ℂ) ^ (-s))
      (riemannZeta s / riemannZeta (2 * s)) := by
  sorry

end ContractiveBergman
