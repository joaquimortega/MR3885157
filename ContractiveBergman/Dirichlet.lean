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
# Bergman spaces of Dirichlet series: Theorems 10, 11 and 12
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {p q : ℝ} {a : ℕ → ℂ} {F : (Nat.Primes → ℂ) → ℂ}

/-- The pointwise estimate (21) in the half-plane `ℂ_{1/2}`. -/
theorem IsBohrLift.enorm_tsum_le (hp : 0 < p) (h : IsBohrLift p a F) {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun n : ℕ ↦ a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)) ∧
      ‖∑' n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖ₑ ≤
        ENNReal.ofReal ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(2 * s.re))) ^ (2 / p)) *
          polyNorm 2 p F := by
  sorry

/-- The constant in the pointwise estimate (21) is the best possible at every point. -/
theorem exists_isBohrLift_lt_enorm_tsum (hp : 0 < p) {s : ℂ} (hs : 1 / 2 < s.re) {c : ℝ}
    (hc : c < (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(2 * s.re))) ^ (2 / p)) :
    ∃ (a : ℕ → ℂ) (F : (Nat.Primes → ℂ) → ℂ), IsBohrLift p a F ∧ polyNorm 2 p F ≤ 1 ∧
      ENNReal.ofReal c < ‖∑' n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖ₑ := by
  sorry

/-- The formula for the norm of `A^p_{α,i}(ℂ_{1/2})`: the image of `m_α` under the conformal map
`𝒯`. -/
theorem map_cayley_discMeasure {α : ℝ} (hα : 1 < α) :
    (discMeasure α).map cayley = halfPlaneMeasure α := by
  sorry

/-- **Theorem 10**, inequality (22). -/
theorem theorem10_coeff (h : IsBohrLift 1 a F) :
    (∑' n : ℕ, ‖a (n + 1)‖ₑ ^ 2 / ENNReal.ofReal (divisorFun 4 (n + 1))) ^ (1 / 2 : ℝ) ≤
      polyNorm 2 1 F := by
  sorry

/-- The embedding of Olsen used in Theorem 10, with an elementary proof. -/
theorem lintegral_halfPlane_le :
    ∃ C : ℝ≥0, ∀ a : ℕ → ℂ, ∫⁻ s, ‖∑' n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖ₑ ^ 2
        ∂halfPlaneMeasure 4 ≤
      C * ∑' n : ℕ, ‖a (n + 1)‖ₑ ^ 2 / ENNReal.ofReal (divisorFun 4 (n + 1)) := by
  sorry

/-- **Theorem 10**, the inequality in the half-plane. -/
theorem theorem10_halfPlane :
    ∃ C : ℝ≥0, ∀ (a : ℕ → ℂ) (F : (Nat.Primes → ℂ) → ℂ), IsBohrLift 1 a F →
      (∫⁻ s, ‖∑' n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖ₑ ^ 2
        ∂halfPlaneMeasure 4) ^ (1 / 2 : ℝ) ≤ C * polyNorm 2 1 F := by
  sorry

/-- **Theorem 11**, first part: `T_ε` is bounded from `𝒜^p` to `𝒜^q` for every `ε > 0`. -/
theorem theorem11_bounded (hp : 0 < p) (hpq : p ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ (a : ℕ → ℂ) (F : (Nat.Primes → ℂ) → ℂ), IsBohrLift p a F →
      ∃ G, IsBohrLift q (fun n ↦ a n * (n : ℂ) ^ (-ε : ℂ)) G ∧
        polyNorm 2 q G ≤ C * polyNorm 2 p F := by
  sorry

/-- **Theorem 11**, second part: `T_ε` is contractive if and only if `2^{-ε} ≤ √(p/q)`. -/
theorem theorem11_contractive_iff (hp : 0 < p) (hpq : p ≤ q) {ε : ℝ} (hε : 0 < ε) :
    (∀ (a : ℕ → ℂ) (F : (Nat.Primes → ℂ) → ℂ), IsBohrLift p a F →
      ∃ G, IsBohrLift q (fun n ↦ a n * (n : ℂ) ^ (-ε : ℂ)) G ∧ polyNorm 2 q G ≤ polyNorm 2 p F) ↔
      (2 : ℝ) ^ (-ε) ≤ √(p / q) := by
  sorry

/-- **Theorem 12**, second part, for every `0 < p ≤ 2` (in the paper `p = 2/(1 + n/2)`). -/
theorem theorem12 (hp : 0 < p) (hp2 : p ≤ 2) (h : IsBohrLift p a F) :
    (∑' n : ℕ, ‖a (n + 1)‖ₑ ^ 2 / ENNReal.ofReal (divisorFun (4 / p) (n + 1))) ^ (1 / 2 : ℝ) ≤
      polyNorm 2 p F := by
  sorry

/-- **Theorem 12**, first part. -/
theorem theorem12_moebius (hp : 0 < p) (hp2 : p ≤ 2) (h : IsBohrLift p a F) :
    (∑' n : ℕ, ‖a (n + 1)‖ₑ ^ 2 * ‖ArithmeticFunction.moebius (n + 1)‖ₑ /
      ENNReal.ofReal (divisorFun (4 / p) (n + 1))) ^ (1 / 2 : ℝ) ≤ polyNorm 2 p F := by
  sorry

end ContractiveBergman
