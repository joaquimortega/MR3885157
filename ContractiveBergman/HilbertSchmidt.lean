/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Polydisc
public import ContractiveBergman.WeakProduct.Polynomials

/-!
# Hilbert–Schmidt forms: Theorem 17

Section 4 of the paper (Bayart, Brevig, Haimi, Ortega-Cerdà and Perfekt, MR3885157).  The square of
the Hilbert–Schmidt norm of `H_φ` on `A²_α(𝔻^ι)`, grouped by the total degree of the monomials, is
a weighted sum of the squares of the coefficients of the symbol (`hilbertSchmidtSq_two`,
`hilbertSchmidtSq_one`).  By the Cauchy–Schwarz inequality and the contraction `A¹ → A²_4`, a
Hilbert–Schmidt form on `A²` has a symbol which is bounded on `A¹`.  A Hilbert–Schmidt form on `H²`
is Hilbert–Schmidt on `A²`, and the converse fails in infinitely many variables.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

open WeakProduct

variable {ι : Type*}

/-- The square of the Hilbert–Schmidt norm on `A²_α(𝔻^ι)`, grouped by the total degree. -/
private theorem hilbertSchmidtSq_eq_tsum {α : ℝ} (hα : 0 < α) (ρ : (ι →₀ ℕ) → ℂ) :
    hilbertSchmidtSq α ρ =
      ∑' μ, ‖ρ μ‖ₑ ^ 2 * ENNReal.ofReal (multiCoeff (α + α) μ / multiCoeff α μ ^ 2) := by
  classical
  have hc := multiCoeff_pos (ι := ι) hα
  let F : (ι →₀ ℕ) × (ι →₀ ℕ) → ℝ≥0∞ := fun x ↦
    ‖ρ (x.1 + x.2)‖ₑ ^ 2 *
      ENNReal.ofReal (multiCoeff α x.1 * multiCoeff α x.2 / multiCoeff α (x.1 + x.2) ^ 2)
  have hF : hilbertSchmidtSq α ρ = ∑' x, F x := by
    rw [tsum_prod', hilbertSchmidtSq]
    refine tsum_congr fun κ ↦ tsum_congr fun l ↦ ?_
    have h : ‖(√(multiCoeff α κ) : ℂ) * (√(multiCoeff α l) : ℂ) / (multiCoeff α (κ + l) : ℂ)‖ₑ ^ 2
        = ENNReal.ofReal (multiCoeff α κ * multiCoeff α l / multiCoeff α (κ + l) ^ 2) := by
      rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_div, norm_mul,
        Complex.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_of_nonneg (hc _).le, div_pow, mul_pow, Real.sq_sqrt (hc _).le,
        Real.sq_sqrt (hc _).le]
    rw [MvPolynomial.monomial_mul_monomial, symbolPairing_monomial, mul_div_right_comm, eNorm_mul,
      mul_pow, h, mul_comm]
  rw [hF, ← (Finset.HasAntidiagonal.sigmaAntidiagonalEquivProd (A := ι →₀ ℕ)).tsum_eq, tsum_sigma']
  refine tsum_congr fun μ ↦ ?_
  refine (Finset.tsum_subtype (Finset.HasAntidiagonal.antidiagonal μ) F).trans ?_
  rw [← sum_antidiagonal_multiCoeff α α μ, Finset.sum_div,
    ENNReal.ofReal_sum_of_nonneg fun x _ ↦
      div_nonneg (mul_nonneg (hc _).le (hc _).le) (sq_nonneg _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  simp only [F, Finset.HasAntidiagonal.mem_antidiagonal.1 hx]

/-- The Hilbert–Schmidt norm on `A²(𝔻^ι)`. -/
theorem hilbertSchmidtSq_two (ρ : (ι →₀ ℕ) → ℂ) :
    hilbertSchmidtSq 2 ρ =
      ∑' κ, ‖ρ κ‖ₑ ^ 2 * ENNReal.ofReal (multiCoeff 4 κ / multiCoeff 2 κ ^ 2) := by
  rw [hilbertSchmidtSq_eq_tsum two_pos, show (2 : ℝ) + 2 = 4 by norm_num]

/-- The Hilbert–Schmidt norm on `H²(𝔻^ι)`. -/
theorem hilbertSchmidtSq_one (ρ : (ι →₀ ℕ) → ℂ) :
    hilbertSchmidtSq 1 ρ = ∑' κ, ‖ρ κ‖ₑ ^ 2 * ENNReal.ofReal (multiCoeff 2 κ) := by
  rw [hilbertSchmidtSq_eq_tsum one_pos, one_add_one_eq_two]
  simp only [multiCoeff_one, one_pow, div_one]

/-- **Theorem 17**: the symbol of a Hilbert–Schmidt form on `A²` defines a bounded functional on
`A¹`, with the norm bounded by the Hilbert–Schmidt norm. -/
theorem functionalNorm_sq_le_hilbertSchmidtSq (ρ : (ι →₀ ℕ) → ℂ) :
    functionalNorm 1 ρ ^ 2 ≤ hilbertSchmidtSq 2 ρ := by
  have key : ∀ P : MvPolynomial ι ℂ, polyNorm 2 1 (polyFun P) ≤ 1 →
      ‖symbolPairing 2 ρ P‖ₑ ^ 2 ≤ hilbertSchmidtSq 2 ρ := by
    intro P hP
    have h2 := multiCoeff_pos (ι := ι) (α := 2) two_pos
    have h4 := multiCoeff_pos (ι := ι) (α := 4) four_pos
    set A : ℝ := ∑ κ ∈ P.support, ‖P.coeff κ‖ ^ 2 / multiCoeff 4 κ with hA
    set B : ℝ := ∑ κ ∈ P.support, ‖ρ κ‖ ^ 2 * (multiCoeff 4 κ / multiCoeff 2 κ ^ 2) with hB
    have hAn : ∀ κ ∈ P.support, 0 ≤ ‖P.coeff κ‖ ^ 2 / multiCoeff 4 κ :=
      fun κ _ ↦ div_nonneg (sq_nonneg _) (h4 κ).le
    have hBn : ∀ κ ∈ P.support, 0 ≤ ‖ρ κ‖ ^ 2 * (multiCoeff 4 κ / multiCoeff 2 κ ^ 2) :=
      fun κ _ ↦ mul_nonneg (sq_nonneg _) (div_nonneg (h4 κ).le (sq_nonneg _))
    have hCS : ‖symbolPairing 2 ρ P‖ ^ 2 ≤ A * B := by
      refine le_trans (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2)
        (Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _ hAn hBn fun κ _ ↦ le_of_eq ?_)
      rw [norm_div, norm_mul, Complex.norm_of_nonneg (h2 κ).le]
      have := (h2 κ).ne'
      have := (h4 κ).ne'
      field_simp
    have hA1 : ENNReal.ofReal A ≤ 1 := by
      have h := polyNorm_le_polyNorm (ι := ι) (p := 1) (q := 2) (α := 2) (β := 4) one_pos
        one_le_two one_le_two (by norm_num) (by norm_num) P
      have e : ENNReal.ofReal A = polyNorm 4 2 (polyFun P) ^ 2 := by
        rw [polyNorm_two_sq_polyFun (by norm_num), hA, ENNReal.ofReal_sum_of_nonneg hAn]
        refine Finset.sum_congr rfl fun κ _ ↦ ?_
        rw [ENNReal.ofReal_div_of_pos (h4 κ), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      rw [e]
      exact pow_le_one (h.trans hP) 2
    have hB1 : ENNReal.ofReal B ≤ hilbertSchmidtSq 2 ρ := by
      rw [hilbertSchmidtSq_two, hB, ENNReal.ofReal_sum_of_nonneg hBn]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun κ _ ↦ ?_)) (sum_le_tsum P.support)
      rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    calc ‖symbolPairing 2 ρ P‖ₑ ^ 2 = ENNReal.ofReal (‖symbolPairing 2 ρ P‖ ^ 2) := by
          rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
      _ ≤ ENNReal.ofReal (A * B) := ENNReal.ofReal_le_ofReal hCS
      _ = ENNReal.ofReal A * ENNReal.ofReal B := ENNReal.ofReal_mul (Finset.sum_nonneg hAn)
      _ ≤ 1 * hilbertSchmidtSq 2 ρ := mul_le_mul' hA1 hB1
      _ = hilbertSchmidtSq 2 ρ := one_mul _
  have h : functionalNorm 1 ρ ≤ hilbertSchmidtSq 2 ρ ^ (2⁻¹ : ℝ) :=
    iSup₂_le fun P hP ↦ (ENNReal.le_rpow_inv_iff two_pos).2 (by
      rw [ENNReal.rpow_two]
      exact key P hP)
  rw [← ENNReal.rpow_two]
  exact (ENNReal.le_rpow_inv_iff two_pos).1 h

/-- **Theorem 17**: a Hilbert–Schmidt form on `H²` is Hilbert–Schmidt on `A²`. -/
theorem hilbertSchmidtSq_two_le_one (ρ : (ι →₀ ℕ) → ℂ) :
    hilbertSchmidtSq 2 ρ ≤ hilbertSchmidtSq 1 ρ := by
  rw [hilbertSchmidtSq_two, hilbertSchmidtSq_one]
  refine tsum_le_tsum fun κ ↦ mul_le_mul_right (ENNReal.ofReal_le_ofReal ?_) _
  rw [div_le_iff₀ (pow_pos (multiCoeff_pos two_pos κ) 2), ← pow_succ']
  exact multiCoeff_four_le κ

/-- **Theorem 17**: the converse does not hold in infinitely many variables. -/
theorem exists_hilbertSchmidt_two_not_one :
    ∃ ρ : (ℕ →₀ ℕ) → ℂ, hilbertSchmidtSq 2 ρ < ∞ ∧ hilbertSchmidtSq 1 ρ = ∞ := by
  classical
  let e : ℕ → (ℕ →₀ ℕ) := fun j ↦ Finsupp.indicator (Finset.range (j + 1)) fun _ _ ↦ 1
  have hsupp : ∀ j, (e j).support = Finset.range (j + 1) := fun j ↦ by
    ext i
    simp [e, Finsupp.indicator_apply]
  have he : Function.Injective e := fun j k h ↦ by
    have := congrArg (fun κ ↦ κ.support.card) h
    simpa [hsupp] using this
  have hc : ∀ (α : ℝ) j, multiCoeff α (e j) = α ^ (j + 1) := fun α j ↦ by
    have h1 : ∀ i ∈ Finset.range (j + 1), binomCoeff α (e j i) = α := fun i hi ↦ by
      have : e j i = 1 := by
        simp only [e, Finsupp.indicator_apply]
        rw [dite_eq_left hi]
      simp [this, binomCoeff]
    rw [multiCoeff, Finsupp.prod, hsupp, Finset.prod_congr rfl h1, Finset.prod_const,
      Finset.card_range]
  let ρ : (ℕ →₀ ℕ) → ℂ := Function.extend e (fun j ↦ (((j + 1 : ℕ) : ℝ)⁻¹ : ℂ)) 0
  have hρ : ∀ j, ‖ρ (e j)‖ₑ ^ 2 = ENNReal.ofReal ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) := fun j ↦ by
    simp only [ρ, he.extend_apply]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), norm_inv,
      Complex.norm_of_nonneg (Nat.cast_nonneg _), inv_pow]
  have hsum : ∀ w : (ℕ →₀ ℕ) → ℝ≥0∞,
      ∑' μ, ‖ρ μ‖ₑ ^ 2 * w μ = ∑' j, ‖ρ (e j)‖ₑ ^ 2 * w (e j) := fun w ↦ by
    refine (he.tsum_eq (f := fun μ ↦ ‖ρ μ‖ₑ ^ 2 * w μ) fun μ hμ ↦ ?_).symm
    by_contra h
    apply hμ
    have : ρ μ = 0 := Function.extend_apply' _ _ _ h
    simp [this]
  refine ⟨ρ, ?_, ?_⟩
  · have h1 : ∀ j, ‖ρ (e j)‖ₑ ^ 2 *
        ENNReal.ofReal (multiCoeff 4 (e j) / multiCoeff 2 (e j) ^ 2) =
        ENNReal.ofReal ((((j + 1 : ℕ) : ℝ) ^ 2)⁻¹) := fun j ↦ by
      have : (4 : ℝ) ^ (j + 1) / (2 ^ (j + 1)) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [hρ, hc, hc, this, ENNReal.ofReal_one, mul_one]
    rw [hilbertSchmidtSq_two, hsum, tsum_congr h1]
    have hs : Summable fun j : ℕ ↦ (((j + 1 : ℕ) : ℝ) ^ 2)⁻¹ :=
      (summable_nat_add_iff 1).2 (Real.summable_nat_pow_inv.2 one_lt_two)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ by positivity) hs]
    exact ENNReal.ofReal_lt_top
  · have hpow : ∀ n : ℕ, 3 ≤ n → n ^ 2 ≤ 2 * 2 ^ n := fun n hn ↦ by
      induction n, hn using Nat.le_induction with
      | base => norm_num
      | succ n hn ih =>
        have : (n + 1) ^ 2 ≤ 2 * n ^ 2 := by nlinarith
        rw [pow_succ 2 n]
        omega
    have hpow' : ∀ n : ℕ, n ^ 2 ≤ 2 * 2 ^ n := fun n ↦ by
      rcases lt_or_ge n 3 with h | h
      · interval_cases n <;> norm_num
      · exact hpow n h
    have h1 : ∀ j, ENNReal.ofReal (1 / 2) ≤
        ‖ρ (e j)‖ₑ ^ 2 * ENNReal.ofReal (multiCoeff 2 (e j)) := fun j ↦ by
      rw [hρ, hc, ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      rw [inv_mul_eq_div, le_div_iff₀ (by positivity)]
      have : (((j + 1 : ℕ) : ℝ)) ^ 2 ≤ 2 * 2 ^ (j + 1) := mod_cast hpow' (j + 1)
      linarith
    rw [hilbertSchmidtSq_one, hsum, eq_top_iff]
    refine le_trans (le_of_eq (ENNReal.tsum_const_eq_top_of_ne_zero (α := ℕ)
      (c := ENNReal.ofReal (1 / 2)) ?_).symm) (tsum_le_tsum h1)
    simp

end ContractiveBergman
