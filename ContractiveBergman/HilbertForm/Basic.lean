/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Polydisc
public import ContractiveBergman.DivisorFun
public import ContractiveBergman.Dirichlet.Basic

/-!
# The Hilbert type form: the matrix of the form, and dyadic blocks

Common part of the proofs of Theorems 13 and 16 of Bayart, Brevig, Haimi, Ortega-Cerdà and Perfekt,
*Contractive inequalities for Bergman spaces and multiplicative Hankel forms*: the matrix of the
form `H_φ(fg)` in the basis of the monomials; its entries for the symbol `hilbertSymbol`, which are
`k(mn)` with `k(n) = 1/(√n log² n)`; and the decomposition of a sum over the integers into the
blocks `2^j ≤ 1 + log n < 2^{j+1}`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

/-! ### The pairing with a symbol -/

section Pairing

variable {ι : Type*}

/-- The pairing with a symbol as a sum over any set containing the support. -/
theorem symbolPairing_eq_sum (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) (P : MvPolynomial ι ℂ)
    {s : Finset (ι →₀ ℕ)} (hs : P.support ⊆ s) :
    symbolPairing α ρ P = ∑ κ ∈ s, P.coeff κ * (ρ κ / multiCoeff α κ) := by
  rw [symbolPairing, ← Finset.sum_subset hs fun κ _ h ↦ by
    rw [MvPolynomial.notMem_support_iff.1 h, zero_mul]]
  exact Finset.sum_congr rfl fun κ _ ↦ mul_div_assoc _ _ _

/-- The pairing with a symbol as a linear map. -/
noncomputable def symbolPairingₗ (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) : MvPolynomial ι ℂ →ₗ[ℂ] ℂ :=
  (MvPolynomial.basisMonomials ι ℂ).constr ℂ fun κ ↦ ρ κ / multiCoeff α κ

/-- The value of `symbolPairingₗ` on a monomial. -/
theorem symbolPairingₗ_monomial (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) (κ : ι →₀ ℕ) (c : ℂ) :
    symbolPairingₗ α ρ (MvPolynomial.monomial κ c) = c * (ρ κ / multiCoeff α κ) := by
  have h : MvPolynomial.monomial κ c = c • MvPolynomial.basisMonomials ι ℂ κ := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, symbolPairingₗ, Module.Basis.constr_basis, smul_eq_mul]

/-- `symbolPairingₗ` is the pairing with the symbol. -/
theorem symbolPairingₗ_apply (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) (P : MvPolynomial ι ℂ) :
    symbolPairingₗ α ρ P = symbolPairing α ρ P := by
  conv_lhs => rw [P.as_sum]
  rw [map_sum, symbolPairing_eq_sum α ρ P Finset.Subset.rfl]
  exact Finset.sum_congr rfl fun κ _ ↦ symbolPairingₗ_monomial _ _ _ _

/-- The matrix of the Hankel form in the basis of the monomials. -/
theorem symbolPairing_mul_eq_sum (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) (f g : MvPolynomial ι ℂ) :
    symbolPairing α ρ (f * g) = ∑ κ ∈ f.support, ∑ l ∈ g.support,
      f.coeff κ * g.coeff l * (ρ (κ + l) / multiCoeff α (κ + l)) := by
  rw [← symbolPairingₗ_apply]
  conv_lhs => rw [f.as_sum, g.as_sum]
  simp only [Finset.sum_mul_sum, MvPolynomial.monomial_mul_monomial, map_sum,
    symbolPairingₗ_monomial]

/-- A bound for the norm (17) of a polynomial gives a bound for its coefficients. -/
theorem sum_norm_coeff_sq_div_le {α : ℝ} (hα : 1 ≤ α) (P : MvPolynomial ι ℂ)
    (hP : polyNorm α 2 (polyFun P) ≤ 1) (s : Finset (ι →₀ ℕ)) :
    ∑ κ ∈ s, ‖P.coeff κ‖ ^ 2 / multiCoeff α κ ≤ 1 := by
  classical
  have hc : ∀ κ : ι →₀ ℕ, 0 < multiCoeff α κ := multiCoeff_pos (one_pos.trans_le hα)
  have h1 : ∑ κ ∈ P.support, ‖P.coeff κ‖ ^ 2 / multiCoeff α κ ≤ 1 := by
    have h := pow_le_one₀ (n := 2) zero_le hP
    rwa [polyNorm_two_sq_polyFun_ofReal hα, ENNReal.ofReal_le_one] at h
  refine le_trans ?_ h1
  rw [← Finset.sum_filter_of_ne (s := s) (p := fun κ ↦ κ ∈ P.support)]
  · exact Finset.sum_le_sum_of_subset_of_nonneg (fun κ hκ ↦ (Finset.mem_filter.1 hκ).2)
      fun κ _ _ ↦ div_nonneg (sq_nonneg _) (hc κ).le
  · intro κ _ h
    refine MvPolynomial.mem_support_iff.2 fun h0 ↦ h ?_
    simp [h0]

end Pairing

/-! ### The symbol of the Hilbert type form -/

/-- `κ ↦ primeProd κ` turns sums into products. -/
theorem primeProd_add (κ l : Nat.Primes →₀ ℕ) : primeProd (κ + l) = primeProd κ * primeProd l :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ ↦ pow_add _

/-- `primeProd 0 = 1`. -/
theorem primeProd_zero : primeProd 0 = 1 := Finsupp.prod_zero_index

/-- `c_2(κ)` is the number of divisors of `primeProd κ`. -/
theorem multiCoeff_two_eq_card (κ : Nat.Primes →₀ ℕ) :
    multiCoeff 2 κ = (primeProd κ).divisors.card := by
  rw [← divisorFun_primeProd, divisorFun_two (primeProd_ne_zero κ)]

/-- The entries `k(n) = 1 / (√n log² n)` of the form, `n = mn'`. -/
noncomputable def hilbertKernel (n : ℕ) : ℝ := (√n * Real.log n ^ 2)⁻¹

/-- The entries of the form are nonnegative. -/
theorem hilbertKernel_nonneg (n : ℕ) : 0 ≤ hilbertKernel n := by
  unfold hilbertKernel
  positivity

/-- The coefficient of the symbol divided by the weight is the entry `k(n)`. -/
theorem hilbertSymbol_div (κ : Nat.Primes →₀ ℕ) :
    hilbertSymbol κ / (multiCoeff 2 κ : ℂ) = (hilbertKernel (primeProd κ) : ℂ) := by
  have h : ((primeProd κ).divisors.card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Finset.card_ne_zero.2
      (Nat.nonempty_divisors.2 (primeProd_ne_zero κ)))
  rw [hilbertSymbol, multiCoeff_two_eq_card, ← Complex.ofReal_div, hilbertKernel]
  congr 1
  rw [div_right_comm, div_self h, one_div]

/-- The Hilbert type form in the basis of the monomials. -/
theorem symbolPairing_hilbertSymbol_mul (f g : MvPolynomial Nat.Primes ℂ) :
    symbolPairing 2 hilbertSymbol (f * g) = ∑ κ ∈ f.support, ∑ l ∈ g.support,
      f.coeff κ * g.coeff l * (hilbertKernel (primeProd κ * primeProd l) : ℂ) := by
  rw [symbolPairing_mul_eq_sum]
  simp only [hilbertSymbol_div, primeProd_add]

/-! ### Blocks -/

/-- A sum over integers is bounded by the sum of the bounds for the blocks
`2^j ≤ 1 + log n < 2^{j+1}`. -/
theorem exists_sum_le_sum_blocks (t : Finset ℕ) (h : ℕ → ℝ) (B : ℕ → ℝ)
    (hB : ∀ j, ∀ u ⊆ t, (∀ n ∈ u, (2 : ℝ) ^ j ≤ 1 + Real.log n ∧ 1 + Real.log n < 2 ^ (j + 1)) →
      ∑ n ∈ u, h n ≤ B j) :
    ∃ J, ∑ n ∈ t, h n ≤ ∑ j ∈ Finset.range J, B j := by
  set b : ℕ → ℕ := fun n ↦ Nat.log 2 ⌊1 + Real.log n⌋₊
  refine ⟨t.sup b + 1, ?_⟩
  have hmaps : ∀ n ∈ t, b n ∈ Finset.range (t.sup b + 1) := fun n hn ↦
    Finset.mem_range.2 (Nat.lt_succ_of_le (Finset.le_sup hn))
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun j _ ↦ hB j _ (Finset.filter_subset _ _) fun n hn ↦ ?_
  obtain ⟨-, rfl⟩ := Finset.mem_filter.1 hn
  have h1 : 1 ≤ 1 + Real.log n := le_add_of_nonneg_right (Real.log_natCast_nonneg n)
  have h0 : ⌊1 + Real.log n⌋₊ ≠ 0 := by
    rw [ne_eq, Nat.floor_eq_zero, not_lt]
    exact h1
  constructor
  · have := (Nat.le_floor_iff (zero_le_one.trans h1)).1 (Nat.pow_log_le_self 2 h0)
    exact_mod_cast this
  · have := Nat.lt_pow_succ_log_self one_lt_two ⌊1 + Real.log n⌋₊
    have := (Nat.floor_lt (zero_le_one.trans h1)).1 this
    exact_mod_cast this

end ContractiveBergman
