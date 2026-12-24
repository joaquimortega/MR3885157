/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Dirichlet

/-!
# A Hilbert type form: Theorem 13 and Theorem 16
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

/-- The Hankel form in multiplicative notation, (2) and (23): for `f = ∑ a_m z^{κ(m)}` and
`g = ∑ b_n z^{κ(n)}`, `H_φ(fg) = ∑∑ a_m b_n ρ_{mn} / d(mn)`. The sums are over the positive integers
`m = primeProd κ`, `n = primeProd l`. -/
theorem symbolPairing_mul (ρ : ℕ → ℂ) (f g : MvPolynomial Nat.Primes ℂ) :
    symbolPairing 2 (fun κ ↦ ρ (primeProd κ)) (f * g) =
      ∑ κ ∈ f.support, ∑ l ∈ g.support, f.coeff κ * g.coeff l *
        ρ (primeProd κ * primeProd l) / (primeProd κ * primeProd l).divisors.card := by
  sorry

/-- **Theorem 13**: `φ` is the symbol of the form (24); more generally, `⟨f, φ⟩` is the integral of
`ℬ⁻¹f` for every polynomial with `f(0) = 0`, as stated before Theorem 16.
Here (24) is stated for the polynomials, which are dense in `𝒜²`. -/
theorem symbolPairing_hilbertSymbol {f : MvPolynomial Nat.Primes ℂ} (hf : f.coeff 0 = 0) :
    IntegrableOn (fun σ : ℝ ↦ polyFun f (bohrPoint σ) * (σ - 1 / 2 : ℝ)) (Ioi (1 / 2)) ∧
      symbolPairing 2 hilbertSymbol f =
        ∫ σ in Ioi (1 / 2 : ℝ), polyFun f (bohrPoint σ) * (σ - 1 / 2 : ℝ) := by
  sorry

/-- **Theorem 13**: the formula for the symbol. -/
theorem integral_zeta_sq {s : ℂ} (hs : 1 / 2 < s.re) :
    ∫ σ in Ioi (1 / 2 : ℝ), (riemannZeta (s + σ) ^ 2 - 1) * (σ - 1 / 2 : ℝ) =
      ∑' n : ℕ, ((n + 2).divisors.card / (√(n + 2) * Real.log (n + 2) ^ 2) : ℝ) *
        ((n + 2 : ℕ) : ℂ) ^ (-s) := by
  sorry

/-- **Theorem 13**: the form is bounded, also on `𝒜² × 𝒜²`. -/
theorem hankelNorm_hilbertSymbol_lt_top : hankelNorm 2 hilbertSymbol < ∞ := by
  sorry

/-- **Theorem 13**: the form is not compact on `𝒜²₀ × 𝒜²₀`: it is not a limit of forms of finite
rank. -/
theorem hilbertSymbol_not_compact :
    ∃ c > (0 : ℝ), ∀ K : MvPolynomial Nat.Primes ℂ →ₗ[ℂ] MvPolynomial Nat.Primes ℂ →ₗ[ℂ] ℂ,
      LinearMap.rank K < Cardinal.aleph0 →
      ∃ f g : MvPolynomial Nat.Primes ℂ, f.coeff 0 = 0 ∧ g.coeff 0 = 0 ∧
        polyNorm 2 2 (polyFun f) ≤ 1 ∧ polyNorm 2 2 (polyFun g) ≤ 1 ∧
        c ≤ ‖symbolPairing 2 hilbertSymbol (f * g) - K f g‖ := by
  sorry

/-- **Theorem 16**: `φ` defines a bounded functional on `A^p(𝔻^∞)` for every `p > 1`. -/
theorem theorem16 {p : ℝ} (hp : 1 < p) : functionalNorm p hilbertSymbol < ∞ := by
  sorry

end ContractiveBergman
