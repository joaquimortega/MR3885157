/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Dirichlet
public import ContractiveBergman.HilbertForm.Basic
public import ContractiveBergman.HilbertForm.NonCompact
public import ContractiveBergman.HilbertForm.Bounded

/-!
# A Hilbert type form: Theorem 13 and Theorem 16
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

/-- The integral of `n^{-σ}` for the weight `σ - 1/2`. -/
private theorem integral_rpow_neg_mul_sub_half {n : ℕ} (hn : 2 ≤ n) :
    IntegrableOn (fun σ : ℝ ↦ (n : ℝ) ^ (-σ) * (σ - 1 / 2)) (Ioi (1 / 2)) ∧
      ∫ σ in Ioi (1 / 2 : ℝ), (n : ℝ) ^ (-σ) * (σ - 1 / 2) = hilbertKernel n := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl : 0 < Real.log n := Real.log_pos (by exact_mod_cast (show 1 < n by omega))
  have hv : ∫ σ in Ioi (1 / 2 : ℝ), (n : ℝ) ^ (-σ) * (σ - 1 / 2) = hilbertKernel n := by
    have h1 := (measurePreserving_add_right volume (1 / 2 : ℝ)).setIntegral_preimage_emb
      (measurableEmbedding_addRight _) (fun σ : ℝ ↦ (n : ℝ) ^ (-σ) * (σ - 1 / 2)) (Ioi (1 / 2))
    rw [preimage_add_const_Ioi, sub_self] at h1
    rw [← h1]
    have h2 : ∀ x ∈ Ioi (0 : ℝ), (n : ℝ) ^ (-(x + 1 / 2)) * (x + 1 / 2 - 1 / 2) =
        (√n)⁻¹ * (x ^ ((2 : ℝ) - 1) * Real.exp (-(Real.log n * x))) := by
      intro x _
      rw [neg_add, Real.rpow_add hn0, Real.rpow_neg hn0.le (1 / 2), ← Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos hn0, add_sub_cancel_right, show (2 : ℝ) - 1 = 1 by norm_num,
        Real.rpow_one, mul_neg]
      ring
    rw [setIntegral_congr_fun measurableSet_Ioi h2, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi two_pos hl, Real.Gamma_two, Real.rpow_two,
      hilbertKernel, mul_inv]
    ring
  refine ⟨Integrable.of_integral_ne_zero ?_, hv⟩
  rw [hv, hilbertKernel]
  exact inv_ne_zero (mul_ne_zero (Real.sqrt_pos.2 hn0).ne' (pow_ne_zero _ hl.ne'))

/-- The Dirichlet series of `ζ² - 1`. -/
private theorem hasSum_divisors_zeta_sq {z : ℂ} (hz : 1 < z.re) :
    HasSum (fun n : ℕ ↦ ((n + 2).divisors.card : ℂ) * ((n + 2 : ℕ) : ℂ) ^ (-z))
      (riemannZeta z ^ 2 - 1) := by
  have h1 := ArithmeticFunction.LSeriesHasSum_zeta hz
  have h := ArithmeticFunction.LSeriesHasSum_mul (f := ArithmeticFunction.zeta)
    (g := ArithmeticFunction.zeta) h1 h1
  rw [sq]
  unfold LSeriesHasSum at h
  rw [← hasSum_nat_add_iff' 2] at h
  have e1 : ∑ i ∈ Finset.range 2, LSeries.term
      (⇑((ArithmeticFunction.zeta : ArithmeticFunction ℂ) * ArithmeticFunction.zeta)) z i = 1 := by
    simp [Finset.sum_range_succ, LSeries.term]
  rw [e1] at h
  refine h.congr_fun fun n ↦ ?_
  rw [LSeries.term_of_ne_zero (by omega), ArithmeticFunction.coe_mul_zeta_apply,
    Complex.cpow_neg, div_eq_mul_inv]
  congr 1
  rw [Finset.sum_congr rfl fun i hi ↦ ?_, Finset.sum_const, nsmul_eq_mul, mul_one]
  rw [ArithmeticFunction.natCoe_apply,
    ArithmeticFunction.zeta_apply_ne (Nat.pos_of_mem_divisors hi).ne', Nat.cast_one]

/-- The Hankel form in multiplicative notation, (2) and (23): for `f = ∑ a_m z^{κ(m)}` and
`g = ∑ b_n z^{κ(n)}`, `H_φ(fg) = ∑∑ a_m b_n ρ_{mn} / d(mn)`. The sums are over the positive integers
`m = primeProd κ`, `n = primeProd l`. -/
theorem symbolPairing_mul (ρ : ℕ → ℂ) (f g : MvPolynomial Nat.Primes ℂ) :
    symbolPairing 2 (fun κ ↦ ρ (primeProd κ)) (f * g) =
      ∑ κ ∈ f.support, ∑ l ∈ g.support, f.coeff κ * g.coeff l *
        ρ (primeProd κ * primeProd l) / (primeProd κ * primeProd l).divisors.card := by
  rw [symbolPairing_mul_eq_sum]
  refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
  rw [multiCoeff_two_eq_card, primeProd_add, Complex.ofReal_natCast, mul_div_assoc]

/-- **Theorem 13**: `φ` is the symbol of the form (24); more generally, `⟨f, φ⟩` is the integral of
`ℬ⁻¹f` for every polynomial with `f(0) = 0`, as stated before Theorem 16.
Here (24) is stated for the polynomials, which are dense in `𝒜²`. -/
theorem symbolPairing_hilbertSymbol {f : MvPolynomial Nat.Primes ℂ} (hf : f.coeff 0 = 0) :
    IntegrableOn (fun σ : ℝ ↦ polyFun f (bohrPoint σ) * (σ - 1 / 2 : ℝ)) (Ioi (1 / 2)) ∧
      symbolPairing 2 hilbertSymbol f =
        ∫ σ in Ioi (1 / 2 : ℝ), polyFun f (bohrPoint σ) * (σ - 1 / 2 : ℝ) := by
  set g : (Nat.Primes →₀ ℕ) → ℝ → ℂ := fun κ σ ↦
    f.coeff κ * (primeProd κ : ℂ) ^ (-(σ : ℂ)) * (σ - 1 / 2 : ℝ) with hg
  have he : ∀ σ : ℝ, polyFun f (bohrPoint σ) * (σ - 1 / 2 : ℝ) = ∑ κ ∈ f.support, g κ σ := by
    intro σ
    rw [polyFun, MvPolynomial.eval_eq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun κ _ ↦ ?_
    simp only [hg, ← monomialFun_bohrPoint]
    rfl
  have hterm : ∀ κ ∈ f.support, IntegrableOn (g κ) (Ioi (1 / 2)) ∧
      ∫ σ in Ioi (1 / 2 : ℝ), g κ σ =
        f.coeff κ * (hilbertKernel (primeProd κ) : ℂ) := by
    intro κ hκ
    have h2 : 2 ≤ primeProd κ := by
      have h0 := primeProd_ne_zero κ
      have h1 : primeProd κ ≠ 1 := fun h ↦ by
        have : κ = 0 := bijOn_primeProd.injOn (mem_univ _) (mem_univ _)
          (h.trans primeProd_zero.symm)
        rw [this] at hκ
        exact MvPolynomial.mem_support_iff.1 hκ hf
      omega
    obtain ⟨hi, hv⟩ := integral_rpow_neg_mul_sub_half h2
    have e : ∀ σ : ℝ, g κ σ =
        f.coeff κ * (((primeProd κ : ℝ) ^ (-σ) * (σ - 1 / 2) : ℝ) : ℂ) := by
      intro σ
      simp only [hg]
      rw [Complex.ofReal_mul, Complex.ofReal_cpow (Nat.cast_nonneg _), mul_assoc]
      push_cast
      rfl
    constructor
    · exact ((hi.ofReal (𝕜 := ℂ)).const_mul _).congr (ae_of_all _ fun σ ↦ (e σ).symm)
    · simp only [e]
      rw [integral_const_mul, integral_complex_ofReal, hv]
  refine ⟨?_, ?_⟩
  · simp only [he]
    exact integrable_finsetSum _ fun κ hκ ↦ (hterm κ hκ).1
  · simp only [he]
    rw [integral_finsetSum _ fun κ hκ ↦ (hterm κ hκ).1,
      symbolPairing_eq_sum 2 hilbertSymbol f Finset.Subset.rfl]
    refine Finset.sum_congr rfl fun κ hκ ↦ ?_
    rw [(hterm κ hκ).2, hilbertSymbol_div]

/-- **Theorem 13**: the formula for the symbol. -/
theorem integral_zeta_sq {s : ℂ} (hs : 1 / 2 < s.re) :
    ∫ σ in Ioi (1 / 2 : ℝ), (riemannZeta (s + σ) ^ 2 - 1) * (σ - 1 / 2 : ℝ) =
      ∑' n : ℕ, ((n + 2).divisors.card / (√(n + 2) * Real.log (n + 2) ^ 2) : ℝ) *
        ((n + 2 : ℕ) : ℂ) ^ (-s) := by
  have hσ : ∀ σ ∈ Ioi (1 / 2 : ℝ), 1 < (s + (σ : ℂ)).re := by
    intro σ hσ
    rw [mem_Ioi] at hσ
    rw [Complex.add_re, Complex.ofReal_re]
    linarith
  set F : ℕ → ℝ → ℂ := fun n σ ↦ (((n + 2).divisors.card : ℕ) : ℂ) *
    ((n + 2 : ℕ) : ℂ) ^ (-s) * ((((n + 2 : ℕ) : ℝ) ^ (-σ) * (σ - 1 / 2) : ℝ) : ℂ) with hF
  have hF1 : ∀ n, IntegrableOn (F n) (Ioi (1 / 2)) ∧ ∫ σ in Ioi (1 / 2 : ℝ), F n σ =
      ((n + 2).divisors.card / (√(n + 2) * Real.log (n + 2) ^ 2) : ℝ) *
        ((n + 2 : ℕ) : ℂ) ^ (-s) := by
    intro n
    obtain ⟨hi, hv⟩ := integral_rpow_neg_mul_sub_half (n := n + 2) (by omega)
    refine ⟨(hi.ofReal (𝕜 := ℂ)).const_mul _, ?_⟩
    simp only [hF]
    rw [integral_const_mul, integral_complex_ofReal, hv, hilbertKernel]
    push_cast
    ring
  have hnorm : ∀ n, ∫ σ in Ioi (1 / 2 : ℝ), ‖F n σ‖ =
      (n + 2).divisors.card * ((n + 2 : ℕ) : ℝ) ^ (-s.re) * hilbertKernel (n + 2) := by
    intro n
    obtain ⟨-, hv⟩ := integral_rpow_neg_mul_sub_half (n := n + 2) (by omega)
    rw [← hv, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ ↦ ?_
    rw [mem_Ioi] at hσ
    simp only [hF]
    rw [norm_mul, norm_mul, Complex.norm_natCast, Complex.norm_natCast_cpow_of_pos (by omega),
      Complex.neg_re, Complex.norm_of_nonneg (mul_nonneg (by positivity) (by linarith))]
  have hsum : Summable fun n ↦ ∫ σ in Ioi (1 / 2 : ℝ), ‖F n σ‖ := by
    simp only [hnorm]
    have h1 := (hasSum_divisorFun (α := 2) (by norm_num) (s := s.re + 1 / 2) (by linarith)).summable
    have h2 := (summable_nat_add_iff 1).2 h1
    refine Summable.of_nonneg_of_le (fun n ↦ mul_nonneg (by positivity)
      (hilbertKernel_nonneg _)) (fun n ↦ ?_) (h2.mul_left (Real.log 2 ^ 2)⁻¹)
    have hn0 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have hl : Real.log 2 ≤ Real.log ((n + 2 : ℕ) : ℝ) :=
      Real.log_le_log two_pos (by exact_mod_cast Nat.le_add_left 2 n)
    have hl2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    rw [show n + 1 + 1 = n + 2 from rfl, divisorFun_two (by omega), hilbertKernel, neg_add,
      Real.rpow_add hn0, Real.rpow_neg hn0.le (1 / 2), ← Real.sqrt_eq_rpow, mul_inv]
    have h3 : (Real.log ((n + 2 : ℕ) : ℝ) ^ 2)⁻¹ ≤ (Real.log 2 ^ 2)⁻¹ :=
      inv_anti₀ (pow_pos hl2 2) (pow_le_pow_left₀ hl2.le hl 2)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h3 (by positivity))
      (by positivity)).trans_eq ?_
    ring
  have h := hasSum_integral_of_summable_integral_norm (fun n ↦ (hF1 n).1) hsum
  simp only [fun n ↦ (hF1 n).2] at h
  rw [h.tsum_eq]
  refine setIntegral_congr_fun measurableSet_Ioi fun σ hσ1 ↦ ?_
  have hz := (hasSum_divisors_zeta_sq (hσ σ hσ1)).tsum_eq
  rw [← hz, ← tsum_mul_right]
  refine tsum_congr fun n ↦ ?_
  have hn0 : ((n + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  simp only [hF]
  rw [neg_add, Complex.cpow_add _ _ hn0, Complex.ofReal_mul (((n + 2 : ℕ) : ℝ) ^ (-σ)),
    Complex.ofReal_cpow (Nat.cast_nonneg _), Complex.ofReal_neg, Complex.ofReal_natCast]
  ring

/-- **Theorem 13**: the form is bounded, also on `𝒜² × 𝒜²`. -/
theorem hankelNorm_hilbertSymbol_lt_top : hankelNorm 2 hilbertSymbol < ∞ :=
  hankelNorm_hilbertSymbol_lt_top_aux

/-- **Theorem 13**: the form is not compact on `𝒜²₀ × 𝒜²₀`: it is not a limit of forms of finite
rank. -/
theorem hilbertSymbol_not_compact :
    ∃ c > (0 : ℝ), ∀ K : MvPolynomial Nat.Primes ℂ →ₗ[ℂ] MvPolynomial Nat.Primes ℂ →ₗ[ℂ] ℂ,
      LinearMap.rank K < Cardinal.aleph0 →
      ∃ f g : MvPolynomial Nat.Primes ℂ, f.coeff 0 = 0 ∧ g.coeff 0 = 0 ∧
        polyNorm 2 2 (polyFun f) ≤ 1 ∧ polyNorm 2 2 (polyFun g) ≤ 1 ∧
        c ≤ ‖symbolPairing 2 hilbertSymbol (f * g) - K f g‖ :=
  hilbertSymbol_not_compact_aux

/-- **Theorem 16**: `φ` defines a bounded functional on `A^p(𝔻^∞)` for every `p > 1`. -/
theorem theorem16 {p : ℝ} (hp : 1 < p) : functionalNorm p hilbertSymbol < ∞ :=
  theorem16_aux hp

end ContractiveBergman
