/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.HilbertForm.Basic

/-!
# The Hilbert type form is bounded, and its symbol defines functionals on `A^p`

The boundedness part of Theorem 13, and Theorem 16, of Bayart, Brevig, Haimi, Ortega-Cerdà and
Perfekt, *Contractive inequalities for Bergman spaces and multiplicative Hankel forms*.

* Boundedness is proved with a Schur test for the matrix `√(d(m) d(n)) k(mn)`, with the weight
  `√(n / d(n)) (1 + log n)`; the Schur sum is estimated on the blocks `2^j ≤ 1 + log n < 2^{j+1}`,
  with the elementary bound of the partial sums of `d(n)/n`.
* For Theorem 16, the Cauchy-Schwarz inequality and the inclusion `A^p ⊂ A^2_β`, `β = 4/p < 4`,
  reduce the statement to the convergence of `∑ d_β(n) k(n)²`, again proved on the blocks.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

/-! ### Boundedness -/

private theorem sum_min_two_pow_le {X : ℝ} (hX : 1 ≤ X) (J : ℕ) :
    ∑ j ∈ Finset.range J, min (2 ^ j / X) (X / 2 ^ j) ≤ 4 := by
  have hX0 : 0 < X := by linarith
  obtain ⟨k, hk1, hk2⟩ := exists_nat_pow_near hX one_lt_two
  have h1 : ∑ j ∈ Finset.range J with j ≤ k, min (2 ^ j / X) (X / 2 ^ j) ≤ 2 := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.range (k + 1)) (fun j hj ↦ ?_)
      fun j _ _ ↦ le_min (by positivity) (by positivity)).trans ?_
    · rw [Finset.mem_filter] at hj
      exact Finset.mem_range.2 (by omega)
    refine (Finset.sum_le_sum fun j _ ↦ min_le_left _ _).trans ?_
    rw [← Finset.sum_div, div_le_iff₀ hX0, geom_sum_eq (by norm_num), pow_succ]
    norm_num
    linarith
  have h2 : ∑ j ∈ Finset.range J with ¬j ≤ k, min (2 ^ j / X) (X / 2 ^ j) ≤ 2 := by
    have e : (Finset.range J).filter (fun j ↦ ¬j ≤ k) = Finset.Ico (k + 1) J := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
      omega
    rw [e, Finset.sum_Ico_eq_sum_range]
    refine (Finset.sum_le_sum fun j _ ↦ (min_le_right _ _).trans
      (?_ : X / 2 ^ (k + 1 + j) ≤ (1 / 2) ^ j)).trans (sum_geometric_two_le _)
    rw [div_le_iff₀ (by positivity), pow_add, one_div, inv_pow, mul_comm ((2 : ℝ) ^ (k + 1)),
      inv_mul_cancel_left₀ (by positivity)]
    exact hk2.le
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.range J) (· ≤ k)]
  linarith

/-- The Schur sum of the Hilbert type form. -/
private theorem sum_schur_le {m : ℕ} (hm : m ≠ 0) (t : Finset ℕ) (ht : ∀ n ∈ t, n ≠ 0) :
    ∑ n ∈ t, divisorFun 2 n / n * ((1 + Real.log m) / (1 + Real.log n) *
      (Real.log ((m : ℝ) * n) ^ 2)⁻¹) ≤ 256 * Real.exp 1 := by
  set X := 1 + Real.log m with hX
  have hX1 : 1 ≤ X := le_add_of_nonneg_right (Real.log_natCast_nonneg m)
  have hX0 : 0 < X := by linarith
  have hnn : ∀ n : ℕ, 0 ≤ divisorFun 2 n / n := fun n ↦
    div_nonneg (divisorFun_pos two_pos n).le n.cast_nonneg
  obtain ⟨J, hJ⟩ := exists_sum_le_sum_blocks t
    (fun n ↦ divisorFun 2 n / n * (X / (1 + Real.log n) * (Real.log ((m : ℝ) * n) ^ 2)⁻¹))
    (fun j ↦ 64 * Real.exp 1 * min (2 ^ j / X) (X / 2 ^ j)) fun j u hu hb ↦ by
    have h2j : (0 : ℝ) < 2 ^ j := by positivity
    have h1 : ∀ n ∈ u, divisorFun 2 n / n *
        (X / (1 + Real.log n) * (Real.log ((m : ℝ) * n) ^ 2)⁻¹) ≤
        divisorFun 2 n / n * (X / 2 ^ j * (16 * ((X + 2 ^ j) ^ 2)⁻¹)) := by
      intro n hn
      have hn0 := ht n (hu hn)
      have hY := (hb n hn).1
      set Y := 1 + Real.log n with hYdef
      refine mul_le_mul_of_nonneg_left ?_ (hnn n)
      have hmn : (m : ℝ) * n ≠ 1 → 2 ≤ (m : ℝ) * n := by
        intro h
        have : m * n ≠ 1 := fun e ↦ h (by exact_mod_cast e)
        have : m * n ≠ 0 := mul_ne_zero hm hn0
        exact_mod_cast (show 2 ≤ m * n by omega)
      have hlog : Real.log ((m : ℝ) * n) = X + Y - 2 := by
        rw [hX, hYdef, Real.log_mul (Nat.cast_ne_zero.2 hm) (Nat.cast_ne_zero.2 hn0)]
        ring
      by_cases h1 : (m : ℝ) * n = 1
      · rw [h1, Real.log_one, zero_pow two_ne_zero, inv_zero, mul_zero]
        positivity
      have hl2 : Real.log 2 ≤ Real.log ((m : ℝ) * n) := Real.log_le_log two_pos (hmn h1)
      have h69 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have hquarter : (X + Y) / 4 ≤ Real.log ((m : ℝ) * n) := by linarith
      have h4 : (Real.log ((m : ℝ) * n) ^ 2)⁻¹ ≤ 16 * ((X + Y) ^ 2)⁻¹ := by
        refine (inv_anti₀ (by positivity)
          (pow_le_pow_left₀ (by positivity) hquarter 2)).trans_eq ?_
        rw [div_pow, inv_div]
        ring
      refine mul_le_mul (div_le_div_of_nonneg_left hX0.le h2j hY) (h4.trans ?_)
        (by positivity) (by positivity)
      exact mul_le_mul_of_nonneg_left
        (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) (by linarith) 2))
        (by norm_num)
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul]
    have h2 := sum_divisorFun_block_le (α := 2) (by norm_num) j u
      fun n hn ↦ ⟨ht n (hu hn), (hb n hn).2⟩
    rw [Real.rpow_two] at h2
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans ?_
    have e : Real.exp 1 * (2 ^ (j + 1)) ^ 2 * (X / 2 ^ j * (16 * ((X + 2 ^ j) ^ 2)⁻¹)) =
        64 * Real.exp 1 * (X * 2 ^ j / (X + 2 ^ j) ^ 2) := by
      rw [pow_succ]
      field_simp
      ring
    rw [e]
    refine mul_le_mul_of_nonneg_left (le_min ?_ ?_) (by positivity)
    · rw [div_le_div_iff₀ (by positivity) hX0]
      have : X ^ 2 ≤ (X + 2 ^ j) ^ 2 := pow_le_pow_left₀ hX0.le (by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_left this h2j.le]
    · rw [div_le_div_iff₀ (by positivity) h2j]
      have : (2 ^ j) ^ 2 ≤ (X + 2 ^ j) ^ 2 := pow_le_pow_left₀ h2j.le (by linarith) 2
      nlinarith [mul_le_mul_of_nonneg_left this hX0.le]
  refine hJ.trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (sum_min_two_pow_le hX1 J) (by positivity)).trans_eq ?_
  ring

/-- The form is bounded on the coefficients. -/
private theorem sum_sum_hilbertKernel_le (s : Finset (Nat.Primes →₀ ℕ))
    (x y : (Nat.Primes →₀ ℕ) → ℝ)
    (hx : ∑ κ ∈ s, x κ ^ 2 / multiCoeff 2 κ ≤ 1)
    (hy : ∑ κ ∈ s, y κ ^ 2 / multiCoeff 2 κ ≤ 1) :
    ∑ κ ∈ s, ∑ l ∈ s, x κ * y l * hilbertKernel (primeProd κ * primeProd l) ≤
      256 * Real.exp 1 := by
  set d : (Nat.Primes →₀ ℕ) → ℝ := fun κ ↦ divisorFun 2 (primeProd κ)
  have hd0 : ∀ κ, 0 < d κ := fun κ ↦ divisorFun_pos two_pos _
  have hdm : ∀ κ, multiCoeff 2 κ = d κ := fun κ ↦ (divisorFun_primeProd 2 κ).symm
  have hn0 : ∀ κ, (0 : ℝ) < primeProd κ := fun κ ↦ by
    exact_mod_cast Nat.pos_of_ne_zero (primeProd_ne_zero κ)
  set K : (Nat.Primes →₀ ℕ) → (Nat.Primes →₀ ℕ) → ℝ := fun κ l ↦
    √(d κ) * √(d l) * hilbertKernel (primeProd κ * primeProd l) with hK
  set g : (Nat.Primes →₀ ℕ) → ℝ := fun κ ↦
    √(primeProd κ) / √(d κ) * (1 + Real.log (primeProd κ)) with hg
  have hlog : ∀ κ, 0 < 1 + Real.log (primeProd κ) := fun κ ↦
    add_pos_of_pos_of_nonneg one_pos (Real.log_natCast_nonneg _)
  have h := sum_sum_mul_le_of_schur s K
    (fun κ _ l _ ↦ mul_nonneg (by positivity) (hilbertKernel_nonneg _))
    (fun κ _ l _ ↦ by
      simp only [hK]
      rw [mul_comm (primeProd κ)]
      ring)
    g (fun κ _ ↦ mul_pos (div_pos (Real.sqrt_pos.2 (hn0 κ)) (Real.sqrt_pos.2 (hd0 κ))) (hlog κ))
    (256 * Real.exp 1) (fun κ _ ↦ ?_) (fun κ ↦ x κ / √(d κ)) (fun κ ↦ y κ / √(d κ))
  · have e1 : ∀ κ l, K κ l * (x κ / √(d κ)) * (y l / √(d l)) =
        x κ * y l * hilbertKernel (primeProd κ * primeProd l) := by
      intro κ l
      have := (Real.sqrt_pos.2 (hd0 κ)).ne'
      have := (Real.sqrt_pos.2 (hd0 l)).ne'
      simp only [hK]
      field_simp
    have e2 : ∀ (z : (Nat.Primes →₀ ℕ) → ℝ) κ,
        (z κ / √(d κ)) ^ 2 = z κ ^ 2 / multiCoeff 2 κ := by
      intro z κ
      rw [div_pow, Real.sq_sqrt (hd0 κ).le, hdm]
    simp only [e1, e2] at h
    refine h.trans ?_
    have h1 := Real.sqrt_le_one.2 hx
    have h2 := Real.sqrt_le_one.2 hy
    refine (mul_le_mul (mul_le_of_le_one_right (by positivity) h1) h2 (Real.sqrt_nonneg _)
      (by positivity)).trans_eq (mul_one _)
  · have e : ∀ l, K κ l * g κ / g l = divisorFun 2 (primeProd l) / primeProd l *
        ((1 + Real.log (primeProd κ)) / (1 + Real.log (primeProd l)) *
          (Real.log ((primeProd κ : ℝ) * primeProd l) ^ 2)⁻¹) := by
      intro l
      have h1 := (Real.sqrt_pos.2 (hd0 κ)).ne'
      have h2 := (Real.sqrt_pos.2 (hd0 l)).ne'
      have h3 := (Real.sqrt_pos.2 (hn0 κ)).ne'
      have h4 := (Real.sqrt_pos.2 (hn0 l)).ne'
      have h5 := (hlog l).ne'
      have hdl : divisorFun 2 (primeProd l) = √(d l) ^ 2 := (Real.sq_sqrt (hd0 l).le).symm
      have hnl : (primeProd l : ℝ) = √(primeProd l) ^ 2 := (Real.sq_sqrt (hn0 l).le).symm
      have e0 : divisorFun 2 (primeProd l) / primeProd l = √(d l) ^ 2 / √(primeProd l) ^ 2 := by
        rw [← hdl, ← hnl]
      rw [e0]
      simp only [hK, hg, hilbertKernel, Nat.cast_mul, Real.sqrt_mul (hn0 κ).le]
      generalize Real.log ((primeProd κ : ℝ) * primeProd l) ^ 2 = L
      generalize 1 + Real.log (primeProd κ) = X
      generalize h6 : 1 + Real.log (primeProd l) = Y
      rw [h6] at h5
      field_simp
    simp only [e]
    have hinj : InjOn primeProd (s : Set (Nat.Primes →₀ ℕ)) :=
      bijOn_primeProd.injOn.mono (subset_univ _)
    have h := sum_schur_le (primeProd_ne_zero κ) (s.image primeProd) fun n hn ↦ by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hn
      exact primeProd_ne_zero l
    rwa [Finset.sum_image hinj] at h

/-- **Theorem 13**: the form is bounded, also on `𝒜² × 𝒜²`. -/
theorem hankelNorm_hilbertSymbol_lt_top : hankelNorm 2 hilbertSymbol < ∞ := by
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := 256 * Real.exp 1))
  refine iSup₂_le fun f g ↦ iSup₂_le fun hf hg ↦ ?_
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  set s := f.support ∪ g.support
  have h := sum_sum_hilbertKernel_le s (fun κ ↦ ‖f.coeff κ‖) (fun κ ↦ ‖g.coeff κ‖)
    (sum_norm_coeff_sq_div_le one_le_two f hf s) (sum_norm_coeff_sq_div_le one_le_two g hg s)
  refine le_trans ?_ h
  change ‖symbolPairing 2 hilbertSymbol (f * g)‖ ≤ _
  rw [symbolPairing_hilbertSymbol_mul]
  refine (norm_sum_le _ _).trans ?_
  refine (Finset.sum_le_sum fun κ _ ↦ norm_sum_le _ _).trans ?_
  simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hilbertKernel_nonneg _)]
  refine (Finset.sum_le_sum fun κ _ ↦ Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_union_right : g.support ⊆ s) fun l _ _ ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left : f.support ⊆ s)
      fun κ _ _ ↦ Finset.sum_nonneg fun l _ ↦ ?_)
  all_goals exact mul_nonneg (by positivity) (hilbertKernel_nonneg _)

/-! ### Functionals on `A^p` -/

/-- The series `∑ d_β(n) k(n)²` converges for `β < 4`. -/
private theorem exists_sum_hilbertKernel_sq_le {β : ℝ} (hβ0 : 0 < β) (hβ : β < 4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : Finset ℕ, (∀ n ∈ t, n ≠ 0) →
      ∑ n ∈ t, divisorFun β n * hilbertKernel n ^ 2 ≤ C := by
  set r : ℝ := 2 ^ (β - 4) with hr
  have hr0 : 0 < r := Real.rpow_pos_of_pos two_pos _
  have hr1 : r < 1 := Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (by linarith)
  set A : ℝ := 81 * Real.exp 1 * 2 ^ β with hA
  have hA0 : 0 < A := by
    have := Real.rpow_pos_of_pos two_pos β
    positivity
  refine ⟨A * (1 - r)⁻¹, mul_nonneg hA0.le (inv_nonneg.2 (by linarith)), fun t ht ↦ ?_⟩
  have hnn : ∀ n : ℕ, 0 ≤ divisorFun β n / n := fun n ↦
    div_nonneg (divisorFun_pos hβ0 n).le n.cast_nonneg
  obtain ⟨J, hJ⟩ := exists_sum_le_sum_blocks t
    (fun n ↦ divisorFun β n * hilbertKernel n ^ 2) (fun j ↦ A * r ^ j) fun j u hu hb ↦ by
    have h1 : ∀ n ∈ u, divisorFun β n * hilbertKernel n ^ 2 ≤
        divisorFun β n / n * (81 * ((2 ^ j) ^ 4)⁻¹) := by
      intro n hn
      have hn0 := ht n (hu hn)
      have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
      have e : divisorFun β n * hilbertKernel n ^ 2 =
          divisorFun β n / n * (Real.log n ^ 4)⁻¹ := by
        rw [hilbertKernel, inv_pow, mul_pow, Real.sq_sqrt hnpos.le, ← pow_mul, mul_inv]
        ring
      rw [e]
      refine mul_le_mul_of_nonneg_left ?_ (hnn n)
      rcases eq_or_ne n 1 with rfl | hn1
      · rw [Nat.cast_one, Real.log_one, zero_pow four_ne_zero, inv_zero]
        positivity
      have hl2 : Real.log 2 ≤ Real.log n :=
        Real.log_le_log two_pos (by exact_mod_cast (show 2 ≤ n by omega))
      have h69 : (0.6931471803 : ℝ) < Real.log 2 := Real.log_two_gt_d9
      have h3 : 2 ^ j / 3 ≤ Real.log n := by linarith [(hb n hn).1]
      refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) h3 4)).trans_eq ?_
      rw [div_pow, inv_div]
      ring
    refine (Finset.sum_le_sum h1).trans ?_
    rw [← Finset.sum_mul]
    have h2 := sum_divisorFun_block_le hβ0.le j u fun n hn ↦ ⟨ht n (hu hn), (hb n hn).2⟩
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
    have e1 : ((2 : ℝ) ^ (j + 1)) ^ β = 2 ^ β * (2 ^ β) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul_natCast zero_le_two,
        ← Real.rpow_add two_pos]
      congr 1
      push_cast
      ring
    have e2 : r = 2 ^ β / 2 ^ 4 := by
      rw [hr, Real.rpow_sub two_pos, Real.rpow_ofNat]
    rw [e1, e2, hA, div_pow, ← pow_mul, ← pow_mul, mul_comm j 4]
    ring
  refine hJ.trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ hA0.le
  have := (summable_geometric_of_lt_one hr0.le hr1).sum_le_tsum (Finset.range J)
    fun _ _ ↦ pow_nonneg hr0.le _
  rwa [tsum_geometric_of_lt_one hr0.le hr1] at this

/-- **Theorem 16**: `φ` defines a bounded functional on `A^p(𝔻^∞)` for every `p > 1`. -/
theorem theorem16 {p : ℝ} (hp : 1 < p) : functionalNorm p hilbertSymbol < ∞ := by
  set p' : ℝ := min p (3 / 2)
  have hp1 : 1 < p' := lt_min hp (by norm_num)
  have hp0 : 0 < p' := by linarith
  have hp2 : p' ≤ 2 := (min_le_right _ _).trans (by norm_num)
  set β : ℝ := 4 / p' with hβ
  have hβ2 : 2 ≤ β := by
    rw [hβ, le_div_iff₀ hp0]
    linarith
  have hβ4 : β < 4 := by
    rw [hβ, div_lt_iff₀ hp0]
    linarith
  have hβ0 : 0 < β := by linarith
  obtain ⟨C, -, hC⟩ := exists_sum_hilbertKernel_sq_le hβ0 hβ4
  refine lt_of_le_of_lt ?_ (ENNReal.ofReal_lt_top (r := √C))
  refine iSup₂_le fun P hP ↦ ?_
  rw [← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ?_
  have hP' : polyNorm 2 p' (polyFun P) ≤ 1 := by
    refine le_trans ?_ hP
    have : IsProbabilityMeasure (polyMeasure Nat.Primes 2) := by
      unfold polyMeasure
      infer_instance
    exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal (min_le_left _ _))
  have hQ : polyNorm β 2 (polyFun P) ≤ 1 := by
    refine (polyNorm_le_polyNorm hp0 hp2 one_le_two (one_le_two.trans hβ2) ?_ P).trans hP'
    rw [hβ]
    exact le_of_eq (by field_simp; ring)
  have h1 := sum_norm_coeff_sq_div_le (one_le_two.trans hβ2) P hQ P.support
  have hc : ∀ κ : Nat.Primes →₀ ℕ, 0 < multiCoeff β κ := multiCoeff_pos hβ0
  have h2 : ∑ κ ∈ P.support, multiCoeff β κ * hilbertKernel (primeProd κ) ^ 2 ≤ C := by
    have h := hC (P.support.image primeProd) fun n hn ↦ by
      obtain ⟨l, -, rfl⟩ := Finset.mem_image.1 hn
      exact primeProd_ne_zero l
    rw [Finset.sum_image (bijOn_primeProd.injOn.mono (subset_univ _))] at h
    simpa only [divisorFun_primeProd] using h
  rw [symbolPairing_eq_sum 2 hilbertSymbol P Finset.Subset.rfl]
  simp only [hilbertSymbol_div]
  refine (norm_sum_le _ _).trans ?_
  have e : ∀ κ ∈ P.support, ‖P.coeff κ * (hilbertKernel (primeProd κ) : ℂ)‖ =
      (‖P.coeff κ‖ / √(multiCoeff β κ)) *
        (√(multiCoeff β κ) * hilbertKernel (primeProd κ)) := by
    intro κ _
    have := (Real.sqrt_pos.2 (hc κ)).ne'
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hilbertKernel_nonneg _)]
    field_simp
  rw [Finset.sum_congr rfl e]
  refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans ?_
  have e1 : ∀ κ, (‖P.coeff κ‖ / √(multiCoeff β κ)) ^ 2 =
      ‖P.coeff κ‖ ^ 2 / multiCoeff β κ := fun κ ↦ by
    rw [div_pow, Real.sq_sqrt (hc κ).le]
  have e2 : ∀ κ, (√(multiCoeff β κ) * hilbertKernel (primeProd κ)) ^ 2 =
      multiCoeff β κ * hilbertKernel (primeProd κ) ^ 2 := fun κ ↦ by
    rw [mul_pow, Real.sq_sqrt (hc κ).le]
  simp only [e1, e2]
  refine (mul_le_mul (Real.sqrt_le_one.2 h1) (Real.sqrt_le_sqrt h2) (Real.sqrt_nonneg _)
    zero_le_one).trans_eq (one_mul _)

end ContractiveBergman
