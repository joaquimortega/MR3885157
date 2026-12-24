/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.DivisorFun
public import ContractiveBergman.OneVar
public import TauCeti.Probability.Distributions.Cauchy.Basic

/-!
# Olsen's embedding of the Bergman space of Dirichlet series in the half-plane

The inequality `∫_{ℂ_{1/2}} |∑ a_n n^{-s}|² dμ_4 ≤ C ∑ |a_n|² / d_4(n)`, which Bayart, Brevig,
Haimi, Ortega-Cerdà and Perfekt (*Contractive inequalities for Bergman spaces and multiplicative
Hankel forms*, proof of Theorem 10) quote from J.-F. Olsen. The proof given here is elementary. It
is enough to treat finite sums, by Fatou's lemma. On the vertical line `Re s = 1/2 + x` the weight
is at most `192/π · x² (1+x)^{-6} (1+t²)^{-1}`, and for the Cauchy weight the mean value of a
Dirichlet polynomial is a bilinear form with kernel `min(m,n)/max(m,n)`. The integral in `x`
produces the factor `(1 + log mn)^{-3}`, and the resulting form is bounded by a Schur test, with the
elementary bound of the partial sums of `d_4`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

/-! ### The Schur sum -/

private theorem sum_divisorFun_four_le {N : ℕ} {x : ℝ} (hx : 1 ≤ x) (hN : (N : ℝ) ≤ x) :
    ∑ n ∈ Finset.Icc 1 N, divisorFun 4 n ≤ Real.exp 1 * x * (1 + Real.log x) ^ 3 := by
  have h := sum_divisorFun_add_one_le (α := 3) (by norm_num) hx
  rw [show (3 : ℝ) + 1 = 4 by norm_num, Real.rpow_ofNat] at h
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.Icc_subset_Icc_right (Nat.le_floor hN)) fun n _ _ ↦ ?_) h
  exact (divisorFun_pos (by norm_num) _).le

/-- The kernel `(mn)^{-1/2} (min/max) (1 + log mn)^{-3}`. -/
private noncomputable def olsenKernel (m n : ℕ) : ℝ :=
  (√((m : ℝ) * n))⁻¹ * (min (m : ℝ) n / max (m : ℝ) n) * ((1 + Real.log ((m : ℝ) * n)) ^ 3)⁻¹

private theorem sum_le_of_le {m N : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc 1 N with n ≤ m, divisorFun 4 n * olsenKernel m n ≤ Real.exp 1 := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  have hlm : 0 ≤ Real.log m := Real.log_nonneg hm1
  have h1 : ∀ n ∈ (Finset.Icc 1 N).filter (· ≤ m),
      divisorFun 4 n * olsenKernel m n ≤
        divisorFun 4 n * ((m : ℝ)⁻¹ * ((1 + Real.log m) ^ 3)⁻¹) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn.1.1
    have hnm : (n : ℝ) ≤ m := by exact_mod_cast hn.2
    have hn0 : (0 : ℝ) < n := by linarith
    refine mul_le_mul_of_nonneg_left ?_ (divisorFun_pos four_pos n).le
    rw [olsenKernel, min_eq_right hnm, max_eq_left hnm]
    have h2 : (√((m : ℝ) * n))⁻¹ * (n / m) ≤ (m : ℝ)⁻¹ := by
      have hs : (n : ℝ) ≤ √((m : ℝ) * n) := by
        refine Real.le_sqrt_of_sq_le ?_
        nlinarith
      rw [inv_mul_eq_div, div_le_iff₀ (Real.sqrt_pos.2 (mul_pos hm0 hn0)), inv_mul_eq_div]
      exact div_le_div_of_nonneg_right hs hm0.le
    have h3 : Real.log m ≤ Real.log ((m : ℝ) * n) :=
      Real.log_le_log hm0 (le_mul_of_one_le_right hm0.le hn1)
    have : 0 ≤ Real.log ((m : ℝ) * n) := hlm.trans h3
    gcongr
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  have h4 : ∑ n ∈ Finset.Icc 1 N with n ≤ m, divisorFun 4 n ≤
      Real.exp 1 * m * (1 + Real.log m) ^ 3 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (t := Finset.Icc 1 m) (fun n hn ↦ ?_)
      fun n _ _ ↦ (divisorFun_pos four_pos n).le) (sum_divisorFun_four_le hm1 le_rfl)
    rw [Finset.mem_filter, Finset.mem_Icc] at hn
    exact Finset.mem_Icc.2 ⟨hn.1.1, hn.2⟩
  refine (mul_le_mul_of_nonneg_right h4 (by positivity)).trans_eq ?_
  have : (1 + Real.log m) ^ 3 ≠ 0 := by positivity
  field_simp

private theorem sum_block_le {m k : ℕ} (hm : 1 ≤ m) (s : Finset ℕ)
    (hs : ∀ n ∈ s, 2 ^ k * m < n ∧ n ≤ 2 ^ (k + 1) * m) :
    ∑ n ∈ s, divisorFun 4 n * olsenKernel m n ≤ 16 * Real.exp 1 * (√2)⁻¹ ^ k := by
  have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hm0 : (0 : ℝ) < m := by linarith
  set y : ℝ := 2 ^ k * m with hy
  have hy1 : 1 ≤ y := one_le_mul_of_one_le_of_one_le (one_le_pow₀ one_le_two) hm1
  have hy0 : 0 < y := by linarith
  have hly : 0 ≤ Real.log y := Real.log_nonneg hy1
  have h1 : ∀ n ∈ s, divisorFun 4 n * olsenKernel m n ≤
      divisorFun 4 n * (√m * (y * √y)⁻¹ * ((1 + Real.log y) ^ 3)⁻¹) := by
    intro n hn
    have hyn : y ≤ n := by
      rw [hy]
      exact_mod_cast (hs n hn).1.le
    have hmn : (m : ℝ) ≤ n :=
      le_trans (le_mul_of_one_le_left hm0.le (one_le_pow₀ one_le_two)) hyn
    have hn0 : (0 : ℝ) < n := by linarith
    refine mul_le_mul_of_nonneg_left ?_ (divisorFun_pos four_pos n).le
    rw [olsenKernel, min_eq_left hmn, max_eq_right hmn]
    have h2 : (√((m : ℝ) * n))⁻¹ * (m / n) = √m * (n * √n)⁻¹ := by
      rw [Real.sqrt_mul hm0.le]
      have e1 : √m ^ 2 = (m : ℝ) := Real.sq_sqrt hm0.le
      have e2 : √m ≠ 0 := (Real.sqrt_pos.2 hm0).ne'
      have e3 : √n ≠ 0 := (Real.sqrt_pos.2 hn0).ne'
      field_simp
      rw [e1]
    have h3 : Real.log y ≤ Real.log ((m : ℝ) * n) :=
      Real.log_le_log hy0 (hyn.trans (le_mul_of_one_le_left hn0.le hm1))
    rw [h2]
    have : 0 ≤ Real.log ((m : ℝ) * n) := hly.trans h3
    gcongr
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.sum_mul]
  have h4 : ∑ n ∈ s, divisorFun 4 n ≤ Real.exp 1 * (2 * y) * (1 + Real.log (2 * y)) ^ 3 := by
    refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg
      (t := Finset.Icc 1 (2 ^ (k + 1) * m)) (fun n hn ↦ ?_)
      fun n _ _ ↦ (divisorFun_pos four_pos n).le)
      (sum_divisorFun_four_le (by linarith) (le_of_eq ?_))
    · exact Finset.mem_Icc.2 ⟨Nat.one_le_of_lt (hs n hn).1, (hs n hn).2⟩
    · rw [hy]
      push_cast
      ring
  have h5 : 1 + Real.log (2 * y) ≤ 2 * (1 + Real.log y) := by
    rw [Real.log_mul two_ne_zero hy0.ne']
    have := Real.log_le_sub_one_of_pos (zero_lt_two' ℝ)
    linarith
  have h6 : 0 ≤ 1 + Real.log (2 * y) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ 2 * y by linarith)
    linarith
  have h7 : (1 + Real.log (2 * y)) ^ 3 ≤ 8 * (1 + Real.log y) ^ 3 := by
    refine (pow_le_pow_left₀ h6 h5 3).trans_eq ?_
    ring
  have h8 : √m * (√y)⁻¹ = (√2)⁻¹ ^ k := by
    have hp : √((2 : ℝ) ^ k) = √2 ^ k := by
      rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), ← pow_mul, mul_comm, pow_mul,
        Real.sq_sqrt zero_le_two]
    rw [hy, Real.sqrt_mul (by positivity), hp, inv_pow]
    have : √m ≠ 0 := (Real.sqrt_pos.2 hm0).ne'
    field_simp
  refine (mul_le_mul_of_nonneg_right (h4.trans (mul_le_mul_of_nonneg_left h7 (by positivity)))
    (by positivity)).trans_eq ?_
  rw [← h8]
  have : (1 + Real.log y) ^ 3 ≠ 0 := by positivity
  have : √y ≠ 0 := (Real.sqrt_pos.2 hy0).ne'
  field_simp
  ring

private theorem sum_geometric_sqrt_le (K : ℕ) : ∑ k ∈ Finset.range K, (√2)⁻¹ ^ k ≤ 4 := by
  have h2 : (4 / 3 : ℝ) ≤ √2 := Real.le_sqrt_of_sq_le (by norm_num)
  have h0 : (0 : ℝ) ≤ (√2)⁻¹ := by positivity
  have h1 : (√2)⁻¹ ≤ (3 / 4 : ℝ) := by
    rw [inv_le_comm₀ (by positivity) (by norm_num)]
    exact le_trans (by norm_num) h2
  refine le_trans (Finset.sum_le_sum fun k _ ↦ pow_le_pow_left₀ h0 h1 k) ?_
  rw [geom_sum_eq (by norm_num)]
  have := pow_nonneg (show (0 : ℝ) ≤ 3 / 4 by norm_num) K
  rw [div_le_iff_of_neg (by norm_num)]
  linarith

private theorem sum_divisorFun_olsenKernel_le {m N : ℕ} (hm : 1 ≤ m) :
    ∑ n ∈ Finset.Icc 1 N, divisorFun 4 n * olsenKernel m n ≤ 65 * Real.exp 1 := by
  rw [← Finset.sum_filter_add_sum_filter_not _ (· ≤ m)]
  have h1 := sum_le_of_le (N := N) hm
  have h2 : ∑ n ∈ Finset.Icc 1 N with ¬n ≤ m, divisorFun 4 n * olsenKernel m n ≤
      64 * Real.exp 1 := by
    set t := (Finset.Icc 1 N).filter (¬· ≤ m) with ht
    have hmaps : ∀ n ∈ t, Nat.log 2 ((n - 1) / m) ∈ Finset.range N := by
      intro n hn
      rw [ht, Finset.mem_filter, Finset.mem_Icc] at hn
      refine Finset.mem_range.2 ((Nat.log_le_self _ _).trans_lt ?_)
      exact (Nat.div_le_self _ _).trans_lt (by omega)
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    have h3 : ∀ k ∈ Finset.range N,
        ∑ n ∈ t with Nat.log 2 ((n - 1) / m) = k, divisorFun 4 n * olsenKernel m n ≤
          16 * Real.exp 1 * (√2)⁻¹ ^ k := by
      intro k _
      refine sum_block_le hm _ fun n hn ↦ ?_
      rw [Finset.mem_filter, ht, Finset.mem_filter, Finset.mem_Icc] at hn
      obtain ⟨⟨-, hnm⟩, hk⟩ := hn
      have hq : (n - 1) / m ≠ 0 := (Nat.div_pos (by omega) (by omega)).ne'
      have ha : 2 ^ k ≤ (n - 1) / m := hk ▸ Nat.pow_log_le_self 2 hq
      have hb : (n - 1) / m < 2 ^ (k + 1) := hk ▸ Nat.lt_pow_succ_log_self one_lt_two _
      rw [Nat.le_div_iff_mul_le (by omega)] at ha
      rw [Nat.div_lt_iff_lt_mul (by omega)] at hb
      omega
    refine (Finset.sum_le_sum h3).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left (sum_geometric_sqrt_le N) (by positivity)).trans_eq ?_
    ring
  linarith

/-- The bilinear form of the kernel is bounded on the sequences weighted by `d_4`. -/
private theorem sum_sum_olsenKernel_le (N : ℕ) (x : ℕ → ℝ) :
    ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N, x m * x n * olsenKernel m n ≤
      65 * Real.exp 1 * ∑ n ∈ Finset.Icc 1 N, x n ^ 2 / divisorFun 4 n := by
  have hd : ∀ n, 0 < √(divisorFun 4 n) := fun n ↦ Real.sqrt_pos.2 (divisorFun_pos four_pos n)
  set K : ℕ → ℕ → ℝ := fun m n ↦
    √(divisorFun 4 m) * √(divisorFun 4 n) * olsenKernel m n with hK
  set y : ℕ → ℝ := fun n ↦ x n / √(divisorFun 4 n) with hy
  have hK0 : ∀ m n, 1 ≤ m → 1 ≤ n → 0 ≤ olsenKernel m n := by
    intro m n hm hn
    have : (1 : ℝ) ≤ (m : ℝ) * n := by exact_mod_cast Nat.mul_le_mul hm hn
    have := Real.log_nonneg this
    unfold olsenKernel
    positivity
  have h := sum_sum_mul_le_of_schur (Finset.Icc 1 N) K
    (fun m hm n hn ↦ mul_nonneg (by positivity)
      (hK0 m n (Finset.mem_Icc.1 hm).1 (Finset.mem_Icc.1 hn).1))
    (fun m _ n _ ↦ by
      simp only [hK, olsenKernel, mul_comm (m : ℝ), min_comm (m : ℝ), max_comm (m : ℝ)]
      ring)
    (fun n ↦ (√(divisorFun 4 n))⁻¹) (fun n _ ↦ inv_pos.2 (hd n)) (65 * Real.exp 1)
    (fun m hm ↦ ?_) y y
  · have e1 : ∀ m n, K m n * y m * y n = x m * x n * olsenKernel m n := by
      intro m n
      have := (hd m).ne'
      have := (hd n).ne'
      simp only [hK, hy]
      field_simp
    have e2 : ∀ n, y n ^ 2 = x n ^ 2 / divisorFun 4 n := by
      intro n
      rw [hy, div_pow, Real.sq_sqrt (divisorFun_pos four_pos n).le]
    simp only [e1, e2] at h
    rwa [mul_assoc, Real.mul_self_sqrt] at h
    exact Finset.sum_nonneg fun n _ ↦ div_nonneg (sq_nonneg _) (divisorFun_pos four_pos n).le
  · refine le_of_eq_of_le (Finset.sum_congr rfl fun n _ ↦ ?_)
      (sum_divisorFun_olsenKernel_le (N := N) (Finset.mem_Icc.1 hm).1)
    have := (hd m).ne'
    have := (hd n).ne'
    simp only [hK]
    field_simp
    rw [Real.sq_sqrt (divisorFun_pos four_pos n).le]
    ring

/-! ### The integrals -/

private theorem integral_cpow_div_one_add_sq {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ∫ t : ℝ, (Real.pi⁻¹ * (1 + t ^ 2)⁻¹) •
        ((m : ℂ) ^ (-((t : ℂ) * Complex.I)) * conj ((n : ℂ) ^ (-((t : ℂ) * Complex.I)))) =
      ((min (m : ℝ) n / max (m : ℝ) n : ℝ) : ℂ) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hcpow : ∀ (k : ℕ), 1 ≤ k → ∀ t : ℝ, (k : ℂ) ^ (-((t : ℂ) * Complex.I)) =
      Complex.exp (-((Real.log k : ℂ) * ((t : ℂ) * Complex.I))) := by
    intro k hk t
    rw [Complex.cpow_def_of_ne_zero (by exact_mod_cast (show k ≠ 0 by omega)),
      ← Complex.natCast_log, mul_neg]
  set u := Real.log n - Real.log m with hu
  have h1 : ∀ t : ℝ, (m : ℂ) ^ (-((t : ℂ) * Complex.I)) *
      conj ((n : ℂ) ^ (-((t : ℂ) * Complex.I))) = Complex.exp ((u : ℂ) * t * Complex.I) := by
    intro t
    rw [hcpow m hm, hcpow n hn, ← Complex.exp_conj, ← Complex.exp_add]
    congr 1
    simp only [map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I, hu, Complex.ofReal_sub]
    ring
  have h2 : charFun (cauchyMeasure 0 1) u = Complex.exp (-((|u| : ℝ) : ℂ)) := by
    rw [TauCeti.Probability.charFun_cauchyMeasure]
    simp
  rw [charFun_apply_real, cauchyMeasure_of_scale_ne_zero 0 one_ne_zero,
    integral_withDensity_eq_integral_toReal_smul (by unfold cauchyPDF; fun_prop)
      (ae_of_all _ fun _ ↦ by simp [cauchyPDF])] at h2
  have h3 : ∀ t : ℝ, (cauchyPDF 0 1 t).toReal = Real.pi⁻¹ * (1 + t ^ 2)⁻¹ := by
    intro t
    rw [cauchyPDF, ENNReal.toReal_ofReal (by unfold cauchyPDFReal; positivity), cauchyPDFReal]
    simp [add_comm]
  simp only [h3, ← h1] at h2
  rw [h2, ← Complex.ofReal_neg, ← Complex.ofReal_exp]
  congr 1
  rcases le_total (m : ℝ) n with h | h
  · have : Real.log m ≤ Real.log n := Real.log_le_log hm0 h
    rw [min_eq_left h, max_eq_right h, abs_of_nonneg (by linarith), hu, neg_sub, Real.exp_sub,
      Real.exp_log hm0, Real.exp_log hn0]
  · have : Real.log n ≤ Real.log m := Real.log_le_log hn0 h
    rw [min_eq_right h, max_eq_left h, abs_of_nonpos (by linarith), neg_neg, hu, Real.exp_sub,
      Real.exp_log hm0, Real.exp_log hn0]

/-- The mean value of a finite Dirichlet series on a vertical line, for the Cauchy weight. -/
private theorem lintegral_line_le (N : ℕ) (b : ℕ → ℂ) :
    ∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2)⁻¹) *
        ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ₑ ^ 2 ≤
      ENNReal.ofReal (Real.pi * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖b m‖ * ‖b n‖ * (min (m : ℝ) n / max (m : ℝ) n)) := by
  set S : ℝ → ℂ := fun t ↦ ∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-((t : ℂ) * Complex.I)) with hS
  have hmeas : ∀ n : ℕ, Measurable fun t : ℝ ↦ (n : ℂ) ^ (-((t : ℂ) * Complex.I)) := fun n ↦ by
    fun_prop
  have hnorm : ∀ n ∈ Finset.Icc 1 N, ∀ t : ℝ, ‖(n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ = 1 := by
    intro n hn t
    rw [Complex.norm_natCast_cpow_of_pos (Finset.mem_Icc.1 hn).1]
    simp
  set w : ℝ → ℝ := fun t ↦ Real.pi⁻¹ * (1 + t ^ 2)⁻¹ with hw
  have hwint : Integrable w := integrable_inv_one_add_sq.const_mul _
  have hint : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N, Integrable fun t : ℝ ↦
      w t • ((m : ℂ) ^ (-((t : ℂ) * Complex.I)) * conj ((n : ℂ) ^ (-((t : ℂ) * Complex.I)))) := by
    intro m hm n hn
    refine hwint.smul_of_top_left (memLp_top_of_bound ?_ 1 (ae_of_all _ fun t ↦ ?_))
    · exact ((hmeas m).mul (Complex.continuous_conj.measurable.comp
        (hmeas n))).aestronglyMeasurable
    · rw [norm_mul, RCLike.norm_conj, hnorm m hm, hnorm n hn, one_mul]
  have hsq : ∀ t, w t * ‖S t‖ ^ 2 = (∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      b m * conj (b n) * (w t • ((m : ℂ) ^ (-((t : ℂ) * Complex.I)) *
        conj ((n : ℂ) ^ (-((t : ℂ) * Complex.I)))))).re := by
    intro t
    have h : ((w t * ‖S t‖ ^ 2 : ℝ) : ℂ) = ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        b m * conj (b n) * (w t • ((m : ℂ) ^ (-((t : ℂ) * Complex.I)) *
          conj ((n : ℂ) ^ (-((t : ℂ) * Complex.I))))) := by
      rw [Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.mul_conj', hS, map_sum,
        Finset.sum_mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [map_mul, Complex.real_smul]
      ring
    rw [← h, Complex.ofReal_re]
  have hIint : Integrable fun t ↦ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      b m * conj (b n) * (w t • ((m : ℂ) ^ (-((t : ℂ) * Complex.I)) *
        conj ((n : ℂ) ^ (-((t : ℂ) * Complex.I))))) :=
    integrable_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun n hn ↦
      (hint m hm n hn).const_mul _
  have hval : ∫ t, w t * ‖S t‖ ^ 2 ≤ ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
      ‖b m‖ * ‖b n‖ * (min (m : ℝ) n / max (m : ℝ) n) := by
    simp only [hsq]
    rw [← RCLike.re_eq_complex_re, integral_re hIint, RCLike.re_eq_complex_re,
      integral_finsetSum _ fun m hm ↦ integrable_finsetSum _ fun n hn ↦
        (hint m hm n hn).const_mul _]
    refine (Complex.re_le_norm _).trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_))
    rw [integral_finsetSum _ fun n hn ↦ (hint m hm n hn).const_mul _]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ le_of_eq ?_)
    rw [integral_const_mul, hw, integral_cpow_div_one_add_sq (Finset.mem_Icc.1 hm).1
      (Finset.mem_Icc.1 hn).1, norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hint2 : Integrable fun t ↦ w t * ‖S t‖ ^ 2 := by
    simp only [hsq]
    exact hIint.re
  have h1 : ∀ t : ℝ, ENNReal.ofReal ((1 + t ^ 2)⁻¹) * ‖S t‖ₑ ^ 2 =
      ENNReal.ofReal Real.pi * ENNReal.ofReal (w t * ‖S t‖ ^ 2) := by
    intro t
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul Real.pi_pos.le, hw]
    congr 1
    field_simp
  change ∫⁻ t : ℝ, ENNReal.ofReal ((1 + t ^ 2)⁻¹) * ‖S t‖ₑ ^ 2 ≤ _
  simp only [h1]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ENNReal.ofReal_mul Real.pi_pos.le]
  gcongr
  rw [← ofReal_integral_eq_lintegral_ofReal hint2
    (ae_of_all _ fun t ↦ by positivity)]
  exact ENNReal.ofReal_le_ofReal hval

private theorem lintegral_sq_mul_le {L : ℝ} (hL : 0 ≤ L) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ 2 * (1 + x) ^ (-6 : ℝ) * Real.exp (-(L * x))) ≤
      ENNReal.ofReal (16 * ((1 + L) ^ 3)⁻¹) := by
  rcases le_or_gt L 1 with h | h
  · have hv : ∫ x in Ioi (0 : ℝ), (1 + x ^ 2)⁻¹ = Real.pi / 2 := by
      rw [integral_Ioi_inv_one_add_sq, Real.arctan_zero, sub_zero]
    have hi : IntegrableOn (fun x : ℝ ↦ (1 + x ^ 2)⁻¹) (Ioi 0) :=
      integrable_inv_one_add_sq.integrableOn
    calc _ ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal ((1 + x ^ 2)⁻¹) := by
          refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          have hx0 : 0 < x := hx
          have h2 : Real.exp (-(L * x)) ≤ 1 := by
            rw [Real.exp_le_one_iff, neg_nonpos]
            positivity
          refine (mul_le_of_le_one_right (by positivity) h2).trans ?_
          rw [Real.rpow_neg (by positivity), Real.rpow_ofNat, ← div_eq_mul_inv,
            inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
          have h3 : x ^ 2 ≤ (1 + x) ^ 2 := pow_le_pow_left₀ hx0.le (by linarith) 2
          have h4 : 1 + x ^ 2 ≤ (1 + x) ^ 4 := by
            have h5 : (1 + x ^ 2) ≤ (1 + x) ^ 2 := by nlinarith
            exact h5.trans (pow_le_pow_right₀ (by linarith) (by norm_num))
          calc x ^ 2 * (1 + x ^ 2) ≤ (1 + x) ^ 2 * (1 + x) ^ 4 :=
                mul_le_mul h3 h4 (by positivity) (by positivity)
            _ = (1 + x) ^ 6 := by ring
      _ = ENNReal.ofReal (Real.pi / 2) := by
          rw [← hv, ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun x ↦ by positivity)]
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← div_eq_mul_inv, le_div_iff₀ (by positivity)]
          have h1 : (1 + L) ^ 3 ≤ 2 ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
          have h2 := mul_le_mul (div_le_div_of_nonneg_right Real.pi_le_four zero_le_two) h1
            (by positivity) (by norm_num)
          linarith
  · have hL0 : 0 < L := by linarith
    have hv : ∫ x in Ioi (0 : ℝ), x ^ ((3 : ℝ) - 1) * Real.exp (-(L * x)) = 2 / L ^ 3 := by
      rw [Real.integral_rpow_mul_exp_neg_mul_Ioi (by norm_num) hL0]
      have hG : Real.Gamma 3 = 2 := by
        rw [show (3 : ℝ) = (2 : ℕ) + 1 by norm_num, Real.Gamma_nat_eq_factorial]
        norm_num
      rw [hG, Real.rpow_ofNat, one_div, inv_pow]
      ring
    have hi : IntegrableOn (fun x : ℝ ↦ x ^ ((3 : ℝ) - 1) * Real.exp (-(L * x))) (Ioi 0) := by
      refine Integrable.of_integral_ne_zero ?_
      rw [hv]
      positivity
    calc _ ≤ ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (x ^ ((3 : ℝ) - 1) * Real.exp (-(L * x))) := by
          refine setLIntegral_mono' measurableSet_Ioi fun x hx ↦ ENNReal.ofReal_le_ofReal ?_
          have hx0 : 0 < x := hx
          rw [show (3 : ℝ) - 1 = 2 by norm_num, Real.rpow_two]
          refine mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (sq_nonneg _) ?_)
            (Real.exp_pos _).le
          exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by norm_num)
      _ = ENNReal.ofReal (2 / L ^ 3) := by
          rw [← hv, ofReal_integral_eq_lintegral_ofReal hi]
          filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
          have hx0 : (0 : ℝ) < x := hx
          positivity
      _ ≤ _ := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (1 + L) ^ 3 ≤ (2 * L) ^ 3 := pow_le_pow_left₀ (by linarith) (by linarith) 3
          nlinarith [pow_pos hL0 3]

/-! ### The embedding for finite sums -/

private theorem halfPlane_density_le {x t : ℝ} (hx : 0 < x) :
    (4 - 1) / Real.pi * x ^ ((4 : ℝ) - 2) *
        (4 ^ ((4 : ℝ) - 1) / ‖((1 / 2 + x : ℝ) : ℂ) + t * Complex.I + 1 / 2‖ ^ (2 * (4 : ℝ))) ≤
      192 / Real.pi * (x ^ 2 * (1 + x) ^ (-6 : ℝ)) * (1 + t ^ 2)⁻¹ := by
  set z : ℂ := ((1 / 2 + x : ℝ) : ℂ) + t * Complex.I + 1 / 2 with hz
  have hsq : ‖z‖ ^ 2 = (1 + x) ^ 2 + t ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hz]
    simp
    ring
  have h8 : ‖z‖ ^ (2 * (4 : ℝ)) = ((1 + x) ^ 2 + t ^ 2) ^ 4 := by
    rw [show 2 * (4 : ℝ) = ((2 * 4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, pow_mul, hsq]
  have h6 : (1 + x) ^ (-6 : ℝ) = (((1 + x) ^ 2) ^ 3)⁻¹ := by
    rw [Real.rpow_neg (by positivity), ← pow_mul,
      show (6 : ℝ) = ((2 * 3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
  have hb : ((1 + x) ^ 2) ^ 3 * (1 + t ^ 2) ≤ ((1 + x) ^ 2 + t ^ 2) ^ 4 := by
    rw [pow_succ ((1 + x) ^ 2 + t ^ 2) 3]
    refine mul_le_mul (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right (sq_nonneg t)) 3)
      ?_ (by positivity) (by positivity)
    have : 1 ≤ (1 + x) ^ 2 := one_le_pow₀ (by linarith)
    linarith
  rw [h8, h6, show (4 : ℝ) - 2 = 2 by norm_num, show (4 : ℝ) - 1 = 3 by norm_num, Real.rpow_two,
    Real.rpow_ofNat]
  have e : 3 / Real.pi * x ^ 2 * (4 ^ 3 / ((1 + x) ^ 2 + t ^ 2) ^ 4) =
      192 / Real.pi * x ^ 2 * (((1 + x) ^ 2 + t ^ 2) ^ 4)⁻¹ := by ring
  have e' : 192 / Real.pi * (x ^ 2 * (((1 + x) ^ 2) ^ 3)⁻¹) * (1 + t ^ 2)⁻¹ =
      192 / Real.pi * x ^ 2 * (((1 + x) ^ 2) ^ 3 * (1 + t ^ 2))⁻¹ := by
    rw [mul_inv]
    ring
  rw [e, e']
  exact mul_le_mul_of_nonneg_left (inv_anti₀ (by positivity) hb) (by positivity)

private theorem lintegral_complex_eq (f : ℂ → ℝ≥0∞) (hf : Measurable f) :
    ∫⁻ s, f s = ∫⁻ σ : ℝ, ∫⁻ t : ℝ, f (σ + t * Complex.I) := by
  rw [← Complex.volume_preserving_equiv_real_prod.symm.lintegral_comp hf, Measure.volume_eq_prod,
    lintegral_prod (fun a ↦ f (Complex.measurableEquivRealProd.symm a))
      (hf.comp Complex.measurableEquivRealProd.symm.measurable).aemeasurable]
  refine lintegral_congr fun σ ↦ lintegral_congr fun t ↦ ?_
  rw [Complex.measurableEquivRealProd_symm_apply, Complex.mk_eq_add_mul_I]

/-- The density of `μ_4` with respect to the area measure. -/
private noncomputable def halfPlaneDensity (s : ℂ) : ℝ :=
  (4 - 1) / Real.pi * (s.re - 1 / 2) ^ ((4 : ℝ) - 2) *
    (4 ^ ((4 : ℝ) - 1) / ‖s + 1 / 2‖ ^ (2 * (4 : ℝ)))

/-- An integral for `μ_4` is estimated line by line. -/
private theorem lintegral_halfPlaneMeasure_four_le {f : ℂ → ℝ≥0∞} (hf : Measurable f)
    {g : ℝ → ℝ≥0∞}
    (h : ∀ x : ℝ, 0 < x → ∫⁻ t : ℝ, ENNReal.ofReal (halfPlaneDensity
      (((1 / 2 + x : ℝ) : ℂ) + t * Complex.I)) * f (((1 / 2 + x : ℝ) : ℂ) + t * Complex.I) ≤ g x) :
    ∫⁻ s, f s ∂halfPlaneMeasure 4 ≤ ∫⁻ x in Ioi (0 : ℝ), g x := by
  have hDm : Measurable halfPlaneDensity := by
    unfold halfPlaneDensity
    fun_prop
  have hHm : MeasurableSet {s : ℂ | 1 / 2 < s.re} :=
    measurableSet_lt measurable_const Complex.measurable_re
  set F : ℂ → ℝ≥0∞ := {s : ℂ | 1 / 2 < s.re}.indicator fun s ↦
    ENNReal.ofReal (halfPlaneDensity s) * f s with hF
  have hFm : Measurable F := (hDm.ennreal_ofReal.mul hf).indicator hHm
  have h0 : ∫⁻ s, f s ∂halfPlaneMeasure 4 = ∫⁻ s, F s := by
    rw [hF, lintegral_indicator hHm, halfPlaneMeasure,
      lintegral_withDensity_eq_lintegral_mul _ (by exact hDm.ennreal_ofReal) hf]
    rfl
  rw [h0, lintegral_complex_eq F hFm,
    ← lintegral_add_right_eq_self (fun σ : ℝ ↦ ∫⁻ t : ℝ, F (σ + t * Complex.I)) (1 / 2),
    ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_mono fun x ↦ ?_
  have hmem : ∀ t : ℝ, ((x + 1 / 2 : ℝ) : ℂ) + t * Complex.I ∈ {s : ℂ | 1 / 2 < s.re} ↔
      0 < x := by
    intro t
    simp
  by_cases hx : 0 < x
  swap
  · have : ∀ t : ℝ, F (((x + 1 / 2 : ℝ) : ℂ) + t * Complex.I) = 0 := fun t ↦
      indicator_of_notMem (fun h ↦ hx ((hmem t).1 h)) _
    simp only [this, lintegral_zero]
    exact zero_le
  rw [indicator_of_mem (mem_Ioi.2 hx)]
  refine le_of_eq_of_le (lintegral_congr fun t ↦ ?_) (h x hx)
  rw [hF, indicator_of_mem ((hmem t).2 hx), add_comm x]

/-- The integral of a finite Dirichlet series on the vertical line `Re s = 1/2 + x`. -/
private theorem lintegral_line_density_le (a : ℕ → ℂ) (N : ℕ) {x : ℝ} (hx : 0 < x) :
    ∫⁻ t : ℝ, ENNReal.ofReal (halfPlaneDensity (((1 / 2 + x : ℝ) : ℂ) + t * Complex.I)) *
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(((1 / 2 + x : ℝ) : ℂ) + t * Complex.I))‖ₑ ^ 2 ≤
      ENNReal.ofReal (192 * (x ^ 2 * (1 + x) ^ (-6 : ℝ)) *
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ‖a m * (m : ℂ) ^ (-((1 / 2 + x : ℝ) : ℂ))‖ *
            ‖a n * (n : ℂ) ^ (-((1 / 2 + x : ℝ) : ℂ))‖ * (min (m : ℝ) n / max (m : ℝ) n)) := by
  set b : ℕ → ℂ := fun n ↦ a n * (n : ℂ) ^ (-((1 / 2 + x : ℝ) : ℂ)) with hb
  set c : ℝ := 192 / Real.pi * (x ^ 2 * (1 + x) ^ (-6 : ℝ)) with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 : ∀ t : ℝ,
      ENNReal.ofReal (halfPlaneDensity (((1 / 2 + x : ℝ) : ℂ) + t * Complex.I)) *
        ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(((1 / 2 + x : ℝ) : ℂ) + t * Complex.I))‖ₑ ^ 2 ≤
        ENNReal.ofReal c * (ENNReal.ofReal ((1 + t ^ 2)⁻¹) *
          ‖∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ₑ ^ 2) := by
    intro t
    have e : ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-(((1 / 2 + x : ℝ) : ℂ) + t * Complex.I)) =
        ∑ n ∈ Finset.Icc 1 N, b n * (n : ℂ) ^ (-((t : ℂ) * Complex.I)) := by
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn0 : (n : ℂ) ≠ 0 := by
        exact_mod_cast (Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hn).1)
      rw [hb, neg_add, Complex.cpow_add _ _ hn0, mul_assoc]
    rw [e, ← mul_assoc, ← ENNReal.ofReal_mul hc0]
    gcongr
    have hre : (((1 / 2 + x : ℝ) : ℂ) + t * Complex.I).re - 1 / 2 = x := by simp
    simp only [halfPlaneDensity, hre]
    exact halfPlane_density_le hx
  refine (lintegral_mono h1).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (lintegral_line_le N b) _).trans_eq ?_
  rw [← ENNReal.ofReal_mul hc0, hc]
  congr 1
  simp only [hb]
  field_simp

private theorem norm_natCast_cpow_half_add {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    ‖(k : ℂ) ^ (-((1 / 2 + x : ℝ) : ℂ))‖ = (√k)⁻¹ * Real.exp (-(Real.log k * x)) := by
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Complex.norm_natCast_cpow_of_pos hk, Complex.neg_re, Complex.ofReal_re, neg_add,
    Real.rpow_add hk0, Real.rpow_neg hk0.le, ← Real.sqrt_eq_rpow, Real.rpow_def_of_pos hk0,
    mul_neg]

/-- The integral in `x` of the bounds on the vertical lines. -/
private theorem lintegral_Ioi_line_bound_le (a : ℕ → ℂ) (N : ℕ) :
    ∫⁻ x in Ioi (0 : ℝ), ENNReal.ofReal (192 * (x ^ 2 * (1 + x) ^ (-6 : ℝ)) *
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ‖a m * (m : ℂ) ^ (-((1 / 2 + x : ℝ) : ℂ))‖ *
            ‖a n * (n : ℂ) ^ (-((1 / 2 + x : ℝ) : ℂ))‖ * (min (m : ℝ) n / max (m : ℝ) n)) ≤
      ENNReal.ofReal (3072 * ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ‖a m‖ * ‖a n‖ * olsenKernel m n) := by
  set C : ℕ → ℕ → ℝ := fun m n ↦
    ‖a m‖ * ‖a n‖ * ((√((m : ℝ) * n))⁻¹ * (min (m : ℝ) n / max (m : ℝ) n)) with hC
  have hC0 : ∀ m n, 0 ≤ 192 * C m n := fun m n ↦ by
    rw [hC]
    positivity
  set g : ℕ → ℕ → ℝ → ℝ := fun m n x ↦
    x ^ 2 * (1 + x) ^ (-6 : ℝ) * Real.exp (-(Real.log ((m : ℝ) * n) * x)) with hg
  have hgm : ∀ m n, Measurable fun x ↦ ENNReal.ofReal (g m n x) := fun m n ↦ by
    rw [hg]
    fun_prop
  have hterm : ∀ x : ℝ, 0 < x → ENNReal.ofReal (192 * (x ^ 2 * (1 + x) ^ (-6 : ℝ)) *
        ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
          ‖a m * (m : ℂ) ^ (-((1 / 2 + x : ℝ) : ℂ))‖ *
            ‖a n * (n : ℂ) ^ (-((1 / 2 + x : ℝ) : ℂ))‖ * (min (m : ℝ) n / max (m : ℝ) n)) =
      ∑ m ∈ Finset.Icc 1 N, ∑ n ∈ Finset.Icc 1 N,
        ENNReal.ofReal (192 * C m n) * ENNReal.ofReal (g m n x) := by
    intro x hx
    have hg0 : ∀ m n, 0 ≤ g m n x := fun m n ↦ by
      rw [hg]
      positivity
    simp only [← ENNReal.ofReal_mul (hC0 _ _)]
    simp only [← ENNReal.ofReal_sum_of_nonneg fun n _ ↦ mul_nonneg (hC0 _ n) (hg0 _ n)]
    rw [← ENNReal.ofReal_sum_of_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦
      mul_nonneg (hC0 m n) (hg0 m n)]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n hn ↦ ?_
    have hm0 : (0 : ℝ) < m := by exact_mod_cast (Finset.mem_Icc.1 hm).1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (Finset.mem_Icc.1 hn).1
    simp only [hC, hg, norm_mul]
    rw [norm_natCast_cpow_half_add (Finset.mem_Icc.1 hm).1,
      norm_natCast_cpow_half_add (Finset.mem_Icc.1 hn).1, Real.sqrt_mul hm0.le,
      Real.log_mul hm0.ne' hn0.ne', mul_inv, add_mul, neg_add, Real.exp_add]
    ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hterm,
    lintegral_finsetSum _ fun m _ ↦ Finset.measurable_sum _ fun n _ ↦ (hgm m n).const_mul _]
  have hmn : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N, (1 : ℝ) ≤ (m : ℝ) * n := by
    intro m hm n hn
    exact_mod_cast Nat.mul_le_mul (Finset.mem_Icc.1 hm).1 (Finset.mem_Icc.1 hn).1
  have h2 : ∀ m ∈ Finset.Icc 1 N, ∫⁻ x in Ioi (0 : ℝ), ∑ n ∈ Finset.Icc 1 N,
        ENNReal.ofReal (192 * C m n) * ENNReal.ofReal (g m n x) ≤
      ∑ n ∈ Finset.Icc 1 N, ENNReal.ofReal (3072 * (‖a m‖ * ‖a n‖ * olsenKernel m n)) := by
    intro m hm
    rw [lintegral_finsetSum _ fun n _ ↦ (hgm m n).const_mul _]
    refine Finset.sum_le_sum fun n hn ↦ ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine (mul_le_mul_right (lintegral_sq_mul_le (Real.log_nonneg (hmn m hm n hn))) _).trans_eq ?_
    rw [← ENNReal.ofReal_mul (hC0 m n)]
    congr 1
    rw [hC, olsenKernel]
    ring
  refine (Finset.sum_le_sum h2).trans_eq ?_
  have hK0 : ∀ m ∈ Finset.Icc 1 N, ∀ n ∈ Finset.Icc 1 N,
      0 ≤ 3072 * (‖a m‖ * ‖a n‖ * olsenKernel m n) := by
    intro m hm n hn
    have := Real.log_nonneg (hmn m hm n hn)
    unfold olsenKernel
    positivity
  rw [Finset.sum_congr rfl fun m hm ↦ (ENNReal.ofReal_sum_of_nonneg (hK0 m hm)).symm,
    ← ENNReal.ofReal_sum_of_nonneg fun m hm ↦ Finset.sum_nonneg (hK0 m hm)]
  simp only [← Finset.mul_sum]

/-- The embedding for finite sums, with a constant independent of the number of terms. -/
private theorem lintegral_halfPlane_finset_le (a : ℕ → ℂ) (N : ℕ) :
    ∫⁻ s, ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)‖ₑ ^ 2 ∂halfPlaneMeasure 4 ≤
      ENNReal.ofReal (3072 * (65 * Real.exp 1) *
        ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 / divisorFun 4 n) := by
  have hSm : Measurable fun s : ℂ ↦ ‖∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)‖ₑ ^ 2 := by
    fun_prop
  refine (lintegral_halfPlaneMeasure_four_le hSm
    fun x hx ↦ lintegral_line_density_le a N hx).trans ?_
  refine (lintegral_Ioi_line_bound_le a N).trans (ENNReal.ofReal_le_ofReal ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_sum_olsenKernel_le N fun n ↦ ‖a n‖) (by norm_num)

/-! ### The embedding -/

private theorem sum_Icc_one_eq_sum_range {M : Type*} [AddCommMonoid M] (f : ℕ → M) (N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, f n = ∑ n ∈ Finset.range N, f (n + 1) := by
  rw [← Finset.Ico_add_one_right_eq_Icc, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  simp only [add_comm 1]

private theorem summable_norm_term {a : ℕ → ℂ}
    (ha : Summable fun n ↦ ‖a (n + 1)‖ ^ 2 / divisorFun 4 (n + 1)) {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable fun n : ℕ ↦ a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s) := by
  have hd := (hasSum_divisorFun (α := 4) (by norm_num) (s := 2 * s.re) (by linarith)).summable
  refine Summable.of_norm_bounded ((ha.add hd).div_const 2) fun n ↦ ?_
  rw [norm_mul, Complex.norm_natCast_cpow_of_pos n.succ_pos, Complex.neg_re]
  have h0 := divisorFun_pos four_pos (n + 1)
  have hn0 : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := by positivity
  set u : ℝ := ‖a (n + 1)‖ / √(divisorFun 4 (n + 1)) with hu
  set v : ℝ := √(divisorFun 4 (n + 1)) * ((n + 1 : ℕ) : ℝ) ^ (-s.re) with hv
  have e1 : ‖a (n + 1)‖ * ((n + 1 : ℕ) : ℝ) ^ (-s.re) = u * v := by
    rw [hu, hv, ← mul_assoc, div_mul_cancel₀ _ (Real.sqrt_pos.2 h0).ne']
  have e2 : ‖a (n + 1)‖ ^ 2 / divisorFun 4 (n + 1) = u ^ 2 := by
    rw [hu, div_pow, Real.sq_sqrt h0.le]
  have e3 : divisorFun 4 (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-(2 * s.re)) = v ^ 2 := by
    rw [hv, mul_pow, Real.sq_sqrt h0.le, ← Real.rpow_mul_natCast hn0.le]
    congr 2
    push_cast
    ring
  rw [e1, e2, e3]
  linarith [two_mul_le_add_sq u v]

/-- The embedding of Olsen used in Theorem 10, with an elementary proof. -/
theorem lintegral_halfPlane_le :
    ∃ C : ℝ≥0, ∀ a : ℕ → ℂ, ∫⁻ s, ‖∑' n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖ₑ ^ 2
        ∂halfPlaneMeasure 4 ≤
      C * ∑' n : ℕ, ‖a (n + 1)‖ₑ ^ 2 / ENNReal.ofReal (divisorFun 4 (n + 1)) := by
  set C0 : ℝ := 3072 * (65 * Real.exp 1) with hC0
  have hC1 : 1 ≤ C0 := by
    have := Real.one_le_exp (zero_le_one' ℝ)
    rw [hC0]
    linarith
  refine ⟨C0.toNNReal, fun a ↦ ?_⟩
  change _ ≤ ENNReal.ofReal C0 * _
  have hterm : ∀ n : ℕ, ‖a (n + 1)‖ₑ ^ 2 / ENNReal.ofReal (divisorFun 4 (n + 1)) =
      ENNReal.ofReal (‖a (n + 1)‖ ^ 2 / divisorFun 4 (n + 1)) := by
    intro n
    rw [ENNReal.ofReal_div_of_pos (divisorFun_pos four_pos _), ENNReal.ofReal_pow (norm_nonneg _),
      ofReal_norm]
  simp only [hterm]
  have hnn : ∀ n : ℕ, 0 ≤ ‖a (n + 1)‖ ^ 2 / divisorFun 4 (n + 1) := fun n ↦
    div_nonneg (sq_nonneg _) (divisorFun_pos four_pos _).le
  by_cases ha : Summable fun n ↦ ‖a (n + 1)‖ ^ 2 / divisorFun 4 (n + 1)
  swap
  · have htop : ∑' n : ℕ, ENNReal.ofReal (‖a (n + 1)‖ ^ 2 / divisorFun 4 (n + 1)) = ∞ := by
      by_contra h
      refine ha ?_
      have := ENNReal.summable_toReal h
      simpa only [ENNReal.toReal_ofReal (hnn _)] using this
    rw [htop, ENNReal.mul_top (by rw [ne_eq, ENNReal.ofReal_eq_zero]; linarith)]
    exact le_top
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn ha, ← ENNReal.ofReal_mul (zero_le_one.trans hC1)]
  set S : ℕ → ℂ → ℂ := fun N s ↦ ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s) with hS
  have hlim : ∀ᵐ s ∂halfPlaneMeasure 4, ‖∑' n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖ₑ ^ 2 =
      liminf (fun N ↦ ‖S N s‖ₑ ^ 2) atTop := by
    have hHm : MeasurableSet {s : ℂ | 1 / 2 < s.re} :=
      measurableSet_lt measurable_const Complex.measurable_re
    have hae : ∀ᵐ s ∂halfPlaneMeasure 4, 1 / 2 < s.re :=
      (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem hHm)
    filter_upwards [hae] with s hs
    have h1 := (summable_norm_term ha hs).hasSum.tendsto_sum_nat
    have h2 : ∀ N, ∑ n ∈ Finset.range N, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s) = S N s :=
      fun N ↦ (sum_Icc_one_eq_sum_range (fun n ↦ a n * (n : ℂ) ^ (-s)) N).symm
    simp only [h2] at h1
    exact (((ENNReal.continuous_pow 2).tendsto _).comp h1.eNorm).liminf_eq.symm
  rw [lintegral_congr_ae hlim]
  refine (lintegral_liminf_le fun N ↦ ?_).trans ?_
  · have : Measurable (S N) := by
      rw [hS]
      fun_prop
    exact this.eNorm.pow_const 2
  refine liminf_le_of_frequently_le' (Frequently.of_forall fun N ↦ ?_)
  refine (lintegral_halfPlane_finset_le a N).trans (ENNReal.ofReal_le_ofReal ?_)
  refine mul_le_mul_of_nonneg_left ?_ (zero_le_one.trans hC1)
  have h3 : ∑ n ∈ Finset.Icc 1 N, ‖a n‖ ^ 2 / divisorFun 4 n =
      ∑ n ∈ Finset.range N, ‖a (n + 1)‖ ^ 2 / divisorFun 4 (n + 1) :=
    sum_Icc_one_eq_sum_range (fun n ↦ ‖a n‖ ^ 2 / divisorFun 4 n) N
  rw [h3]
  exact ha.sum_le_tsum _ fun n _ ↦ hnn n

end ContractiveBergman
