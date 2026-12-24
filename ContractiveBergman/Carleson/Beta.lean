/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Defs
public import TauCeti.Analysis.SpecialFunctions.Beta.Basic
public import TauCeti.Analysis.SpecialFunctions.Beta.Trigonometric

/-!
# The integral of `|(1 + ζ) / 2|^p` over the circle

The inequality used in Lemma 21 of the paper (Bayart, Brevig, Haimi, Ortega-Cerdà and Perfekt,
MR3885157): for `0 < p < 2` the integral of `|(1 + ζ) / 2|^p` over the circle is smaller than
`2 / (2 + p)`.  With `x = p / 2` the integral equals `B(x + 1/2, 1/2) / π = 1 / (x B(x, 1/2))`, and
`B(x, 1/2) > 1 / x + 1` because `(t^{x-1} - 1) ((1 - t)^{-1/2} - 1) > 0` on `(0, 1)`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate Topology Real

namespace ContractiveBergman.Carleson

/-- The Beta integral on the open interval. -/
private theorem integrableOn_and_integral_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) (Ioo 0 1) ∧
      ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) = beta a b := by
  refine ⟨TauCeti.integrableOn_rpow_mul_one_sub_rpow_iff.2 ⟨ha, hb⟩, ?_⟩
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
    TauCeti.integral_rpow_mul_one_sub_rpow ha hb]

/-- `B(x, 1/2) > 1 / x + 1` for `0 < x < 1`. -/
private theorem lt_beta_half {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 1 / x + 1 < beta x (1 / 2) := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨i1, e1⟩ := integrableOn_and_integral_beta hx h12
  obtain ⟨i2, e2⟩ := integrableOn_and_integral_beta hx one_pos
  obtain ⟨i3, e3⟩ := integrableOn_and_integral_beta one_pos h12
  obtain ⟨i4, e4⟩ := integrableOn_and_integral_beta one_pos one_pos
  set D : ℝ → ℝ := fun t ↦ t ^ (x - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1)
    - t ^ (x - 1) * (1 - t) ^ ((1 : ℝ) - 1)
    - t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1)
    + t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) - 1) with hD
  have hpos : ∀ t ∈ Ioo (0 : ℝ) 1, 0 < D t := by
    intro t ht
    have h1t : 0 < 1 - t := by linarith [ht.2]
    have hA : 1 < t ^ (x - 1) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg ht.1 ht.2 (by linarith)
    have hB : 1 < (1 - t) ^ ((1 : ℝ) / 2 - 1) :=
      Real.one_lt_rpow_of_pos_of_lt_one_of_neg h1t (by linarith [ht.1]) (by norm_num)
    have : D t = (t ^ (x - 1) - 1) * ((1 - t) ^ ((1 : ℝ) / 2 - 1) - 1) := by
      simp only [hD, sub_self, Real.rpow_zero]
      ring
    rw [this]
    exact mul_pos (by linarith) (by linarith)
  have iD : IntegrableOn D (Ioo 0 1) := ((i1.sub i2).sub i3).add i4
  have hint : 0 < ∫ t in Ioo (0 : ℝ) 1, D t := by
    refine (integral_pos_iff_support_of_nonneg_ae ?_ iD).2 ?_
    · exact (ae_restrict_iff' measurableSet_Ioo).2
        (Eventually.of_forall fun t ht ↦ (hpos t ht).le)
    · refine lt_of_lt_of_le ?_ (measure_mono (show Ioo (0 : ℝ) 1 ⊆ Function.support D from
        fun t ht ↦ (hpos t ht).ne'))
      rw [Measure.restrict_apply_self, Real.volume_Ioo]
      norm_num
  have i12 : IntegrableOn (fun t : ℝ ↦ t ^ (x - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1)
      - t ^ (x - 1) * (1 - t) ^ ((1 : ℝ) - 1)) (Ioo 0 1) := i1.sub i2
  have i123 : IntegrableOn (fun t : ℝ ↦ t ^ (x - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1)
      - t ^ (x - 1) * (1 - t) ^ ((1 : ℝ) - 1)
      - t ^ ((1 : ℝ) - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1)) (Ioo 0 1) := i12.sub i3
  have hsum : ∫ t in Ioo (0 : ℝ) 1, D t =
      beta x (1 / 2) - beta x 1 - beta 1 (1 / 2) + beta 1 1 := by
    simp only [hD]
    rw [integral_add i123 i4, integral_sub i12 i3, integral_sub i1 i2, e1, e2, e3, e4]
  have hb2 : beta x 1 = 1 / x := by
    rw [beta, Real.Gamma_one, mul_one, Real.Gamma_add_one hx.ne']
    have := (Real.Gamma_pos_of_pos hx).ne'
    field_simp
  have hb3 : beta 1 (1 / 2) = 2 := by
    rw [beta, Real.Gamma_one, one_mul, add_comm, Real.Gamma_add_one h12.ne']
    have := (Real.Gamma_pos_of_pos h12).ne'
    field_simp
  have hb4 : beta 1 1 = 1 := by
    rw [beta, Real.Gamma_one, one_mul, Real.Gamma_add_one one_ne_zero, Real.Gamma_one]
    norm_num
  rw [hsum, hb2, hb3, hb4] at hint
  linarith

/-- The integral of `cos^{2x}` in terms of the Beta function. -/
private theorem integral_cos_rpow {x : ℝ} (hx : 0 < x) :
    ∫ u in (0 : ℝ)..π / 2, Real.cos u ^ (2 * x) = beta (x + 1 / 2) (1 / 2) / 2 := by
  have h := Complex.integral_sin_cpow_mul_cos_cpow (a := 1 / 2) (b := ((x + 1 / 2 : ℝ) : ℂ))
    (by norm_num) (by rw [Complex.ofReal_re]; linarith)
  have he : EqOn (fun u : ℝ ↦ (Real.sin u : ℂ) ^ (2 * (1 / 2 : ℂ) - 1) *
      (Real.cos u : ℂ) ^ (2 * ((x + 1 / 2 : ℝ) : ℂ) - 1))
      (fun u ↦ ((Real.cos u ^ (2 * x) : ℝ) : ℂ)) (uIcc 0 (π / 2)) := fun u hu ↦ by
    rw [uIcc_of_le (by positivity)] at hu
    have hc : 0 ≤ Real.cos u :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
    have h1 : 2 * (1 / 2 : ℂ) - 1 = 0 := by norm_num
    have h2 : 2 * ((x + 1 / 2 : ℝ) : ℂ) - 1 = ((2 * x : ℝ) : ℂ) := by push_cast; ring
    simp only [h1, h2, Complex.cpow_zero, one_mul, ← Complex.ofReal_cpow hc]
  have h3 : (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by norm_num
  rw [intervalIntegral.integral_congr he, intervalIntegral.integral_ofReal, h3,
    ← Complex.ofReal_add, Complex.Gamma_ofReal, Complex.Gamma_ofReal, Complex.Gamma_ofReal] at h
  rw [beta, mul_comm (Real.Gamma (x + 1 / 2)), add_comm (x + 1 / 2)]
  refine (show _ = _ by exact_mod_cast h).trans (by ring)

/-- The integral of `|(1 + ζ) / 2|^p` over the circle. -/
private theorem lintegral_circle_half_eq {p : ℝ} (hp : 0 < p) :
    ∫⁻ ζ, ‖(1 + ζ) / 2‖ₑ ^ p ∂circleMeasure =
      ENNReal.ofReal (beta (p / 2 + 1 / 2) (1 / 2) / π) := by
  set x := p / 2 with hx
  have hx0 : 0 < x := by positivity
  have hmeas : Measurable fun θ : UnitAddCircle ↦ (AddCircle.toCircle θ : ℂ) :=
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable
  have hF : Measurable fun ζ : ℂ ↦ ‖(1 + ζ) / 2‖ₑ ^ p := by fun_prop
  have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have hcos : ∀ θ ∈ Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1),
      ‖(1 + (AddCircle.toCircle (θ : UnitAddCircle) : ℂ)) / 2‖ₑ ^ p =
        ENNReal.ofReal (Real.cos (π * θ) ^ p) := by
    intro θ hθ
    have hc : 0 ≤ Real.cos (π * θ) := by
      refine Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩
      · nlinarith [hθ.1, Real.pi_pos]
      · nlinarith [hθ.2, Real.pi_pos]
    have h : (1 + (AddCircle.toCircle (θ : UnitAddCircle) : ℂ)) / 2 =
        Complex.exp ((π * θ : ℝ) * Complex.I) * (Real.cos (π * θ) : ℂ) := by
      rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, Complex.ofReal_cos, Complex.cos,
        mul_div_assoc', mul_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      rw [add_comm]
      congr 1
      · congr 1
        push_cast
        ring
      · rw [neg_mul, add_neg_cancel, Complex.exp_zero]
    rw [h, ← ofReal_norm, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul,
      Complex.norm_of_nonneg hc, ENNReal.ofReal_rpow_of_nonneg hc hp.le]
  have h1 : ∫⁻ ζ, ‖(1 + ζ) / 2‖ₑ ^ p ∂circleMeasure =
      ∫⁻ θ in Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1), ENNReal.ofReal (Real.cos (π * θ) ^ p) := by
    rw [circleMeasure, lintegral_map hF hmeas, hhaar,
      ← UnitAddCircle.lintegral_preimage (-(1 / 2))]
    exact setLIntegral_congr_fun measurableSet_Ioc hcos
  have hcont : Continuous fun θ : ℝ ↦ Real.cos (π * θ) ^ p :=
    Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hp.le
  have h2 : ∫ θ in Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1), Real.cos (π * θ) ^ p =
      beta (x + 1 / 2) (1 / 2) / π := by
    rw [← intervalIntegral.integral_of_le (by norm_num),
      show (-(1 / 2) : ℝ) + 1 = 1 / 2 by norm_num,
      ← intervalIntegral.integral_add_adjacent_intervals (b := 0)
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)]
    have heven : ∫ θ in -(1 / 2 : ℝ)..0, Real.cos (π * θ) ^ p =
        ∫ θ in (0 : ℝ)..1 / 2, Real.cos (π * θ) ^ p := by
      have h := intervalIntegral.integral_comp_neg (a := 0) (b := (1 / 2 : ℝ))
        fun θ ↦ Real.cos (π * θ) ^ p
      simp only [mul_neg, Real.cos_neg, neg_zero] at h
      exact h.symm
    have hsc : ∫ θ in (0 : ℝ)..1 / 2, Real.cos (π * θ) ^ p =
        π⁻¹ * ∫ u in (0 : ℝ)..π / 2, Real.cos u ^ p := by
      rw [intervalIntegral.integral_comp_mul_left (fun u ↦ Real.cos u ^ p) Real.pi_ne_zero,
        mul_zero, smul_eq_mul, mul_one_div]
    have hI := integral_cos_rpow hx0
    rw [show 2 * x = p by rw [hx]; ring] at hI
    rw [heven, hsc, hI]
    field_simp
    ring
  have h3 : ∫⁻ θ in Ioc (-(1 / 2) : ℝ) (-(1 / 2) + 1), ENNReal.ofReal (Real.cos (π * θ) ^ p) =
      ENNReal.ofReal (beta (x + 1 / 2) (1 / 2) / π) := by
    rw [← h2, ofReal_integral_eq_lintegral_ofReal]
    · exact hcont.integrableOn_Ioc
    · refine (ae_restrict_iff' measurableSet_Ioc).2 (Eventually.of_forall fun θ hθ ↦ ?_)
      refine Real.rpow_nonneg (Real.cos_nonneg_of_mem_Icc ⟨?_, ?_⟩) _
      · nlinarith [hθ.1, Real.pi_pos]
      · nlinarith [hθ.2, Real.pi_pos]
  rw [h1, h3]

/-- The integral of `|(1 + ζ) / 2|^p` over the circle is smaller than `2 / (2 + p)`, the integral
of `|w|^p` over the disc, when `0 < p < 2`. -/
theorem lintegral_circle_half_lt {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    ∫⁻ ζ, ‖(1 + ζ) / 2‖ₑ ^ p ∂circleMeasure < ENNReal.ofReal (2 / (2 + p)) := by
  rw [lintegral_circle_half_eq hp]
  set x := p / 2 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by linarith
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hprod : beta (x + 1 / 2) (1 / 2) * beta x (1 / 2) = π / x := by
    have g1 := (Real.Gamma_pos_of_pos hx0).ne'
    have : Real.Gamma (x + 1 / 2) ≠ 0 :=
      (Real.Gamma_pos_of_pos (show 0 < x + 1 / 2 by linarith)).ne'
    have g3 : Real.Gamma (1 / 2) * Real.Gamma (1 / 2) = π := by
      rw [Real.Gamma_one_half_eq, Real.mul_self_sqrt Real.pi_pos.le]
    rw [beta, beta, show x + 1 / 2 + 1 / 2 = x + 1 by ring, Real.Gamma_add_one hx0.ne']
    field_simp
    rw [sq, g3]
  have hlt := lt_beta_half hx0 hx1
  have hb := beta_pos hx0 h12
  refine (ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 ?_
  have hA : beta (x + 1 / 2) (1 / 2) / π = (x * beta x (1 / 2))⁻¹ := by
    have h := Real.pi_pos.ne'
    have hx' := hx0.ne'
    rw [eq_div_iff hb.ne' |>.2 hprod]
    field_simp
  have hC : 2 / (2 + p) = (x + 1)⁻¹ := by
    rw [hx]
    field_simp
    ring
  rw [hA, hC]
  refine inv_strictAnti₀ (by positivity) ?_
  have := mul_lt_mul_of_pos_left hlt hx0
  have hx' := hx0.ne'
  field_simp at this
  linarith

end ContractiveBergman.Carleson
