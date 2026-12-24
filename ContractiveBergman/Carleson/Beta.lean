/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Defs

/-!
# The integral of `|(1 + ζ) / 2|^p` over the circle

The Beta function inequality used in Lemma 21.
-/

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate Topology Real

namespace ContractiveBergman.Carl

/-- The Beta integral. -/
theorem integrableOn_and_integral_beta {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    IntegrableOn (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) (Ioo 0 1) ∧
      ∫ t in Ioo (0 : ℝ) 1, t ^ (a - 1) * (1 - t) ^ (b - 1) = beta a b := by
  have hB := beta_pos ha hb
  have h1 := lintegral_betaPDF_eq_one ha hb
  rw [lintegral_betaPDF] at h1
  have hnn : 0 ≤ᵐ[volume.restrict (Ioo (0 : ℝ) 1)]
      fun t : ℝ ↦ 1 / beta a b * t ^ (a - 1) * (1 - t) ^ (b - 1) := by
    refine (ae_restrict_iff' measurableSet_Ioo).2 (Eventually.of_forall fun t ht ↦ ?_)
    have h1t : 0 ≤ 1 - t := by linarith [ht.2]
    have := ht.1.le
    exact mul_nonneg (mul_nonneg (by positivity) (Real.rpow_nonneg this _))
      (Real.rpow_nonneg h1t _)
  have hm : AEStronglyMeasurable (fun t : ℝ ↦ 1 / beta a b * t ^ (a - 1) * (1 - t) ^ (b - 1))
      (volume.restrict (Ioo (0 : ℝ) 1)) := Measurable.aestronglyMeasurable (by fun_prop)
  have hi : IntegrableOn (fun t : ℝ ↦ 1 / beta a b * t ^ (a - 1) * (1 - t) ^ (b - 1))
      (Ioo 0 1) := ⟨hm, (hasFiniteIntegral_iff_ofReal hnn).2 (h1 ▸ ENNReal.one_lt_top)⟩
  have h2 : ∫ t in Ioo (0 : ℝ) 1, 1 / beta a b * t ^ (a - 1) * (1 - t) ^ (b - 1) = 1 := by
    rw [integral_eq_lintegral_of_nonneg_ae hnn hm, h1, ENNReal.toReal_one]
  have he : (fun t : ℝ ↦ t ^ (a - 1) * (1 - t) ^ (b - 1)) =
      fun t ↦ beta a b * (1 / beta a b * t ^ (a - 1) * (1 - t) ^ (b - 1)) := by
    funext t
    field_simp
  rw [he]
  exact ⟨hi.const_mul _, by rw [integral_const_mul, h2, mul_one]⟩

/-- `B(x, 1/2) > 1 / x + 1` for `0 < x < 1`. -/
theorem lt_beta_half {x : ℝ} (hx : 0 < x) (hx1 : x < 1) : 1 / x + 1 < beta x (1 / 2) := by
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
theorem integral_cos_rpow {x : ℝ} (hx : 0 < x) :
    ∫ u in Ioo 0 (π / 2), Real.cos u ^ (2 * x) = beta (x + 1 / 2) (1 / 2) / 2 := by
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨-, e⟩ := integrableOn_and_integral_beta (a := x + 1 / 2) (b := 1 / 2)
    (by linarith) h12
  have hc : ∀ u ∈ Ioo 0 (π / 2), 0 < Real.cos u := fun u hu ↦
    Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1, Real.pi_pos], hu.2⟩
  have hs : ∀ u ∈ Ioo 0 (π / 2), 0 < Real.sin u := fun u hu ↦
    Real.sin_pos_of_pos_of_lt_pi hu.1 (by linarith [hu.2, Real.pi_pos])
  have hanti : StrictAntiOn (fun u ↦ Real.cos u ^ 2) (Ioo 0 (π / 2)) := by
    intro a ha b hb hab
    have : Real.cos b < Real.cos a := Real.cos_lt_cos_of_nonneg_of_le_pi_div_two ha.1.le
      hb.2.le hab
    exact pow_lt_pow_left₀ this (hc b hb).le two_ne_zero
  have himg : (fun u ↦ Real.cos u ^ 2) '' Ioo 0 (π / 2) = Ioo 0 1 := by
    apply Subset.antisymm
    · rintro _ ⟨u, hu, rfl⟩
      have h1 := Real.sin_sq_add_cos_sq u
      have h2 := pow_pos (hs u hu) 2
      exact ⟨pow_pos (hc u hu) 2, show Real.cos u ^ 2 < 1 by linarith⟩
    · intro t ht
      have h := intermediate_value_Ioo' (f := fun u ↦ Real.cos u ^ 2) (a := 0) (b := π / 2)
        (by positivity) (by fun_prop)
      simp only [Real.cos_zero, Real.cos_pi_div_two] at h
      exact h (by simpa using ht)
  have hsub := integral_image_eq_integral_abs_deriv_smul (s := Ioo 0 (π / 2))
    (f := fun u ↦ Real.cos u ^ 2) (f' := fun u ↦ 2 * Real.cos u * -Real.sin u)
    measurableSet_Ioo (fun u _ ↦ by
      simpa using ((Real.hasDerivAt_cos u).fun_pow 2).hasDerivWithinAt)
    hanti.injOn (fun t : ℝ ↦ t ^ (x + 1 / 2 - 1) * (1 - t) ^ ((1 : ℝ) / 2 - 1))
  rw [himg, e] at hsub
  have h : ∀ u ∈ Ioo 0 (π / 2),
      |2 * Real.cos u * -Real.sin u| • ((Real.cos u ^ 2) ^ (x + 1 / 2 - 1) *
        (1 - Real.cos u ^ 2) ^ ((1 : ℝ) / 2 - 1)) = 2 * Real.cos u ^ (2 * x) := by
    intro u hu
    have h1 := hc u hu
    have h2 := hs u hu
    have h3 : 1 - Real.cos u ^ 2 = Real.sin u ^ 2 := by
      linarith [Real.sin_sq_add_cos_sq u]
    have h4 : (Real.cos u ^ 2) ^ (x + 1 / 2 - 1) = Real.cos u ^ (2 * x) / Real.cos u := by
      rw [← Real.rpow_natCast_mul h1.le, ← Real.rpow_sub_one h1.ne']
      congr 1
      push_cast
      ring
    have h5 : (Real.sin u ^ 2) ^ ((1 : ℝ) / 2 - 1) = (Real.sin u)⁻¹ := by
      rw [← Real.rpow_natCast_mul h2.le, ← Real.rpow_neg_one]
      congr 1
      norm_num
    rw [h3, h4, h5, mul_neg, abs_neg, abs_of_pos (by positivity), smul_eq_mul]
    field_simp
  rw [setIntegral_congr_fun measurableSet_Ioo h, integral_const_mul] at hsub
  linarith

/-- The integral of `|(1 + ζ) / 2|^p` over the circle is smaller than `2 / (2 + p)`, the integral
of `|w|^p` over the disc, when `0 < p < 2`. -/
theorem lintegral_circle_half_lt {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    ∫⁻ ζ, ‖(1 + ζ) / 2‖ₑ ^ p ∂circleMeasure < ENNReal.ofReal (2 / (2 + p)) := by
  set x := p / 2 with hx
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by linarith
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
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
    rw [show 2 * x = p by rw [hx]; ring, ← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by positivity)] at hI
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
  rw [h1, h3]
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

end ContractiveBergman.Carl
