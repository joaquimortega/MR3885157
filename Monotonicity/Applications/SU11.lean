/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Applications.SU11Model
public import Monotonicity.Applications.Rigidity

/-!
# `SU(1,1)` coherent states

Theorems 4.3 and 5.4 of the paper, for the weighted Bergman spaces of the disc.

Both follow from the crossing property of `discLog` (`singleCrossing_discLog`) and the abstract
rearrangement theorems, applied to the profile `(α - 1) e^(pt)` and the distribution function
`e^(-pt/α) - 1` of the coherent states. In the cases of equality the density attains the value `1`;
an automorphism moves that point to the origin, where the rigidity in the sub-mean value property
shows that the function is constant.
-/

@[expose] public section

open MeasureTheory Module Set Filter Metric Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {α p : ℝ} {G : ℝ → ℝ} {f : ℂ → ℂ}

/-- The normalization of the functions of the weighted Bergman space. -/
def IsDiscNormalized (α p : ℝ) (f : ℂ → ℂ) : Prop :=
  (α - 1) * ∫ z, discDensity α p f z ∂discMeasure = 1

/-! ### Elementary facts -/

/-- The lower integral for the hyperbolic measure, as an integral for the area on the disc. -/
private lemma lintegral_discMeasure (g : ℂ → ℝ≥0∞) :
    ∫⁻ z, g z ∂discMeasure =
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (Real.pi * (1 - ‖z‖ ^ 2) ^ 2)⁻¹ * g z := by
  have hm : Measurable fun w : ℂ ↦ ENNReal.ofReal (Real.pi * (1 - ‖w‖ ^ 2) ^ 2)⁻¹ := by
    fun_prop
  rw [discMeasure, lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  rfl

/-- The weight of the Bergman space has integral `1`. -/
private lemma lintegral_weight (hα : 1 < α) :
    ∫⁻ z in ball (0 : ℂ) 1,
      ENNReal.ofReal ((α - 1) / Real.pi * (1 - ‖z‖ ^ 2) ^ (α - 2)) = 1 := by
  have h1 : 0 < α - 1 := sub_pos.2 hα
  set F : ℝ → ℝ := fun y ↦ -(1 - y ^ 2) ^ (α - 1) / (2 * (α - 1)) with hF
  have hFc : ContinuousOn F (Icc 0 1) := by
    refine ContinuousOn.div_const (ContinuousOn.neg ?_) _
    exact ContinuousOn.rpow_const (by fun_prop) fun _ _ ↦ Or.inr h1.le
  have hFd (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) :
      HasDerivAt F (y * (1 - y ^ 2) ^ (α - 2)) y := by
    have h0 : 0 < 1 - y ^ 2 := sub_pos.2 (pow_lt_one₀ hy.1.le hy.2 two_ne_zero)
    have h := (((hasDerivAt_pow 2 y).const_sub 1).rpow_const (p := α - 1)
      (Or.inl h0.ne')).neg.div_const (2 * (α - 1))
    refine h.congr_deriv ?_
    rw [show α - 1 - 1 = α - 2 by ring]
    have := h1.ne'
    push_cast
    field_simp
  have hpos (y : ℝ) (hy : y ∈ Ioo (0 : ℝ) 1) : 0 ≤ y * (1 - y ^ 2) ^ (α - 2) :=
    mul_nonneg hy.1.le (Real.rpow_nonneg (sub_nonneg.2 (pow_le_one₀ hy.1.le hy.2.le)) _)
  have hint : IntervalIntegrable (fun y ↦ y * (1 - y ^ 2) ^ (α - 2)) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).2
      (intervalIntegral.integrableOn_deriv_of_nonneg hFc hFd hpos)
  have hval := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one hFc hFd hint
  have hF1 : F 1 - F 0 = 1 / (2 * (α - 1)) := by
    simp only [hF]
    norm_num [Real.zero_rpow h1.ne']
    have := h1.ne'
    field_simp
  rw [hF1, intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo] at hval
  -- polar coordinates
  have hrad : ∫ z : ℂ, (Iio (1 : ℝ)).indicator (fun y ↦ (1 - y ^ 2) ^ (α - 2)) ‖z‖ =
      Real.pi / (α - 1) := by
    have hind : (fun y : ℝ ↦ y ^ (2 - 1) •
        (Iio (1 : ℝ)).indicator (fun y ↦ (1 - y ^ 2) ^ (α - 2)) y) =
        (Iio (1 : ℝ)).indicator fun y ↦ y * (1 - y ^ 2) ^ (α - 2) := by
      funext y
      by_cases hy : y ∈ Iio (1 : ℝ)
      · simp [indicator_of_mem hy]
      · simp [indicator_of_notMem hy]
    rw [integral_fun_norm_addHaar volume, Complex.finrank_real_complex, hind,
      setIntegral_indicator measurableSet_Iio, Ioi_inter_Iio, hval, Measure.real,
      Complex.volume_ball]
    simp only [ENNReal.ofReal_one, one_pow, one_mul, ENNReal.coe_toReal, NNReal.coe_real_pi,
      nsmul_eq_mul, smul_eq_mul, Nat.cast_ofNat]
    have := h1.ne'
    field_simp
  have heq : (fun z : ℂ ↦ (Iio (1 : ℝ)).indicator (fun y ↦ (1 - y ^ 2) ^ (α - 2)) ‖z‖) =
      (ball (0 : ℂ) 1).indicator fun z ↦ (1 - ‖z‖ ^ 2) ^ (α - 2) := by
    funext z
    by_cases hz : ‖z‖ < 1
    · rw [indicator_of_mem (mem_Iio.2 hz), indicator_of_mem (mem_ball_zero_iff.2 hz)]
    · rw [indicator_of_notMem (mt mem_Iio.1 hz), indicator_of_notMem (mt mem_ball_zero_iff.1 hz)]
  rw [heq, integral_indicator measurableSet_ball] at hrad
  have hi : IntegrableOn (fun z : ℂ ↦ (1 - ‖z‖ ^ 2) ^ (α - 2)) (ball 0 1) := by
    by_contra hi
    rw [integral_undef hi] at hrad
    exact (div_pos Real.pi_pos h1).ne hrad
  rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul _), integral_const_mul, hrad,
    ← ENNReal.ofReal_one]
  · congr 1
    have := Real.pi_ne_zero
    have := h1.ne'
    field_simp
  · exact (ae_restrict_mem measurableSet_ball).mono fun z hz ↦
      mul_nonneg (div_nonneg h1.le Real.pi_pos.le)
        (Real.rpow_nonneg (one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)).le _)

/-- The integral of `(α - 1) |f|ᵖ (1 - |z|²)^α` as an integral with the weight. -/
private lemma lintegral_mul_discDensity (hα : 1 < α) (F : ℂ → ℂ) :
    ∫⁻ z, ENNReal.ofReal ((α - 1) * discDensity α p F z) ∂discMeasure =
      ∫⁻ z in ball (0 : ℂ) 1,
        ENNReal.ofReal (‖F z‖ ^ p * ((α - 1) / Real.pi * (1 - ‖z‖ ^ 2) ^ (α - 2))) := by
  rw [lintegral_discMeasure]
  refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have hZ := one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)
  have := Real.pi_pos
  rw [← ENNReal.ofReal_mul (by positivity), discDensity, Real.rpow_sub hZ, Real.rpow_two]
  congr 1
  have := hZ.ne'
  field_simp

/-- The coherent states are the functions `1`, moved by the automorphisms. -/
private lemma discDensity_discState (hp : 0 < p) {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    discDensity α p (discState α p a) z =
      discDensity α p (fun _ ↦ 1) ((a - z) / (1 - starRingEnd ℂ a * z)) := by
  have h := discDensity_comp_mul_discState (α := α) (f := fun _ ↦ 1) hp ha hz
  simpa only [one_mul] using h

/-- The automorphisms `z ↦ (a - z) / (1 - conj a z)` map the disc into itself. -/
private lemma norm_automorphism_lt_one {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    ‖(a - z) / (1 - starRingEnd ℂ a * z)‖ < 1 :=
  mem_ball_zero_iff.1 (AnalysisToolkit.mapsTo_discInvolution ha (mem_ball_zero_iff.2 hz))

/-- The coherent states have no zeros in the disc. -/
private lemma discState_ne_zero (α p : ℝ) {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    discState α p a z ≠ 0 := by
  refine div_ne_zero (Complex.ofReal_ne_zero.2
    (Real.rpow_pos_of_pos (one_sub_sq_norm_pos_of_norm_lt_one ha) _).ne') ?_
  exact Complex.cpow_ne_zero_iff.2
    (Or.inl (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le ha))

/-- The integral of a function of the form `g ∘ φ`, for an automorphism `φ` of the disc. -/
private lemma lintegral_comp_automorphism {a : ℂ} (ha : ‖a‖ < 1) {g : ℂ → ℝ≥0∞}
    (hg : AEMeasurable g discMeasure) :
    ∫⁻ z, g ((a - z) / (1 - starRingEnd ℂ a * z)) ∂discMeasure = ∫⁻ z, g z ∂discMeasure := by
  have hmp := measurePreserving_discInvolution ha
  refine (lintegral_map' (hmp.map_eq.symm ▸ hg) hmp.measurable.aemeasurable).symm.trans ?_
  rw [hmp.map_eq]

/-- The density of a holomorphic function is measurable. -/
private lemma aemeasurable_discDensity (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    AEMeasurable (discDensity α p f) discMeasure :=
  ((continuousOn_discDensity hp hf).aemeasurable measurableSet_ball).mono_ac
    (withDensity_absolutelyContinuous _ _)

/-- The density of a normalized function is integrable. -/
private lemma integrable_of_isDiscNormalized (hnorm : IsDiscNormalized α p f) :
    Integrable (discDensity α p f) discMeasure := by
  by_contra h
  simp [IsDiscNormalized, integral_undef h] at hnorm

/-- The normalization, with a lower integral. -/
private lemma ofReal_integral_eq (hα : 1 < α) (hnorm : IsDiscNormalized α p f) :
    ∫⁻ z, ENNReal.ofReal ((α - 1) * discDensity α p f z) ∂discMeasure = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((integrable_of_isDiscNormalized hnorm).const_mul _), integral_const_mul, hnorm,
    ENNReal.ofReal_one]
  exact ae_norm_lt_one_discMeasure.mono fun z hz ↦
    mul_nonneg (sub_pos.2 hα).le (discDensity_nonneg_of_norm_lt hz)

/-- The coherent states are normalized. -/
theorem isDiscNormalized_discState (hα : 1 < α) (hp : 0 < p) {a : ℂ} (ha : ‖a‖ < 1) :
    IsDiscNormalized α p (discState α p a) := by
  have h1 : 0 < α - 1 := sub_pos.2 hα
  have hae : ∀ᵐ z ∂discMeasure, 0 ≤ (α - 1) * discDensity α p (discState α p a) z :=
    ae_norm_lt_one_discMeasure.mono fun z hz ↦ mul_nonneg h1.le (discDensity_nonneg_of_norm_lt hz)
  have hm := aemeasurable_discDensity (α := α) hp (differentiableOn_discState α p ha)
  have hone : ∫⁻ z, ENNReal.ofReal ((α - 1) * discDensity α p (discState α p a) z)
      ∂discMeasure = 1 := by
    have hc : DifferentiableOn ℂ (fun _ : ℂ ↦ (1 : ℂ)) (ball 0 1) := differentiableOn_const 1
    have h2 : ∫⁻ z, ENNReal.ofReal ((α - 1) * discDensity α p (discState α p a) z)
        ∂discMeasure = ∫⁻ z, ENNReal.ofReal ((α - 1) * discDensity α p (fun _ ↦ 1)
          ((a - z) / (1 - starRingEnd ℂ a * z))) ∂discMeasure :=
      lintegral_congr_ae (ae_norm_lt_one_discMeasure.mono fun z hz ↦ by
        simp only [discDensity_discState hp ha hz])
    rw [h2, lintegral_comp_automorphism ha
      (g := fun w ↦ ENNReal.ofReal ((α - 1) * discDensity α p (fun _ ↦ 1) w))
      ((aemeasurable_discDensity hp hc).const_mul _).ennreal_ofReal,
      lintegral_mul_discDensity hα]
    simpa using lintegral_weight hα
  unfold IsDiscNormalized
  rw [← integral_const_mul, integral_eq_lintegral_of_nonneg_ae hae
    (hm.const_mul _).aestronglyMeasurable, hone, ENNReal.toReal_one]

/-! ### The distribution functions -/

/-- `discLog` of a coherent state is measurable. -/
private lemma measurable_discLog_state (α p : ℝ) (a : ℂ) :
    Measurable (discLog α p (discState α p a)) := by
  unfold discLog discState
  fun_prop

/-- The density of a coherent state is `exp(pu)` in the whole disc. -/
private lemma discDensity_eq_exp_state (hp : 0 < p) {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    discDensity α p (discState α p a) z = Real.exp (p * discLog α p (discState α p a) z) :=
  discDensity_eq_exp hp.ne' hz (discState_ne_zero α p ha hz)

/-- `discLog` of the coherent state at `a` is that of the function `1`, composed with the
automorphism of `a`. -/
private lemma discLog_discState (hp : 0 < p) {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    discLog α p (discState α p a) z =
      discLog α p (fun _ ↦ 1) ((a - z) / (1 - starRingEnd ℂ a * z)) := by
  have h := discDensity_discState (α := α) hp ha hz
  rw [discDensity_eq_exp_state hp ha hz,
    discDensity_eq_exp hp.ne' (norm_automorphism_lt_one ha hz) one_ne_zero,
    Real.exp_eq_exp] at h
  exact mul_left_cancel₀ hp.ne' h

/-- The hyperbolic measure of the closed disc of radius `s < 1` is `s² / (1 - s²)`. -/
private lemma discMeasure_closedBall {s : ℝ} (hs0 : 0 ≤ s) (hs : s < 1) :
    discMeasure (closedBall 0 s) = ENNReal.ofReal (s ^ 2 / (1 - s ^ 2)) := by
  have hae : closedBall (0 : ℂ) s =ᵐ[discMeasure] ball (0 : ℂ) s := by
    have h : closedBall (0 : ℂ) s =ᵐ[volume] ball (0 : ℂ) s := by
      refine (ae_eq_of_subset_of_measure_ge ball_subset_closedBall ?_
        measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne).symm
      exact (Measure.addHaar_closedBall_eq_addHaar_ball volume 0 s).le
    exact ((withDensity_absolutelyContinuous _ _).trans
      Measure.absolutelyContinuous_restrict).ae_le h
  have hset : ball (0 : ℂ) s = {w ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr w 0 < s} := by
    ext w
    have h0 : pseudoHyperbolicExpr w 0 = ‖w‖ := by simp [pseudoHyperbolicExpr_def]
    change w ∈ ball (0 : ℂ) s ↔ w ∈ ball (0 : ℂ) 1 ∧ pseudoHyperbolicExpr w 0 < s
    rw [h0, mem_ball_zero_iff, mem_ball_zero_iff]
    exact ⟨fun h ↦ ⟨h.trans hs, h⟩, And.right⟩
  rw [measure_congr hae, hset, discMeasure_eq_smul_hyperbolicArea, smul_apply,
    AnalysisToolkit.hyperbolicArea_setOf_pseudoHyperbolicExpr_lt (by simp) hs0 hs, smul_eq_mul,
    ← ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le), inv_mul_cancel_left₀ Real.pi_ne_zero]

/-- The distribution function of the coherent states is `e^(-pt/α) - 1`. -/
private lemma discMeasure_setOf_le_discLog_state (hα : 0 < α) (hp : 0 < p) {a : ℂ}
    (ha : ‖a‖ < 1) {t : ℝ} (ht : t ≤ 0) :
    discMeasure {z | t ≤ discLog α p (discState α p a) z} =
      ENNReal.ofReal (Real.exp (-p * t / α) - 1) := by
  set e := Real.exp (p * t / α) with he
  have he0 : 0 < e := Real.exp_pos _
  have he1 : e ≤ 1 := Real.exp_le_one_iff.2
    (div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hp.le ht) hα.le)
  have hsq : √(1 - e) ^ 2 = 1 - e := Real.sq_sqrt (sub_nonneg.2 he1)
  have hs1 : √(1 - e) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  -- the coherent state at the origin
  have h0 : discMeasure {z | t ≤ discLog α p (fun _ ↦ 1) z} =
      discMeasure (closedBall 0 (√(1 - e))) := by
    refine measure_congr (eventuallyEqSet_iff.2 (ae_norm_lt_one_discMeasure.mono fun z hz ↦ ?_))
    have hZ := one_sub_sq_norm_pos_of_norm_lt_one hz
    have hlog : discLog α p (fun _ ↦ 1) z = α / p * Real.log (1 - ‖z‖ ^ 2) := by
      simp [discLog]
    have hiff : t ≤ α / p * Real.log (1 - ‖z‖ ^ 2) ↔ p * t / α ≤ Real.log (1 - ‖z‖ ^ 2) := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hp, div_le_iff₀ hα, mul_comm t, mul_comm α]
    rw [mem_ofPred_eq, mem_closedBall_zero_iff, hlog, hiff, Real.le_log_iff_exp_le hZ, ← he,
      Real.le_sqrt (norm_nonneg _) (sub_nonneg.2 he1), le_sub_comm]
  -- the other ones
  have hmp := measurePreserving_discInvolution ha
  have h1 : discMeasure {z | t ≤ discLog α p (discState α p a) z} =
      discMeasure {z | t ≤ discLog α p (fun _ ↦ 1) z} := by
    rw [← hmp.measure_preimage (s := {z | t ≤ discLog α p (fun _ ↦ 1) z})]
    · refine measure_congr (eventuallyEqSet_iff.2
        (ae_norm_lt_one_discMeasure.mono fun z hz ↦ ?_))
      rw [mem_preimage, mem_ofPred_eq, mem_ofPred_eq, discLog_discState hp ha hz]
    · refine (measurableSet_le measurable_const ?_).nullMeasurableSet
      unfold discLog
      fun_prop
  rw [h1, h0, discMeasure_closedBall (Real.sqrt_nonneg _) hs1, hsq, sub_sub_cancel, he,
    show -p * t / α = -(p * t / α) by ring, Real.exp_neg, ← he]
  congr 1
  rw [sub_div, div_self he0.ne', one_div]

/-- `(α - 1) e^(pt)` and `e^(-pt/α) - 1` form a normalized profile. -/
private lemma isNormalizedProfile_disc (hα : 1 < α) (hp : 0 < p) :
    IsNormalizedProfile (fun t ↦ (α - 1) * Real.exp (p * t))
      (fun t ↦ Real.exp (-p * t / α) - 1) 0 := by
  have h1 : 0 < α - 1 := sub_pos.2 hα
  have hα0 : 0 < α := one_pos.trans hα
  refine ⟨by fun_prop, fun a b h ↦ ?_, ?_, by fun_prop, fun t ht ↦ ?_, ?_, ?_⟩
  · gcongr
  · have := (Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hp)).const_mul (α - 1)
    simpa using this
  · exact sub_pos.2 (Real.one_lt_exp_iff.2
      (div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.2 hp) ht) hα0))
  · have h : Continuous fun t : ℝ ↦ Real.exp (-p * t / α) - 1 := by fun_prop
    exact (h.tendsto' 0 0 (by simp)).mono_left nhdsWithin_le_nhds
  · have hb : 0 < p * (α - 1) / α := div_pos (mul_pos hp h1) hα0
    have hd (t : ℝ) : deriv (fun t ↦ (α - 1) * Real.exp (p * t)) t *
        (Real.exp (-p * t / α) - 1) =
        (α - 1) * p * (Real.exp (p * (α - 1) / α * t) - Real.exp (p * t)) := by
      have h := ((hasDerivAt_id t).const_mul p).exp.const_mul (α - 1)
      simp only [id_eq, mul_one] at h
      have he : Real.exp (p * (α - 1) / α * t) = Real.exp (p * t) * Real.exp (-p * t / α) := by
        rw [← Real.exp_add]
        congr 1
        have := hα0.ne'
        field_simp
        ring
      rw [h.deriv, he]
      ring
    simp_rw [hd]
    rw [integral_const_mul, ← integral_Iic_eq_integral_Iio,
      integral_sub (integrableOn_exp_mul_Iic hb 0) (integrableOn_exp_mul_Iic hp 0),
      integral_exp_mul_Iic hb, integral_exp_mul_Iic hp, mul_zero, mul_zero, Real.exp_zero]
    have := h1.ne'
    have := hα0.ne'
    have := hp.ne'
    field_simp
    ring

/-- A normalized function is not zero. -/
private lemma exists_ne_zero_of_isDiscNormalized (hp : 0 < p) (hnorm : IsDiscNormalized α p f) :
    ∃ z ∈ ball (0 : ℂ) 1, f z ≠ 0 := by
  by_contra! h
  have h0 : ∫ z, discDensity α p f z ∂discMeasure = 0 := by
    refine integral_eq_zero_of_ae (ae_norm_lt_one_discMeasure.mono fun z hz ↦ ?_)
    simp [discDensity, h z (mem_ball_zero_iff.2 hz), Real.zero_rpow hp.ne']
  rw [IsDiscNormalized, h0, mul_zero] at hnorm
  exact zero_ne_one hnorm

/-- The density of a normalized function is `exp(pu)` almost everywhere. -/
private lemma discDensity_ae_eq_exp (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hnorm : IsDiscNormalized α p f) :
    ∀ᵐ z ∂discMeasure, discDensity α p f z = Real.exp (p * discLog α p f z) := by
  filter_upwards [ae_norm_lt_one_discMeasure,
    ae_ne_zero_discMeasure hf (exists_ne_zero_of_isDiscNormalized hp hnorm)] with z hz hfz
  exact discDensity_eq_exp hp.ne' hz hfz

/-- The normalization in terms of `u = discLog`. -/
private lemma lintegral_exp_discLog (hα : 1 < α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hnorm : IsDiscNormalized α p f) :
    ∫⁻ z, ENNReal.ofReal ((α - 1) * Real.exp (p * discLog α p f z)) ∂discMeasure = 1 := by
  refine (lintegral_congr_ae ?_).trans (ofReal_integral_eq hα hnorm)
  exact (discDensity_ae_eq_exp hp hf hnorm).mono fun z hz ↦ by simp only [hz]

/-- The crossing property for normalized functions. -/
private lemma singleCrossing_of_isDiscNormalized (hα : 1 < α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hnorm : IsDiscNormalized α p f) :
    SingleCrossing discMeasure (discLog α p f) (fun t ↦ Real.exp (-p * t / α) - 1) 0 :=
  singleCrossing_discLog (one_pos.trans hα) hp hf (exists_ne_zero_of_isDiscNormalized hp hnorm)
    (integrable_of_isDiscNormalized hnorm)

/-- The pointwise bound for normalized functions. -/
theorem discDensity_le_one (hα : 1 < α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hnorm : IsDiscNormalized α p f) {z : ℂ} (hz : ‖z‖ < 1) : discDensity α p f z ≤ 1 := by
  have h1 := (singleCrossing_of_isDiscNormalized hα hp hf hnorm).ae_exp_le_one (K := α - 1) hp
    (isNormalizedProfile_disc hα hp) (lintegral_exp_discLog hα hp hf hnorm)
  have h2 : ∀ᵐ z ∂discMeasure, max (discDensity α p f z) 1 = 1 := by
    filter_upwards [h1, discDensity_ae_eq_exp hp hf hnorm] with w hw he
    exact max_eq_right (he ▸ hw)
  have hm : Measurable fun w : ℂ ↦ ENNReal.ofReal (Real.pi * (1 - ‖w‖ ^ 2) ^ 2)⁻¹ := by
    fun_prop
  rw [discMeasure, ae_withDensity_iff hm] at h2
  have h3 : (fun w ↦ max (discDensity α p f w) 1) =ᵐ[volume.restrict (ball 0 1)] fun _ ↦ 1 := by
    filter_upwards [h2, ae_restrict_mem measurableSet_ball] with w hw hwb
    have hZ := one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hwb)
    have := Real.pi_pos
    exact hw (ENNReal.ofReal_pos.2 (by positivity)).ne'
  have h4 := Measure.eqOn_open_of_ae_eq h3 isOpen_ball
    (continuous_max.comp_continuousOn ((continuousOn_discDensity hp hf).prodMk continuousOn_const))
    continuousOn_const
  exact max_eq_right_iff.1 (h4 (mem_ball_zero_iff.2 hz))

/-- The automorphisms move the coherent state at `a` to its inverse. -/
private lemma discState_mul_discState_automorphism (α p : ℝ) {a w : ℂ} (ha : ‖a‖ < 1)
    (hw : ‖w‖ < 1) :
    discState α p a ((a - w) / (1 - starRingEnd ℂ a * w)) * discState α p a w = 1 := by
  set c : ℂ := ((2 * α / p : ℝ) : ℂ) with hc
  set D := 1 - starRingEnd ℂ a * w with hD
  have hD0 : D ≠ 0 := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hw.le ha
  have hA := one_sub_sq_norm_pos_of_norm_lt_one ha
  have hre : 0 < D.re := by
    rw [hD, Complex.sub_re, Complex.one_re, sub_pos]
    refine (Complex.re_le_norm _).trans_lt ?_
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg a) hw.le).trans_lt ha
  have harg : D.arg ≠ Real.pi := fun h ↦ hre.not_ge (Complex.arg_eq_pi_iff.1 h).1.le
  have h1 : 1 - starRingEnd ℂ a * ((a - w) / D) = ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * D⁻¹ := by
    have h2 : (‖a‖ : ℂ) ^ 2 = starRingEnd ℂ a * a := (Complex.conj_mul' a).symm
    rw [← div_eq_mul_inv, eq_div_iff hD0, sub_mul, mul_assoc, div_mul_cancel₀ _ hD0]
    push_cast
    rw [h2, hD]
    ring
  have h3 : (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * D⁻¹) ^ c =
      (((1 - ‖a‖ ^ 2) ^ (2 * α / p) : ℝ) : ℂ) * (D ^ c)⁻¹ := by
    have hA0 : (((1 - ‖a‖ ^ 2 : ℝ)) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hA.ne'
    have hm : (((1 - ‖a‖ ^ 2 : ℝ) : ℂ) * D⁻¹) ^ c =
        ((1 - ‖a‖ ^ 2 : ℝ) : ℂ) ^ c * (D⁻¹) ^ c := by
      rw [Complex.cpow_def_of_ne_zero (mul_ne_zero hA0 (inv_ne_zero hD0)),
        Complex.cpow_def_of_ne_zero hA0, Complex.cpow_def_of_ne_zero (inv_ne_zero hD0),
        Complex.log_ofReal_mul hA (inv_ne_zero hD0), Complex.ofReal_log hA.le, add_mul,
        Complex.exp_add]
    rw [hm, Complex.inv_cpow _ _ harg, hc, ← Complex.ofReal_cpow hA.le]
  have hDc : D ^ c ≠ 0 := Complex.cpow_ne_zero_iff.2 (Or.inl hD0)
  have hsq : (1 - ‖a‖ ^ 2) ^ (2 * α / p) = (1 - ‖a‖ ^ 2) ^ (α / p) * (1 - ‖a‖ ^ 2) ^ (α / p) := by
    rw [← Real.rpow_add hA]
    congr 1
    ring
  have hne : (((1 - ‖a‖ ^ 2) ^ (α / p) : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hA _).ne'
  unfold discState
  rw [h1, ← hc, ← hD, h3, hsq, Complex.ofReal_mul]
  field_simp

/-- The normalized functions with the distribution function of the coherent states are coherent
states, up to a unimodular factor. -/
theorem exists_eq_discState (hα : 1 < α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hnorm : IsDiscNormalized α p f)
    (h : ∀ t < 0, discMeasure.real {z | t ≤ discLog α p f z} = Real.exp (-p * t / α) - 1) :
    ∃ a w : ℂ, ‖a‖ < 1 ∧ ‖w‖ = 1 ∧ ∀ z, ‖z‖ < 1 → f z = w * discState α p a z := by
  have hα0 : 0 < α := one_pos.trans hα
  set d := discDensity α p f with hd
  have hdc : ContinuousOn d (ball 0 1) := continuousOn_discDensity hp hf
  have hint : Integrable d discMeasure := integrable_of_isDiscNormalized hnorm
  have hf0 := exists_ne_zero_of_isDiscNormalized hp hnorm
  -- the density takes the values close to `1`
  have hex (t : ℝ) (ht : t < 0) : ∃ z ∈ ball (0 : ℂ) 1, Real.exp (p * t) ≤ d z := by
    have hpos : 0 < discMeasure.real {z | t ≤ discLog α p f z} := by
      rw [h t ht]
      exact sub_pos.2 (Real.one_lt_exp_iff.2
        (div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.2 hp) ht) hα0))
    have hne : discMeasure {z | t ≤ discLog α p f z} ≠ 0 := fun h0 ↦ by
      simp [Measure.real, h0] at hpos
    obtain ⟨z, hz, hzb, hfz⟩ : ∃ z, t ≤ discLog α p f z ∧ ‖z‖ < 1 ∧ f z ≠ 0 := by
      by_contra hcon
      refine hne (measure_mono_null (fun z hz ↦ ?_)
        (ae_iff.1 (ae_norm_lt_one_discMeasure.and (ae_ne_zero_discMeasure hf hf0))))
      exact fun hz' ↦ hcon ⟨z, hz, hz'⟩
    refine ⟨z, mem_ball_zero_iff.2 hzb, ?_⟩
    rw [hd, discDensity_eq_exp hp.ne' hzb hfz]
    gcongr
  -- the maximum is attained, and it is `1`
  obtain ⟨z₁, hz₁b, hz₁⟩ := hex (-1) (by norm_num)
  obtain ⟨z₀, ⟨hz₀b, hz₀1⟩, hmax⟩ :=
    (isCompact_setOf_le_discDensity (α := α) hp hf hint (Real.exp_pos (p * -1))).exists_isMaxOn
      ⟨z₁, hz₁b, hz₁⟩ (hdc.mono fun _ hz ↦ hz.1)
  have hz₀ : ‖z₀‖ < 1 := mem_ball_zero_iff.1 hz₀b
  have hle (z : ℂ) (hz : z ∈ ball (0 : ℂ) 1) : d z ≤ d z₀ := by
    rcases le_total (Real.exp (p * -1)) (d z) with h | h
    · exact hmax ⟨hz, h⟩
    · exact h.trans hz₀1
  have h1 : d z₀ = 1 := by
    refine le_antisymm (discDensity_le_one hα hp hf hnorm hz₀) ?_
    have hlim : Tendsto (fun t : ℝ ↦ Real.exp (p * t)) (𝓝[<] 0) (𝓝 1) := by
      have hc : Continuous fun t : ℝ ↦ Real.exp (p * t) := by fun_prop
      exact (hc.tendsto' 0 1 (by simp)).mono_left nhdsWithin_le_nhds
    refine le_of_tendsto hlim (eventually_nhdsWithin_of_forall fun t ht ↦ ?_)
    obtain ⟨z, hzb, hz⟩ := hex t ht
    exact hz.trans (hle z hzb)
  -- move the maximum to the origin
  set φ : ℂ → ℂ := fun z ↦ (z₀ - z) / (1 - starRingEnd ℂ z₀ * z) with hφ
  set F : ℂ → ℂ := fun z ↦ f (φ z) * discState α p z₀ z with hF
  have hφd : DifferentiableOn ℂ φ (ball 0 1) := by
    refine (by fun_prop : DifferentiableOn ℂ (fun z ↦ z₀ - z) (ball 0 1)).div (by fun_prop)
      fun z hz ↦ one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one
        (mem_ball_zero_iff.1 hz).le hz₀
  have hFd : DifferentiableOn ℂ F (ball 0 1) := by
    refine (hf.comp hφd fun z hz ↦ ?_).mul (differentiableOn_discState α p hz₀)
    exact mem_ball_zero_iff.2 (norm_automorphism_lt_one hz₀ (mem_ball_zero_iff.1 hz))
  have hdF (z : ℂ) (hz : ‖z‖ < 1) : discDensity α p F z = d (φ z) :=
    discDensity_comp_mul_discState hp hz₀ hz
  have hF0 : ‖F 0‖ ^ p = 1 := by
    have h := hdF 0 (by simp)
    have h0 : φ 0 = z₀ := by simp [hφ]
    rw [h0, h1] at h
    simpa [discDensity] using h
  set ρ : ℝ → ℝ := fun r ↦ (α - 1) / Real.pi * (1 - r ^ 2) ^ (α - 2) with hρ
  have hρm : Measurable ρ := by rw [hρ]; fun_prop
  have hball : {z : ℂ | ‖z‖ₑ < 1} = ball 0 1 := by
    ext z
    rw [mem_ofPred_eq, mem_ball_zero_iff, ← ofReal_norm, ENNReal.ofReal_lt_one]
  have hFle : ∫⁻ z in {z : ℂ | ‖z‖ₑ < 1}, ENNReal.ofReal (‖F z‖ ^ p * ρ ‖z‖) ≤
      ENNReal.ofReal (‖F 0‖ ^ p) := by
    rw [hball, hF0, ENNReal.ofReal_one, hρ, ← lintegral_mul_discDensity hα F]
    refine le_of_eq (Eq.trans ?_ (ofReal_integral_eq hα hnorm))
    rw [← hd, ← lintegral_comp_automorphism hz₀ (g := fun w ↦ ENNReal.ofReal ((α - 1) * d w))
      ((aemeasurable_discDensity hp hf).const_mul _).ennreal_ofReal]
    exact lintegral_congr_ae (ae_norm_lt_one_discMeasure.mono fun z hz ↦ by
      simp only [hdF z hz, hφ])
  have hconst := eq_const_of_lintegral_le (R := 1) hp (hball ▸ hFd) hρm
    (fun r hr hr1 ↦ by
      have h1r : 0 < 1 - r ^ 2 :=
        sub_pos.2 (pow_lt_one₀ hr (ENNReal.ofReal_lt_one.1 hr1) two_ne_zero)
      exact mul_pos (div_pos (sub_pos.2 hα) Real.pi_pos) (Real.rpow_pos_of_pos h1r _))
    (hball ▸ lintegral_weight hα) hFle
  refine ⟨z₀, F 0, hz₀, (Real.rpow_left_inj (norm_nonneg _) zero_le_one hp.ne').1 (by
    rw [hF0, Real.one_rpow]), fun w hw ↦ ?_⟩
  have hφw : ‖φ w‖ < 1 := norm_automorphism_lt_one hz₀ hw
  have h := hconst (φ w) (by
    change φ w ∈ {z : ℂ | ‖z‖ₑ < 1}
    rw [hball]
    exact mem_ball_zero_iff.2 hφw)
  have hinv : φ (φ w) = w := AnalysisToolkit.discInvolution_discInvolution hz₀ hw.le
  have hmul : discState α p z₀ (φ w) * discState α p z₀ w = 1 :=
    discState_mul_discState_automorphism α p hz₀ hw
  have h' : f w * discState α p z₀ (φ w) = F 0 := by
    rw [← h]
    simp only [hF, hinv]
  rw [← h', mul_assoc, hmul, mul_one]

/-- **Theorem 4.3.** The integral of `G(|f(z)|ᵖ (1 - |z|²)^α)` for the hyperbolic measure, for
normalized holomorphic functions `f` in the disc, is largest at the coherent states. If `G` is not
linear and the maximum is not `-∞`, they are the only maximizers, up to a unimodular factor. -/
theorem theorem4_3 (hα : 1 < α) (hp : 0 < p) (hG : ConvexOn ℝ (Icc 0 1) G)
    (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0) (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hnorm : IsDiscNormalized α p f) :
    (∀ a : ℂ, ‖a‖ < 1 → extIntegral discMeasure (fun z ↦ G (discDensity α p f z)) ≤
      extIntegral discMeasure (fun z ↦ G (discDensity α p (discState α p a) z))) ∧
    (¬ IsLinearOn G 1 → ∀ a : ℂ, ‖a‖ < 1 →
      extIntegral discMeasure (fun z ↦ G (discDensity α p f z)) =
        extIntegral discMeasure (fun z ↦ G (discDensity α p (discState α p a) z)) →
      extIntegral discMeasure (fun z ↦ G (discDensity α p f z)) ≠ ⊥ →
      ∃ a' w : ℂ, ‖a'‖ < 1 ∧ ‖w‖ = 1 ∧ ∀ z, ‖z‖ < 1 → f z = w * discState α p a' z) := by
  have hα0 : 0 < α := one_pos.trans hα
  have hK : 0 < α - 1 := sub_pos.2 hα
  have h₀ (a : ℂ) (ha : ‖a‖ < 1) (t : ℝ) (ht : t < 0) :=
    discMeasure_setOf_le_discLog_state (α := α) (p := p) hα0 hp ha ht.le
  have hu₀ (a : ℂ) := (measurable_discLog_state α p a).aemeasurable (μ := discMeasure)
  have hcr := singleCrossing_of_isDiscNormalized hα hp hf hnorm
  have hF := isNormalizedProfile_disc hα hp
  have hn := lintegral_exp_discLog hα hp hf hnorm
  have hcf : extIntegral discMeasure (fun z ↦ G (discDensity α p f z)) =
      extIntegral discMeasure (fun z ↦ G (Real.exp (p * discLog α p f z))) :=
    extIntegral_congr_ae ((discDensity_ae_eq_exp hp hf hnorm).mono fun z hz ↦ by simp only [hz])
  have hcs (a : ℂ) (ha : ‖a‖ < 1) :
      extIntegral discMeasure (fun z ↦ G (discDensity α p (discState α p a) z)) =
        extIntegral discMeasure (fun z ↦ G (Real.exp (p * discLog α p (discState α p a) z))) :=
    extIntegral_congr_ae (ae_norm_lt_one_discMeasure.mono fun z hz ↦ by
      simp only [discDensity_eq_exp_state hp ha hz])
  refine ⟨fun a ha ↦ ?_, fun hlin a ha heq hbot ↦ ?_⟩
  · rw [hcf, hcs a ha]
    exact hcr.extIntegral_exp_le hK hF hn (hu₀ a) (h₀ a ha) hG hGc hG0
  · rw [hcf] at heq hbot
    rw [hcs a ha] at heq
    exact exists_eq_discState hα hp hf hnorm
      (hcr.eq_of_extIntegral_exp_eq hK hF hn (hu₀ a) (h₀ a ha) hG hGc hG0 hlin heq hbot)

/-- The distribution function is that of the coherent states exactly for the coherent states. -/
private lemma forall_measureReal_iff (hα : 1 < α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hnorm : IsDiscNormalized α p f) :
    (∀ t < 0, discMeasure.real {z | t ≤ discLog α p f z} = Real.exp (-p * t / α) - 1) ↔
      ∃ a w : ℂ, ‖a‖ < 1 ∧ ‖w‖ = 1 ∧ ∀ z, ‖z‖ < 1 → f z = w * discState α p a z := by
  have hα0 : 0 < α := one_pos.trans hα
  refine ⟨exists_eq_discState hα hp hf hnorm, fun ⟨a, w, ha, hw, hfw⟩ t ht ↦ ?_⟩
  have hae : {z | t ≤ discLog α p f z} =ᵐ[discMeasure]
      {z | t ≤ discLog α p (discState α p a) z} := by
    refine eventuallyEqSet_iff.2 (ae_norm_lt_one_discMeasure.mono fun z hz ↦ ?_)
    have h : discLog α p f z = discLog α p (discState α p a) z := by
      rw [discLog, discLog, hfw z hz, norm_mul, hw, one_mul]
    rw [mem_ofPred_eq, mem_ofPred_eq, h]
  rw [Measure.real, measure_congr hae, discMeasure_setOf_le_discLog_state hα0 hp ha ht.le,
    ENNReal.toReal_ofReal]
  exact sub_nonneg.2 (Real.one_le_exp
    (div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hp.le) ht.le) hα0.le))

/-- If `f` is a coherent state, a superlevel set of its density which has positive and finite
measure `v` is the set where the density is at least `(1 + v)^(-α)`. -/
private lemma eq_rpow_of_ae_eq_superlevel (hα : 1 < α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hnorm : IsDiscNormalized α p f) {a w : ℂ}
    (ha : ‖a‖ < 1) (hw : ‖w‖ = 1) (hfw : ∀ z, ‖z‖ < 1 → f z = w * discState α p a z)
    {Ω : Set ℂ} {c : ℝ} (hc : Ω =ᵐ[discMeasure] {z | c ≤ discDensity α p f z})
    (hV0 : discMeasure Ω ≠ 0) (hVt : discMeasure Ω ≠ ⊤) :
    (1 + (discMeasure Ω).toReal) ^ (-α) = c := by
  have hα0 : 0 < α := one_pos.trans hα
  have hVc : discMeasure Ω = discMeasure {z | c ≤ discDensity α p f z} := measure_congr hc
  have hc0 : 0 < c := by
    by_contra hc0
    refine hVt (hVc.trans (?_ : _ = ⊤))
    rw [← discMeasure_univ]
    refine measure_congr (eventuallyEqSet_univ.2 (ae_norm_lt_one_discMeasure.mono fun z hz ↦ ?_))
    exact (not_lt.1 hc0).trans (discDensity_nonneg_of_norm_lt hz)
  have hc1 : c ≤ 1 := by
    by_contra hc1
    refine hV0 (hVc.trans ?_)
    refine measure_mono_null (t := {z : ℂ | ¬ ‖z‖ < 1}) (fun z hz ↦ ?_)
      (ae_iff.1 ae_norm_lt_one_discMeasure)
    change ¬ ‖z‖ < 1
    intro h
    exact hc1 (le_trans hz (discDensity_le_one hα hp hf hnorm h))
  set t := Real.log c / p with ht
  have hct : c = Real.exp (p * t) := by
    rw [ht, mul_div_cancel₀ _ hp.ne', Real.exp_log hc0]
  have ht0 : t ≤ 0 := div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos hc0.le hc1) hp.le
  have hsets : {z | c ≤ discDensity α p f z} =ᵐ[discMeasure]
      {z | t ≤ discLog α p (discState α p a) z} := by
    refine eventuallyEqSet_iff.2 (ae_norm_lt_one_discMeasure.mono fun z hz ↦ ?_)
    have hd : discDensity α p f z = Real.exp (p * discLog α p (discState α p a) z) := by
      rw [← discDensity_eq_exp_state hp ha hz, discDensity, discDensity, hfw z hz, norm_mul, hw,
        one_mul]
    rw [mem_ofPred_eq, mem_ofPred_eq, hd, hct, Real.exp_le_exp, mul_le_mul_iff_right₀ hp]
  have h1 : 0 ≤ Real.exp (-p * t / α) - 1 := sub_nonneg.2 (Real.one_le_exp
    (div_nonneg (mul_nonneg_of_nonpos_of_nonpos (neg_nonpos.2 hp.le) ht0) hα0.le))
  rw [hVc, measure_congr hsets, discMeasure_setOf_le_discLog_state hα0 hp ha ht0,
    ENNReal.toReal_ofReal h1, add_sub_cancel, ← Real.exp_mul, hct]
  congr 1
  have := hα0.ne'
  field_simp

/-- **Theorem 5.4.** The local estimate (5.6) for the weighted Bergman space, with the cases of
equality. If `Ω` has full measure and `G` is linear, there is equality for every `f`. -/
theorem theorem5_4 (hα : 1 < α) (hp : 0 < p) (hG : ConvexOn ℝ (Icc 0 1) G)
    (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0) (hGpos : ∀ x ∈ Ioc 0 1, 0 < G x)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hnorm : IsDiscNormalized α p f) {Ω : Set ℂ}
    (hΩ : MeasurableSet Ω) :
    ∫⁻ z in Ω, ENNReal.ofReal (G (discDensity α p f z)) ∂discMeasure ≤
        localBound G (fun s ↦ (1 + s) ^ (-α)) (discMeasure Ω) ∧
      (discMeasure Ω ≠ 0 → discMeasure Ω ≠ ⊤ →
        (∫⁻ z in Ω, ENNReal.ofReal (G (discDensity α p f z)) ∂discMeasure =
            localBound G (fun s ↦ (1 + s) ^ (-α)) (discMeasure Ω) ↔
          (∃ a w : ℂ, ‖a‖ < 1 ∧ ‖w‖ = 1 ∧ ∀ z, ‖z‖ < 1 → f z = w * discState α p a z) ∧
            ∃ t : ℝ, Ω =ᵐ[discMeasure] {z | t ≤ discDensity α p f z})) ∧
      (¬ IsLinearOn G 1 → discMeasure Ω = ⊤ →
        (∫⁻ z in Ω, ENNReal.ofReal (G (discDensity α p f z)) ∂discMeasure =
            localBound G (fun s ↦ (1 + s) ^ (-α)) (discMeasure Ω) ↔
          (∃ a w : ℂ, ‖a‖ < 1 ∧ ‖w‖ = 1 ∧ ∀ z, ‖z‖ < 1 → f z = w * discState α p a z) ∧
            Ω =ᵐ[discMeasure] univ)) ∧
      (IsLinearOn G 1 → discMeasure Ω = ⊤ →
        (∫⁻ z in Ω, ENNReal.ofReal (G (discDensity α p f z)) ∂discMeasure =
            localBound G (fun s ↦ (1 + s) ^ (-α)) (discMeasure Ω) ↔
          Ω =ᵐ[discMeasure] univ)) := by
  have hα0 : 0 < α := one_pos.trans hα
  have hK : 0 < α - 1 := sub_pos.2 hα
  set q : ℝ → ℝ := fun s ↦ (1 + s) ^ (-α) with hq
  have hqν (t : ℝ) : q (Real.exp (-p * t / α) - 1) = Real.exp (p * t) := by
    have := hα0.ne'
    simp only [hq]
    rw [add_sub_cancel, ← Real.exp_mul]
    congr 1
    field_simp
  have hanti : StrictAntiOn (fun t ↦ Real.exp (-p * t / α) - 1) (Iio 0) := fun x _ y _ hxy ↦
    sub_lt_sub_right (Real.exp_lt_exp.2 (div_lt_div_of_pos_right
      (mul_lt_mul_of_neg_left hxy (neg_lt_zero.2 hp)) hα0)) 1
  have hbij : BijOn (fun t ↦ Real.exp (-p * t / α) - 1) (Iio 0)
      (massInterval (discMeasure univ)) := by
    refine ⟨fun t (ht : t < 0) ↦ ?_, hanti.injOn, fun x hx ↦ ?_⟩
    · rw [discMeasure_univ]
      exact ⟨sub_pos.2 (Real.one_lt_exp_iff.2
        (div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.2 hp) ht) hα0)), ENNReal.ofReal_lt_top⟩
    · have h1 : 1 < 1 + x := lt_add_of_pos_right _ hx.1
      refine ⟨-(α * Real.log (1 + x)) / p, div_neg_of_neg_of_pos
        (neg_lt_zero.2 (mul_pos hα0 (Real.log_pos h1))) hp, ?_⟩
      have h2 : -p * (-(α * Real.log (1 + x)) / p) / α = Real.log (1 + x) := by
        have := hα0.ne'
        have := hp.ne'
        field_simp
      dsimp only
      rw [h2, Real.exp_log (one_pos.trans h1), add_sub_cancel_left]
  have h := (singleCrossing_of_isDiscNormalized hα hp hf hnorm).setLIntegral_exp_le hK
    (isNormalizedProfile_disc hα hp) hanti hbij (q := q) (fun t _ ↦ hqν t)
    (lintegral_exp_discLog hα hp hf hnorm) hG hGc hG0 hGpos hΩ
  have hae := discDensity_ae_eq_exp hp hf hnorm
  have hint : ∫⁻ z in Ω, ENNReal.ofReal (G (Real.exp (p * discLog α p f z))) ∂discMeasure =
      ∫⁻ z in Ω, ENNReal.ofReal (G (discDensity α p f z)) ∂discMeasure :=
    lintegral_congr_ae (ae_restrict_of_ae (hae.mono fun z hz ↦ by simp only [hz]))
  have hset (c : ℝ) : {z | c ≤ Real.exp (p * discLog α p f z)} =ᵐ[discMeasure]
      {z | c ≤ discDensity α p f z} :=
    eventuallyEqSet_iff.2 (hae.mono fun z hz ↦ by simp only [mem_ofPred_eq, hz])
  rw [hint, discMeasure_univ, forall_measureReal_iff hα hp hf hnorm] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  refine ⟨h1, fun hV0 hVt ↦ ?_, h3, h4⟩
  rw [h2 hV0 hVt.lt_top]
  refine and_congr_right fun ⟨a, w, ha, hw, hfw⟩ ↦
    ⟨fun hΩq ↦ ⟨_, hΩq.trans (hset _)⟩, fun ⟨c, hc⟩ ↦ ?_⟩
  suffices q (discMeasure Ω).toReal = c by
    rw [this]
    exact hc.trans (hset c).symm
  exact eq_rpow_of_ae_eq_superlevel hα hp hf hnorm ha hw hfw hc hV0 hVt

end Monotonicity
