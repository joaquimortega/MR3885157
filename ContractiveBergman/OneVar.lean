/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Defs
public import Monotonicity.Applications.SU11
public import TauCeti.Analysis.Complex.JensenFormula
public import TauCeti.Analysis.Complex.Poisson.InverseSquare

/-!
# Bergman spaces of the disc: basic facts

The basic properties of the measures `m_α` and of the norms of `A^p_α(𝔻)` used in F. Bayart,
O. F. Brevig, A. Haimi, J. Ortega-Cerdà, K.-M. Perfekt, *Contractive inequalities for Bergman
spaces and multiplicative Hankel forms*, Trans. Amer. Math. Soc. 371 (2019), 681–707, §1.

* The circle means `∫ |f(sζ)|^p dm₁(ζ)` increase with `s` (maximum principle for the mean over
  the rotations, which is subharmonic).
* `m_α` is the law of `ρ_α(x) ζ`, `x` uniform in `[0, 1]`, `ζ` uniform in the circle, where
  `ρ_α(x) = √(1 - x^{1/(α-1)})` (`ρ_α = 1` for `α ≤ 1`). This formula gives the monotonicity and
  the continuity of the norm in `α`.
* The binomial coefficients `c_α(j)` and the formula for the norm of `A²_α(𝔻)` (Parseval).
* The sharp pointwise estimate, from the comparison theorem of the folder `Monotonicity`.

The proofs follow `blueprint/M01_OneVar.md`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {α β p r : ℝ} {f : ℂ → ℂ}

/-! ### General facts -/

/-- `0 < 1 - ‖w‖²` for a point `w` of the open unit ball. -/
theorem one_sub_sq_norm_pos {E : Type*} [SeminormedAddGroup E] {w : E} (hw : ‖w‖ < 1) :
    0 < 1 - ‖w‖ ^ 2 :=
  sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hw two_ne_zero)

/-- A dilation of ratio `r ∈ [0, 1)` maps the closed unit disc into the open one. -/
theorem mapsTo_mul_closedBall {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    MapsTo (fun w : ℂ ↦ (r : ℂ) * w) (closedBall 0 1) (ball 0 1) := by
  intro w hw
  rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
  exact (mul_le_of_le_one_right hr.1 (mem_closedBall_zero_iff.1 hw)).trans_lt hr.2

/-- The `L^p` norm for a finite positive exponent as a lower integral. -/
theorem eLpNorm_ofReal_eq_lintegral {X E : Type*} [MeasurableSpace X] [NormedAddCommGroup E]
    {μ : Measure X} {g : X → E} (hp : 0 < p) (hg : AEStronglyMeasurable g μ) :
    eLpNorm g (ENNReal.ofReal p) μ = (∫⁻ x, ‖g x‖ₑ ^ p ∂μ) ^ (1 / p) := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top hg, ENNReal.toReal_ofReal hp.le]

/-! ### Circle means -/

/-- `Φ(w) = (2π)⁻¹ ∫₀^{2π} |f(w e^{iθ})|^p dθ`, the mean of `|f|^p` over the rotations of `w`. -/
private def rotMean (p : ℝ) (f : ℂ → ℂ) (w : ℂ) : ℝ :=
  (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖f (w * circleMap 0 1 θ)‖ ^ p

private lemma norm_mul_circleMap (w : ℂ) (θ : ℝ) : ‖w * circleMap 0 1 θ‖ = ‖w‖ := by
  rw [norm_mul, norm_circleMap_zero, abs_one, mul_one]

private lemma continuous_rotMean_integrand (hp : 0 < p) {t : ℝ}
    (hf : ContinuousOn f (closedBall 0 t)) {X : Type*} [TopologicalSpace X] {g h : X → ℂ}
    (hg : Continuous g) (hh : Continuous h) (hgt : ∀ x, ‖g x‖ ≤ t) (hh1 : ∀ x, ‖h x‖ = 1) :
    Continuous fun x ↦ ‖f (g x * h x)‖ ^ p := by
  refine (hf.comp_continuous (hg.mul hh) fun x ↦ ?_).norm.rpow_const fun _ ↦ Or.inr hp.le
  rw [mem_closedBall_zero_iff, Pi.mul_apply, norm_mul, hh1, mul_one]
  exact hgt x

private lemma continuousOn_rotMean (hp : 0 < p) {t : ℝ} (hf : ContinuousOn f (closedBall 0 t)) :
    ContinuousOn (rotMean p f) (closedBall 0 t) := by
  rw [continuousOn_iff_continuous_domRestrict]
  refine Continuous.const_mul ?_ _
  refine intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (w : closedBall (0 : ℂ) t) θ ↦ ‖f ((w : ℂ) * circleMap 0 1 θ)‖ ^ p) ?_ _ _
  exact continuous_rotMean_integrand hp hf (g := fun x : closedBall (0 : ℂ) t × ℝ ↦ (x.1 : ℂ))
    (h := fun x ↦ circleMap 0 1 x.2) (by fun_prop) (by fun_prop)
    (fun x ↦ mem_closedBall_zero_iff.1 (Subtype.prop _)) fun x ↦ by simp

private lemma rotMean_norm (p : ℝ) (f : ℂ → ℂ) (w : ℂ) : rotMean p f w = rotMean p f ‖w‖ := by
  unfold rotMean
  congr 1
  have hper : Function.Periodic (fun θ ↦ ‖f (‖w‖ * circleMap 0 1 θ)‖ ^ p) (2 * Real.pi) :=
    fun θ ↦ by simp only [periodic_circleMap 0 1 θ]
  have h (θ : ℝ) : w * circleMap 0 1 θ = ‖w‖ * circleMap 0 1 (θ + Complex.arg w) := by
    conv_lhs => rw [← Complex.norm_mul_exp_arg_mul_I w]
    simp only [circleMap_zero, Complex.ofReal_one, one_mul, Complex.ofReal_add, add_mul,
      Complex.exp_add]
    ring
  simp only [h]
  rw [intervalIntegral.integral_comp_add_right
    (fun θ ↦ ‖f (‖w‖ * circleMap 0 1 θ)‖ ^ p) (Complex.arg w), zero_add,
    add_comm (2 * Real.pi)]
  simpa using hper.intervalIntegral_add_eq (Complex.arg w) 0

/-- The sub-mean-value inequality of `rotMean`. -/
private lemma rotMean_le_circleAverage (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    {c : ℂ} {ρ : ℝ} (hρ : 0 ≤ ρ) (h1 : ‖c‖ + ρ < 1) :
    rotMean p f c ≤ Real.circleAverage (rotMean p f) c ρ := by
  set t := ‖c‖ + ρ
  have hft : ContinuousOn f (closedBall 0 t) :=
    hf.continuousOn.mono (closedBall_subset_ball h1)
  have hmem (φ : ℝ) : ‖circleMap c ρ φ‖ ≤ t := by
    refine (norm_add_le _ _).trans_eq ?_
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hρ]
  have hW : Continuous fun q : ℝ × ℝ ↦ ‖f (circleMap c ρ q.2 * circleMap 0 1 q.1)‖ ^ p :=
    continuous_rotMean_integrand hp hft (by fun_prop) (by fun_prop) (fun q ↦ hmem _)
      (fun q ↦ by simp)
  have hsub (θ : ℝ) : ‖f (c * circleMap 0 1 θ)‖ ^ p ≤
      (2 * Real.pi)⁻¹ * ∫ φ in (0 : ℝ)..2 * Real.pi,
        ‖f (circleMap c ρ φ * circleMap 0 1 θ)‖ ^ p := by
    have han : AnalyticOnNhd ℂ (fun z ↦ f (z * circleMap 0 1 θ)) (closedBall c |ρ|) := by
      have hd : DifferentiableOn ℂ (fun z ↦ f (z * circleMap 0 1 θ)) (ball 0 1) := by
        refine hf.comp (by fun_prop) fun z hz ↦ ?_
        rwa [mem_ball_zero_iff, norm_mul_circleMap, ← mem_ball_zero_iff]
      refine (hd.analyticOnNhd isOpen_ball).mono (closedBall_subset_ball' ?_)
      rw [dist_zero_right, abs_of_nonneg hρ, add_comm]
      exact h1
    have h := han.norm_rpow_le_circleAverage hp.le
    rwa [Real.circleAverage_def, smul_eq_mul] at h
  have hinner : Continuous fun θ : ℝ ↦ ∫ φ in (0 : ℝ)..2 * Real.pi,
      ‖f (circleMap c ρ φ * circleMap 0 1 θ)‖ ^ p :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
      (f := fun θ φ : ℝ ↦ ‖f (circleMap c ρ φ * circleMap 0 1 θ)‖ ^ p) hW _ _
  have hleft : Continuous fun θ : ℝ ↦ ‖f (c * circleMap 0 1 θ)‖ ^ p :=
    continuous_rotMean_integrand hp hft continuous_const (by fun_prop)
      (fun _ ↦ le_add_of_nonneg_right hρ) (fun _ ↦ by simp)
  have h2 := intervalIntegral.integral_mono_on (μ := volume) Real.two_pi_pos.le
    (hleft.intervalIntegrable _ _) ((hinner.const_mul _).intervalIntegrable _ _)
    fun θ _ ↦ hsub θ
  have hswap : (∫ θ in (0 : ℝ)..2 * Real.pi, ∫ φ in (0 : ℝ)..2 * Real.pi,
        ‖f (circleMap c ρ φ * circleMap 0 1 θ)‖ ^ p) =
      ∫ φ in (0 : ℝ)..2 * Real.pi, ∫ θ in (0 : ℝ)..2 * Real.pi,
        ‖f (circleMap c ρ φ * circleMap 0 1 θ)‖ ^ p := by
    refine intervalIntegral_intervalIntegral_swap ?_
    exact hW.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)
      |>.mono_set (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)
  rw [intervalIntegral.integral_const_mul, hswap] at h2
  rw [Real.circleAverage_def, smul_eq_mul]
  unfold rotMean
  rw [intervalIntegral.integral_const_mul]
  exact mul_le_mul_of_nonneg_left h2 (by positivity)

/-- **Monotonicity of the circle means**: the maximum principle for `rotMean`. -/
private lemma rotMean_monotoneOn (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    MonotoneOn (fun s : ℝ ↦ rotMean p f s) (Ico 0 1) := by
  intro s hs t ht hst
  have ht0 : 0 ≤ t := ht.1
  have hc : ContinuousOn (rotMean p f) (closedBall 0 t) :=
    continuousOn_rotMean hp (hf.continuousOn.mono (closedBall_subset_ball ht.2))
  obtain ⟨x, hx, hmax⟩ := (isCompact_closedBall (0 : ℂ) t).exists_isMaxOn
    (nonempty_closedBall.2 ht0) hc
  set K := closedBall (0 : ℂ) t ∩ rotMean p f ⁻¹' {rotMean p f x}
  have hK : IsCompact K := (isCompact_closedBall (0 : ℂ) t).of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_closedBall isClosed_singleton) inter_subset_left
  obtain ⟨c, hcK, hcmax⟩ := hK.exists_isMaxOn ⟨x, hx, rfl⟩ continuous_norm.continuousOn
  have hct : ‖c‖ ≤ t := mem_closedBall_zero_iff.1 hcK.1
  have hsmem : (s : ℂ) ∈ closedBall (0 : ℂ) t := by
    rwa [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hs.1]
  refine (hmax hsmem).trans ?_
  rcases hct.eq_or_lt with h | h
  · beta_reduce
    rw [← h, ← rotMean_norm]
    exact (show rotMean p f c = rotMean p f x from hcK.2).ge
  exfalso
  set ρ := t - ‖c‖ with hρdef
  have hρ : 0 < ρ := sub_pos.2 h
  have hsph : sphere c |ρ| ⊆ closedBall 0 t := by
    refine sphere_subset_closedBall.trans (closedBall_subset_closedBall' ?_)
    rw [dist_zero_right, abs_of_pos hρ, hρdef, sub_add_cancel]
  have hsub := rotMean_le_circleAverage hp hf (c := c) hρ.le
    (by rw [hρdef, add_sub_cancel]; exact ht.2)
  have hcM : rotMean p f c = rotMean p f x := hcK.2
  -- the maximum is attained on the whole small circle
  have hcont : ContinuousOn (fun φ ↦ rotMean p f (circleMap c ρ φ))
      (Icc 0 (2 * Real.pi)) :=
    hc.comp (by fun_prop) fun φ _ ↦ hsph (circleMap_mem_sphere' c ρ φ)
  have hall : ∀ φ ∈ Icc 0 (2 * Real.pi), rotMean p f (circleMap c ρ φ) = rotMean p f x := by
    intro φ hφ
    refine le_antisymm (hmax (hsph (circleMap_mem_sphere' c ρ φ))) (le_of_not_gt fun hlt ↦ ?_)
    have := intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
      Real.two_pi_pos hcont continuousOn_const
      (fun ψ _ ↦ hmax (hsph (circleMap_mem_sphere' c ρ ψ))) ⟨φ, hφ, hlt⟩
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at this
    rw [Real.circleAverage_def, smul_eq_mul, hcM, le_inv_mul_iff₀ Real.two_pi_pos] at hsub
    exact hsub.not_gt this
  have hφ : toIcoMod Real.two_pi_pos 0 (Complex.arg c) ∈ Icc 0 (2 * Real.pi) := by
    have := toIcoMod_mem_Ico Real.two_pi_pos 0 (Complex.arg c)
    rw [zero_add] at this
    exact Ico_subset_Icc_self this
  have harg : circleMap c ρ (toIcoMod Real.two_pi_pos 0 (Complex.arg c)) =
      circleMap c ρ (Complex.arg c) := by
    rw [← self_sub_toIcoDiv_zsmul, zsmul_eq_mul]
    exact (periodic_circleMap c ρ).sub_int_mul_eq _
  have hnorm : ‖circleMap c ρ (Complex.arg c)‖ = t := by
    have : circleMap c ρ (Complex.arg c) =
        ((‖c‖ + ρ : ℝ) : ℂ) * Complex.exp (Complex.arg c * Complex.I) := by
      rw [circleMap]
      conv_lhs => enter [1]; rw [← Complex.norm_mul_exp_arg_mul_I c]
      push_cast
      ring
    rw [this, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by positivity), hρdef, add_sub_cancel]
  have hmemK : circleMap c ρ (Complex.arg c) ∈ K := by
    refine ⟨mem_closedBall_zero_iff.2 hnorm.le, ?_⟩
    have := hall _ hφ
    rwa [harg] at this
  have := hcmax hmemK
  simp only [mem_ofPred_eq, hnorm] at this
  exact this.not_gt h

/-! ### The circle measure -/

private lemma measurable_toCircleC :
    Measurable fun θ : UnitAddCircle ↦ (AddCircle.toCircle θ : ℂ) :=
  (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable

/-- The circle measure is a probability measure. -/
instance isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure :=
  ⟨by rw [circleMeasure, Measure.map_apply measurable_toCircleC MeasurableSet.univ,
    preimage_univ, measure_univ]⟩

/-- The circle measure is carried by the unit circle. -/
theorem ae_norm_eq_one_circleMeasure : ∀ᵐ z ∂circleMeasure, ‖z‖ = 1 := by
  refine (ae_map_iff measurable_toCircleC.aemeasurable ?_).2
    (Eventually.of_forall fun θ ↦ Circle.norm_coe _)
  exact measurableSet_eq_fun measurable_norm measurable_const

/-- For `α = 1` the measure `m_α` is the normalized arc length of the circle. -/
theorem bergmanMeasure_one : bergmanMeasure 1 = circleMeasure := ite_eq_left le_rfl

private lemma toCircle_coe_eq (x : ℝ) :
    (AddCircle.toCircle (x : UnitAddCircle) : ℂ) = circleMap 0 1 (2 * Real.pi * x) := by
  rw [AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, circleMap_zero, Complex.ofReal_one,
    one_mul]

private lemma integral_circleMeasure {g : ℂ → ℝ} (hg : ContinuousOn g (sphere 0 1)) :
    ∫ z, g z ∂circleMeasure = (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi,
      g (circleMap 0 1 θ) := by
  have hae : AEStronglyMeasurable g circleMeasure := by
    have : circleMeasure.restrict (sphere 0 1) = circleMeasure :=
      Measure.restrict_eq_self_of_ae_mem
        (ae_norm_eq_one_circleMeasure.mono fun z hz ↦ mem_sphere_zero_iff_norm.2 hz)
    rw [← this]
    exact hg.aestronglyMeasurable isClosed_sphere.measurableSet
  have hv : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  unfold circleMeasure at hae ⊢
  rw [integral_map measurable_toCircleC.aemeasurable hae, hv,
    ← AddCircle.intervalIntegral_preimage 1 0]
  simp only [toCircle_coe_eq, zero_add]
  rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ g (circleMap 0 1 θ))
    Real.two_pi_pos.ne', mul_zero, mul_one, smul_eq_mul]

/-- The lower integral for the normalized measure of the circle as an integral over the angle. -/
theorem lintegral_circleMeasure {g : ℂ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂circleMeasure = (ENNReal.ofReal (2 * Real.pi))⁻¹ *
      ∫⁻ θ in Ioc 0 (2 * Real.pi), g (circleMap 0 1 θ) := by
  have hv : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have h2 : ∫⁻ θ in Ioc 0 (2 * Real.pi), g (circleMap 0 1 θ) =
      ENNReal.ofReal (2 * Real.pi) *
        ∫⁻ x in Ioc (0 : ℝ) 1, g (circleMap 0 1 (2 * Real.pi * x)) := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul (s := Ioc (0 : ℝ) 1)
      (f := fun x ↦ 2 * Real.pi * x) (f' := fun _ ↦ 2 * Real.pi) measurableSet_Ioc
      (fun x _ ↦ by simpa using ((hasDerivAt_id x).const_mul (2 * Real.pi)).hasDerivWithinAt)
      (mul_right_injective₀ Real.two_pi_pos.ne').injOn (fun θ ↦ g (circleMap 0 1 θ))
    rw [image_mul_left_Ioc Real.two_pi_pos, mul_zero, mul_one] at h
    rw [h, abs_of_pos Real.two_pi_pos, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  rw [h2, ← mul_assoc, ENNReal.inv_mul_cancel (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top,
    one_mul]
  unfold circleMeasure
  rw [lintegral_map hg measurable_toCircleC, hv,
    ← AddCircle.lintegral_preimage 1 0]
  simp only [toCircle_coe_eq, zero_add]

/-- `M(s) = ∫ |f(sζ)|^p dm₁(ζ)`. -/
private def circMean (p : ℝ) (f : ℂ → ℂ) (s : ℝ) : ℝ≥0∞ :=
  ∫⁻ ζ, ‖f (s * ζ)‖ₑ ^ p ∂circleMeasure

private lemma circMean_eq_ofReal (hp : 0 < p) {s : ℝ} (hs : 0 ≤ s)
    (hf : ContinuousOn f (closedBall 0 s)) :
    circMean p f s = ENNReal.ofReal (rotMean p f s) := by
  have hg : ContinuousOn (fun ζ : ℂ ↦ ‖f (s * ζ)‖ ^ p) (sphere 0 1) := by
    refine (hf.comp (by fun_prop) fun z hz ↦ ?_).norm.rpow_const fun _ _ ↦ Or.inr hp.le
    rw [mem_closedBall_zero_iff, norm_mul, mem_sphere_zero_iff_norm.1 hz, mul_one,
      Complex.norm_real, Real.norm_of_nonneg hs]
  have hae : circleMeasure.restrict (sphere 0 1) = circleMeasure :=
    Measure.restrict_eq_self_of_ae_mem
      (ae_norm_eq_one_circleMeasure.mono fun z hz ↦ mem_sphere_zero_iff_norm.2 hz)
  have hi : Integrable (fun ζ : ℂ ↦ ‖f (s * ζ)‖ ^ p) circleMeasure := by
    rw [← hae]
    exact hg.integrableOn_compact (isCompact_sphere _ _)
  rw [rotMean, ← integral_circleMeasure hg, circMean,
    ofReal_integral_eq_lintegral_ofReal hi (Eventually.of_forall fun _ ↦ by positivity)]
  simp only [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]

private lemma circMean_monotoneOn (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    MonotoneOn (circMean p f) (Ico 0 1) := by
  intro s hs t ht hst
  have h (u : ℝ) (hu : u ∈ Ico (0 : ℝ) 1) : circMean p f u = ENNReal.ofReal (rotMean p f u) :=
    circMean_eq_ofReal hp hu.1 (hf.continuousOn.mono (closedBall_subset_ball hu.2))
  rw [h s hs, h t ht]
  exact ENNReal.ofReal_le_ofReal (rotMean_monotoneOn hp hf hs ht hst)

private lemma circMean_monotoneOn_Icc (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hc : ContinuousOn f (closedBall 0 1)) : MonotoneOn (circMean p f) (Icc 0 1) := by
  have h (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) : circMean p f u = ENNReal.ofReal (rotMean p f u) :=
    circMean_eq_ofReal hp hu.1 (hc.mono (closedBall_subset_closedBall hu.2))
  intro s hs t ht hst
  rcases ht.2.eq_or_lt with h1 | h1
  swap
  · exact circMean_monotoneOn hp hf ⟨hs.1, hst.trans_lt h1⟩ ⟨ht.1, h1⟩ hst
  rcases hs.2.eq_or_lt with h2 | h2
  · rw [h1, h2]
  rw [h s hs, h t ht, h1]
  refine ENNReal.ofReal_le_ofReal ?_
  have hcont : ContinuousWithinAt (fun u : ℝ ↦ rotMean p f u) (Ico s 1) 1 := by
    have := (continuousOn_rotMean hp hc).comp (s := Icc (0 : ℝ) 1)
      Complex.continuous_ofReal.continuousOn (fun u hu ↦ by
        rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hu.1]
        exact hu.2)
    exact (this 1 (right_mem_Icc.2 zero_le_one)).mono
      (Ico_subset_Icc_self.trans (Icc_subset_Icc_left hs.1))
  have : (𝓝[Ico s 1] (1 : ℝ)).NeBot := by
    rw [← mem_closure_iff_nhdsWithin_neBot, closure_Ico h2.ne]
    exact right_mem_Icc.2 h2.le
  refine ge_of_tendsto hcont (eventually_mem_nhdsWithin.mono fun u hu ↦ ?_)
  exact rotMean_monotoneOn hp hf ⟨hs.1, h2⟩ ⟨hs.1.trans hu.1, hu.2⟩ hu.1


/-! ### The measure `m_α` -/

/-- The radius `ρ_α(x)` of the circle of parameter `x ∈ [0, 1]` for `m_α`. -/
private def rad (α x : ℝ) : ℝ := if α ≤ 1 then 1 else √(1 - x ^ (1 / (α - 1)))

private lemma rad_nonneg (α x : ℝ) : 0 ≤ rad α x := by
  unfold rad
  split_ifs
  exacts [zero_le_one, Real.sqrt_nonneg _]

private lemma rad_le_one (α : ℝ) {x : ℝ} (hx : 0 ≤ x) : rad α x ≤ 1 := by
  unfold rad
  split_ifs
  · exact le_rfl
  · exact Real.sqrt_le_one.2 (sub_le_self _ (Real.rpow_nonneg hx _))

private lemma rad_lt_one (hα : 1 < α) {x : ℝ} (hx : 0 < x) : rad α x < 1 := by
  rw [rad, ite_eq_right hα.not_ge, Real.sqrt_lt' one_pos, one_pow]
  exact sub_lt_self _ (Real.rpow_pos_of_pos hx _)

private lemma measurable_rad (α : ℝ) : Measurable (rad α) := by
  unfold rad
  split_ifs <;> fun_prop

/-- The substitution `x = (1 - s²)^(α - 1)`. -/
private lemma lintegral_rad_substitution (hα : 1 < α) (H : ℝ → ℝ≥0∞) :
    ∫⁻ x in Ioo (0 : ℝ) 1, H (rad α x) =
      ∫⁻ s in Ioo (0 : ℝ) 1, ENNReal.ofReal (2 * s * (α - 1) * (1 - s ^ 2) ^ (α - 2)) * H s := by
  have h1 : 0 < α - 1 := sub_pos.2 hα
  set φ : ℝ → ℝ := fun s ↦ (1 - s ^ 2) ^ (α - 1) with hφ
  have hpos (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : 0 < 1 - s ^ 2 :=
    sub_pos.2 (pow_lt_one₀ hs.1.le hs.2 two_ne_zero)
  have hrad (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) : rad α (φ s) = s := by
    rw [rad, ite_eq_right hα.not_ge, hφ]
    simp only [one_div]
    rw [Real.rpow_rpow_inv (hpos s hs).le h1.ne', sub_sub_cancel, Real.sqrt_sq hs.1.le]
  have himage : φ '' Ioo 0 1 = Ioo 0 1 := by
    refine Subset.antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨s, hs, rfl⟩
      refine ⟨Real.rpow_pos_of_pos (hpos s hs) _, Real.rpow_lt_one (hpos s hs).le ?_ h1⟩
      exact sub_lt_self _ (pow_pos hs.1 2)
    · have hy0 : 0 < x ^ (α - 1)⁻¹ := Real.rpow_pos_of_pos hx.1 _
      have hy1 : x ^ (α - 1)⁻¹ < 1 := Real.rpow_lt_one hx.1.le hx.2 (inv_pos.2 h1)
      refine ⟨√(1 - x ^ (α - 1)⁻¹), ⟨Real.sqrt_pos.2 (sub_pos.2 hy1), ?_⟩, ?_⟩
      · rw [Real.sqrt_lt' one_pos, one_pow]
        exact sub_lt_self _ hy0
      · simp only [hφ]
        rw [Real.sq_sqrt (sub_pos.2 hy1).le, sub_sub_cancel,
          Real.rpow_inv_rpow hx.1.le h1.ne']
  have hderiv (s : ℝ) (hs : s ∈ Ioo (0 : ℝ) 1) :
      HasDerivWithinAt φ (-(2 * s * (α - 1) * (1 - s ^ 2) ^ (α - 2))) (Ioo 0 1) s := by
    have h := ((hasDerivAt_pow 2 s).const_sub 1).rpow_const (p := α - 1) (Or.inl (hpos s hs).ne')
    refine (h.congr_deriv ?_).hasDerivWithinAt
    rw [show α - 1 - 1 = α - 2 by ring]
    push_cast
    ring
  have hinj : InjOn φ (Ioo 0 1) := fun s hs t ht h ↦ by
    rw [← hrad s hs, ← hrad t ht, h]
  have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioo hderiv hinj
    (fun x ↦ H (rad α x))
  rw [himage] at h
  rw [h]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have : 0 ≤ 2 * s * (α - 1) * (1 - s ^ 2) ^ (α - 2) := by
    have := hs.1
    have := Real.rpow_nonneg (hpos s hs).le (α - 2)
    positivity
  simp only [abs_neg, abs_of_nonneg this, hrad s hs]

private lemma lintegral_discMeasure_eq_rad (hα : 1 < α) {h : ℂ → ℝ≥0∞} (hh : Measurable h) :
    ∫⁻ z, h z ∂discMeasure α =
      ∫⁻ x in Icc (0 : ℝ) 1, ∫⁻ ζ, h (rad α x * ζ) ∂circleMeasure := by
  have h1 : 0 < α - 1 := sub_pos.2 hα
  set w : ℝ → ℝ := fun s ↦ (α - 1) / Real.pi * (1 - s ^ 2) ^ (α - 2) with hw
  have hwm : Measurable w := by fun_prop
  have hm : Measurable fun z : ℂ ↦ ENNReal.ofReal (w ‖z‖) := by fun_prop
  have hL : ∫⁻ z, h z ∂discMeasure α =
      ∫⁻ z in ball (0 : ℂ) 1, ENNReal.ofReal (w ‖z‖) * h z := by
    rw [discMeasure, lintegral_withDensity_eq_lintegral_mul _ hm hh]
    rfl
  set H : ℝ → ℝ≥0∞ := fun s ↦ ∫⁻ ζ, h (s * ζ) ∂circleMeasure with hH
  rw [hL, ← setLIntegral_congr Ioo_ae_eq_Icc, lintegral_rad_substitution hα H,
    AnalysisToolkit.setLIntegral_ball_eq_lintegral_circleMap 0 1 (f := fun z ↦
      ENNReal.ofReal (w ‖z‖) * h z) (hm.mul hh)]
  refine setLIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
  have hs0 : 0 < s := hs.1
  have : 0 ≤ w s := mul_nonneg (div_nonneg h1.le Real.pi_pos.le)
    (Real.rpow_nonneg (sub_nonneg.2 (pow_le_one₀ hs0.le hs.2.le)) _)
  have hnorm (θ : ℝ) : ‖circleMap 0 s θ‖ = s := by
    rw [norm_circleMap_zero, abs_of_pos hs0]
  have hmul (θ : ℝ) : (s : ℂ) * circleMap 0 1 θ = circleMap 0 s θ := by
    simp [circleMap_zero]
  simp only [hnorm, hH]
  rw [lintegral_circleMeasure (by fun_prop), lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [hmul]
  simp only [← mul_assoc]
  congr 1
  rw [← ENNReal.ofReal_mul hs0.le, ← ENNReal.ofReal_inv_of_pos Real.two_pi_pos,
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (mul_nonneg zero_le_two hs0.le) h1.le)
      (Real.rpow_nonneg (sub_nonneg.2 (pow_le_one₀ hs0.le hs.2.le)) _))]
  congr 1
  simp only [hw]
  have := Real.pi_ne_zero
  field_simp

/-- `m_α` is a probability measure. -/
instance isProbabilityMeasure_bergmanMeasure (α : ℝ) : IsProbabilityMeasure (bergmanMeasure α) := by
  unfold bergmanMeasure
  split_ifs with hα
  · infer_instance
  refine ⟨?_⟩
  rw [← lintegral_one, lintegral_discMeasure_eq_rad (not_le.1 hα) (h := fun _ ↦ 1)
    measurable_const]
  simp

/-- `m_α` lives on the closed unit disc. -/
theorem ae_norm_le_one_bergmanMeasure (α : ℝ) : ∀ᵐ z ∂bergmanMeasure α, ‖z‖ ≤ 1 := by
  unfold bergmanMeasure
  split_ifs with hα
  · exact ae_norm_eq_one_circleMeasure.mono fun z hz ↦ hz.le
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact (mem_ball_zero_iff.1 hz).le

/-- For `α > 1`, `m_α` is the law of `√(1 - x^{1/(α-1)}) ζ`, where `x` is uniform in `[0, 1]` and
`ζ` is uniform in the circle. -/
theorem bergmanMeasure_eq_map (hα : 1 < α) :
    bergmanMeasure α = ((volume.restrict (Icc (0 : ℝ) 1)).prod circleMeasure).map
      fun y ↦ (√(1 - y.1 ^ (1 / (α - 1))) : ℂ) * y.2 := by
  refine Measure.ext_of_lintegral _ fun h hh ↦ ?_
  have hm : Measurable fun y : ℝ × ℂ ↦ (√(1 - y.1 ^ (1 / (α - 1))) : ℂ) * y.2 := by
    fun_prop
  rw [bergmanMeasure, ite_eq_right hα.not_ge, lintegral_discMeasure_eq_rad hα hh,
    lintegral_map hh hm, lintegral_prod (fun y : ℝ × ℂ ↦
      h ((√(1 - y.1 ^ (1 / (α - 1))) : ℂ) * y.2)) (hh.comp hm).aemeasurable]
  simp only [rad, ite_eq_right hα.not_ge]

private lemma lintegral_bergmanMeasure (α : ℝ) {F : ℂ → ℝ≥0∞}
    (hF : AEMeasurable F (bergmanMeasure α)) :
    ∫⁻ z, F z ∂bergmanMeasure α =
      ∫⁻ x in Icc (0 : ℝ) 1, ∫⁻ ζ, F (rad α x * ζ) ∂circleMeasure := by
  rcases le_or_gt α 1 with hα | hα
  · simp [rad, bergmanMeasure, ite_eq_left hα]
  have hm : Measurable fun y : ℝ × ℂ ↦ (√(1 - y.1 ^ (1 / (α - 1))) : ℂ) * y.2 := by
    fun_prop
  rw [bergmanMeasure_eq_map hα] at hF ⊢
  rw [lintegral_map' hF hm.aemeasurable,
    lintegral_prod _ (by exact hF.comp_measurable hm)]
  simp only [rad, ite_eq_right hα.not_ge]

/-- A function which is continuous in the closed disc is measurable for `m_α`. -/
theorem aestronglyMeasurable_bergmanMeasure {g : ℂ → ℂ}
    (hg : ContinuousOn g (closedBall 0 1)) : AEStronglyMeasurable g (bergmanMeasure α) := by
  have : (bergmanMeasure α).restrict (closedBall 0 1) = bergmanMeasure α :=
    Measure.restrict_eq_self_of_ae_mem
      ((ae_norm_le_one_bergmanMeasure α).mono fun z hz ↦ mem_closedBall_zero_iff.2 hz)
  rw [← this]
  exact hg.aestronglyMeasurable isClosed_closedBall.measurableSet

private lemma continuousOn_dilation (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : ContinuousOn (fun w ↦ f (r * w)) (closedBall 0 1) :=
  hf.continuousOn.comp (by fun_prop) (mapsTo_mul_closedBall hr)

private lemma differentiableOn_dilation (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ}
    (hr : r ∈ Icc (0 : ℝ) 1) : DifferentiableOn ℂ (fun w ↦ f (r * w)) (ball 0 1) := by
  refine hf.comp (by fun_prop) fun w hw ↦ ?_
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1]
  exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt hw

private lemma lintegral_dilation (hf : DifferentiableOn ℂ f (ball 0 1)) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫⁻ z, ‖f (r * z)‖ₑ ^ p ∂bergmanMeasure α =
      ∫⁻ x in Icc (0 : ℝ) 1, circMean p f (r * rad α x) := by
  rw [lintegral_bergmanMeasure α (F := fun z ↦ ‖f (r * z)‖ₑ ^ p)
    ((aestronglyMeasurable_bergmanMeasure (continuousOn_dilation hf hr)).eNorm.pow_const p)]
  refine lintegral_congr fun x ↦ lintegral_congr fun ζ ↦ ?_
  rw [Complex.ofReal_mul, mul_assoc]

/-- The norm as a supremum of integrals of circle means. -/
private lemma bergmanNorm_eq_iSup (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm α p f = ⨆ r ∈ Ioo (0 : ℝ) 1,
      (∫⁻ x in Icc (0 : ℝ) 1, circMean p f (r * rad α x)) ^ (1 / p) := by
  refine iSup_congr fun r ↦ iSup_congr fun hr ↦ ?_
  have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
  rw [eLpNorm_ofReal_eq_lintegral hp
    (aestronglyMeasurable_bergmanMeasure (continuousOn_dilation hf hr')),
    lintegral_dilation hf hr']

private lemma bergmanNorm_eq_eLpNorm_of (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hm : AEStronglyMeasurable f (bergmanMeasure α))
    (hlim : ∀ᵐ z ∂bergmanMeasure α, ∀ u : ℕ → ℝ, (∀ k, u k ∈ Ioo (0 : ℝ) 1) →
      Tendsto u atTop (𝓝 1) → Tendsto (fun k ↦ f (u k * z)) atTop (𝓝 (f z)))
    (hmono : ∀ r ∈ Ioo (0 : ℝ) 1, ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1),
      circMean p f (r * rad α x) ≤ circMean p f (rad α x)) :
    bergmanNorm α p f = eLpNorm f (ENNReal.ofReal p) (bergmanMeasure α) := by
  have hF : AEMeasurable (fun z ↦ ‖f z‖ₑ ^ p) (bergmanMeasure α) := hm.eNorm.pow_const p
  refine le_antisymm (iSup₂_le fun r hr ↦ ?_) ?_
  · have hr' : r ∈ Ico (0 : ℝ) 1 := Ioo_subset_Ico_self hr
    rw [eLpNorm_ofReal_eq_lintegral hp hm, eLpNorm_ofReal_eq_lintegral hp
      (aestronglyMeasurable_bergmanMeasure (continuousOn_dilation hf hr')),
      lintegral_dilation hf hr', lintegral_bergmanMeasure α hF]
    exact ENNReal.rpow_le_rpow (lintegral_mono_ae (hmono r hr)) (by positivity)
  · obtain ⟨u, -, hu, hu1⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
    have hmk (k : ℕ) : AEStronglyMeasurable (fun z ↦ f (u k * z)) (bergmanMeasure α) :=
      aestronglyMeasurable_bergmanMeasure
        (continuousOn_dilation hf (Ioo_subset_Ico_self (hu k)))
    have hle (k : ℕ) : ∫⁻ z, ‖f (u k * z)‖ₑ ^ p ∂bergmanMeasure α ≤
        bergmanNorm α p f ^ p := by
      have h : eLpNorm (fun z ↦ f (u k * z)) (ENNReal.ofReal p) (bergmanMeasure α) ≤
          bergmanNorm α p f := le_iSup₂ (f := fun r (_ : r ∈ Ioo (0 : ℝ) 1) ↦
            eLpNorm (fun w ↦ f (r * w)) (ENNReal.ofReal p) (bergmanMeasure α)) (u k) (hu k)
      rw [eLpNorm_ofReal_eq_lintegral hp (hmk k), one_div] at h
      exact (ENNReal.rpow_inv_le_iff hp).1 h
    have h : ∫⁻ z, ‖f z‖ₑ ^ p ∂bergmanMeasure α ≤ bergmanNorm α p f ^ p := by
      calc ∫⁻ z, ‖f z‖ₑ ^ p ∂bergmanMeasure α
          = ∫⁻ z, liminf (fun k ↦ ‖f (u k * z)‖ₑ ^ p) atTop ∂bergmanMeasure α := by
            refine lintegral_congr_ae (hlim.mono fun z hz ↦ ?_)
            exact (((ENNReal.continuous_rpow_const.tendsto _).comp
              (hz u hu hu1).eNorm).liminf_eq).symm
        _ ≤ liminf (fun k ↦ ∫⁻ z, ‖f (u k * z)‖ₑ ^ p ∂bergmanMeasure α) atTop :=
            lintegral_liminf_le' fun k ↦ (hmk k).eNorm.pow_const p
        _ ≤ bergmanNorm α p f ^ p :=
            liminf_le_of_frequently_le' (Frequently.of_forall hle)
    rw [eLpNorm_ofReal_eq_lintegral hp hm, one_div]
    exact (ENNReal.rpow_inv_le_iff hp).2 h

/-- For `α > 1` the norm of `A^p_α(𝔻)` is the norm of `L^p(m_α)`. -/
theorem bergmanNorm_eq_eLpNorm (hα : 1 < α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm α p f = eLpNorm f (ENNReal.ofReal p) (discMeasure α) := by
  have hb : bergmanMeasure α = discMeasure α := ite_eq_right hα.not_ge
  have hball : ∀ᵐ z ∂bergmanMeasure α, z ∈ ball (0 : ℂ) 1 := by
    rw [hb]
    exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_ball)
  have hm : AEStronglyMeasurable f (bergmanMeasure α) := by
    have : (bergmanMeasure α).restrict (ball 0 1) = bergmanMeasure α :=
      Measure.restrict_eq_self_of_ae_mem hball
    rw [← this]
    exact hf.continuousOn.aestronglyMeasurable measurableSet_ball
  rw [← hb]
  refine bergmanNorm_eq_eLpNorm_of hp hf hm ?_ ?_
  · filter_upwards [hball] with z hz u _ hu1
    refine (hf.continuousOn.continuousAt (isOpen_ball.mem_nhds hz)).tendsto.comp ?_
    have := (Complex.continuous_ofReal.tendsto _).comp hu1 |>.mul_const z
    simpa using this
  · intro r hr
    rw [← restrict_Ioo_eq_restrict_Icc]
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    have h0 := rad_nonneg α x
    have h1 := rad_lt_one hα hx.1
    have h2 : r * rad α x ≤ rad α x := mul_le_of_le_one_left h0 hr.2.le
    exact circMean_monotoneOn hp hf ⟨mul_nonneg hr.1.le h0, h2.trans_lt h1⟩ ⟨h0, h1⟩ h2

/-- For a function which is continuous in the closed disc the norm of `A^p_α(𝔻)`, `α ≥ 1`, is the
norm of `L^p(m_α)`. -/
theorem bergmanNorm_eq_of_continuousOn (hα : 1 ≤ α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hc : ContinuousOn f (closedBall 0 1)) :
    bergmanNorm α p f = eLpNorm f (ENNReal.ofReal p) (bergmanMeasure α) := by
  rcases hα.eq_or_lt with rfl | hα1
  swap
  · rw [bergmanNorm_eq_eLpNorm hα1 hp hf, bergmanMeasure, ite_eq_right hα1.not_ge]
  refine bergmanNorm_eq_eLpNorm_of hp hf (aestronglyMeasurable_bergmanMeasure hc) ?_ ?_
  · filter_upwards [ae_norm_le_one_bergmanMeasure 1] with z hz u hu hu1
    have hz' : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz
    refine (hc z hz').tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨?_, Eventually.of_forall fun k ↦ ?_⟩)
    · have := (Complex.continuous_ofReal.tendsto _).comp hu1 |>.mul_const z
      simpa using this
    · exact ball_subset_closedBall
        (mapsTo_mul_closedBall (Ioo_subset_Ico_self (hu k)) hz')
  · intro r hr
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    have h0 := rad_nonneg 1 x
    have h1 := rad_le_one 1 hx.1
    have h2 : r * rad 1 x ≤ rad 1 x := mul_le_of_le_one_left h0 hr.2.le
    exact circMean_monotoneOn_Icc hp hf hc ⟨mul_nonneg hr.1.le h0, h2.trans h1⟩ ⟨h0, h1⟩ h2

private lemma continuousOn_rad {x : ℝ} (hx : x ∈ Ioo (0 : ℝ) 1) :
    ContinuousOn (fun α ↦ rad α x) (Ici 1) := by
  intro α hα
  rcases (mem_Ici.1 hα).eq_or_lt with rfl | h
  · rw [← insert_Ioi, continuousWithinAt_insert_self]
    have h1 : Tendsto (fun α : ℝ ↦ α - 1) (𝓝[>] 1) (𝓝[>] 0) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
      · have : Tendsto (fun α : ℝ ↦ α - 1) (𝓝 1) (𝓝 (1 - 1)) := tendsto_id.sub_const 1
        rw [sub_self] at this
        exact this.mono_left nhdsWithin_le_nhds
      · exact eventually_mem_nhdsWithin.mono fun a ha ↦ sub_pos.2 (mem_Ioi.1 ha)
    have h2 : Tendsto (fun α : ℝ ↦ 1 / (α - 1)) (𝓝[>] 1) atTop := by
      simpa only [one_div, Function.comp_def] using tendsto_inv_nhdsGT_zero.comp h1
    have h3 := (tendsto_rpow_atTop_of_base_lt_one x (by linarith [hx.1]) hx.2).comp h2
    have h4 := (h3.const_sub 1).sqrt
    rw [sub_zero, Real.sqrt_one] at h4
    have h5 : rad 1 x = 1 := ite_eq_left le_rfl
    change Tendsto (fun a ↦ rad a x) (𝓝[>] 1) (𝓝 (rad 1 x))
    rw [h5]
    refine h4.congr' (eventually_mem_nhdsWithin.mono fun a ha ↦ ?_)
    change √(1 - x ^ (1 / (a - 1))) = rad a x
    exact (ite_eq_right (not_le.2 (mem_Ioi.1 ha))).symm
  · have h1 : ContinuousAt (fun a : ℝ ↦ √(1 - x ^ (1 / (a - 1)))) α := by
      refine (continuousAt_const.sub (continuousAt_const.rpow ?_ (Or.inl hx.1.ne'))).sqrt
      exact continuousAt_const.div (continuousAt_id.sub continuousAt_const) (sub_pos.2 h).ne'
    refine (h1.congr ?_).continuousWithinAt
    filter_upwards [Ioi_mem_nhds h] with a ha
    rw [rad, ite_eq_right (not_le.2 ha)]

/-- The norm of a function which is continuous in the closed disc is a continuous function of the
parameter `α ∈ [1, ∞)`. -/
theorem continuousOn_bergmanNorm (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hc : ContinuousOn f (closedBall 0 1)) :
    ContinuousOn (fun α ↦ bergmanNorm α p f) (Ici 1) := by
  have hg : ContinuousOn (fun s : ℝ ↦ rotMean p f s) (Icc 0 1) := by
    refine (continuousOn_rotMean hp hc).comp Complex.continuous_ofReal.continuousOn fun u hu ↦ ?_
    rw [mem_closedBall_zero_iff, Complex.norm_real, Real.norm_of_nonneg hu.1]
    exact hu.2
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hg
  set g : ℝ → ℝ := IccExtend zero_le_one ((Icc (0 : ℝ) 1).domRestrict fun s ↦ rotMean p f s)
    with hgdef
  have hgc : Continuous g := hg.domRestrict.Icc_extend'
  have hgeq {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : g s = rotMean p f s := by
    rw [hgdef, IccExtend_of_mem _ _ hs]
    rfl
  have hgb (s : ℝ) : ‖g s‖ ≤ C := hC _ (Subtype.prop _)
  have hg0 (s : ℝ) : 0 ≤ g s := by
    refine mul_nonneg (by positivity) (intervalIntegral.integral_nonneg Real.two_pi_pos.le ?_)
    exact fun _ _ ↦ by positivity
  have hrm (a : ℝ) : Measurable fun x ↦ g (rad a x) := hgc.measurable.comp (measurable_rad a)
  have hint (a : ℝ) : Integrable (fun x ↦ g (rad a x)) (volume.restrict (Ioo (0 : ℝ) 1)) :=
    Integrable.of_bound (hrm a).aestronglyMeasurable C (Eventually.of_forall fun x ↦ hgb _)
  have hG : ContinuousOn (fun a ↦ ∫ x in Ioo (0 : ℝ) 1, g (rad a x)) (Ici 1) := by
    refine continuousOn_of_dominated (bound := fun _ ↦ C)
      (fun a _ ↦ (hrm a).aestronglyMeasurable)
      (fun a _ ↦ Eventually.of_forall fun x ↦ hgb _) (integrable_const _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact hgc.comp_continuousOn (continuousOn_rad hx)
  have heq : EqOn (fun a ↦ bergmanNorm a p f)
      (fun a ↦ ENNReal.ofReal (∫ x in Ioo (0 : ℝ) 1, g (rad a x)) ^ (1 / p)) (Ici 1) := by
    intro a ha
    have hF : AEMeasurable (fun z ↦ ‖f z‖ₑ ^ p) (bergmanMeasure a) :=
      (aestronglyMeasurable_bergmanMeasure hc).eNorm.pow_const p
    change bergmanNorm a p f = ENNReal.ofReal (∫ x in Ioo (0 : ℝ) 1, g (rad a x)) ^ (1 / p)
    rw [bergmanNorm_eq_of_continuousOn ha hp hf hc,
      eLpNorm_ofReal_eq_lintegral hp (aestronglyMeasurable_bergmanMeasure hc),
      lintegral_bergmanMeasure a hF, ← restrict_Ioo_eq_restrict_Icc,
      ofReal_integral_eq_lintegral_ofReal (hint a) (Eventually.of_forall fun x ↦ hg0 _)]
    congr 1
    refine setLIntegral_congr_fun measurableSet_Ioo fun x hx ↦ ?_
    have hmem : rad a x ∈ Icc (0 : ℝ) 1 := ⟨rad_nonneg _ _, rad_le_one _ hx.1.le⟩
    change circMean p f (rad a x) = _
    rw [hgeq hmem, circMean_eq_ofReal hp hmem.1
      (hc.mono (closedBall_subset_closedBall hmem.2))]
  refine ContinuousOn.congr ?_ heq
  exact ENNReal.continuous_rpow_const.comp_continuousOn
    (ENNReal.continuous_ofReal.comp_continuousOn hG)

/-- The norm depends only on the values of the function in the disc. -/
theorem bergmanNorm_congr {g : ℂ → ℂ} (h : EqOn f g (ball 0 1)) :
    bergmanNorm α p f = bergmanNorm α p g := by
  refine iSup_congr fun r ↦ iSup_congr fun hr ↦ eLpNorm_congr_ae ?_
  filter_upwards [ae_norm_le_one_bergmanMeasure α] with z hz
  exact h (mapsTo_mul_closedBall (Ioo_subset_Ico_self hr) (mem_closedBall_zero_iff.2 hz))

/-- The norm is homogeneous. -/
theorem bergmanNorm_const_mul (c : ℂ) (f : ℂ → ℂ) :
    bergmanNorm α p (fun w ↦ c * f w) = ‖c‖ₑ * bergmanNorm α p f := by
  simp only [bergmanNorm, ENNReal.mul_iSup]
  refine iSup_congr fun r ↦ iSup_congr fun _ ↦ ?_
  exact eLpNorm_const_smul c (fun w ↦ f (r * w)) _ _

/-- The norm in terms of the invariant measure. -/
theorem bergmanNorm_rpow_eq_lintegral (hα : 1 < α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm α p f ^ p =
      ∫⁻ z, ENNReal.ofReal ((α - 1) * Monotonicity.discDensity α p f z)
        ∂Monotonicity.discMeasure := by
  have hm : AEStronglyMeasurable f (discMeasure α) :=
    (hf.continuousOn.aestronglyMeasurable measurableSet_ball).mono_ac
      (withDensity_absolutelyContinuous _ _)
  rw [bergmanNorm_eq_eLpNorm hα hp hf, eLpNorm_ofReal_eq_lintegral hp hm, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one, discMeasure, Monotonicity.discMeasure,
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
    lintegral_withDensity_eq_lintegral_mul_non_measurable _ (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  refine setLIntegral_congr_fun measurableSet_ball fun z hz ↦ ?_
  have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
  have hZ : 0 < 1 - ‖z‖ ^ 2 := one_sub_sq_norm_pos hz1
  have h1 : 0 ≤ α - 1 := (sub_pos.2 hα).le
  have hpi := Real.pi_pos
  simp only [Pi.mul_apply]
  rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le,
    ← ENNReal.ofReal_mul (mul_nonneg (div_nonneg h1 hpi.le) (Real.rpow_nonneg hZ.le _)),
    ← ENNReal.ofReal_mul (inv_nonneg.2 (by positivity)), Monotonicity.discDensity,
    Real.rpow_sub hZ, Real.rpow_two]
  congr 1
  have := hZ.ne'
  field_simp

/-- A function has norm `1` in `A^p_α(𝔻)` if and only if it is normalized in the sense of the
comparison theorem of the folder `Monotonicity`. -/
theorem isDiscNormalized_iff_bergmanNorm_eq_one (hα : 1 < α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    Monotonicity.IsDiscNormalized α p f ↔ bergmanNorm α p f = 1 := by
  have h1 : 0 ≤ α - 1 := (sub_pos.2 hα).le
  have hnn : ∀ᵐ z ∂Monotonicity.discMeasure,
      0 ≤ (α - 1) * Monotonicity.discDensity α p f z := by
    refine (withDensity_absolutelyContinuous _ _).ae_le ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
    have hz1 : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have hZ : 0 < 1 - ‖z‖ ^ 2 := one_sub_sq_norm_pos hz1
    exact mul_nonneg h1 (mul_nonneg (by positivity) (Real.rpow_nonneg hZ.le _))
  have hm : AEStronglyMeasurable (fun z ↦ (α - 1) * Monotonicity.discDensity α p f z)
      Monotonicity.discMeasure := by
    refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_ball).mono_ac
      (withDensity_absolutelyContinuous _ _)
    refine continuousOn_const.mul ((hf.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le).mul
      (ContinuousOn.rpow_const (by fun_prop) fun z hz ↦ Or.inl ?_))
    exact (one_sub_sq_norm_pos (mem_ball_zero_iff.1 hz)).ne'
  have hrpow := bergmanNorm_rpow_eq_lintegral hα hp hf
  unfold Monotonicity.IsDiscNormalized
  rw [← integral_const_mul]
  constructor
  · intro h
    have hi : Integrable (fun z ↦ (α - 1) * Monotonicity.discDensity α p f z)
        Monotonicity.discMeasure := by
      by_contra hi
      rw [integral_undef hi] at h
      exact zero_ne_one h
    rw [← ofReal_integral_eq_lintegral_ofReal hi hnn, h, ENNReal.ofReal_one] at hrpow
    exact (ENNReal.rpow_left_injective hp.ne') (hrpow.trans (ENNReal.one_rpow p).symm)
  · intro h
    rw [h, ENNReal.one_rpow] at hrpow
    rw [integral_eq_lintegral_of_nonneg_ae hnn hm, ← hrpow, ENNReal.toReal_one]

/-- The norm decreases with the parameter. -/
theorem bergmanNorm_antitone (hp : 0 < p) (hα : 1 ≤ α) (hαβ : α ≤ β)
    (hf : DifferentiableOn ℂ f (ball 0 1)) : bergmanNorm β p f ≤ bergmanNorm α p f := by
  rw [bergmanNorm_eq_iSup hp hf, bergmanNorm_eq_iSup hp hf]
  refine iSup₂_mono fun r hr ↦ ENNReal.rpow_le_rpow (lintegral_mono_ae ?_) (by positivity)
  rw [← restrict_Ioo_eq_restrict_Icc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
  have hle : rad β x ≤ rad α x := by
    rcases hα.eq_or_lt with rfl | hα1
    · rw [show rad 1 x = 1 from ite_eq_left le_rfl]
      exact rad_le_one β hx.1.le
    have hβ1 : 1 < β := hα1.trans_le hαβ
    rw [rad, rad, ite_eq_right hα1.not_ge, ite_eq_right hβ1.not_ge]
    refine Real.sqrt_le_sqrt (sub_le_sub_left ?_ _)
    refine Real.rpow_le_rpow_of_exponent_ge hx.1 hx.2.le ?_
    exact one_div_le_one_div_of_le (sub_pos.2 hα1) (by linarith)
  have hmem (a : ℝ) : r * rad a x ∈ Ico (0 : ℝ) 1 :=
    ⟨mul_nonneg hr.1.le (rad_nonneg _ _),
      (mul_le_of_le_one_right hr.1.le (rad_le_one a hx.1.le)).trans_lt hr.2⟩
  exact circMean_monotoneOn hp hf (hmem β) (hmem α) (mul_le_mul_of_nonneg_left hle hr.1.le)

/-- The coefficients of the binomial series are positive. -/
theorem binomCoeff_pos (hα : 0 < α) (j : ℕ) : 0 < binomCoeff α j :=
  Finset.prod_pos fun i _ ↦ by positivity

/-- `c_α(j) ≥ 1` for `α ≥ 1`. -/
theorem one_le_binomCoeff (hα : 1 ≤ α) (j : ℕ) : 1 ≤ binomCoeff α j := by
  refine Finset.one_le_prod₀ fun i _ ↦ ?_
  rw [one_le_div (by positivity)]
  linarith

/-- `H^p(𝔻)` is the limit of `A^p_α(𝔻)` when `α → 1⁺`. -/
theorem tendsto_bergmanNorm_one (hp : 0 < p) (P : Polynomial ℂ) :
    Tendsto (fun α ↦ bergmanNorm α p P.eval) (𝓝[>] 1) (𝓝 (bergmanNorm 1 p P.eval)) :=
  (continuousOn_bergmanNorm hp P.differentiable.differentiableOn P.continuous.continuousOn 1
    self_mem_Ici).mono Ioi_subset_Ici_self

private lemma binomCoeff_eq_multichoose (α : ℝ) (j : ℕ) :
    binomCoeff α j = Ring.multichoose α j := by
  have h : (j.factorial : ℝ) * Ring.multichoose α j = ∏ i ∈ Finset.range j, (α + i) := by
    rw [← nsmul_eq_mul, Ring.factorial_nsmul_multichoose_eq_ascPochhammer,
      Polynomial.ascPochhammer_smeval_eq_eval]
    induction j with
    | zero => simp
    | succ j ih => rw [ascPochhammer_succ_eval, ih, Finset.prod_range_succ]
  have h2 : (∏ i ∈ Finset.range j, ((i : ℝ) + 1)) = j.factorial := by
    exact_mod_cast Finset.prod_range_add_one_eq_factorial j
  rw [binomCoeff, Finset.prod_div_distrib, h2, ← h, mul_div_cancel_left₀]
  exact_mod_cast j.factorial_ne_zero

/-- The binomial series (3). -/
theorem hasSum_binomCoeff (α : ℝ) {w : ℂ} (hw : ‖w‖ < 1) :
    HasSum (fun j ↦ (binomCoeff α j : ℂ) * w ^ j) ((1 - w) ^ (-α : ℂ)) := by
  have hmem : w ∈ Metric.eball (0 : ℂ) 1 := by
    rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
    exact hw
  have h := (Complex.one_div_one_sub_cpow_hasFPowerSeriesOnBall_zero (α : ℂ)).hasSum hmem
  rw [zero_add, one_div, ← Complex.cpow_neg] at h
  refine h.congr_fun fun j ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, binomCoeff_eq_multichoose,
    ← Ring.multichoose_eq]
  congr 1
  exact Ring.map_multichoose Complex.ofRealHom α j

/-- Formula (4). -/
theorem sum_antidiagonal_binomCoeff (α β : ℝ) (l : ℕ) :
    ∑ x ∈ Finset.HasAntidiagonal.antidiagonal l, binomCoeff α x.1 * binomCoeff β x.2 =
      binomCoeff (α + β) l := by
  have h (a : ℝ) (n : ℕ) : Ring.choose (-a) n = (-1) ^ n * binomCoeff a n := by
    rw [Ring.choose_neg, binomCoeff_eq_multichoose, Ring.multichoose_eq, Units.smul_def,
      zsmul_eq_mul, Int.coe_negOnePow_natCast]
    push_cast
    ring
  have hv := Ring.add_choose_eq l (Commute.all (-α) (-β))
  rw [← neg_add, h] at hv
  have hs : ∑ x ∈ Finset.HasAntidiagonal.antidiagonal l,
        Ring.choose (-α) x.1 * Ring.choose (-β) x.2 =
      (-1) ^ l * ∑ x ∈ Finset.HasAntidiagonal.antidiagonal l,
        binomCoeff α x.1 * binomCoeff β x.2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hx
    rw [h, h, ← hx, pow_add]
    ring
  rw [hs] at hv
  exact (mul_left_cancel₀ (pow_ne_zero l (neg_ne_zero.2 one_ne_zero)) hv).symm

private lemma multichoose_natCast_real (k j : ℕ) :
    Ring.multichoose (k : ℝ) j = (Nat.multichoose k j : ℝ) := by
  induction k generalizing j with
  | zero =>
    cases j with
    | zero => simp
    | succ j => simp [Ring.multichoose_zero_succ]
  | succ k ih =>
    induction j with
    | zero => simp
    | succ j ihj =>
      rw [Nat.cast_succ] at ihj ⊢
      rw [Ring.multichoose_succ_succ, ih, ihj, Nat.multichoose_succ_succ, Nat.cast_add]

/-- For an integer `k`, `c_k(j)` is the number of ways to write `j` as a sum of `k` nonnegative
integers. -/
theorem binomCoeff_natCast (k j : ℕ) :
    binomCoeff k j = Nat.card {x : Fin k → ℕ // ∑ i, x i = j} := by
  rw [← Nat.card_congr (Sym.equivNatSumOfFintype (Fin k) j), Nat.card_eq_fintype_card,
    Sym.card_sym_eq_multichoose, Fintype.card_fin, binomCoeff_eq_multichoose]
  exact multichoose_natCast_real k j

/-- `∫₀¹ (1 - x^β)^j dx = ∏_{i < j} (i + 1) β / (1 + (i + 1) β)`, by parts. -/
private lemma integral_one_sub_rpow {β : ℝ} (hβ : 0 < β) (j : ℕ) :
    (∫ x in (0 : ℝ)..1, (1 - x ^ β) ^ j) =
      ∏ i ∈ Finset.range j, ((i : ℝ) + 1) * β / (1 + ((i : ℝ) + 1) * β) := by
  have hc : Continuous fun x : ℝ ↦ x ^ β := Real.continuous_rpow_const hβ.le
  have hint (n : ℕ) : IntervalIntegrable (fun x : ℝ ↦ (1 - x ^ β) ^ n) volume 0 1 :=
    ((continuous_const.sub hc).pow n).intervalIntegrable _ _
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Finset.prod_range_succ, ← ih]
    set a : ℝ := ((j : ℝ) + 1) * β with ha
    have ha0 : 0 < 1 + a := by positivity
    have hderiv (x : ℝ) (hx : x ∈ Ioo (0 : ℝ) 1) : HasDerivAt
        (fun x : ℝ ↦ x * (1 - x ^ β) ^ (j + 1))
        ((1 + a) * (1 - x ^ β) ^ (j + 1) - a * (1 - x ^ β) ^ j) x := by
      have h := (hasDerivAt_id x).mul
        (((Real.hasDerivAt_rpow_const (p := β) (Or.inl hx.1.ne')).const_sub 1).pow (j + 1))
      refine h.congr_deriv ?_
      have hxx : x * x ^ (β - 1) = x ^ β := by
        rw [Real.rpow_sub_one hx.1.ne']
        have := hx.1.ne'
        field_simp
      simp only [id_eq, Pi.pow_apply, Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, one_mul, ha]
      rw [pow_succ]
      linear_combination (-(((j : ℝ) + 1) * β * (1 - x ^ β) ^ j)) * hxx
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le zero_le_one
      ((continuous_id.mul ((continuous_const.sub hc).pow (j + 1))).continuousOn) hderiv
      (((hint (j + 1)).const_mul _).sub ((hint j).const_mul _))
    rw [intervalIntegral.integral_sub ((hint (j + 1)).const_mul _) ((hint j).const_mul _),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at h
    simp only [Pi.mul_apply, id_eq, Pi.pow_apply, Pi.sub_apply, Real.one_rpow, sub_self,
      ne_eq, Nat.add_eq_zero_iff, one_ne_zero, and_false, not_false_eq_true, zero_pow, mul_zero,
      zero_mul] at h
    have := ha0.ne'
    field_simp
    linear_combination h

/-- The moments `∫ |w|^{2j} dm_α = 1 / c_α(j)`. -/
private lemma lintegral_rad_pow (hα : 1 ≤ α) (j : ℕ) :
    ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (rad α x ^ (2 * j)) =
      (ENNReal.ofReal (binomCoeff α j))⁻¹ := by
  have hα0 : 0 < α := one_pos.trans_le hα
  rw [← ENNReal.ofReal_inv_of_pos (binomCoeff_pos hα0 j)]
  rcases hα.eq_or_lt with rfl | hα1
  · have h1 : binomCoeff 1 j = 1 := by
      refine Finset.prod_eq_one fun i _ ↦ ?_
      rw [add_comm, div_self (by positivity)]
    simp [rad, h1]
  have hβ : 0 < 1 / (α - 1) := one_div_pos.2 (sub_pos.2 hα1)
  have hc : Continuous fun x : ℝ ↦ (1 - x ^ (1 / (α - 1))) ^ j :=
    (continuous_const.sub (Real.continuous_rpow_const hβ.le)).pow j
  have hnn (x : ℝ) (hx : x ∈ Icc (0 : ℝ) 1) : 0 ≤ 1 - x ^ (1 / (α - 1)) :=
    sub_nonneg.2 (Real.rpow_le_one hx.1 hx.2 hβ.le)
  have h : ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal (rad α x ^ (2 * j)) =
      ∫⁻ x in Icc (0 : ℝ) 1, ENNReal.ofReal ((1 - x ^ (1 / (α - 1))) ^ j) := by
    refine setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    rw [rad, ite_eq_right hα1.not_ge, pow_mul, Real.sq_sqrt (hnn x hx)]
  rw [h, ← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
    ((ae_restrict_mem measurableSet_Icc).mono fun x hx ↦ pow_nonneg (hnn x hx) _),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    integral_one_sub_rpow hβ, binomCoeff, ← Finset.prod_inv_distrib]
  congr 1
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  have h1 : α - 1 ≠ 0 := (sub_pos.2 hα1).ne'
  have h2 : (α - 1) + ((i : ℝ) + 1) = α + i := by ring
  rw [inv_div, ← h2]
  field_simp

private lemma hasFPowerSeriesOnBall_of_hasSum {a : ℕ → ℂ}
    (hf : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun j ↦ a j * w ^ j) (f w)) :
    HasFPowerSeriesOnBall f (FormalMultilinearSeries.ofScalars ℂ a) 0 1 := by
  refine ⟨?_, one_pos, fun {y} hy ↦ ?_⟩
  · refine ENNReal.le_of_forall_nnreal_lt fun r hr ↦ ?_
    have hr1 : (r : ℝ) < 1 := by exact_mod_cast hr
    have hmem : ((r : ℝ) : ℂ) ∈ ball (0 : ℂ) 1 := by
      simpa using hr1
    refine FormalMultilinearSeries.le_radius_of_tendsto _ (l := 0) ?_
    have h := (hf _ hmem).summable.tendsto_atTop_zero.norm
    rw [norm_zero] at h
    refine h.congr fun n ↦ ?_
    simp
  · rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one] at hy
    rw [zero_add]
    refine (hf y (mem_ball_zero_iff.2 hy)).congr_fun fun n ↦ ?_
    rw [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul]

/-- The sum of a power series which converges in the disc is analytic there. -/
theorem differentiableOn_of_hasSum {a : ℕ → ℂ}
    (hf : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun j ↦ a j * w ^ j) (f w)) :
    DifferentiableOn ℂ f (ball 0 1) := by
  refine (hasFPowerSeriesOnBall_of_hasSum hf).differentiableOn.mono fun y hy ↦ ?_
  rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm, ENNReal.ofReal_lt_one]
  exact mem_ball_zero_iff.1 hy

/-- The coefficients of a power series which converges in the disc are absolutely summable on every
circle of radius `s < 1`. -/
private lemma summable_norm_mul_pow_of_hasSum {a : ℕ → ℂ}
    (hf : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun j ↦ a j * w ^ j) (f w)) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) : Summable fun j ↦ ‖a j‖ * s ^ j := by
  have hr : (s.toNNReal : ℝ≥0∞) < (FormalMultilinearSeries.ofScalars ℂ a).radius :=
    (ENNReal.coe_lt_one_iff.2 (Real.toNNReal_lt_one.2 hs.2)).trans_le
      (hasFPowerSeriesOnBall_of_hasSum hf).r_le
  refine ((FormalMultilinearSeries.ofScalars ℂ a).summable_norm_mul_pow hr).congr fun n ↦ ?_
  rw [FormalMultilinearSeries.ofScalars_norm, Real.coe_toNNReal _ hs.1]

/-- Parseval's identity for an absolutely convergent Fourier series with nonnegative
frequencies. -/
private lemma hasSum_sq_norm_tsum_fourier {c : ℕ → ℂ} (hc : Summable fun j ↦ ‖c j‖) :
    HasSum (fun j ↦ ‖c j‖ ^ 2) (∫ θ, ‖(∑' j : ℕ, c j • AddCircle.fourier (j : ℤ) :
      C(UnitAddCircle, ℂ)) θ‖ ^ 2 ∂AddCircle.haarAddCircle) := by
  set F : C(UnitAddCircle, ℂ) := ∑' j : ℕ, c j • AddCircle.fourier (j : ℤ)
  have hFs : Summable fun j : ℕ ↦ c j • (AddCircle.fourier (j : ℤ) : C(UnitAddCircle, ℂ)) := by
    refine Summable.of_norm (hc.congr fun j ↦ ?_)
    rw [norm_smul, AddCircle.fourier_norm, mul_one]
  set e : ℕ → Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) := fun j ↦ AddCircle.fourierLp 2 (j : ℤ)
  have he : Orthonormal ℂ e := AddCircle.orthonormal_fourier.comp _ Nat.cast_injective
  set x := ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 1)) ℂ F with hxdef
  have hx : HasSum (fun j ↦ c j • e j) x := by
    have := (ContinuousMap.toLp (E := ℂ) 2 (AddCircle.haarAddCircle (T := 1)) ℂ).hasSum hFs.hasSum
    refine this.congr_fun fun j ↦ ?_
    rw [map_smul]
  have hpars : HasSum (fun j ↦ ‖c j‖ ^ 2) (‖x‖ ^ 2) := by
    refine (hx.norm.pow 2).congr fun u ↦ ?_
    have h := he.inner_sum c c u
    rw [inner_self_eq_norm_sq_to_K] at h
    have h' : ((‖∑ j ∈ u, c j • e j‖ ^ 2 : ℝ) : ℂ) = ((∑ j ∈ u, ‖c j‖ ^ 2 : ℝ) : ℂ) := by
      push_cast
      exact h.trans (Finset.sum_congr rfl fun j _ ↦ Complex.conj_mul' _)
    exact_mod_cast h'
  have hnorm : ‖x‖ ^ 2 = ∫ θ, ‖F θ‖ ^ 2 ∂AddCircle.haarAddCircle := by
    rw [@norm_sq_eq_re_inner ℂ, L2.inner_def, ← integral_re (L2.integrable_inner x x)]
    refine integral_congr_ae ((ContinuousMap.coeFn_toLp (p := 2) (𝕜 := ℂ)
      (AddCircle.haarAddCircle (T := 1)) F).mono fun θ hθ ↦ ?_)
    change RCLike.re (inner ℂ (x θ) (x θ)) = _
    rw [hxdef, hθ, ← norm_sq_eq_re_inner]
  rwa [hnorm] at hpars

/-- Parseval's identity on the circle of radius `s < 1`. -/
private lemma circMean_two_eq_tsum {a : ℕ → ℂ}
    (hf : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun j ↦ a j * w ^ j) (f w)) {s : ℝ}
    (hs : s ∈ Ico (0 : ℝ) 1) :
    circMean 2 f s = ∑' j, ‖a j‖ₑ ^ 2 * ENNReal.ofReal (s ^ (2 * j)) := by
  set c : ℕ → ℂ := fun j ↦ a j * (s : ℂ) ^ j with hcdef
  have hcn (j : ℕ) : ‖c j‖ = ‖a j‖ * s ^ j := by
    rw [hcdef, norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hs.1]
  have hsum : Summable fun j ↦ ‖c j‖ := by
    simpa only [hcn] using summable_norm_mul_pow_of_hasSum hf hs
  set F : C(UnitAddCircle, ℂ) := ∑' j : ℕ, c j • AddCircle.fourier (j : ℤ) with hFdef
  have hFs : Summable fun j : ℕ ↦ c j • (AddCircle.fourier (j : ℤ) : C(UnitAddCircle, ℂ)) := by
    refine Summable.of_norm (hsum.congr fun j ↦ ?_)
    rw [norm_smul, AddCircle.fourier_norm, mul_one]
  have hF (θ : UnitAddCircle) : F θ = f (s * AddCircle.toCircle θ) := by
    have h1 := (ContinuousMap.evalCLM ℂ θ).hasSum hFs.hasSum
    have hmem : (s : ℂ) * AddCircle.toCircle θ ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball_zero_iff, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
        Real.norm_of_nonneg hs.1]
      exact hs.2
    refine h1.unique ((hf _ hmem).congr_fun fun j ↦ ?_)
    change c j * AddCircle.fourier (j : ℤ) θ = _
    rw [AddCircle.fourier_apply, natCast_zsmul, AddCircle.toCircle_nsmul, Circle.coe_pow, mul_pow,
      hcdef]
    ring
  have hpars : HasSum (fun j ↦ ‖c j‖ ^ 2) (∫ θ, ‖F θ‖ ^ 2 ∂AddCircle.haarAddCircle) := by
    rw [hFdef]
    exact hasSum_sq_norm_tsum_fourier hsum
  have hI : Integrable (fun θ ↦ ‖F θ‖ ^ 2) (AddCircle.haarAddCircle (T := 1)) :=
    (F.continuous.norm.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : circMean 2 f s = ENNReal.ofReal (∫ θ, ‖F θ‖ ^ 2 ∂AddCircle.haarAddCircle) := by
    have hfm : AEMeasurable (fun ζ : ℂ ↦ ‖f (s * ζ)‖ₑ ^ (2 : ℝ)) circleMeasure := by
      have hfc : ContinuousOn f (closedBall 0 s) :=
        (differentiableOn_of_hasSum hf).continuousOn.mono (closedBall_subset_ball hs.2)
      have hg : ContinuousOn (fun ζ : ℂ ↦ f (s * ζ)) (sphere 0 1) := by
        refine hfc.comp (by fun_prop) fun z hz ↦ ?_
        rw [mem_closedBall_zero_iff, norm_mul, mem_sphere_zero_iff_norm.1 hz, mul_one,
          Complex.norm_real, Real.norm_of_nonneg hs.1]
      have hae : circleMeasure.restrict (sphere 0 1) = circleMeasure :=
        Measure.restrict_eq_self_of_ae_mem
          (ae_norm_eq_one_circleMeasure.mono fun z hz ↦ mem_sphere_zero_iff_norm.2 hz)
      rw [← hae]
      exact (hg.aestronglyMeasurable isClosed_sphere.measurableSet).eNorm.pow_const _
    rw [ofReal_integral_eq_lintegral_ofReal hI
      (Eventually.of_forall fun _ ↦ by positivity), circMean]
    unfold circleMeasure at hfm ⊢
    rw [lintegral_map' hfm measurable_toCircleC.aemeasurable]
    refine lintegral_congr fun θ ↦ ?_
    rw [hF, ← ofReal_norm, ENNReal.rpow_two, ← ENNReal.ofReal_pow (norm_nonneg _)]
  rw [hmean, ← hpars.tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ sq_nonneg _) hpars.summable]
  refine tsum_congr fun j ↦ ?_
  rw [hcn, mul_pow, ENNReal.ofReal_mul (sq_nonneg _), ← pow_mul, mul_comm j,
    ← ofReal_norm, ENNReal.ofReal_pow (norm_nonneg _)]

/-- The norm of `A²_α(𝔻)` in terms of the coefficients, (5). -/
theorem bergmanNorm_two_sq (hα : 1 ≤ α) {a : ℕ → ℂ}
    (hf : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun j ↦ a j * w ^ j) (f w)) :
    bergmanNorm α 2 f ^ 2 = ∑' j, ‖a j‖ₑ ^ 2 / ENNReal.ofReal (binomCoeff α j) := by
  have hd := differentiableOn_of_hasSum hf
  have : 0 < α := one_pos.trans_le hα
  have hsq (I : ℝ≥0∞) : (I ^ (1 / 2 : ℝ)) ^ 2 = I := by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have hterm {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1) :
      ∫⁻ x in Icc (0 : ℝ) 1, circMean 2 f (r * rad α x) =
        ∑' j, ‖a j‖ₑ ^ 2 / ENNReal.ofReal (binomCoeff α j) * ENNReal.ofReal (r ^ (2 * j)) := by
    have h1 : ∫⁻ x in Icc (0 : ℝ) 1, circMean 2 f (r * rad α x) =
        ∫⁻ x in Icc (0 : ℝ) 1, ∑' j, ‖a j‖ₑ ^ 2 * ENNReal.ofReal (r ^ (2 * j)) *
          ENNReal.ofReal (rad α x ^ (2 * j)) := by
      refine setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      have hmem : r * rad α x ∈ Ico (0 : ℝ) 1 :=
        ⟨mul_nonneg hr.1.le (rad_nonneg _ _),
          (mul_le_of_le_one_right hr.1.le (rad_le_one α hx.1)).trans_lt hr.2⟩
      change circMean _ _ _ = _
      rw [circMean_two_eq_tsum hf hmem]
      refine tsum_congr fun j ↦ ?_
      rw [mul_pow, ENNReal.ofReal_mul (pow_nonneg hr.1.le _), mul_assoc]
    have hmeas (j : ℕ) : Measurable fun x ↦ ENNReal.ofReal (rad α x ^ (2 * j)) :=
      ((measurable_rad α).pow_const _).ennreal_ofReal
    rw [h1, lintegral_tsum fun j ↦ ((hmeas j).const_mul _).aemeasurable]
    refine tsum_congr fun j ↦ ?_
    rw [lintegral_const_mul _ (hmeas j), lintegral_rad_pow hα, div_eq_mul_inv, mul_right_comm]
  have hsup : bergmanNorm α 2 f ^ 2 = ⨆ r ∈ Ioo (0 : ℝ) 1,
      ∑' j, ‖a j‖ₑ ^ 2 / ENNReal.ofReal (binomCoeff α j) * ENNReal.ofReal (r ^ (2 * j)) := by
    rw [bergmanNorm_eq_iSup two_pos hd, ← ENNReal.rpow_natCast,
      ← ENNReal.orderIsoRpow_apply ((2 : ℕ) : ℝ) (by norm_num), OrderIso.map_iSup]
    refine iSup_congr fun r ↦ ?_
    rw [OrderIso.map_iSup]
    refine iSup_congr fun hr ↦ ?_
    rw [ENNReal.orderIsoRpow_apply, Nat.cast_ofNat, ENNReal.rpow_two, hsq, hterm hr]
  rw [hsup]
  refine le_antisymm (iSup₂_le fun r hr ↦ tsum_le_tsum fun j ↦ ?_) ?_
  · exact mul_le_of_le_one_right' (ENNReal.ofReal_le_one.2 (pow_le_one₀ hr.1.le hr.2.le))
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun u ↦ ?_
  obtain ⟨v, -, hv, hv1⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  refine le_of_tendsto' (x := atTop) (f := fun k : ℕ ↦
    ∑ j ∈ u, ‖a j‖ₑ ^ 2 / ENNReal.ofReal (binomCoeff α j) *
      ENNReal.ofReal (v k ^ (2 * j))) ?_ fun k ↦ ?_
  · refine tendsto_finsetSum _ fun j _ ↦ ?_
    have h := ENNReal.tendsto_ofReal (hv1.pow (2 * j))
    rw [one_pow, ENNReal.ofReal_one] at h
    have h' := ENNReal.Tendsto.const_mul (a := ‖a j‖ₑ ^ 2 / ENNReal.ofReal (binomCoeff α j)) h
      (Or.inl one_ne_zero)
    rwa [mul_one] at h'
  · exact le_iSup₂_of_le _ (hv k) (sum_le_tsum u)

/-- A function of norm `0` in `A^p_β(𝔻)`, `β > 1`, vanishes in the disc. -/
private lemma apply_eq_zero_of_bergmanNorm_eq_zero (hβ : 1 < β) (hp : 0 < p) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) (h0 : bergmanNorm β p g = 0) {w : ℂ} (hw : ‖w‖ < 1) :
    g w = 0 := by
  have h := bergmanNorm_rpow_eq_lintegral hβ hp hg
  rw [h0, ENNReal.zero_rpow_of_pos hp] at h
  have hcont : ContinuousOn (Monotonicity.discDensity β p g) (ball 0 1) := by
    refine (hg.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le).mul
      (ContinuousOn.rpow_const (by fun_prop) fun z hz ↦ Or.inl ?_)
    exact (one_sub_sq_norm_pos (mem_ball_zero_iff.1 hz)).ne'
  have hm : AEMeasurable (fun z ↦ ENNReal.ofReal
      ((β - 1) * Monotonicity.discDensity β p g z)) Monotonicity.discMeasure := by
    refine (((continuousOn_const.mul hcont).aemeasurable measurableSet_ball).mono_ac
      (withDensity_absolutelyContinuous _ _)).ennreal_ofReal
  have h2 := (lintegral_eq_zero_iff' hm).1 h.symm
  rw [Monotonicity.discMeasure, Filter.EventuallyEq, ae_withDensity_iff (by fun_prop)] at h2
  have h3 : Monotonicity.discDensity β p g =ᵐ[volume.restrict (ball 0 1)] fun _ ↦ 0 := by
    filter_upwards [h2, ae_restrict_mem measurableSet_ball] with z hz hzb
    have hZz : 0 < 1 - ‖z‖ ^ 2 :=
      one_sub_sq_norm_pos (mem_ball_zero_iff.1 hzb)
    have := Real.pi_pos
    have h4 := hz (ENNReal.ofReal_pos.2 (by positivity)).ne'
    rw [Pi.zero_apply, ENNReal.ofReal_eq_zero] at h4
    refine le_antisymm (nonpos_of_mul_nonpos_right h4 (sub_pos.2 hβ)) ?_
    exact mul_nonneg (by positivity) (Real.rpow_nonneg hZz.le _)
  have h5 := Measure.eqOn_open_of_ae_eq h3 isOpen_ball hcont continuousOn_const
    (mem_ball_zero_iff.2 hw)
  rcases mul_eq_zero.1 h5 with h | h
  · exact norm_eq_zero.1 ((Real.rpow_eq_zero (norm_nonneg _) hp.ne').1 h)
  · exact absurd h (Real.rpow_pos_of_pos (one_sub_sq_norm_pos hw) _).ne'

/-- The pointwise estimate (6) for `β > 1`: apply the comparison theorem of the folder
`Monotonicity` to `g / ‖g‖`. -/
private lemma enorm_apply_le_of_one_lt (hβ : 1 < β) (hp : 0 < p) {g : ℂ → ℂ}
    (hg : DifferentiableOn ℂ g (ball 0 1)) {w : ℂ} (hw : ‖w‖ < 1) :
    ‖g w‖ₑ ≤ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-(β / p))) * bergmanNorm β p g := by
  have hZ := one_sub_sq_norm_pos hw
  rcases eq_or_ne (bergmanNorm β p g) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hZ _)).ne']
    exact le_top
  rcases eq_or_ne (bergmanNorm β p g) 0 with h0 | h0
  · simp [apply_eq_zero_of_bergmanNorm_eq_zero hβ hp hg h0 hw]
  set N := bergmanNorm β p g with hN
  set c := N.toReal
  have hc : 0 < c := ENNReal.toReal_pos h0 htop
  have hcN : ‖(c : ℂ)‖ₑ = N := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hc.le,
      ENNReal.ofReal_toReal htop]
  set g₁ : ℂ → ℂ := fun z ↦ (c : ℂ)⁻¹ * g z with hg₁
  have hg₁d : DifferentiableOn ℂ g₁ (ball 0 1) := hg.const_mul _
  have hg₁n : bergmanNorm β p g₁ = 1 := by
    rw [hg₁, bergmanNorm_const_mul, ← hN, eNorm_inv (Complex.ofReal_ne_zero.2 hc.ne'), hcN,
      ENNReal.inv_mul_cancel h0 htop]
  have h1 := Monotonicity.discDensity_le_one hβ hp hg₁d
    ((isDiscNormalized_iff_bergmanNorm_eq_one hβ hp hg₁d).2 hg₁n) hw
  have h2 : ‖g₁ w‖ ≤ (1 - ‖w‖ ^ 2) ^ (-(β / p)) := by
    rw [Monotonicity.discDensity] at h1
    have h3 : ‖g₁ w‖ ^ p ≤ (1 - ‖w‖ ^ 2) ^ (-β) := by
      rw [Real.rpow_neg hZ.le, ← one_div, le_div_iff₀ (Real.rpow_pos_of_pos hZ _)]
      exact h1
    have h4 := Real.rpow_le_rpow (by positivity) h3 (inv_nonneg.2 hp.le)
    rwa [Real.rpow_rpow_inv (norm_nonneg _) hp.ne', ← Real.rpow_mul hZ.le, neg_mul,
      ← div_eq_mul_inv] at h4
  have h5 : g w = (c : ℂ) * g₁ w := by
    rw [hg₁, mul_inv_cancel_left₀ (Complex.ofReal_ne_zero.2 hc.ne')]
  rw [h5, eNorm_mul, hcN, mul_comm, ← ofReal_norm]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal h2) _

/-- The pointwise estimate (6). -/
theorem enorm_apply_le_bergmanNorm (hα : 1 ≤ α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    {w : ℂ} (hw : ‖w‖ < 1) :
    ‖f w‖ₑ ≤ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-(α / p))) * bergmanNorm α p f := by
  have hZ := one_sub_sq_norm_pos hw
  rcases hα.eq_or_lt with rfl | hα1
  swap
  · exact enorm_apply_le_of_one_lt hα1 hp hf hw
  rcases eq_or_ne (bergmanNorm 1 p f) ∞ with htop | htop
  · rw [htop, ENNReal.mul_top (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hZ _)).ne']
    exact le_top
  -- `α = 1`: the case `β > 1` for the dilations, then `β → 1` and `r → 1`
  have hdil (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) :
      ‖f (r * w)‖ₑ ≤ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-(1 / p))) * bergmanNorm 1 p f := by
    set g : ℂ → ℂ := fun z ↦ f (r * z) with hg
    have hgd : DifferentiableOn ℂ g (ball 0 1) :=
      differentiableOn_dilation hf (Ioo_subset_Icc_self hr)
    have hgN : bergmanNorm 1 p g ≤ bergmanNorm 1 p f := by
      refine iSup₂_le fun s hs ↦ ?_
      have hrs : r * s ∈ Ioo (0 : ℝ) 1 :=
        ⟨mul_pos hr.1 hs.1, (mul_le_of_le_one_right hr.1.le hs.2.le).trans_lt hr.2⟩
      refine le_iSup₂_of_le (r * s) hrs (le_of_eq ?_)
      simp only [hg, Complex.ofReal_mul, mul_assoc]
    have hb (β : ℝ) (hβ : 1 < β) :
        ‖g w‖ₑ ≤ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-(β / p))) * bergmanNorm 1 p f :=
      (enorm_apply_le_of_one_lt hβ hp hgd hw).trans
        (mul_le_mul_right ((bergmanNorm_antitone hp le_rfl hβ.le hgd).trans hgN) _)
    have hlim : Tendsto (fun β ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-(β / p))) *
        bergmanNorm 1 p f) (𝓝[>] 1)
        (𝓝 (ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-(1 / p))) * bergmanNorm 1 p f)) := by
      refine ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal ?_) (Or.inr htop)
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (continuousAt_const.rpow (by fun_prop) (Or.inl hZ.ne')).tendsto
    exact ge_of_tendsto hlim (eventually_mem_nhdsWithin.mono hb)
  obtain ⟨u, -, hu, hu1⟩ := exists_seq_strictMono_tendsto' (zero_lt_one' ℝ)
  refine le_of_tendsto' (x := atTop) ?_ fun k ↦ hdil _ (hu k)
  refine ((hf.continuousOn.continuousAt (isOpen_ball.mem_nhds
    (mem_ball_zero_iff.2 hw))).tendsto.comp ?_).eNorm
  have := (Complex.continuous_ofReal.tendsto _).comp hu1 |>.mul_const w
  simpa using this

/-- The dilations are contractions. -/
theorem bergmanNorm_dilate_le (hα : 1 ≤ α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
    (hr : r ∈ Icc (0 : ℝ) 1) : bergmanNorm α p (fun w ↦ f (r * w)) ≤ bergmanNorm α p f := by
  rcases hr.1.eq_or_lt with rfl | hr0
  · have h0 := enorm_apply_le_bergmanNorm hα hp hf (w := 0) (by simp)
    rw [norm_zero, zero_pow two_ne_zero, sub_zero, Real.one_rpow, ENNReal.ofReal_one,
      one_mul] at h0
    refine iSup₂_le fun s _ ↦ ?_
    simp only [Complex.ofReal_zero, zero_mul]
    rw [eLpNorm_const _ (ENNReal.ofReal_pos.2 hp).ne' (IsProbabilityMeasure.ne_zero _),
      measure_univ, ENNReal.one_rpow, mul_one]
    exact h0
  refine iSup₂_le fun s hs ↦ ?_
  have hrs : r * s ∈ Ioo (0 : ℝ) 1 :=
    ⟨mul_pos hr0 hs.1, (mul_le_of_le_one_left hs.1.le hr.2).trans_lt hs.2⟩
  refine le_iSup₂_of_le (r * s) hrs (le_of_eq ?_)
  simp only [Complex.ofReal_mul, mul_assoc]

/-- The pointwise estimate (6) is sharp at every point. -/
theorem exists_enorm_apply_eq_bergmanNorm (hα : 1 ≤ α) (hp : 0 < p) {w : ℂ} (hw : ‖w‖ < 1) :
    ∃ f : ℂ → ℂ, MemBergman α p f ∧ f w ≠ 0 ∧
      ‖f w‖ₑ = ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (-(α / p))) * bergmanNorm α p f := by
  have hZ : 0 < 1 - ‖w‖ ^ 2 := one_sub_sq_norm_pos hw
  set g := Monotonicity.discState α p w with hg
  have hgd : DifferentiableOn ℂ g (ball 0 1) := Monotonicity.differentiableOn_discState α p hw
  have hval : g w = (((1 - ‖w‖ ^ 2) ^ (-(α / p)) : ℝ) : ℂ) := by
    rw [hg, Monotonicity.discState, Complex.conj_mul', ← Complex.ofReal_pow,
      ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_cpow hZ.le,
      ← Complex.ofReal_div, ← Real.rpow_sub hZ]
    congr 2
    ring
  have hnorm : bergmanNorm α p g = 1 := by
    rcases hα.eq_or_lt with rfl | hα1
    swap
    · exact (isDiscNormalized_iff_bergmanNorm_eq_one hα1 hp hgd).1
        (Monotonicity.isDiscNormalized_discState hα1 hp hw)
    have hne (z : ℂ) (hz : ‖z‖ ≤ 1) : 1 - conj w * z ∈ Complex.slitPlane := by
      refine Or.inl ?_
      rw [Complex.sub_re, Complex.one_re, sub_pos]
      refine (Complex.re_le_norm _).trans_lt ?_
      rw [norm_mul, RCLike.norm_conj]
      exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans_lt hw
    have hgc : ContinuousOn g (closedBall 0 1) := by
      intro z hz
      have hz' := hne z (mem_closedBall_zero_iff.1 hz)
      refine ContinuousAt.continuousWithinAt (ContinuousAt.div continuousAt_const
        (ContinuousAt.cpow (by fun_prop) continuousAt_const hz') ?_)
      exact Complex.cpow_ne_zero_iff.2 (Or.inl (Complex.slitPlane_ne_zero hz'))
    have hcirc (z : ℂ) (hz : ‖z‖ = 1) :
        ‖g z‖ ^ p = (1 - ‖w‖ ^ 2) * (‖z - w‖ ^ 2)⁻¹ := by
      have h1 : ‖1 - conj w * z‖ = ‖z - w‖ := by
        have h2 : conj z * z = 1 := by rw [Complex.conj_mul', hz]; simp
        have h3 : 1 - conj w * z = conj (z - w) * z := by
          rw [map_sub, sub_mul, h2]
        rw [h3, norm_mul, RCLike.norm_conj, hz, mul_one]
      have h4 : 0 < ‖z - w‖ := norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ by
        rw [h] at hz; exact hw.ne hz)
      rw [hg, Monotonicity.discState, norm_div, Complex.norm_cpow_real, h1, Complex.norm_real,
        Real.norm_of_nonneg (Real.rpow_nonneg hZ.le _),
        Real.div_rpow (Real.rpow_nonneg hZ.le _) (Real.rpow_nonneg h4.le _),
        ← Real.rpow_mul hZ.le, ← Real.rpow_mul h4.le, div_mul_cancel₀ _ hp.ne',
        div_mul_cancel₀ _ hp.ne', div_eq_mul_inv]
      norm_num
    have hmean : circMean p g 1 = 1 := by
      have hgc' : ContinuousOn g (closedBall 0 (1 : ℝ)) := hgc
      rw [circMean_eq_ofReal hp zero_le_one hgc', rotMean, Complex.ofReal_one]
      have h : (2 * Real.pi)⁻¹ * ∫ θ in (0 : ℝ)..2 * Real.pi, ‖g (1 * circleMap 0 1 θ)‖ ^ p =
          Real.circleAverage (fun z ↦ (1 - ‖w‖ ^ 2) • (‖z - w‖ ^ 2)⁻¹) 0 1 := by
        rw [Real.circleAverage_def, smul_eq_mul]
        congr 1
        refine intervalIntegral.integral_congr fun θ _ ↦ ?_
        rw [one_mul, hcirc _ (by rw [norm_circleMap_zero, abs_one]), smul_eq_mul]
      rw [h, Real.circleAverage_fun_smul,
        TauCeti.circleAverage_inv_norm_sub_sq_of_mem_ball (by simpa using hw), one_pow, sub_zero,
        smul_eq_mul, mul_inv_cancel₀ hZ.ne', ENNReal.ofReal_one]
    rw [bergmanNorm_eq_of_continuousOn le_rfl hp hgd hgc,
      eLpNorm_ofReal_eq_lintegral hp (aestronglyMeasurable_bergmanMeasure hgc),
      lintegral_bergmanMeasure 1 (F := fun z ↦ ‖g z‖ₑ ^ p)
        ((aestronglyMeasurable_bergmanMeasure hgc).eNorm.pow_const p)]
    have h1 (x : ℝ) : ∫⁻ ζ, ‖g (rad 1 x * ζ)‖ₑ ^ p ∂circleMeasure = 1 := by
      rw [show rad 1 x = 1 from ite_eq_left le_rfl]
      exact hmean
    simp [h1]
  refine ⟨g, ⟨hgd, by rw [hnorm]; exact ENNReal.one_lt_top⟩, ?_, ?_⟩
  · rw [hval]
    exact Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hZ _).ne'
  · rw [hnorm, mul_one, hval, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (Real.rpow_nonneg hZ.le _)]

end ContractiveBergman
