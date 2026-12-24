/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.OneVar
public import ContractiveBergman.TraceGradient
public import AnalysisToolkit.Complex.Wirtinger.Laplacian
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball

/-!
# The integral identity of Lemma 4
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology Gradient RealInnerProductSpace

namespace ContractiveBergman

namespace Carlen

variable {p β ε : ℝ} {f : ℂ → ℂ} {w : ℂ}

/-- `(1 - |w|²)^γ` is integrable in the disc for `γ > -1`. -/
theorem integrableOn_one_sub_normSq_rpow {γ : ℝ} (hγ : -1 < γ) :
    IntegrableOn (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ γ) (ball 0 1) := by
  have hP := isProbabilityMeasure_bergmanMeasure (γ + 2)
  have h1 : bergmanMeasure (γ + 2) univ = 1 := measure_univ
  rw [bergmanMeasure, ite_eq_right (by linarith), discMeasure,
    withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at h1
  have hc : 0 < (γ + 2 - 1) / Real.pi := div_pos (by linarith) Real.pi_pos
  have hnn : 0 ≤ᵐ[volume.restrict (ball (0 : ℂ) 1)]
      fun w : ℂ ↦ (γ + 2 - 1) / Real.pi * (1 - ‖w‖ ^ 2) ^ (γ + 2 - 2) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    have hw' : ‖w‖ < 1 := by simpa using hw
    have : 0 ≤ 1 - ‖w‖ ^ 2 := by nlinarith [norm_nonneg w]
    exact mul_nonneg hc.le (Real.rpow_nonneg this _)
  have h2 : Integrable (fun w : ℂ ↦ (γ + 2 - 1) / Real.pi * (1 - ‖w‖ ^ 2) ^ (γ + 2 - 2))
      (volume.restrict (ball 0 1)) := by
    refine ⟨(by fun_prop : Measurable _).aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal hnn, h1]
    exact ENNReal.one_lt_top
  refine (h2.const_mul ((γ + 2 - 1) / Real.pi)⁻¹).congr (ae_of_all _ fun w ↦ ?_)
  simp only []
  rw [← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul, add_sub_cancel_right]

/-- The regularization `|f|² + ε`. -/
noncomputable def Fe (f : ℂ → ℂ) (ε : ℝ) (w : ℂ) : ℝ := ‖f w‖ ^ 2 + ε

/-- The regularization `(|f|² + ε)^{p/2} (1 - |w|²)^β` of `u`. -/
noncomputable def ue (f : ℂ → ℂ) (p β ε : ℝ) (w : ℂ) : ℝ := Fe f ε w ^ (p / 2) * (1 - ‖w‖ ^ 2) ^ β

/-- The vector which represents the derivative of `ue`. -/
noncomputable def Ge (f : ℂ → ℂ) (p β ε : ℝ) (w : ℂ) : ℂ :=
  (p * Fe f ε w ^ (p / 2 - 1) * (1 - ‖w‖ ^ 2) ^ β) • (conj (deriv f w) * f w) -
    (2 * β * Fe f ε w ^ (p / 2) * (1 - ‖w‖ ^ 2) ^ (β - 1)) • w

theorem ue_zero (f : ℂ → ℂ) (p β : ℝ) :
    ue f p β 0 = fun z ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ β := by
  funext z
  rw [ue, Fe, add_zero, ← Real.rpow_natCast_mul (norm_nonneg _)]
  congr 2
  push_cast
  ring

theorem one_sub_normSq_pos (hw : ‖w‖ < 1) : 0 < 1 - ‖w‖ ^ 2 := by
  nlinarith [norm_nonneg w]

/-- The derivative of `|f|²`. -/
theorem hasFDerivAt_normSq (hf : DifferentiableAt ℂ f w) :
    HasFDerivAt (fun z ↦ ‖f z‖ ^ 2) (2 • innerSL ℝ (conj (deriv f w) * f w)) w := by
  have h := (hf.hasDerivAt.hasFDerivAt.restrictScalars ℝ).norm_sq
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun z ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.coe_restrictScalars', ContinuousLinearMap.toSpanSingleton_apply,
    innerSL_apply_apply, Complex.inner, smul_eq_mul, map_mul, Complex.conj_conj]
  congr 2
  ring

/-- The derivative of `ue`. -/
theorem hasFDerivAt_ue (hf : DifferentiableAt ℂ f w) (hw : ‖w‖ < 1) (hF : 0 < Fe f ε w) :
    HasFDerivAt (ue f p β ε) (innerSL ℝ (Ge f p β ε w)) w := by
  have h1 : HasFDerivAt (Fe f ε) (2 • innerSL ℝ (conj (deriv f w) * f w)) w :=
    (hasFDerivAt_normSq hf).add_const ε
  have h2 : HasFDerivAt (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) (-(2 • innerSL ℝ w)) w :=
    ((hasStrictFDerivAt_norm_sq w).hasFDerivAt).const_sub 1
  have h := (h1.rpow_const (p := p / 2) (Or.inl hF.ne')).mul
    (h2.rpow_const (p := β) (Or.inl (one_sub_normSq_pos hw).ne'))
  refine h.congr_fderiv ?_
  refine ContinuousLinearMap.ext fun z ↦ ?_
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply, neg_apply, innerSL_apply_apply, Ge,
    inner_sub_left, real_inner_smul_left, smul_eq_mul, two_nsmul]
  ring

theorem norm_fderiv_ue (hf : DifferentiableAt ℂ f w) (hw : ‖w‖ < 1) (hF : 0 < Fe f ε w) :
    ‖fderiv ℝ (ue f p β ε) w‖ = ‖Ge f p β ε w‖ := by
  rw [(hasFDerivAt_ue hf hw hF).fderiv, innerSL_apply_norm]

theorem contDiffAt_ue (hf : AnalyticAt ℂ f w) (hw : ‖w‖ < 1) (hF : 0 < Fe f ε w) :
    ContDiffAt ℝ 2 (ue f p β ε) w := by
  have h1 : ContDiffAt ℝ 2 (Fe f ε) w :=
    ((hf.contDiffAt.restrict_scalars ℝ).norm_sq ℝ).add contDiffAt_const
  have h2 : ContDiffAt ℝ 2 (fun z : ℂ ↦ 1 - ‖z‖ ^ 2) w :=
    contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt
  exact (h1.rpow_const_of_ne hF.ne').mul (h2.rpow_const_of_ne (one_sub_normSq_pos hw).ne')

/-- `Δ log (|f|² + ε) = 4ε |f'|² / (|f|² + ε)²`. -/
theorem laplacian_log_Fe (hf : AnalyticAt ℂ f w) (hε : 0 < ε) :
    Laplacian.laplacian (fun z ↦ Real.log (Fe f ε z)) w =
      4 * ε * ‖deriv f w‖ ^ 2 / Fe f ε w ^ 2 := by
  have hpos : ∀ t : ℝ, 0 ≤ t → t + ε ≠ 0 := fun t ht ↦ (by linarith : 0 < t + ε).ne'
  have hg : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.log (t + ε)) (‖f w‖ ^ 2) :=
    (contDiffAt_id.add contDiffAt_const).log (hpos (‖f w‖ ^ 2) (by positivity))
  have hφ : ContDiffAt ℝ 2 (fun z : ℂ ↦ Real.log (‖z‖ ^ 2 + ε)) (f w) :=
    hg.comp (f w) (contDiff_norm_sq ℝ).contDiffAt
  have h1 := AnalysisToolkit.ddbar_comp_of_analyticAt hφ hf
  have h2 := AnalysisToolkit.ddbar_comp_norm_sq hg
  have hd : deriv (fun t : ℝ ↦ Real.log (t + ε)) = fun t ↦ (t + ε)⁻¹ := by
    funext t
    rw [deriv_comp_add_const (f := Real.log), Real.deriv_log]
  have hd2 : deriv (fun t : ℝ ↦ (t + ε)⁻¹) (‖f w‖ ^ 2) = -((‖f w‖ ^ 2 + ε) ^ 2)⁻¹ := by
    rw [deriv_comp_add_const (f := fun t : ℝ ↦ t⁻¹), deriv_inv]
  rw [hd, hd2] at h2
  rw [AnalysisToolkit.laplacian_eq_four_mul_ddbar]
  unfold Fe
  rw [h1, h2]
  have := hpos (‖f w‖ ^ 2) (by positivity)
  field_simp
  ring

/-- `Δ log (1 - |w|²) = -4 / (1 - |w|²)²`. -/
theorem laplacian_log_one_sub (hw : ‖w‖ < 1) :
    Laplacian.laplacian (fun z : ℂ ↦ Real.log (1 - ‖z‖ ^ 2)) w = -4 / (1 - ‖w‖ ^ 2) ^ 2 := by
  have hpos := one_sub_normSq_pos hw
  have hg : ContDiffAt ℝ 2 (fun t : ℝ ↦ Real.log (1 - t)) (‖w‖ ^ 2) :=
    (contDiffAt_const.sub contDiffAt_id).log hpos.ne'
  have h2 := AnalysisToolkit.ddbar_comp_norm_sq hg
  have hd : deriv (fun t : ℝ ↦ Real.log (1 - t)) = fun t ↦ -(1 - t)⁻¹ := by
    funext t
    rw [deriv_comp_const_sub (f := Real.log), Real.deriv_log]
  have hd2 : deriv (fun t : ℝ ↦ -(1 - t)⁻¹) (‖w‖ ^ 2) = -((1 - ‖w‖ ^ 2) ^ 2)⁻¹ := by
    rw [deriv.fun_neg, deriv_comp_const_sub (f := fun t : ℝ ↦ t⁻¹), deriv_inv, neg_neg]
  rw [hd, hd2] at h2
  rw [AnalysisToolkit.laplacian_eq_four_mul_ddbar, h2]
  field_simp
  ring

/-- The Laplacian of `ue²`. -/
theorem laplacian_ue_sq (hf : AnalyticAt ℂ f w) (hw : ‖w‖ < 1) (hε : 0 < ε) :
    Laplacian.laplacian (fun z ↦ ue f p β ε z ^ 2) w =
      4 * ‖Ge f p β ε w‖ ^ 2 +
        4 * p * ε * (ue f p β ε w ^ 2 * ‖deriv f w‖ ^ 2 / Fe f ε w ^ 2) -
        8 * β * (ue f p β ε w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2) := by
  have hF : ∀ z, 0 < Fe f ε z := fun z ↦ by unfold Fe; positivity
  have h1m := one_sub_normSq_pos hw
  have hv := contDiffAt_ue (p := p) (β := β) hf hw (hF w)
  have hvpos : 0 < ue f p β ε w :=
    mul_pos (Real.rpow_pos_of_pos (hF w) _) (Real.rpow_pos_of_pos h1m _)
  have hsq := laplacian_comp_real (g := fun t : ℝ ↦ t ^ 2) (v := ue f p β ε) (x := w)
    (contDiffAt_id.pow 2) hv
  have hlog := laplacian_comp_real (g := Real.log) (v := ue f p β ε) (x := w)
    (Real.contDiffAt_log.2 hvpos.ne') hv
  have hd1 : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := by
    funext t
    simp
  have hd2 : deriv (fun t : ℝ ↦ 2 * t) (ue f p β ε w) = 2 := by
    rw [deriv_const_mul_field, deriv_id'', mul_one]
  rw [hd1, hd2] at hsq
  rw [Real.deriv_log', deriv_inv] at hlog
  have hc1 : ContDiffAt ℝ 2 (fun z ↦ Real.log (Fe f ε z)) w :=
    (((hf.contDiffAt.restrict_scalars ℝ).norm_sq ℝ).add contDiffAt_const).log (hF w).ne'
  have hc2 : ContDiffAt ℝ 2 (fun z : ℂ ↦ Real.log (1 - ‖z‖ ^ 2)) w :=
    (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).log h1m.ne'
  have hsum : (fun z ↦ Real.log (ue f p β ε z)) =ᶠ[𝓝 w]
      (p / 2) • (fun z ↦ Real.log (Fe f ε z)) + β • fun z : ℂ ↦ Real.log (1 - ‖z‖ ^ 2) := by
    filter_upwards [isOpen_ball.mem_nhds (by simpa using hw : w ∈ ball (0 : ℂ) 1)] with z hz
    have hz' := one_sub_normSq_pos (by simpa using hz : ‖z‖ < 1)
    rw [ue, Real.log_mul (Real.rpow_pos_of_pos (hF z) _).ne' (Real.rpow_pos_of_pos hz' _).ne',
      Real.log_rpow (hF z), Real.log_rpow hz']
    simp
  have hsum' := (InnerProductSpace.laplacian_congr_nhds hsum).eq_of_nhds
  have hc1' : ContDiffAt ℝ 2 ((p / 2) • fun z ↦ Real.log (Fe f ε z)) w :=
    hc1.const_smul (p / 2)
  have hc2' : ContDiffAt ℝ 2 (β • fun z : ℂ ↦ Real.log (1 - ‖z‖ ^ 2)) w := hc2.const_smul β
  rw [hc1'.laplacian_add hc2', InnerProductSpace.laplacian_smul _ hc1,
    InnerProductSpace.laplacian_smul _ hc2, laplacian_log_Fe hf hε,
    laplacian_log_one_sub hw, hlog] at hsum'
  rw [hsq, ← norm_fderiv_ue hf.differentiableAt hw (hF w)]
  simp only [smul_eq_mul] at hsum'
  have key : Laplacian.laplacian (ue f p β ε) w =
      ‖fderiv ℝ (ue f p β ε) w‖ ^ 2 / ue f p β ε w + ue f p β ε w *
        (p / 2 * (4 * ε * ‖deriv f w‖ ^ 2 / Fe f ε w ^ 2) + β * (-4 / (1 - ‖w‖ ^ 2) ^ 2)) := by
    rw [← hsum']
    field_simp
    ring
  rw [key]
  field_simp
  ring

theorem Fe_pos (f : ℂ → ℂ) (hε : 0 < ε) (w : ℂ) : 0 < Fe f ε w := by
  unfold Fe; positivity

/-- `ue² (1 - |w|²)⁻²` in closed form. -/
theorem ue_sq_div (hw : ‖w‖ < 1) (hF : 0 ≤ Fe f ε w) :
    ue f p β ε w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2 =
      Fe f ε w ^ p * (1 - ‖w‖ ^ 2) ^ (2 * β - 2) := by
  have h := one_sub_normSq_pos hw
  rw [ue, mul_pow, ← Real.rpow_mul_natCast hF, ← Real.rpow_mul_natCast h.le,
    show β * ((2 : ℕ) : ℝ) = 2 * β - 2 + (2 : ℕ) by push_cast; ring,
    Real.rpow_add_natCast h.ne', show p / 2 * ((2 : ℕ) : ℝ) = p by push_cast; ring]
  field_simp

theorem continuousOn_Fe (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (ε : ℝ) :
    ContinuousOn (Fe f ε) (closedBall 0 1) :=
  (hf.continuousOn.norm.pow 2).add continuousOn_const

theorem integrableOn_Ce (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hp : 0 < p)
    (hβ : 1 / 2 < β) (hε : 0 ≤ ε) :
    IntegrableOn (fun w ↦ ue f p β ε w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2) (ball 0 1) := by
  have hc : ContinuousOn (fun w ↦ Fe f ε w ^ p) (closedBall 0 1) :=
    (continuousOn_Fe hf ε).rpow_const fun _ _ ↦ Or.inr hp.le
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hc
  have hi := integrableOn_one_sub_normSq_rpow (γ := 2 * β - 2) (by linarith)
  have h := hi.bdd_mul (f := fun w ↦ Fe f ε w ^ p)
    ((hc.mono ball_subset_closedBall).aestronglyMeasurable measurableSet_ball)
    (c := M) (by
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      exact hM w (ball_subset_closedBall hw))
  refine h.congr ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  exact (ue_sq_div (by simpa using hw) (by unfold Fe; positivity)).symm

/-- The integrands are continuous in the smaller closed discs. -/
theorem continuousOn_integrands (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hε : 0 < ε)
    {R : ℝ} (hR : R < 1) :
    ContinuousOn (fun w ↦ ‖Ge f p β ε w‖ ^ 2) (closedBall 0 R) ∧
      ContinuousOn (fun w ↦ ue f p β ε w ^ 2 * ‖deriv f w‖ ^ 2 / Fe f ε w ^ 2)
        (closedBall 0 R) ∧
      ContinuousOn (fun w ↦ ue f p β ε w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2) (closedBall 0 R) := by
  have hsub : closedBall (0 : ℂ) R ⊆ closedBall 0 1 := closedBall_subset_closedBall hR.le
  have h1 : ∀ w ∈ closedBall (0 : ℂ) R, 1 - ‖w‖ ^ 2 ≠ 0 := fun w hw ↦
    (one_sub_normSq_pos ((mem_closedBall_zero_iff.1 hw).trans_lt hR)).ne'
  have hfc : ContinuousOn f (closedBall 0 R) := hf.continuousOn.mono hsub
  have hdc : ContinuousOn (deriv f) (closedBall 0 R) := hf.deriv.continuousOn.mono hsub
  have hFc : ContinuousOn (Fe f ε) (closedBall 0 R) := (continuousOn_Fe hf ε).mono hsub
  have hF0 : ∀ w, Fe f ε w ≠ 0 := fun w ↦ (Fe_pos f hε w).ne'
  have hmc : ContinuousOn (fun w : ℂ ↦ 1 - ‖w‖ ^ 2) (closedBall 0 R) :=
    (by fun_prop : Continuous fun w : ℂ ↦ 1 - ‖w‖ ^ 2).continuousOn
  have hrp : ∀ a : ℝ, ContinuousOn (fun w ↦ Fe f ε w ^ a) (closedBall 0 R) := fun a ↦
    hFc.rpow_const fun w _ ↦ Or.inl (hF0 w)
  have hrm : ∀ a : ℝ, ContinuousOn (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ a) (closedBall 0 R) := fun a ↦
    hmc.rpow_const fun w hw ↦ Or.inl (h1 w hw)
  have huc : ContinuousOn (ue f p β ε) (closedBall 0 R) := (hrp _).mul (hrm _)
  refine ⟨?_, ?_, ?_⟩
  · refine (ContinuousOn.norm ?_).pow 2
    exact (((continuousOn_const.mul (hrp _)).mul (hrm _)).smul
      ((Complex.continuous_conj.comp_continuousOn hdc).mul hfc)).sub
      (((continuousOn_const.mul (hrp _)).mul (hrm _)).smul continuousOn_id)
  · exact ((huc.pow 2).mul (hdc.norm.pow 2)).div (hFc.pow 2) fun w _ ↦ pow_ne_zero 2 (hF0 w)
  · exact (huc.pow 2).div (hmc.pow 2) fun w hw ↦ pow_ne_zero 2 (h1 w hw)

/-- The divergence theorem in the disc of radius `R < 1`, with a bound for the flux. -/
theorem identity_ball (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hp : 0 < p)
    (hβ : 1 / 2 < β) (hε : 0 < ε) :
    ∃ K : ℝ, ∀ R ∈ Ico (0 : ℝ) 1,
      |(∫ w in ball 0 R, (‖Ge f p β ε w‖ ^ 2 +
          p * ε * (ue f p β ε w ^ 2 * ‖deriv f w‖ ^ 2 / Fe f ε w ^ 2))) -
        2 * β * ∫ w in ball 0 R, ue f p β ε w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2| ≤
        K * (1 - R ^ 2) ^ (2 * β - 1) := by
  have hF := Fe_pos f hε
  have hFc := continuousOn_Fe hf ε
  have hrp : ∀ a : ℝ, ContinuousOn (fun w ↦ Fe f ε w ^ a) (closedBall 0 1) := fun a ↦
    hFc.rpow_const fun w _ ↦ Or.inl (hF w).ne'
  have hHc : ContinuousOn (fun w ↦ 2 * Fe f ε w ^ (p / 2) *
      (p * Fe f ε w ^ (p / 2 - 1) * (‖deriv f w‖ * ‖f w‖) + 2 * β * Fe f ε w ^ (p / 2)))
      (closedBall 0 1) :=
    (continuousOn_const.mul (hrp _)).mul
      (((continuousOn_const.mul (hrp _)).mul
        (hf.deriv.continuousOn.norm.mul hf.continuousOn.norm)).add
        (continuousOn_const.mul (hrp _)))
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hHc
  refine ⟨M * (volume : Measure ℂ).toSphere.real univ / 4, fun R hR ↦ ?_⟩
  obtain ⟨hR0, hR1⟩ := hR
  have hlt : ∀ w ∈ closedBall (0 : ℂ) R, ‖w‖ < 1 := fun w hw ↦
    (mem_closedBall_zero_iff.1 hw).trans_lt hR1
  have han : ∀ w ∈ closedBall (0 : ℂ) R, AnalyticAt ℂ f w := fun w hw ↦
    hf w (closedBall_subset_closedBall hR1.le hw)
  have hC2 : ∀ w ∈ closedBall (0 : ℂ) R, ContDiffAt ℝ 2 (fun z ↦ ue f p β ε z ^ 2) w :=
    fun w hw ↦ (contDiffAt_ue (han w hw) (hlt w hw) (hF w)).pow 2
  obtain ⟨hA, hB, hC⟩ := continuousOn_integrands (p := p) (β := β) hf hε hR1
  have hint : ∀ g : ℂ → ℝ, ContinuousOn g (closedBall 0 R) → IntegrableOn g (ball 0 R) :=
    fun g hg ↦ (hg.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have hdiv := TauCeti.setIntegral_ball_trace_fderiv (μ := (volume : Measure ℂ)) 0 hR0
    (V := ∇ fun z ↦ ue f p β ε z ^ 2) fun w hw ↦ contDiffAt_gradient (hC2 w hw)
  have hL : ∫ w in ball 0 R,
      LinearMap.trace ℝ ℂ (fderiv ℝ (∇ fun z ↦ ue f p β ε z ^ 2) w : ℂ →ₗ[ℝ] ℂ) =
      4 * (∫ w in ball 0 R, (‖Ge f p β ε w‖ ^ 2 +
          p * ε * (ue f p β ε w ^ 2 * ‖deriv f w‖ ^ 2 / Fe f ε w ^ 2))) -
        8 * β * ∫ w in ball 0 R, ue f p β ε w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2 := by
    have hAB := (hint _ hA).add ((hint _ hB).const_mul (p * ε))
    refine (setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_).trans
      ((integral_sub (hAB.const_mul 4) ((hint _ hC).const_mul (8 * β))).trans
        (by rw [integral_const_mul, integral_const_mul]; rfl))
    have hw' := ball_subset_closedBall hw
    simp only [Pi.add_apply]
    rw [trace_fderiv_gradient (hC2 w hw'), laplacian_ue_sq (han w hw') (hlt w hw') hε]
    ring
  have hflux : |R ^ (Module.finrank ℝ ℂ - 1) * ∫ θ : sphere (0 : ℂ) 1,
      ⟪(∇ fun z ↦ ue f p β ε z ^ 2) (0 + R • (θ : ℂ)), (θ : ℂ)⟫
        ∂(volume : Measure ℂ).toSphere| ≤
      M * (volume : Measure ℂ).toSphere.real univ * (1 - R ^ 2) ^ (2 * β - 1) := by
    have hb : ∀ θ : sphere (0 : ℂ) 1,
        ‖⟪(∇ fun z ↦ ue f p β ε z ^ 2) (0 + R • (θ : ℂ)), (θ : ℂ)⟫‖ ≤
          M * (1 - R ^ 2) ^ (2 * β - 1) := by
      intro θ
      set x : ℂ := 0 + R • (θ : ℂ) with hx
      have hθ : ‖(θ : ℂ)‖ = 1 := norm_eq_of_mem_sphere θ
      have hxR : ‖x‖ = R := by
        rw [hx, zero_add, norm_smul, hθ, mul_one, Real.norm_of_nonneg hR0]
      have hxm : x ∈ closedBall (0 : ℂ) R := mem_closedBall_zero_iff.2 hxR.le
      have hx1 := hlt x hxm
      have hm := one_sub_normSq_pos hx1
      have hd := ((hasFDerivAt_ue (p := p) (β := β) (han x hxm).differentiableAt hx1
        (hF x)).pow 2).fderiv
      rw [inner_gradient_eq_fderiv, hd, ← hxR]
      have hFx := hF x
      have hux : 0 ≤ ue f p β ε x :=
        (mul_pos (Real.rpow_pos_of_pos hFx _) (Real.rpow_pos_of_pos hm _)).le
      have hG : ‖Ge f p β ε x‖ ≤ (1 - ‖x‖ ^ 2) ^ (β - 1) *
          (p * Fe f ε x ^ (p / 2 - 1) * (‖deriv f x‖ * ‖f x‖) +
            2 * β * Fe f ε x ^ (p / 2)) := by
        have hle : (1 - ‖x‖ ^ 2) ^ β ≤ (1 - ‖x‖ ^ 2) ^ (β - 1) :=
          Real.rpow_le_rpow_of_exponent_ge hm (by nlinarith [norm_nonneg x]) (by linarith)
        refine (norm_sub_le _ _).trans ?_
        rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hp.le
            (Real.rpow_nonneg hFx.le _)) (Real.rpow_nonneg hm.le _)),
          Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by linarith : 0 ≤ 2 * β)
            (Real.rpow_nonneg hFx.le _)) (Real.rpow_nonneg hm.le _)), norm_mul,
          RCLike.norm_conj, mul_add]
        refine add_le_add ?_ ?_
        · calc _ ≤ p * Fe f ε x ^ (p / 2 - 1) * (1 - ‖x‖ ^ 2) ^ (β - 1) *
                (‖deriv f x‖ * ‖f x‖) := by gcongr
            _ = _ := by ring
        · calc _ ≤ 2 * β * Fe f ε x ^ (p / 2) * (1 - ‖x‖ ^ 2) ^ (β - 1) * 1 := by
                have : 0 ≤ β := by linarith
                gcongr
            _ = _ := by ring
      have hMx := (le_abs_self _).trans (hM x (closedBall_subset_closedBall hR1.le hxm))
      refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
      rw [hθ, mul_one, norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity)]
      calc _ = 2 * ue f p β ε x * ‖Ge f p β ε x‖ := by simp
        _ ≤ 2 * ue f p β ε x * ((1 - ‖x‖ ^ 2) ^ (β - 1) *
            (p * Fe f ε x ^ (p / 2 - 1) * (‖deriv f x‖ * ‖f x‖) +
              2 * β * Fe f ε x ^ (p / 2))) := by gcongr
        _ = (1 - ‖x‖ ^ 2) ^ (2 * β - 1) * (2 * Fe f ε x ^ (p / 2) *
            (p * Fe f ε x ^ (p / 2 - 1) * (‖deriv f x‖ * ‖f x‖) +
              2 * β * Fe f ε x ^ (p / 2))) := by
          rw [show 2 * β - 1 = β + (β - 1) by ring, Real.rpow_add hm, ue]
          ring
        _ ≤ (1 - ‖x‖ ^ 2) ^ (2 * β - 1) * M := by gcongr
        _ = M * (1 - ‖x‖ ^ 2) ^ (2 * β - 1) := mul_comm _ _
    have h := norm_integral_le_of_norm_le_const (μ := (volume : Measure ℂ).toSphere)
      (ae_of_all _ hb)
    rw [Complex.finrank_real_complex, abs_mul, show 2 - 1 = 1 from rfl, pow_one,
      abs_of_nonneg hR0, ← Real.norm_eq_abs]
    refine (mul_le_of_le_one_left (norm_nonneg _) hR1.le).trans (h.trans_eq ?_)
    ring
  rw [← hdiv, hL] at hflux
  rw [show ∀ X Y : ℝ, X - 2 * β * Y = (4 * X - 8 * β * Y) / 4 from fun _ _ ↦ by ring,
    abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
  refine (div_le_div_of_nonneg_right hflux (by norm_num)).trans_eq ?_
  ring

/-- The identity (E) of the blueprint in the whole disc. -/
theorem identity_disc (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hp : 0 < p)
    (hβ : 1 / 2 < β) (hε : 0 < ε) :
    IntegrableOn (fun w ↦ ‖Ge f p β ε w‖ ^ 2 +
        p * ε * (ue f p β ε w ^ 2 * ‖deriv f w‖ ^ 2 / Fe f ε w ^ 2)) (ball 0 1) ∧
      ∫ w in ball 0 1, (‖Ge f p β ε w‖ ^ 2 +
          p * ε * (ue f p β ε w ^ 2 * ‖deriv f w‖ ^ 2 / Fe f ε w ^ 2)) =
        2 * β * ∫ w in ball 0 1, ue f p β ε w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2 := by
  set q : ℂ → ℝ := fun w ↦ ‖Ge f p β ε w‖ ^ 2 +
    p * ε * (ue f p β ε w ^ 2 * ‖deriv f w‖ ^ 2 / Fe f ε w ^ 2) with hq
  set c : ℂ → ℝ := fun w ↦ ue f p β ε w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2 with hc
  have hq0 : ∀ w, 0 ≤ q w := fun w ↦ by
    have := Fe_pos f hε w
    simp only [hq]
    positivity
  have hI0 : 0 ≤ 2 * β * ∫ w in ball 0 1, c w :=
    mul_nonneg (by linarith) (setIntegral_nonneg measurableSet_ball fun w _ ↦ by
      simp only [hc]; positivity)
  set R : ℕ → ℝ := fun n ↦ 1 - 1 / (n + 2) with hRdef
  have hR : ∀ n, R n ∈ Ico (0 : ℝ) 1 := fun n ↦ by
    have h1 : (0 : ℝ) < 1 / (n + 2) := by positivity
    have h2 : (1 : ℝ) / (n + 2) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [n.cast_nonneg (α := ℝ)]
    constructor <;> simp only [hRdef] <;> linarith
  have hRm : Monotone R := fun m n h ↦ by
    have : (m : ℝ) ≤ n := by exact_mod_cast h
    simp only [hRdef]
    gcongr
  have hRt : Tendsto R atTop (𝓝 1) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp (tendsto_add_atTop_nat 1)
    have h' : Tendsto (fun n : ℕ ↦ (1 : ℝ) / (n + 2)) atTop (𝓝 0) := by
      refine h.congr fun n ↦ ?_
      simp only [Function.comp_apply]
      push_cast
      ring
    simpa [hRdef] using h'.const_sub 1
  set S : ℕ → Set ℂ := fun n ↦ ball 0 (R n) with hS
  have hSm : Monotone S := fun m n h ↦ ball_subset_ball (hRm h)
  have hSU : ⋃ n, S n = ball 0 1 := by
    refine subset_antisymm (iUnion_subset fun n ↦ ball_subset_ball (hR n).2.le) fun w hw ↦ ?_
    have hw' : ‖w‖ < 1 := by simpa using hw
    obtain ⟨n, hn⟩ := (hRt.eventually (lt_mem_nhds hw')).exists
    exact mem_iUnion.2 ⟨n, by simpa [hS] using hn⟩
  have hCint : IntegrableOn c (ball 0 1) := integrableOn_Ce hf hp hβ hε.le
  have hCt : Tendsto (fun n ↦ ∫ w in S n, c w) atTop (𝓝 (∫ w in ball 0 1, c w)) := by
    have h := tendsto_setIntegral_of_monotone (f := c) (μ := volume) (s := S)
      (fun n ↦ measurableSet_ball) hSm (by rwa [hSU])
    rwa [hSU] at h
  obtain ⟨K, hK⟩ := identity_ball (p := p) (β := β) hf hp hβ hε
  have hQt : Tendsto (fun n ↦ ∫ w in S n, q w) atTop (𝓝 (2 * β * ∫ w in ball 0 1, c w)) := by
    have h0 : Tendsto (fun n ↦ K * (1 - R n ^ 2) ^ (2 * β - 1)) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ 1 - R n ^ 2) atTop (𝓝 0) := by
        simpa using (hRt.pow 2).const_sub 1
      have h2 := h1.rpow_const (p := 2 * β - 1) (Or.inr (by linarith))
      rw [Real.zero_rpow (by linarith)] at h2
      simpa using h2.const_mul K
    have h3 : Tendsto (fun n ↦ (∫ w in S n, q w) - 2 * β * ∫ w in S n, c w) atTop (𝓝 0) :=
      squeeze_zero_norm (fun n ↦ hK (R n) (hR n)) h0
    simpa using h3.add (hCt.const_mul (2 * β))
  have hqint : ∀ n, IntegrableOn q (S n) := fun n ↦ by
    obtain ⟨hA, hB, -⟩ := continuousOn_integrands (p := p) (β := β) hf hε (hR n).2
    exact ((hA.add (continuousOn_const.mul hB)).integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hqm : AEStronglyMeasurable q (volume.restrict (ball 0 1)) := by
    rw [← hSU]
    exact (aestronglyMeasurable_iUnion_iff.2 fun n ↦ (hqint n).1)
  have hL : ∫⁻ w in ball 0 1, ENNReal.ofReal (q w) =
      ENNReal.ofReal (2 * β * ∫ w in ball 0 1, c w) := by
    set ν : Measure ℂ := volume.withDensity fun w ↦ ENNReal.ofReal (q w) with hν
    have h1 : Tendsto (fun n ↦ ν (S n)) atTop (𝓝 (ν (⋃ n, S n))) :=
      tendsto_measure_iUnion_atTop hSm
    rw [hSU] at h1
    rw [hν, withDensity_apply _ measurableSet_ball] at h1
    refine tendsto_nhds_unique h1 ?_
    refine (ENNReal.tendsto_ofReal hQt).congr fun n ↦ ?_
    rw [withDensity_apply _ measurableSet_ball,
      ofReal_integral_eq_lintegral_ofReal (hqint n) (ae_of_all _ hq0)]
  have hint : IntegrableOn q (ball 0 1) := by
    refine ⟨hqm, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ hq0), hL]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ hq0)] at hL
  exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hq0) hI0).1 hL

/-- Almost no point of the disc is a zero of `f`, unless `f = 0`. -/
theorem ae_ne_zero (hf : AnalyticOnNhd ℂ f (closedBall 0 1))
    (h0 : ¬EqOn f 0 (closedBall 0 1)) : ∀ᵐ w ∂volume.restrict (ball (0 : ℂ) 1), f w ≠ 0 := by
  have h := (hf.eqOn_zero_or_eventually_ne_zero_of_preconnected
    (convex_closedBall (0 : ℂ) 1).isPreconnected).resolve_left h0
  exact ae_restrict_of_ae_restrict_of_subset ball_subset_closedBall
    (ae_restrict_le_codiscreteWithin measurableSet_closedBall h)

/-! ### The limit `ε → 0` -/

/-- The sequence of regularization parameters. -/
noncomputable def eps (n : ℕ) : ℝ := 1 / (n + 1)

theorem eps_pos (n : ℕ) : 0 < eps n := by unfold eps; positivity

theorem eps_le_one (n : ℕ) : eps n ≤ 1 := by
  rw [eps, div_le_one (by positivity)]
  linarith [n.cast_nonneg (α := ℝ)]

theorem tendsto_Fe (f : ℂ → ℂ) (w : ℂ) :
    Tendsto (fun n ↦ Fe f (eps n) w) atTop (𝓝 (Fe f 0 w)) :=
  tendsto_one_div_add_atTop_nhds_zero_nat.const_add _

theorem Fe_zero_nonneg (f : ℂ → ℂ) (w : ℂ) : 0 ≤ Fe f 0 w := by unfold Fe; positivity

theorem Fe_zero_pos (hw : f w ≠ 0) : 0 < Fe f 0 w := by
  unfold Fe
  rw [add_zero]
  exact pow_pos (norm_pos_iff.2 hw) 2

theorem sq_rpow {a : ℝ} (ha : 0 ≤ a) (b : ℝ) : (a ^ b) ^ 2 = a ^ (2 * b) := by
  rw [← Real.rpow_mul_natCast ha, mul_comm]
  norm_num

theorem tendsto_Ge (hw : f w ≠ 0) :
    Tendsto (fun n ↦ Ge f p β (eps n) w) atTop (𝓝 (Ge f p β 0 w)) := by
  have h : ∀ a : ℝ, Tendsto (fun n ↦ Fe f (eps n) w ^ a) atTop (𝓝 (Fe f 0 w ^ a)) := fun a ↦
    (tendsto_Fe f w).rpow_const (Or.inl (Fe_zero_pos hw).ne')
  exact ((((h _).const_mul _).mul_const _).smul_const _).sub
    ((((h _).const_mul _).mul_const _).smul_const _)

theorem aemeasurable_normSq_Ge (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (p β ε : ℝ) :
    AEMeasurable (fun w ↦ ‖Ge f p β ε w‖ ^ 2) (volume.restrict (ball 0 1)) := by
  have hfm : AEMeasurable f (volume.restrict (ball 0 1)) :=
    (hf.continuousOn.mono ball_subset_closedBall).aemeasurable measurableSet_ball
  unfold Ge Fe
  fun_prop

/-- The limit of the right hand side of (E). -/
theorem tendsto_integral_Ce (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hp : 0 < p)
    (hβ : 1 / 2 < β) :
    Tendsto (fun n ↦ ∫ w in ball 0 1, ue f p β (eps n) w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2) atTop
      (𝓝 (∫ w in ball 0 1, ue f p β 0 w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2)) := by
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hf.continuousOn
  have hFM : ∀ n, ∀ w ∈ ball (0 : ℂ) 1, Fe f (eps n) w ≤ M ^ 2 + 1 := fun n w hw ↦ by
    have := hM w (ball_subset_closedBall hw)
    have := eps_le_one n
    unfold Fe
    gcongr
  refine tendsto_integral_of_dominated_convergence
    (fun w ↦ (M ^ 2 + 1) ^ p * (1 - ‖w‖ ^ 2) ^ (2 * β - 2))
    (fun n ↦ (integrableOn_Ce hf hp hβ (eps_pos n).le).1)
    ((integrableOn_one_sub_normSq_rpow (by linarith)).const_mul _) (fun n ↦ ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    have hw' : ‖w‖ < 1 := by simpa using hw
    have h1 := one_sub_normSq_pos hw'
    have h2 := (Fe_pos f (eps_pos n) w).le
    rw [Real.norm_of_nonneg (by positivity), ue_sq_div hw' h2]
    gcongr
    exact hFM n w hw
  · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
    have hw' : ‖w‖ < 1 := by simpa using hw
    rw [ue_sq_div hw' (Fe_zero_nonneg f w)]
    simp only [ue_sq_div hw' (Fe_pos f (eps_pos _) w).le]
    exact ((tendsto_Fe f w).rpow_const (Or.inr hp.le)).mul_const _

/-- By Fatou's lemma the derivative of `u` is square integrable. -/
theorem integrableOn_Ge_zero (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hp : 0 < p)
    (hβ : 1 / 2 < β) (h0 : ¬EqOn f 0 (closedBall 0 1)) :
    IntegrableOn (fun w ↦ ‖Ge f p β 0 w‖ ^ 2) (ball 0 1) := by
  refine ⟨(aemeasurable_normSq_Ge hf p β 0).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (ae_of_all _ fun w ↦ sq_nonneg _)]
  have hle : ∀ n, ∫⁻ w in ball 0 1, ENNReal.ofReal (‖Ge f p β (eps n) w‖ ^ 2) ≤
      ENNReal.ofReal (2 * β * ∫ w in ball 0 1,
        ue f p β (eps n) w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2) := fun n ↦ by
    obtain ⟨hi, heq⟩ := identity_disc (p := p) (β := β) hf hp hβ (eps_pos n)
    have hn0 : ∀ w, 0 ≤ p * eps n * (ue f p β (eps n) w ^ 2 * ‖deriv f w‖ ^ 2 /
        Fe f (eps n) w ^ 2) := fun w ↦ by
      have := eps_pos n
      positivity
    rw [← heq, ofReal_integral_eq_lintegral_ofReal hi
      (ae_of_all _ fun w ↦ add_nonneg (sq_nonneg _) (hn0 w))]
    exact lintegral_mono fun w ↦ ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (hn0 w))
  have hlim : ∀ᵐ w ∂volume.restrict (ball (0 : ℂ) 1),
      ENNReal.ofReal (‖Ge f p β 0 w‖ ^ 2) =
        liminf (fun n ↦ ENNReal.ofReal (‖Ge f p β (eps n) w‖ ^ 2)) atTop := by
    filter_upwards [ae_ne_zero hf h0] with w hw
    exact ((ENNReal.tendsto_ofReal ((tendsto_Ge hw).norm.pow 2)).liminf_eq).symm
  rw [lintegral_congr_ae hlim]
  refine lt_of_le_of_lt (lintegral_liminf_le' fun n ↦
    (aemeasurable_normSq_Ge hf p β (eps n)).ennreal_ofReal) ?_
  refine lt_of_le_of_lt (liminf_le_liminf (Eventually.of_forall hle)) ?_
  rw [(ENNReal.tendsto_ofReal ((tendsto_integral_Ce hf hp hβ).const_mul (2 * β))).liminf_eq]
  exact ENNReal.ofReal_lt_top

/-- The majorant `p |f|^{p-1} |f'| (1 - |w|²)^β`. -/
noncomputable def Hf (f : ℂ → ℂ) (p β : ℝ) (w : ℂ) : ℝ :=
  p * Fe f 0 w ^ (p / 2 - 1) * (1 - ‖w‖ ^ 2) ^ β * (‖deriv f w‖ * ‖f w‖)

theorem Hf_nonneg (hp : 0 < p) (hw : ‖w‖ < 1) : 0 ≤ Hf f p β w := by
  have := Fe_zero_nonneg f w
  have := one_sub_normSq_pos hw
  unfold Hf
  positivity

theorem integrableOn_Hf_sq (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hp : 0 < p)
    (hβ : 1 / 2 < β) (h0 : ¬EqOn f 0 (closedBall 0 1)) :
    IntegrableOn (fun w ↦ Hf f p β w ^ 2) (ball 0 1) := by
  have hfm : AEMeasurable f (volume.restrict (ball 0 1)) :=
    (hf.continuousOn.mono ball_subset_closedBall).aemeasurable measurableSet_ball
  have hHm : AEStronglyMeasurable (fun w ↦ Hf f p β w ^ 2) (volume.restrict (ball 0 1)) := by
    have : AEMeasurable (fun w ↦ Hf f p β w ^ 2) (volume.restrict (ball 0 1)) := by
      unfold Hf Fe
      fun_prop
    exact this.aestronglyMeasurable
  have hb := ((integrableOn_Ge_zero hf hp hβ h0).const_mul 2).add
    ((integrableOn_Ce (ε := 0) hf hp hβ le_rfl).const_mul (8 * β ^ 2))
  refine hb.mono' hHm ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  have hw' : ‖w‖ < 1 := by simpa using hw
  have h1 := one_sub_normSq_pos hw'
  have hF := Fe_zero_nonneg f w
  set a : ℝ := 2 * β * Fe f 0 w ^ (p / 2) * (1 - ‖w‖ ^ 2) ^ (β - 1) with ha
  have ha0 : 0 ≤ a :=
    mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg hF _)) (Real.rpow_nonneg h1.le _)
  have hHle : Hf f p β w ≤ ‖Ge f p β 0 w‖ + a := by
    have h2 : Hf f p β w = ‖Ge f p β 0 w + a • w‖ := by
      rw [Ge, ← ha, sub_add_cancel, norm_smul,
        Real.norm_of_nonneg (mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg hF _))
          (Real.rpow_nonneg h1.le _)), norm_mul, RCLike.norm_conj, Hf]
    rw [h2]
    refine (norm_add_le _ _).trans (add_le_add le_rfl ?_)
    rw [norm_smul, Real.norm_of_nonneg ha0]
    exact mul_le_of_le_one_right ha0 hw'.le
  have hH0 : 0 ≤ Hf f p β w := Hf_nonneg hp hw'
  have ha2 : a ^ 2 = 4 * β ^ 2 * (ue f p β 0 w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2) := by
    rw [ue_sq_div hw' hF, ha, mul_pow, mul_pow, sq_rpow hF, sq_rpow h1.le,
      show 2 * (p / 2) = p by ring, show 2 * (β - 1) = 2 * β - 2 by ring]
    ring
  rw [Real.norm_of_nonneg (sq_nonneg _), Pi.add_apply]
  calc Hf f p β w ^ 2 ≤ (‖Ge f p β 0 w‖ + a) ^ 2 := by gcongr
    _ ≤ 2 * ‖Ge f p β 0 w‖ ^ 2 + 2 * a ^ 2 := by
      nlinarith [sq_nonneg (‖Ge f p β 0 w‖ - a)]
    _ = _ := by rw [ha2]; ring

/-- The quantity `|f_ε|^{p-1} |f'| (1 - |w|²)^β`. -/
noncomputable def Te (f : ℂ → ℂ) (p β ε : ℝ) (w : ℂ) : ℝ :=
  Fe f ε w ^ ((p - 1) / 2) * ‖deriv f w‖ * (1 - ‖w‖ ^ 2) ^ β

theorem Te_nonneg (hε : 0 < ε) (hw : ‖w‖ < 1) : 0 ≤ Te f p β ε w := by
  have := Fe_pos f hε w
  have := one_sub_normSq_pos hw
  unfold Te
  positivity

theorem mul_Te_le {M M' : ℝ} (hp : 0 < p) (hβ : 1 / 2 < β) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hw : ‖w‖ < 1) (hfw : f w ≠ 0) (hM : ‖f w‖ ≤ M) (hM' : ‖deriv f w‖ ≤ M') :
    p * Te f p β ε w ≤ p * (M ^ 2 + 1) ^ (|p - 1| / 2) * M' + Hf f p β w := by
  have h1 := one_sub_normSq_pos hw
  have hFε := Fe_pos f hε w
  have hFw := Fe_zero_pos hfw
  have hM'0 : 0 ≤ M' := (norm_nonneg _).trans hM'
  have hH0 : 0 ≤ Hf f p β w := Hf_nonneg hp hw
  have hK0 : 0 ≤ p * (M ^ 2 + 1) ^ (|p - 1| / 2) * M' :=
    mul_nonneg (mul_nonneg hp.le (Real.rpow_nonneg (by positivity) _)) hM'0
  rcases le_or_gt 1 p with hp1 | hp1
  · have : p * Te f p β ε w ≤ p * (M ^ 2 + 1) ^ (|p - 1| / 2) * M' := by
      have h2 : Fe f ε w ^ ((p - 1) / 2) ≤ (M ^ 2 + 1) ^ (|p - 1| / 2) := by
        rw [abs_of_nonneg (by linarith : 0 ≤ p - 1)]
        refine Real.rpow_le_rpow hFε.le ?_ (by linarith)
        unfold Fe
        gcongr
      have h3 : (1 - ‖w‖ ^ 2) ^ β ≤ 1 :=
        Real.rpow_le_one h1.le (by nlinarith [norm_nonneg w]) (by linarith)
      calc p * Te f p β ε w ≤ p * ((M ^ 2 + 1) ^ (|p - 1| / 2) * M' * 1) := by
            unfold Te
            gcongr
        _ = _ := by ring
    linarith
  · have h2 : Fe f ε w ^ ((p - 1) / 2) ≤ Fe f 0 w ^ ((p - 1) / 2) :=
      Real.rpow_le_rpow_of_nonpos hFw (by unfold Fe; linarith) (by linarith)
    have h3 : Hf f p β w =
        p * (Fe f 0 w ^ ((p - 1) / 2) * ‖deriv f w‖ * (1 - ‖w‖ ^ 2) ^ β) := by
      have hroot : ‖f w‖ = Fe f 0 w ^ (1 / 2 : ℝ) := by
        rw [Fe, add_zero, ← Real.sqrt_eq_rpow, Real.sqrt_sq (norm_nonneg _)]
      rw [Hf, hroot, show (p - 1) / 2 = (p / 2 - 1) + 1 / 2 by ring, Real.rpow_add hFw]
      ring
    have : p * Te f p β ε w ≤ Hf f p β w := by
      rw [h3]
      unfold Te
      gcongr
    linarith

theorem norm_Ge_le {M : ℝ} (hp : 0 < p) (hβ : 1 / 2 < β) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hw : ‖w‖ < 1) (hM : ‖f w‖ ≤ M) :
    ‖Ge f p β ε w‖ ≤ p * Te f p β ε w +
      2 * β * (M ^ 2 + 1) ^ (p / 2) * (1 - ‖w‖ ^ 2) ^ (β - 1) := by
  have h1 := one_sub_normSq_pos hw
  have hF := Fe_pos f hε w
  have hβ0 : 0 ≤ 2 * β := by linarith
  have h2 : p * Fe f ε w ^ (p / 2 - 1) * (1 - ‖w‖ ^ 2) ^ β * (‖deriv f w‖ * ‖f w‖) ≤
      p * Te f p β ε w := by
    have h3 : ‖f w‖ ≤ Fe f ε w ^ (1 / 2 : ℝ) := by
      rw [← Real.sqrt_eq_rpow]
      exact Real.le_sqrt_of_sq_le (by unfold Fe; linarith)
    calc _ ≤ p * Fe f ε w ^ (p / 2 - 1) * (1 - ‖w‖ ^ 2) ^ β *
          (‖deriv f w‖ * Fe f ε w ^ (1 / 2 : ℝ)) := by gcongr
      _ = p * Te f p β ε w := by
        rw [Te, show (p - 1) / 2 = (p / 2 - 1) + 1 / 2 by ring, Real.rpow_add hF]
        ring
  have h4 : 2 * β * Fe f ε w ^ (p / 2) * (1 - ‖w‖ ^ 2) ^ (β - 1) * ‖w‖ ≤
      2 * β * (M ^ 2 + 1) ^ (p / 2) * (1 - ‖w‖ ^ 2) ^ (β - 1) := by
    calc _ ≤ 2 * β * (M ^ 2 + 1) ^ (p / 2) * (1 - ‖w‖ ^ 2) ^ (β - 1) * 1 := by
          gcongr
          unfold Fe
          gcongr
      _ = _ := mul_one _
  refine (norm_sub_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (mul_nonneg (mul_nonneg hp.le
      (Real.rpow_nonneg hF.le _)) (Real.rpow_nonneg h1.le _)),
    Real.norm_of_nonneg (mul_nonneg (mul_nonneg hβ0 (Real.rpow_nonneg hF.le _))
      (Real.rpow_nonneg h1.le _)), norm_mul, RCLike.norm_conj]
  exact add_le_add h2 h4

/-- The error term of (E) in terms of `Te`. -/
theorem error_term_eq (hε : 0 < ε) :
    p * ε * (ue f p β ε w ^ 2 * ‖deriv f w‖ ^ 2 / Fe f ε w ^ 2) =
      ε / Fe f ε w * (p * Te f p β ε w ^ 2) := by
  have hF := Fe_pos f hε w
  have : ue f p β ε w ^ 2 / Fe f ε w ^ 2 * ‖deriv f w‖ ^ 2 = Te f p β ε w ^ 2 / Fe f ε w := by
    simp only [ue, Te, mul_pow, sq_rpow hF.le, show 2 * (p / 2) = p by ring,
      show 2 * ((p - 1) / 2) = p - 1 by ring, Real.rpow_sub_one hF.ne']
    field_simp
  rw [mul_div_right_comm, this]
  ring

/-- The identity of Lemma 4 for the Lebesgue measure of the disc, when `f ≠ 0`. -/
theorem identity_limit (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hp : 0 < p)
    (hβ : 1 / 2 < β) (h0 : ¬EqOn f 0 (closedBall 0 1)) :
    IntegrableOn (fun w ↦ ‖Ge f p β 0 w‖ ^ 2) (ball 0 1) ∧
      ∫ w in ball 0 1, ‖Ge f p β 0 w‖ ^ 2 =
        2 * β * ∫ w in ball 0 1, ue f p β 0 w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2 := by
  refine ⟨integrableOn_Ge_zero hf hp hβ h0, ?_⟩
  obtain ⟨M, hM⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hf.continuousOn
  obtain ⟨M', hM'⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn
    hf.deriv.continuousOn
  set K : ℝ := p * (M ^ 2 + 1) ^ (|p - 1| / 2) * M'
  set L : ℝ := 2 * β * (M ^ 2 + 1) ^ (p / 2)
  have hbound : IntegrableOn (fun w ↦ (1 + 1 / p) * (3 * (K ^ 2 + Hf f p β w ^ 2 +
      L ^ 2 * (1 - ‖w‖ ^ 2) ^ (2 * β - 2)))) (ball 0 1) := by
    have hconst : IntegrableOn (fun _ : ℂ ↦ K ^ 2) (ball 0 1) :=
      integrableOn_const measure_ball_lt_top.ne
    exact (((hconst.add (integrableOn_Hf_sq hf hp hβ h0)).add
      ((integrableOn_one_sub_normSq_rpow (by linarith)).const_mul _)).const_mul 3).const_mul _
  have key : ∀ᵐ w ∂volume.restrict (ball (0 : ℂ) 1),
      (∀ n, ‖‖Ge f p β (eps n) w‖ ^ 2 + p * eps n * (ue f p β (eps n) w ^ 2 *
        ‖deriv f w‖ ^ 2 / Fe f (eps n) w ^ 2)‖ ≤ (1 + 1 / p) * (3 * (K ^ 2 +
          Hf f p β w ^ 2 + L ^ 2 * (1 - ‖w‖ ^ 2) ^ (2 * β - 2)))) ∧
      Tendsto (fun n ↦ ‖Ge f p β (eps n) w‖ ^ 2 + p * eps n * (ue f p β (eps n) w ^ 2 *
        ‖deriv f w‖ ^ 2 / Fe f (eps n) w ^ 2)) atTop (𝓝 (‖Ge f p β 0 w‖ ^ 2)) := by
    filter_upwards [ae_ne_zero hf h0, ae_restrict_mem measurableSet_ball] with w hw hw1
    have hw' : ‖w‖ < 1 := by simpa using hw1
    have h1 := one_sub_normSq_pos hw'
    have hMw := hM w (ball_subset_closedBall hw1)
    have hM'w := hM' w (ball_subset_closedBall hw1)
    refine ⟨fun n ↦ ?_, ?_⟩
    · have hF := Fe_pos f (eps_pos n) w
      have hT0 : 0 ≤ Te f p β (eps n) w := Te_nonneg (eps_pos n) hw'
      have hpT : p * Te f p β (eps n) w ≤ K + Hf f p β w :=
        mul_Te_le hp hβ (eps_pos n) (eps_le_one n) hw' hw hMw hM'w
      have hG : ‖Ge f p β (eps n) w‖ ≤ p * Te f p β (eps n) w +
          L * (1 - ‖w‖ ^ 2) ^ (β - 1) :=
        norm_Ge_le hp hβ (eps_pos n) (eps_le_one n) hw' hMw
      have hL0 : 0 ≤ L * (1 - ‖w‖ ^ 2) ^ (β - 1) :=
        mul_nonneg (mul_nonneg (by linarith) (Real.rpow_nonneg (by positivity) _))
          (Real.rpow_nonneg h1.le _)
      set Φ := K + Hf f p β w + L * (1 - ‖w‖ ^ 2) ^ (β - 1) with hΦ
      have hBle : eps n / Fe f (eps n) w * (p * Te f p β (eps n) w ^ 2) ≤ Φ ^ 2 / p := by
        have h2 : eps n / Fe f (eps n) w ≤ 1 := by
          rw [div_le_one hF]
          unfold Fe
          linarith [sq_nonneg ‖f w‖]
        have h3 : p * Te f p β (eps n) w ≤ Φ := hpT.trans (le_add_of_nonneg_right hL0)
        refine (mul_le_of_le_one_left (mul_nonneg hp.le (sq_nonneg _)) h2).trans ?_
        rw [le_div_iff₀ hp]
        calc p * Te f p β (eps n) w ^ 2 * p = (p * Te f p β (eps n) w) ^ 2 := by ring
          _ ≤ Φ ^ 2 := by gcongr
      have hB0 : 0 ≤ eps n / Fe f (eps n) w * (p * Te f p β (eps n) w ^ 2) :=
        mul_nonneg (div_nonneg (eps_pos n).le hF.le) (mul_nonneg hp.le (sq_nonneg _))
      have hΦ3 : Φ ^ 2 ≤ 3 * (K ^ 2 + Hf f p β w ^ 2 +
          L ^ 2 * (1 - ‖w‖ ^ 2) ^ (2 * β - 2)) := by
        rw [show 2 * β - 2 = 2 * (β - 1) by ring, ← sq_rpow h1.le, ← mul_pow, hΦ]
        nlinarith [sq_nonneg (K - Hf f p β w),
          sq_nonneg (K - L * (1 - ‖w‖ ^ 2) ^ (β - 1)),
          sq_nonneg (Hf f p β w - L * (1 - ‖w‖ ^ 2) ^ (β - 1))]
      rw [error_term_eq (eps_pos n), Real.norm_of_nonneg (add_nonneg (sq_nonneg _) hB0)]
      have hGΦ : ‖Ge f p β (eps n) w‖ ≤ Φ := hG.trans (add_le_add hpT le_rfl)
      calc _ ≤ Φ ^ 2 + Φ ^ 2 / p := add_le_add (by gcongr) hBle
        _ = (1 + 1 / p) * Φ ^ 2 := by ring
        _ ≤ _ := by gcongr
    · have h2 : Tendsto (fun n ↦ eps n / Fe f (eps n) w) atTop (𝓝 (0 / Fe f 0 w)) :=
        tendsto_one_div_add_atTop_nhds_zero_nat.div (tendsto_Fe f w) (Fe_zero_pos hw).ne'
      have h3 : Tendsto (fun n ↦ Te f p β (eps n) w) atTop
          (𝓝 (Fe f 0 w ^ ((p - 1) / 2) * ‖deriv f w‖ * (1 - ‖w‖ ^ 2) ^ β)) :=
        (((tendsto_Fe f w).rpow_const (Or.inl (Fe_zero_pos hw).ne')).mul_const _).mul_const _
      have h4 := ((tendsto_Ge (p := p) (β := β) hw).norm.pow 2).add
        (h2.mul ((h3.pow 2).const_mul p))
      rw [zero_div, zero_mul, add_zero] at h4
      exact h4.congr fun n ↦ by rw [error_term_eq (eps_pos n)]
  have hlim := tendsto_integral_of_dominated_convergence _
    (fun n ↦ (identity_disc (p := p) (β := β) hf hp hβ (eps_pos n)).1.1) hbound
    (fun n ↦ key.mono fun w hw ↦ hw.1 n) (key.mono fun w hw ↦ hw.2)
  refine tendsto_nhds_unique hlim ?_
  exact ((tendsto_integral_Ce hf hp hβ).const_mul (2 * β)).congr fun n ↦
    (identity_disc (p := p) (β := β) hf hp hβ (eps_pos n)).2.symm

/-- The identity of Lemma 4 for the Lebesgue measure of the disc. -/
theorem identity (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) (hp : 0 < p) (hβ : 1 / 2 < β) :
    IntegrableOn (fun w ↦ ‖fderiv ℝ (ue f p β 0) w‖ ^ 2) (ball 0 1) ∧
      IntegrableOn (fun w ↦ ue f p β 0 w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2) (ball 0 1) ∧
      ∫ w in ball 0 1, ‖fderiv ℝ (ue f p β 0) w‖ ^ 2 =
        2 * β * ∫ w in ball 0 1, ue f p β 0 w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2 := by
  have hC := integrableOn_Ce (ε := 0) hf hp hβ le_rfl
  by_cases h0 : EqOn f 0 (closedBall 0 1)
  · have hu : ∀ w ∈ ball (0 : ℂ) 1, ue f p β 0 w = 0 := fun w hw ↦ by
      rw [ue_zero]
      simp [h0 (ball_subset_closedBall hw), Real.zero_rpow hp.ne']
    have hd : EqOn (fun w ↦ ‖fderiv ℝ (ue f p β 0) w‖ ^ 2) 0 (ball 0 1) := fun w hw ↦ by
      have h : ue f p β 0 =ᶠ[𝓝 w] fun _ ↦ (0 : ℝ) := by
        filter_upwards [isOpen_ball.mem_nhds hw] with z hz using hu z hz
      simp [h.fderiv_eq]
    have hc : EqOn (fun w ↦ ue f p β 0 w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2) 0 (ball 0 1) :=
      fun w hw ↦ by simp [hu w hw]
    refine ⟨(integrableOn_congr_fun hd measurableSet_ball).2 integrableOn_zero, hC, ?_⟩
    rw [setIntegral_congr_fun measurableSet_ball hd,
      setIntegral_congr_fun measurableSet_ball hc]
    simp
  · obtain ⟨hi, heq⟩ := identity_limit (p := p) (β := β) hf hp hβ h0
    have hae : (fun w ↦ ‖fderiv ℝ (ue f p β 0) w‖ ^ 2) =ᵐ[volume.restrict (ball 0 1)]
        fun w ↦ ‖Ge f p β 0 w‖ ^ 2 := by
      filter_upwards [ae_ne_zero hf h0, ae_restrict_mem measurableSet_ball] with w hw hw1
      have hF : 0 < Fe f 0 w := by
        unfold Fe
        rw [add_zero]
        exact pow_pos (norm_pos_iff.2 hw) 2
      rw [norm_fderiv_ue (hf w (ball_subset_closedBall hw1)).differentiableAt
        (by simpa using hw1) hF]
    exact ⟨hi.congr hae.symm, hC, (integral_congr_ae hae).trans heq⟩

/-- Integrals for the invariant measure in terms of the Lebesgue measure. -/
theorem integral_moebiusMeasure (g : ℂ → ℝ) :
    ∫ w, g w ∂moebiusMeasure =
      ∫ w in ball 0 1, (Real.pi * (1 - ‖w‖ ^ 2) ^ 2)⁻¹ * g w := by
  rw [moebiusMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun w ↦ ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

theorem integrable_moebiusMeasure_iff (g : ℂ → ℝ) :
    Integrable g moebiusMeasure ↔
      IntegrableOn (fun w ↦ (Real.pi * (1 - ‖w‖ ^ 2) ^ 2)⁻¹ * g w) (ball 0 1) := by
  rw [moebiusMeasure, integrable_withDensity_iff_integrable_smul' (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), IntegrableOn]
  refine integrable_congr (ae_of_all _ fun w ↦ ?_)
  simp only [smul_eq_mul]
  rw [ENNReal.toReal_ofReal (by positivity)]

end Carlen

/-- **Lemma 4**. -/
theorem integral_hypGradNorm_sq {p β : ℝ} (hp : 0 < p) (hβ : 1 / 2 < β) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    Integrable (fun w ↦ hypGradNorm (fun z ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ β) w ^ 2)
        moebiusMeasure ∧
      Integrable (fun w ↦ (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ β) ^ 2) moebiusMeasure ∧
      ∫ w, hypGradNorm (fun z ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ β) w ^ 2 ∂moebiusMeasure =
        β / 2 * ∫ w, (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ β) ^ 2 ∂moebiusMeasure := by
  obtain ⟨hD, hC, heq⟩ := Carlen.identity (p := p) (β := β) hf hp hβ
  have hu := Carlen.ue_zero f p β
  have hπ := Real.pi_pos.ne'
  have h1 : EqOn (fun w : ℂ ↦ (Real.pi * (1 - ‖w‖ ^ 2) ^ 2)⁻¹ *
      hypGradNorm (fun z ↦ ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ β) w ^ 2)
      (fun w ↦ (4 * Real.pi)⁻¹ * ‖fderiv ℝ (Carlen.ue f p β 0) w‖ ^ 2) (ball 0 1) := by
    intro w hw
    have h := (Carlen.one_sub_normSq_pos (by simpa using hw : ‖w‖ < 1)).ne'
    simp only [hypGradNorm, hu]
    field_simp
    ring
  have h2 : EqOn (fun w : ℂ ↦ (Real.pi * (1 - ‖w‖ ^ 2) ^ 2)⁻¹ *
      (‖f w‖ ^ p * (1 - ‖w‖ ^ 2) ^ β) ^ 2)
      (fun w ↦ Real.pi⁻¹ * (Carlen.ue f p β 0 w ^ 2 / (1 - ‖w‖ ^ 2) ^ 2)) (ball 0 1) := by
    intro w _
    simp only [hu, mul_inv]
    ring
  rw [Carlen.integrable_moebiusMeasure_iff, Carlen.integrable_moebiusMeasure_iff,
    Carlen.integral_moebiusMeasure, Carlen.integral_moebiusMeasure,
    setIntegral_congr_fun measurableSet_ball h1, setIntegral_congr_fun measurableSet_ball h2,
    integrableOn_congr_fun h1 measurableSet_ball, integrableOn_congr_fun h2 measurableSet_ball,
    integral_const_mul, integral_const_mul, heq]
  refine ⟨hD.const_mul _, hC.const_mul _, ?_⟩
  field_simp
  ring

end ContractiveBergman
