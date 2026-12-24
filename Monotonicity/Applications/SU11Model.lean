/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Main
public import Monotonicity.Isoperimetric.Hyperbolic
public import Monotonicity.Applications.Exponential
public import TauCeti.Analysis.Complex.UpperHalfPlane.DiscCoordinate
public import AnalysisToolkit.Disc.Area
import AnalysisToolkit.Complex.LocalEstimates
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Conformal
import TauCeti.Geometry.Manifold.Riemannian.Hessian.Isometry

/-!
# The weighted Bergman spaces on the hyperbolic plane

The automorphisms of the disc, and Theorem 1.2 on the hyperbolic plane for the function
`log (|f(z)| (1 - |z|²)^(α/p))`.

The hyperbolic measure of the disc is the area of the upper half-plane divided by `4π`, so the
crossing property is proved on the upper half-plane, where the isoperimetric inequality is known,
and moved to the disc. Away from the zeros of `f` the Laplacian of the function is the constant
`-α/p`, and its superlevel sets are compact because a normalized function is small near the boundary
(a mean value estimate on a pseudohyperbolic disc). As in the paper the measure is `π⁻¹ (1 - |z|²)⁻²
dx dy`, but the curvature used in the proof is `-1`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Metric InnerProductSpace Laplacian Bundle
  TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold ComplexConjugate UpperHalfPlane InnerProductSpace

namespace Monotonicity

variable {α p : ℝ} {f : ℂ → ℂ}

/-- The function `u = log (|f(z)| (1 - |z|²)^(α/p))`. -/
noncomputable def discLog (α p : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.log ‖f z‖ + α / p * Real.log (1 - ‖z‖ ^ 2)

/-! ### The automorphisms of the disc -/

/-- The measure of the disc is `π⁻¹` times the hyperbolic area. -/
theorem discMeasure_eq_smul_hyperbolicArea :
    discMeasure = ENNReal.ofReal Real.pi⁻¹ • AnalysisToolkit.hyperbolicArea := by
  rw [discMeasure, AnalysisToolkit.hyperbolicArea, ← withDensity_smul' _ _ ENNReal.ofReal_ne_top]
  congr 1
  funext z
  rw [Pi.smul_apply, smul_eq_mul, ← ENNReal.ofReal_mul (inv_nonneg.2 Real.pi_pos.le), mul_inv,
    inv_pow]

/-- The hyperbolic plane has infinite area. -/
theorem discMeasure_univ : discMeasure univ = ⊤ := by
  have h : AnalysisToolkit.hyperbolicArea univ = ⊤ := by
    refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
    set s : ℝ := (r + 1) / (r + 2) with hs
    have : (0 : ℝ) ≤ r := r.coe_nonneg
    have hs0 : 0 ≤ s := by positivity
    have hs1 : s < 1 := by rw [hs, div_lt_one (by positivity)]; linarith
    refine le_trans ?_ (measure_mono (subset_univ
      {w ∈ ball (0 : ℂ) 1 | pseudoHyperbolicExpr w 0 < s}))
    rw [AnalysisToolkit.hyperbolicArea_setOf_pseudoHyperbolicExpr_lt (by simp) hs0 hs1,
      ← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h1 : s ^ 2 / (1 - s ^ 2) = (r + 1) ^ 2 / (2 * r + 3) := by
      have : (r : ℝ) + 2 ≠ 0 := by positivity
      have h2 : 1 - s ^ 2 = (2 * r + 3) / (r + 2) ^ 2 := by
        rw [hs]; field_simp; ring
      rw [h2, hs]
      field_simp
    have h3 : (r : ℝ) / 2 ≤ (r + 1) ^ 2 / (2 * r + 3) := by
      rw [div_le_div_iff₀ two_pos (by positivity)]
      nlinarith
    rw [h1]
    nlinarith [Real.two_le_pi, div_nonneg (sq_nonneg ((r : ℝ) + 1))
      (by positivity : (0 : ℝ) ≤ 2 * r + 3)]
  rw [discMeasure_eq_smul_hyperbolicArea, smul_apply, h, smul_eq_mul,
    ENNReal.mul_top (ENNReal.ofReal_pos.2 (inv_pos.2 Real.pi_pos)).ne']

/-- The automorphism `z ↦ (a - z) / (1 - conj a z)` of the disc preserves the hyperbolic measure. -/
theorem measurePreserving_discInvolution {a : ℂ} (ha : ‖a‖ < 1) :
    MeasurePreserving (fun z : ℂ ↦ (a - z) / (1 - starRingEnd ℂ a * z)) discMeasure
      discMeasure := by
  have h := (AnalysisToolkit.measurePreserving_discInvolution ha).smul_measure
    (ENNReal.ofReal Real.pi⁻¹)
  rwa [← discMeasure_eq_smul_hyperbolicArea] at h

/-- The density of `z ↦ f(φ(z)) discState a z` is the density of `f` at `φ(z)`, for the
automorphism `φ(z) = (a - z) / (1 - conj a z)`. -/
theorem discDensity_comp_mul_discState (hp : 0 < p) {a z : ℂ} (ha : ‖a‖ < 1) (hz : ‖z‖ < 1) :
    discDensity α p (fun z ↦ f ((a - z) / (1 - starRingEnd ℂ a * z)) * discState α p a z) z =
      discDensity α p f ((a - z) / (1 - starRingEnd ℂ a * z)) := by
  have hne := one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz.le ha
  have hD : 0 < ‖1 - conj a * z‖ := norm_pos_iff.2 hne
  have hA := one_sub_sq_norm_pos_of_norm_lt_one ha
  have hZ := one_sub_sq_norm_pos_of_norm_lt_one hz
  have hφ : 1 - ‖(a - z) / (1 - conj a * z)‖ ^ 2 =
      (1 - ‖a‖ ^ 2) * (1 - ‖z‖ ^ 2) / ‖1 - conj a * z‖ ^ 2 :=
    AnalysisToolkit.one_sub_norm_sq_discInvolution hne
  have hs : ‖discState α p a z‖ ^ p = (1 - ‖a‖ ^ 2) ^ α / (‖1 - conj a * z‖ ^ 2) ^ α := by
    rw [discState, norm_div, Complex.norm_cpow_real, Complex.norm_of_nonneg
      (Real.rpow_nonneg hA.le _), Real.div_rpow (Real.rpow_nonneg hA.le _)
      (Real.rpow_nonneg hD.le _), ← Real.rpow_mul hA.le, ← Real.rpow_mul hD.le,
      div_mul_cancel₀ _ hp.ne', div_mul_cancel₀ _ hp.ne', ← Real.rpow_natCast_mul hD.le]
    norm_num
  rw [discDensity, discDensity, hφ, norm_mul, Real.mul_rpow (norm_nonneg _) (norm_nonneg _), hs,
    Real.div_rpow (mul_nonneg hA.le hZ.le) (sq_nonneg _), Real.mul_rpow hA.le hZ.le]
  ring

/-! ### Decay at the boundary -/

/-- The coherent states are holomorphic in the disc. -/
theorem differentiableOn_discState (α p : ℝ) {a : ℂ} (ha : ‖a‖ < 1) :
    DifferentiableOn ℂ (discState α p a) (ball 0 1) := by
  intro z hz
  have hz' := mem_ball_zero_iff.1 hz
  have h1 : 1 - conj a * z ∈ Complex.slitPlane := by
    refine Or.inl ?_
    rw [Complex.sub_re, Complex.one_re, sub_pos]
    refine (Complex.re_le_norm _).trans_lt ?_
    rw [norm_mul, Complex.norm_conj]
    exact (mul_le_of_le_one_right (norm_nonneg a) hz'.le).trans_lt ha
  have h2 : DifferentiableAt ℂ (fun z ↦ (1 - conj a * z) ^ ((2 * α / p : ℝ) : ℂ)) z :=
    DifferentiableAt.cpow (by fun_prop) (differentiableAt_const _) h1
  refine ((differentiableAt_const _).div h2 ?_).differentiableWithinAt
  exact Complex.cpow_ne_zero_iff.2
    (Or.inl (one_sub_conj_mul_ne_zero_of_norm_le_one_of_norm_lt_one hz'.le ha))

/-- The density of a holomorphic function is continuous in the disc. -/
theorem continuousOn_discDensity (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    ContinuousOn (discDensity α p f) (ball 0 1) := by
  refine (hf.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr hp.le).mul
    (ContinuousOn.rpow_const (by fun_prop) fun z hz ↦ Or.inl ?_)
  exact (one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 hz)).ne'

/-- The density is nonnegative in the disc. -/
theorem discDensity_nonneg_of_norm_lt {z : ℂ} (hz : ‖z‖ < 1) : 0 ≤ discDensity α p f z :=
  mul_nonneg (Real.rpow_nonneg (norm_nonneg _) _)
    (Real.rpow_nonneg (one_sub_sq_norm_pos_of_norm_lt_one hz).le _)

/-- The hyperbolic measure is carried by the disc. -/
theorem ae_norm_lt_one_discMeasure : ∀ᵐ z ∂discMeasure, ‖z‖ < 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le
    ((ae_restrict_mem measurableSet_ball).mono fun _ h ↦ mem_ball_zero_iff.1 h)

/-- The value at `a` of the density is bounded by an integral over the pseudohyperbolic disc of
radius `1 / 2` around `a`. -/
private lemma ofReal_discDensity_le (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) {a : ℂ}
    (ha : ‖a‖ < 1) :
    ENNReal.ofReal (discDensity α p f a * min 1 ((3 / 4) ^ α) / 4) ≤
      ∫⁻ w in AnalysisToolkit.discInvolution a '' ball 0 (1 / 2),
        ENNReal.ofReal (discDensity α p f w) ∂discMeasure := by
  set φ : ℂ → ℂ := fun z ↦ (a - z) / (1 - starRingEnd ℂ a * z) with hφ
  have hφe : AnalysisToolkit.discInvolution a = φ := rfl
  rw [hφe]
  set g : ℂ → ℂ := fun z ↦ f (φ z) * discState α p a z with hg
  set c : ℝ := min 1 ((3 / 4) ^ α)
  have hc0 : 0 < c := lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _)
  have hgd : DifferentiableOn ℂ g (ball 0 1) := by
    refine DifferentiableOn.mul ?_ (differentiableOn_discState α p ha)
    refine hf.comp ?_ ?_
    · exact hφe ▸ AnalysisToolkit.differentiableOn_discInvolution ha
    · exact hφe ▸ AnalysisToolkit.mapsTo_discInvolution ha
  have hsub : ball (0 : ℂ) (1 / 2) ⊆ ball 0 1 := ball_subset_ball (by norm_num)
  have h1 := AnalysisToolkit.ofReal_pi_mul_sq_mul_norm_rpow_le_setLIntegral_ball
    (a := 0) (r := 1 / 2) (by norm_num) (hgd.mono hsub) hp.le
  have h0 : ‖g 0‖ ^ p = discDensity α p f a := by
    have h := discDensity_comp_mul_discState (α := α) (p := p) (f := f) hp ha
      (z := 0) (by simp)
    simpa [discDensity, hg, hφ] using h
  rw [h0] at h1
  -- compare with the density on the small disc
  have h2 : ∫⁻ w in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (‖g w‖ ^ p) ≤
      ENNReal.ofReal (Real.pi / c) *
        ∫⁻ w in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (discDensity α p f (φ w)) ∂discMeasure := by
    have hm : Measurable fun w : ℂ ↦ ENNReal.ofReal (Real.pi * (1 - ‖w‖ ^ 2) ^ 2)⁻¹ := by
      fun_prop
    rw [discMeasure, restrict_withDensity measurableSet_ball,
      Measure.restrict_restrict measurableSet_ball, inter_eq_left.2 hsub,
      lintegral_withDensity_eq_lintegral_mul_non_measurable _ hm
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top),
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine setLIntegral_mono' measurableSet_ball fun w hw ↦ ?_
    have hwh : ‖w‖ < 1 / 2 := mem_ball_zero_iff.1 hw
    have hw1 : ‖w‖ < 1 := hwh.trans (by norm_num)
    have hZ := one_sub_sq_norm_pos_of_norm_lt_one hw1
    have hZ1 : 1 - ‖w‖ ^ 2 ≤ 1 := sub_le_self _ (sq_nonneg _)
    have hZ34 : 3 / 4 ≤ 1 - ‖w‖ ^ 2 := by
      nlinarith [norm_nonneg w]
    have hcZ : c ≤ (1 - ‖w‖ ^ 2) ^ α := by
      rcases le_total 0 α with h | h
      · exact (min_le_right _ _).trans (Real.rpow_le_rpow (by norm_num) hZ34 h)
      · exact (min_le_left _ _).trans (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hZ hZ1 h)
    have hd : discDensity α p f (φ w) = ‖g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α :=
      (discDensity_comp_mul_discState hp ha hw1).symm
    rw [Pi.mul_apply, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity [Real.pi_pos]), hd]
    refine ENNReal.ofReal_le_ofReal ?_
    have hgp : 0 ≤ ‖g w‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
    have hkey : c * (1 - ‖w‖ ^ 2) ^ 2 ≤ (1 - ‖w‖ ^ 2) ^ α :=
      (mul_le_of_le_one_right hc0.le (pow_le_one₀ hZ.le hZ1)).trans hcZ
    have he : Real.pi / c * ((Real.pi * (1 - ‖w‖ ^ 2) ^ 2)⁻¹ *
        (‖g w‖ ^ p * (1 - ‖w‖ ^ 2) ^ α)) =
        ‖g w‖ ^ p * ((1 - ‖w‖ ^ 2) ^ α / (c * (1 - ‖w‖ ^ 2) ^ 2)) := by
      have := Real.pi_ne_zero
      field_simp
    rw [he]
    exact le_mul_of_one_le_right hgp ((one_le_div (mul_pos hc0 (pow_pos hZ 2))).2 hkey)
  -- change variables
  have h3 : ∫⁻ w in ball (0 : ℂ) (1 / 2), ENNReal.ofReal (discDensity α p f (φ w)) ∂discMeasure =
      ∫⁻ w in φ '' ball 0 (1 / 2), ENNReal.ofReal (discDensity α p f w) ∂discMeasure := by
    have hmp : MeasurePreserving φ discMeasure discMeasure := measurePreserving_discInvolution ha
    have hinv : LeftInvOn φ φ (ball 0 1) := fun z hz ↦ by
      rw [← hφe]
      exact AnalysisToolkit.discInvolution_discInvolution ha (mem_ball_zero_iff.1 hz).le
    have himg : MeasurableSet (φ '' ball 0 (1 / 2)) := by
      refine measurableSet_ball.image_of_continuousOn_injOn ?_ (hinv.injOn.mono hsub)
      exact hφe ▸ (AnalysisToolkit.differentiableOn_discInvolution ha).continuousOn.mono hsub
    have hae : ∀ᵐ w ∂discMeasure, (φ '' ball 0 (1 / 2)).indicator
        (fun w ↦ ENNReal.ofReal (discDensity α p f w)) (φ w) =
        (ball (0 : ℂ) (1 / 2)).indicator
          (fun w ↦ ENNReal.ofReal (discDensity α p f (φ w))) w := by
      filter_upwards [ae_norm_lt_one_discMeasure] with w hw
      have hiff : φ w ∈ φ '' ball 0 (1 / 2) ↔ w ∈ ball (0 : ℂ) (1 / 2) :=
        hinv.injOn.mem_image_iff hsub (mem_ball_zero_iff.2 hw)
      by_cases h : w ∈ ball (0 : ℂ) (1 / 2)
      · rw [indicator_of_mem h, indicator_of_mem (hiff.2 h)]
      · rw [indicator_of_notMem h, indicator_of_notMem (mt hiff.1 h)]
    have hF : AEMeasurable ((φ '' ball 0 (1 / 2)).indicator
        fun w ↦ ENNReal.ofReal (discDensity α p f w)) discMeasure :=
      (((continuousOn_discDensity hp hf).aemeasurable measurableSet_ball).mono_ac
        (withDensity_absolutelyContinuous _ _)).ennreal_ofReal.indicator himg
    rw [← lintegral_indicator measurableSet_ball, ← lintegral_indicator himg,
      ← lintegral_congr_ae hae]
    exact (lintegral_map' (hmp.map_eq.symm ▸ hF) hmp.measurable.aemeasurable).symm.trans
      (by rw [hmp.map_eq])
  have h4 := h1.trans (h2.trans_eq (by rw [h3]))
  have hpc : 0 < Real.pi / c := div_pos Real.pi_pos hc0
  have h5 : Real.pi * (1 / 2) ^ 2 * discDensity α p f a =
      Real.pi / c * (discDensity α p f a * c / 4) := by
    field_simp
    ring
  rw [h5, ENNReal.ofReal_mul hpc.le] at h4
  exact (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.2 hpc).ne' ENNReal.ofReal_ne_top).1 h4

/-- The functions of the Bergman space, with the weight, are small near the boundary of the disc. -/
theorem isCompact_setOf_le_discDensity (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1))
    (hint : Integrable (discDensity α p f) discMeasure) {ε : ℝ} (hε : 0 < ε) :
    IsCompact {z ∈ Metric.ball (0 : ℂ) 1 | ε ≤ discDensity α p f z} := by
  set d := discDensity α p f with hd
  set c : ℝ := min 1 ((3 / 4) ^ α) with hc
  have hc0 : 0 < c := lt_min one_pos (Real.rpow_pos_of_pos (by norm_num) _)
  set ν : Measure ℂ := discMeasure.withDensity fun w ↦ ENNReal.ofReal (d w)
  have : IsFiniteMeasure ν := isFiniteMeasure_withDensity_ofReal hint.2
  set T : ℕ → Set ℂ := fun n ↦ ball 0 1 ∩ {w | 1 - ‖w‖ ^ 2 < 1 / (n + 1)}
  have hTm (n : ℕ) : MeasurableSet (T n) :=
    measurableSet_ball.inter (measurableSet_lt (by fun_prop) measurable_const)
  have hTa : Antitone T := fun m n hmn w hw ↦ by
    refine ⟨hw.1, lt_of_lt_of_le (mem_ofPred_eq ▸ hw.2) ?_⟩
    gcongr
  have hTi : ⋂ n, T n = ∅ := by
    refine eq_empty_of_forall_notMem fun w hw ↦ ?_
    rw [mem_iInter] at hw
    have hw1 := one_sub_sq_norm_pos_of_norm_lt_one (mem_ball_zero_iff.1 (hw 0).1)
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hw1
    exact lt_asymm hn (hw n).2
  have hlim := tendsto_measure_iInter_atTop (μ := ν) (fun n ↦ (hTm n).nullMeasurableSet) hTa
    ⟨0, measure_ne_top _ _⟩
  rw [hTi, measure_empty] at hlim
  obtain ⟨n, hn⟩ := (hlim.eventually_lt_const
    (ENNReal.ofReal_pos.2 (show 0 < ε * c / 4 by positivity))).exists
  set δ : ℝ := 1 / (n + 1) / 3 with hδ
  have hδ0 : 0 < δ := by positivity
  have hsub : {z ∈ ball (0 : ℂ) 1 | ε ≤ d z} ⊆ closedBall 0 (√(1 - δ)) := by
    rintro a ⟨ha, hεa⟩
    have ha1 := mem_ball_zero_iff.1 ha
    rw [mem_closedBall_zero_iff]
    refine Real.le_sqrt_of_sq_le (le_sub_comm.1 (not_lt.1 fun hlt ↦ ?_))
    have himg : AnalysisToolkit.discInvolution a '' ball 0 (1 / 2) ⊆ T n := by
      rw [AnalysisToolkit.image_discInvolution_ball_zero ha1 (by norm_num)]
      rintro w ⟨hw, hwa⟩
      have h := AnalysisToolkit.one_sub_norm_sq_le_mul_of_pseudoHyperbolicExpr_le
        ha1 (mem_ball_zero_iff.1 hw) (t := 1 / 2) (by norm_num)
        (pseudoHyperbolicExpr_comm w a ▸ hwa.le)
      refine ⟨hw, ?_⟩
      rw [mem_ofPred_eq]
      norm_num at h
      rw [hδ] at hlt
      linarith
    have h1 := ofReal_discDensity_le (α := α) hp hf ha1
    have h2 : ∫⁻ w in AnalysisToolkit.discInvolution a '' ball 0 (1 / 2),
        ENNReal.ofReal (d w) ∂discMeasure ≤ ν (T n) := by
      rw [withDensity_apply _ (hTm n)]
      exact lintegral_mono_set himg
    have h3 := h1.trans_lt (h2.trans_lt hn)
    rw [ENNReal.ofReal_lt_ofReal_iff (by positivity), ← hd, ← hc] at h3
    have := mul_le_mul_of_nonneg_right hεa hc0.le
    linarith
  have hr : √(1 - δ) < 1 := by
    rw [Real.sqrt_lt' one_pos]
    linarith
  have hK : closedBall (0 : ℂ) (√(1 - δ)) ⊆ ball 0 1 := closedBall_subset_ball hr
  have heq : {z ∈ ball (0 : ℂ) 1 | ε ≤ d z} =
      closedBall 0 (√(1 - δ)) ∩ d ⁻¹' Ici ε :=
    Subset.antisymm (fun z hz ↦ ⟨hsub hz, hz.2⟩) fun z hz ↦ ⟨hK hz.1, hz.2⟩
  rw [heq]
  exact (isCompact_closedBall _ _).of_isClosed_subset
    (((continuousOn_discDensity hp hf).mono hK).preimage_isClosed_of_isClosed
      isClosed_closedBall isClosed_Ici) inter_subset_left

/-! ### The crossing property -/

/-- A holomorphic function which is not zero vanishes only on a null set. -/
theorem ae_ne_zero_discMeasure (hf : DifferentiableOn ℂ f (ball 0 1))
    (hf0 : ∃ z ∈ ball (0 : ℂ) 1, f z ≠ 0) : ∀ᵐ z ∂discMeasure, f z ≠ 0 := by
  have han : AnalyticOnNhd ℂ f (ball 0 1) := hf.analyticOnNhd isOpen_ball
  have hcod : f ⁻¹' {0}ᶜ ∈ codiscreteWithin (ball (0 : ℂ) 1) := by
    obtain ⟨z₀, hz₀, h⟩ := hf0
    exact han.preimage_zero_mem_codiscreteWithin h hz₀
      (isConnected_ball (x := (0 : ℂ)) one_pos)
  have h := ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℂ))
    (measurableSet_ball (x := (0 : ℂ)) (ε := 1))
  exact (withDensity_absolutelyContinuous _ _).ae_le (h hcod)

/-- The density is `exp(p u)` away from the zeros. -/
theorem discDensity_eq_exp (hp : p ≠ 0) {z : ℂ} (hz : ‖z‖ < 1) (hfz : f z ≠ 0) :
    discDensity α p f z = Real.exp (p * discLog α p f z) := by
  have h0 : 0 < ‖f z‖ := norm_pos_iff.2 hfz
  have hZ := one_sub_sq_norm_pos_of_norm_lt_one hz
  rw [discDensity, discLog, Real.rpow_def_of_pos h0, Real.rpow_def_of_pos hZ, ← Real.exp_add]
  congr 1
  field_simp

/-- The Euclidean Laplacian of `log y` is `-1/y²`. -/
private lemma laplacian_log_im {z : ℂ} (hz : 0 < z.im) :
    ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log w.im) z ∧
      Δ (fun w : ℂ ↦ Real.log w.im) z = -(z.im ^ 2)⁻¹ := by
  have hsm : ContDiffAt ℝ 2 (fun w : ℂ ↦ Real.log w.im) z :=
    Complex.imCLM.contDiff.contDiffAt.log hz.ne'
  refine ⟨hsm, ?_⟩
  have h1 : fderiv ℝ (fun w : ℂ ↦ Real.log w.im) =ᶠ[𝓝 z] fun w ↦ (w.im)⁻¹ • Complex.imCLM := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
    exact ((Real.hasDerivAt_log (ne_of_gt hw)).comp_hasFDerivAt w
      Complex.imCLM.hasFDerivAt).fderiv
  have h2 : HasFDerivAt (fun w : ℂ ↦ (w.im)⁻¹ • Complex.imCLM)
      (((-(z.im ^ 2)⁻¹) • Complex.imCLM).smulRight Complex.imCLM) z := by
    have h := (hasDerivAt_inv (x := z.im) hz.ne').comp_hasFDerivAt z Complex.imCLM.hasFDerivAt
    exact h.smul_const Complex.imCLM
  have h3 (v : ℂ) : iteratedFDeriv ℝ 2 (fun w : ℂ ↦ Real.log w.im) z ![v, v] =
      -(z.im ^ 2)⁻¹ * v.im ^ 2 := by
    rw [iteratedFDeriv_two_apply, h1.fderiv_eq, h2.fderiv]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      ContinuousLinearMap.smulRight_apply, smul_apply, Complex.imCLM_apply, smul_eq_mul]
    ring
  rw [laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [h3, Complex.one_im, Complex.I_im]
  ring

/-- The function `u` in the coordinates of the upper half-plane. -/
private noncomputable def halfPlaneLog (α p : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  Real.log ‖f ((z - Complex.I) / (z + Complex.I))‖ +
    α / p * Real.log (4 * z.im / ‖z + Complex.I‖ ^ 2)

/-- `z + i ≠ 0` in the upper half-plane. -/
private lemma add_I_ne_zero {z : ℂ} (hz : 0 < z.im) : z + Complex.I ≠ 0 := by
  intro h
  have := congrArg Complex.im h
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
  linarith

/-- The Cayley transform maps the upper half-plane into the disc. -/
private lemma norm_cayley_lt_one {z : ℂ} (hz : 0 < z.im) :
    ‖(z - Complex.I) / (z + Complex.I)‖ < 1 := by
  have h := UpperHalfPlane.norm_discCoordinate_lt_one UpperHalfPlane.I ⟨z, hz⟩
  rwa [UpperHalfPlane.discCoordinate_def, UpperHalfPlane.coe_I, Complex.conj_I,
    sub_neg_eq_add] at h

/-- `1 - |w|²` for the Cayley transform `w` of `z`. -/
private lemma one_sub_norm_sq_cayley {z : ℂ} (hz : 0 < z.im) :
    1 - ‖(z - Complex.I) / (z + Complex.I)‖ ^ 2 = 4 * z.im / ‖z + Complex.I‖ ^ 2 := by
  have h0 : ‖z + Complex.I‖ ^ 2 ≠ 0 :=
    pow_ne_zero _ (norm_ne_zero_iff.2 (add_I_ne_zero hz))
  rw [norm_div, div_pow, one_sub_div h0]
  congr 1
  simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
  ring

/-- `discLog` read in the upper half-plane is `halfPlaneLog`. -/
private lemma discLog_discCoordinate (τ : ℍ) :
    discLog α p f (UpperHalfPlane.discCoordinate UpperHalfPlane.I τ) =
      halfPlaneLog α p f τ := by
  have hτ : 0 < (τ : ℂ).im := τ.im_pos
  rw [UpperHalfPlane.discCoordinate_def, UpperHalfPlane.coe_I, Complex.conj_I, sub_neg_eq_add,
    discLog, halfPlaneLog, one_sub_norm_sq_cayley hτ]

/-- In the Euclidean coordinates of the upper half-plane, `Δu = -(α/p) / y²`. -/
private lemma laplacian_halfPlaneLog (hf : DifferentiableOn ℂ f (ball 0 1)) {z : ℂ}
    (hz : 0 < z.im) (hfz : f ((z - Complex.I) / (z + Complex.I)) ≠ 0) :
    ContDiffAt ℝ 2 (halfPlaneLog α p f) z ∧
      Δ (halfPlaneLog α p f) z = -(α / p) * (z.im ^ 2)⁻¹ := by
  set F : ℂ → ℂ := fun w ↦ f ((w - Complex.I) / (w + Complex.I)) with hF
  set v1 : ℂ → ℝ := fun w ↦ Real.log ‖F w‖ with hv1
  set v2 : ℂ → ℝ := fun w ↦ Real.log ‖w + Complex.I‖
  set v3 : ℂ → ℝ := fun w ↦ Real.log w.im
  have hne := add_I_ne_zero hz
  have hFan : AnalyticAt ℂ F z := by
    refine (hf.analyticAt (isOpen_ball.mem_nhds
      (mem_ball_zero_iff.2 (norm_cayley_lt_one hz)))).comp
      (f := fun w ↦ (w - Complex.I) / (w + Complex.I)) ?_
    exact (analyticAt_id.sub analyticAt_const).div (analyticAt_id.add analyticAt_const) hne
  have h1 := hFan.harmonicAt_log_norm hfz
  have h2 : HarmonicAt v2 z :=
    (analyticAt_id.add (analyticAt_const (v := Complex.I))).harmonicAt_log_norm (z := z) hne
  have h3 := laplacian_log_im hz
  have heq : halfPlaneLog α p f =ᶠ[𝓝 z]
      v1 - (2 * (α / p)) • v2 + (α / p) • v3 + fun _ ↦ α / p * Real.log 4 := by
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds hz] with w hw
    have hw' : 0 < w.im := hw
    have hn : ‖w + Complex.I‖ ^ 2 ≠ 0 :=
      pow_ne_zero _ (norm_ne_zero_iff.2 (add_I_ne_zero hw'))
    simp only [halfPlaneLog, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hv1, hF,
      v2, v3]
    rw [Real.log_div (by positivity) hn, Real.log_mul four_ne_zero hw'.ne', Real.log_pow]
    push_cast
    ring
  have h2' : ContDiffAt ℝ 2 v2 z := h2.1
  have c2 : ContDiffAt ℝ 2 ((2 * (α / p)) • v2) z := h2'.const_smul (2 * (α / p))
  have c3 : ContDiffAt ℝ 2 ((α / p) • v3) z := h3.1.const_smul (α / p)
  have c12 : ContDiffAt ℝ 2 (v1 - (2 * (α / p)) • v2) z := h1.1.sub c2
  have c123 : ContDiffAt ℝ 2 (v1 - (2 * (α / p)) • v2 + (α / p) • v3) z := c12.add c3
  refine ⟨(c123.add contDiffAt_const).congr_of_eventuallyEq heq, ?_⟩
  rw [(laplacian_congr_nhds heq).eq_of_nhds, c123.laplacian_add contDiffAt_const,
    c12.laplacian_add c3, h1.1.laplacian_sub c2, laplacian_smul _ h2', laplacian_smul _ h3.1,
    h1.2.eq_of_nhds, h2.2.eq_of_nhds, h3.2]
  simp [laplacian_const]

/-- The inclusion of the upper half-plane in `ℂ` is smooth as a map of real manifolds. -/
private lemma contMDiff_coe_real : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ UpperHalfPlane.coe :=
  fun _ ↦ contMDiffAt_extChartAt

/-- The conformal factor `y²` is smooth. -/
private lemma contMDiff_im_sq : ContMDiff 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ fun τ : ℍ ↦ τ.im ^ 2 :=
  fun τ ↦ (Complex.imCLM.contMDiff.contMDiffAt.comp τ (contMDiff_coe_real τ)).pow 2

/-- The Laplacian of the hyperbolic plane is `y²` times the Euclidean one. -/
private lemma laplaceBeltrami_comp_coe {V : ℂ → ℝ} {τ : ℍ} (hV : ContDiffAt ℝ 2 V τ) :
    laplaceBeltrami 𝓘(ℝ, ℂ) (V ∘ UpperHalfPlane.coe) τ = τ.im ^ 2 * Δ V τ := by
  have hu : ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) 2 (V ∘ UpperHalfPlane.coe) τ :=
    hV.contMDiffAt.comp τ ((contMDiff_coe_real.of_le ENat.LEInfty.out) τ)
  have hpos (σ : ℍ) : 0 < σ.im ^ 2 := pow_pos σ.im_pos 2
  have h := Bundle.ContMDiffRiemannianMetric.laplaceBeltrami_rescale
    UpperHalfPlane.poincareRiemannianMetric ENat.LEInfty.out contMDiff_im_sq hpos hu
  have h2 : ((Module.finrank ℝ ℂ : ℝ) - 2) = 0 := by
    rw [Complex.finrank_real_complex]
    norm_num
  rw [h2, zero_div, zero_mul, add_zero] at h
  -- the rescaled metric is the flat one
  let : RiemannianBundle (fun σ : ℍ ↦ TangentSpace 𝓘(ℝ, ℂ) σ) :=
    ⟨(UpperHalfPlane.poincareRiemannianMetric.rescale _ contMDiff_im_sq hpos).toRiemannianMetric⟩
  let : IsContMDiffRiemannianBundle 𝓘(ℝ, ℂ) 1 ℂ (fun σ : ℍ ↦ TangentSpace 𝓘(ℝ, ℂ) σ) :=
    IsContMDiffRiemannianBundle.of_le (n := ∞) ENat.LEInfty.out
  have hiso : IsLocalRiemannianIsometry 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) UpperHalfPlane.coe := by
    have hd (σ : ℍ) (v : TangentSpace 𝓘(ℝ, ℂ) σ) :
        tangentSpaceCastModel 𝓘(ℝ, ℂ) (σ : ℂ)
          (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) UpperHalfPlane.coe σ v) =
        tangentSpaceCastModel 𝓘(ℝ, ℂ) σ v := by
      have hm : MDifferentiableAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) UpperHalfPlane.coe σ :=
        (contMDiff_coe_real σ).mdifferentiableAt (by simp)
      rw [hm.tangentSpaceCastModel_mfderiv_apply]
      have hlocal : writtenInExtChartAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) σ UpperHalfPlane.coe =ᶠ[𝓝 (σ : ℂ)]
          id := by
        filter_upwards [(isOpen_lt continuous_const Complex.continuous_im).mem_nhds σ.im_pos]
          with z hz
        change ((UpperHalfPlane.ofComplex z : ℍ) : ℂ) = z
        rw [UpperHalfPlane.ofComplex_apply_of_im_pos hz]
      rw [show (extChartAt 𝓘(ℝ, ℂ) σ) σ = (σ : ℂ) by simp, hlocal.fderiv_eq, fderiv_id]
      rfl
    refine ⟨contMDiff_coe_real, fun σ ↦ ?_, fun σ v w ↦ ?_⟩
    · refine ⟨(tangentSpaceCastModel 𝓘(ℝ, ℂ) σ).trans
        (tangentSpaceCastModel 𝓘(ℝ, ℂ) (σ : ℂ)).symm, ContinuousLinearMap.ext fun v ↦ ?_⟩
      apply (tangentSpaceCastModel 𝓘(ℝ, ℂ) (σ : ℂ)).injective
      rw [hd]
      simp
    · change inner ℝ
          (tangentSpaceCastModel 𝓘(ℝ, ℂ) (σ : ℂ)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) UpperHalfPlane.coe σ v))
          (tangentSpaceCastModel 𝓘(ℝ, ℂ) (σ : ℂ)
            (mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) UpperHalfPlane.coe σ w)) =
        (UpperHalfPlane.poincareRiemannianMetric.rescale _ contMDiff_im_sq hpos).inner σ v w
      rw [hd, hd, Bundle.ContMDiffRiemannianMetric.rescale_inner,
        UpperHalfPlane.poincareRiemannianMetric_inner]
      have := σ.im_pos.ne'
      field_simp
  have h3 : laplaceBeltrami 𝓘(ℝ, ℂ) (V ∘ UpperHalfPlane.coe) τ = Δ V τ := by
    rw [hiso.laplaceBeltrami_comp hV.contMDiffAt]
    refine laplaceBeltrami_eq_laplacian_of_differentiableAt_gradient ?_
    have h4 : DifferentiableAt ℝ (fderiv ℝ V) τ :=
      (hV.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
    exact (toDual ℝ ℂ).symm.toContinuousLinearEquiv.differentiableAt.comp (τ : ℂ) h4
  rw [h3] at h
  rw [h, ← mul_assoc, mul_inv_cancel₀ (hpos τ).ne', one_mul]

/-- The function `discLog`, read in the upper half-plane, satisfies the hypotheses of the crossing
theorem away from the zeros of `f`, with `Δu = -α/p`. -/
private lemma isSuperlevelAdmissible_discLog (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (hint : Integrable (discDensity α p f) discMeasure) :
    IsSuperlevelAdmissible 𝓘(ℝ, ℂ)
      (fun τ ↦ discLog α p f (UpperHalfPlane.discCoordinate UpperHalfPlane.I τ))
      {τ : ℍ | f (UpperHalfPlane.discCoordinate UpperHalfPlane.I τ) ≠ 0} ⊥ (α / p) := by
  set w := UpperHalfPlane.discCoordinate UpperHalfPlane.I with hw
  have hwc : Continuous w := UpperHalfPlane.continuous_discCoordinate _
  have hwlt (τ : ℍ) : ‖w τ‖ < 1 := UpperHalfPlane.norm_discCoordinate_lt_one _ τ
  have hfw : Continuous fun τ ↦ f (w τ) :=
    hf.continuousOn.comp_continuous hwc fun τ ↦ mem_ball_zero_iff.2 (hwlt τ)
  have hu : (fun τ ↦ discLog α p f (w τ)) = halfPlaneLog α p f ∘ UpperHalfPlane.coe :=
    funext fun τ ↦ discLog_discCoordinate τ
  have hF (τ : ℍ) (hτ : f (w τ) ≠ 0) :
      f (((τ : ℂ) - Complex.I) / ((τ : ℂ) + Complex.I)) ≠ 0 := by
    rwa [hw, UpperHalfPlane.discCoordinate_def, UpperHalfPlane.coe_I, Complex.conj_I,
      sub_neg_eq_add] at hτ
  refine ⟨isOpen_ne.preimage hfw, fun τ hτ ↦ ?_, fun t _ ↦ ?_, fun τ hτ _ ↦ ?_⟩
  · rw [hu]
    exact ((laplacian_halfPlaneLog hf τ.im_pos (hF τ hτ)).1.contMDiffAt.comp τ
      ((contMDiff_coe_real.of_le ENat.LEInfty.out) τ)).contMDiffWithinAt
  · set K := {z ∈ ball (0 : ℂ) 1 | Real.exp (p * t) ≤ discDensity α p f z} with hK
    have hKc : IsCompact K := isCompact_setOf_le_discDensity hp hf hint (Real.exp_pos _)
    have hset : {τ ∈ {τ | f (w τ) ≠ 0} | t ≤ discLog α p f (w τ)} =
        UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I ⁻¹'
          (((↑) : Complex.UnitDisc → ℂ) ⁻¹' K) := by
      ext τ
      have hmem : τ ∈ UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I ⁻¹'
          (((↑) : Complex.UnitDisc → ℂ) ⁻¹' K) ↔ w τ ∈ K := by
        rw [mem_preimage, mem_preimage, UpperHalfPlane.coe_discCoordinateHomeomorph_apply]
      rw [hmem, hK]
      simp only [mem_ofPred_eq, mem_ball_zero_iff, hwlt τ, true_and]
      have hexp (h : f (w τ) ≠ 0) : discDensity α p f (w τ) =
          Real.exp (p * discLog α p f (w τ)) :=
        discDensity_eq_exp hp.ne' (hwlt τ) h
      constructor
      · rintro ⟨h, ht⟩
        rw [hexp h]
        gcongr
      · intro ht
        have h : f (w τ) ≠ 0 := fun h0 ↦ by
          rw [discDensity, h0, norm_zero, Real.zero_rpow hp.ne', zero_mul] at ht
          exact (Real.exp_pos _).not_ge ht
        rw [hexp h, Real.exp_le_exp] at ht
        exact ⟨h, le_of_mul_le_mul_left ht hp⟩
    rw [hset, Homeomorph.isCompact_preimage]
    refine Topology.IsEmbedding.subtypeVal.isInducing.isCompact_preimage' hKc fun z hz ↦ ?_
    exact ⟨Complex.UnitDisc.mk z (mem_ball_zero_iff.1 hz.1), rfl⟩
  · have h := laplacian_halfPlaneLog (α := α) (p := p) hf τ.im_pos (hF τ hτ)
    rw [hu, laplacian_eq_laplaceBeltrami, laplaceBeltrami_comp_coe h.1, h.2]
    have h0 : τ.im ^ 2 ≠ 0 := pow_ne_zero _ τ.im_pos.ne'
    rw [UpperHalfPlane.coe_im, mul_left_comm, mul_inv_cancel₀ h0, mul_one]

/-- **Theorem 1.2 on the hyperbolic plane**: the distribution function of
`log (|f| (1 - |z|²)^(α/p))` crosses `exp(-pt/α) - 1` at most once. -/
theorem singleCrossing_discLog (hα : 0 < α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (Metric.ball 0 1)) (hf0 : ∃ z ∈ Metric.ball (0 : ℂ) 1, f z ≠ 0)
    (hint : Integrable (discDensity α p f) discMeasure) :
    SingleCrossing discMeasure (discLog α p f) (fun t ↦ Real.exp (-p * t / α) - 1) 0 := by
  set w := UpperHalfPlane.discCoordinate UpperHalfPlane.I with hw
  have hadm := isSuperlevelAdmissible_discLog (α := α) hp hf hint
  have hwemb : MeasurableEmbedding w :=
    (UpperHalfPlane.continuous_discCoordinate _).measurableEmbedding
      (UpperHalfPlane.discCoordinate_injective _)
  have hmap := map_riemannianVolume_upperHalfPlane_eq
  rw [← hw] at hmap
  have hpi : 0 < 4 * Real.pi := by positivity
  have hpre (s : Set ℂ) : riemannianVolume 𝓘(ℝ, ℂ) ℍ (w ⁻¹' s) =
      ENNReal.ofReal (4 * Real.pi) * discMeasure s := by
    rw [← hwemb.map_apply, hmap, smul_apply, smul_eq_mul]
  have hode : IsODESolution (fun x ↦ 4 * Real.pi * x + x ^ 2) (α / p)
      (fun t ↦ 4 * Real.pi * (Real.exp (-p * t / α) - 1)) (Iio 0) := by
    intro t (ht : t < 0)
    have h := ((((hasDerivAt_id t).const_mul (-p)).div_const α).exp.sub_const 1).const_mul
      (4 * Real.pi)
    refine h.hasDerivWithinAt.congr_deriv ?_
    have h1 : Real.exp (-p * t / α) - 1 ≠ 0 := by
      refine sub_ne_zero.2 (Real.one_lt_exp_iff.2 ?_).ne'
      exact div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.2 hp) ht) hα
    have := Real.pi_ne_zero
    have := hα.ne'
    have := hp.ne'
    simp only [id_eq]
    set e := Real.exp (-p * t / α)
    field_simp
    ring
  have hcr := hadm.singleCrossing isoperimetricInequality_upperHalfPlane_poincare
    (by positivity) hode fun t ht ↦ by
      have h1 : 1 < Real.exp (-p * t / α) := Real.one_lt_exp_iff.2
        (div_pos (mul_pos_of_neg_of_neg (neg_lt_zero.2 hp) ht) hα)
      refine ⟨mul_pos hpi (sub_pos.2 h1), ?_⟩
      rw [volumeMeasure_eq_riemannianVolume, ← preimage_univ (f := w), hpre, discMeasure_univ,
        ENNReal.mul_top (ENNReal.ofReal_pos.2 hpi).ne']
      exact ENNReal.ofReal_lt_top
  have hfull : ∀ᵐ τ ∂riemannianVolume 𝓘(ℝ, ℂ) ℍ, f (w τ) ≠ 0 := by
    refine ae_of_ae_map hwemb.measurable.aemeasurable (p := fun z ↦ f z ≠ 0) ?_
    rw [hmap]
    exact Measure.ae_smul_measure (ae_ne_zero_discMeasure hf hf0) _
  rw [volumeMeasure_eq_riemannianVolume,
    Measure.restrict_eq_self_of_ae_mem (s := {τ | f (w τ) ≠ 0}) hfull] at hcr
  refine hcr.transfer (k := 4 * Real.pi) hpi ?_ fun t ↦ ?_
  · have hcont : ContinuousOn f (ball 0 1) := hf.continuousOn
    have hfm : AEMeasurable f discMeasure :=
      (hcont.aemeasurable measurableSet_ball).mono_ac (withDensity_absolutelyContinuous _ _)
    unfold discLog
    exact (Real.measurable_log.comp_aemeasurable hfm.norm).add (by fun_prop)
  · exact hpre {z | t ≤ discLog α p f z}

end Monotonicity
