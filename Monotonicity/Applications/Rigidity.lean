/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Defs
import AnalysisToolkit.Complex.LocalEstimates
import AnalysisToolkit.Complex.Polar

/-!
# The sub-mean value property with a radial weight

The value of `|f|ᵖ` at the centre is at most its mean for a radial probability density, with
equality only if `f` is constant.

The inequality is the sub-mean value inequality on circles, integrated in polar coordinates. In the
case of equality, the inequality for `|f|^(p/2)` shows that this function has variance zero for the
probability measure `ρ dA`; so `|f|` is constant, and `f` is constant by the maximum modulus
principle. The paper uses the case of equality of this estimate for the coherent states.
-/

@[expose] public section

open MeasureTheory Module Set Filter Metric Bundle
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

/-- The disc `|z| < R`, with `R ∈ [0, ∞]`, is open. -/
private lemma isOpen_setOf_enorm_lt (R : ℝ≥0∞) : IsOpen {z : ℂ | ‖z‖ₑ < R} :=
  isOpen_lt continuous_eNorm continuous_const

/-- **Sub-mean value property** for a radial weight on the disc `|z| < R`, where `R ∈ (0, ∞]`. -/
theorem ofReal_norm_rpow_le_lintegral {R : ℝ≥0∞} {f : ℂ → ℂ} {p : ℝ} {ρ : ℝ → ℝ} (hp : 0 < p)
    (hf : DifferentiableOn ℂ f {z | ‖z‖ₑ < R}) (hρ : Measurable ρ)
    (hone : ∫⁻ z in {z : ℂ | ‖z‖ₑ < R}, ENNReal.ofReal (ρ ‖z‖) = 1) :
    ENNReal.ofReal (‖f 0‖ ^ p) ≤
      ∫⁻ z in {z : ℂ | ‖z‖ₑ < R}, ENNReal.ofReal (‖f z‖ ^ p * ρ ‖z‖) := by
  set B := {z : ℂ | ‖z‖ₑ < R} with hB
  have hBm : MeasurableSet B := (isOpen_setOf_enorm_lt R).measurableSet
  classical
  set g : ℂ → ℂ := B.piecewise f 0 with hg
  have hgm : Measurable g := hf.continuousOn.measurable_piecewise continuousOn_const hBm
  set W : ℂ → ℝ≥0∞ := B.indicator fun z ↦ ENNReal.ofReal (ρ ‖z‖) with hW
  have hWm : Measurable W := (hρ.comp measurable_norm).ennreal_ofReal.indicator hBm
  set V : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (‖g z‖ ^ p) * W z with hV
  have hVm : Measurable V := (hgm.norm.pow_const p).ennreal_ofReal.mul hWm
  have hVint : ∫⁻ z in B, ENNReal.ofReal (‖f z‖ ^ p * ρ ‖z‖) = ∫⁻ z, V z := by
    rw [← lintegral_indicator hBm]
    congr 1 with z
    by_cases hz : z ∈ B
    · simp [hV, hW, hg, hz, ENNReal.ofReal_mul (Real.rpow_nonneg (norm_nonneg (f z)) p)]
    · simp [hV, hW, hz]
  have hWint : ∫⁻ z, W z = 1 := by rw [hW, lintegral_indicator hBm]; exact hone
  have key : ∀ s ∈ Ioi (0 : ℝ),
      ENNReal.ofReal (‖f 0‖ ^ p) * (∫⁻ θ in Ioc 0 (2 * Real.pi), W (circleMap 0 s θ)) ≤
        ∫⁻ θ in Ioc 0 (2 * Real.pi), V (circleMap 0 s θ) := by
    intro s (hs : 0 < s)
    have hn (θ : ℝ) : ‖circleMap 0 s θ‖ = s := by simp [abs_of_pos hs]
    have hmem (θ : ℝ) : circleMap 0 s θ ∈ B ↔ ENNReal.ofReal s < R := by
      rw [hB, mem_ofPred_eq, ← ofReal_norm, hn]
    by_cases hsR : ENNReal.ofReal s < R
    swap
    · simp [hV, hW, indicator_of_notMem, hmem, hsR]
    have hWc (θ : ℝ) : W (circleMap 0 s θ) = ENNReal.ofReal (ρ s) := by
      rw [hW, indicator_of_mem ((hmem θ).2 hsR), hn]
    have hVc (θ : ℝ) : V (circleMap 0 s θ) =
        ENNReal.ofReal (‖f (circleMap 0 s θ)‖ ^ p) * ENNReal.ofReal (ρ s) := by
      simp only [hV, hWc, hg, piecewise_eq_of_mem _ _ _ ((hmem θ).2 hsR)]
    have hsub : closedBall (0 : ℂ) s ⊆ B := fun z hz ↦ by
      rw [hB, mem_ofPred_eq, ← ofReal_norm]
      exact (ENNReal.ofReal_le_ofReal (mem_closedBall_zero_iff.1 hz)).trans_lt hsR
    have hdc : DiffContOnCl ℂ f (ball 0 |s|) := by
      rw [abs_of_pos hs]
      exact ((hf.mono hsub).mono closure_ball_subset_closedBall).diffContOnCl
    have hmean := AnalysisToolkit.ofReal_two_pi_mul_norm_rpow_le_setLIntegral_circleMap hdc hp.le
    simp only [hWc, hVc]
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top, setLIntegral_const, Real.volume_Ioc,
      sub_zero]
    calc ENNReal.ofReal (‖f 0‖ ^ p) * (ENNReal.ofReal (ρ s) * ENNReal.ofReal (2 * Real.pi))
        = ENNReal.ofReal (2 * Real.pi * ‖f 0‖ ^ p) * ENNReal.ofReal (ρ s) := by
          rw [ENNReal.ofReal_mul Real.two_pi_pos.le]; ring
      _ ≤ _ := by gcongr
  calc ENNReal.ofReal (‖f 0‖ ^ p)
      = ENNReal.ofReal (‖f 0‖ ^ p) * ∫⁻ z, W z := by rw [hWint, mul_one]
    _ = ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal (‖f 0‖ ^ p) * (ENNReal.ofReal s *
          ∫⁻ θ in Ioc 0 (2 * Real.pi), W (circleMap 0 s θ)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          AnalysisToolkit.lintegral_eq_lintegral_circleMap 0 hWm]
    _ ≤ ∫⁻ s in Ioi (0 : ℝ), ENNReal.ofReal s *
          ∫⁻ θ in Ioc 0 (2 * Real.pi), V (circleMap 0 s θ) := by
        refine setLIntegral_mono' measurableSet_Ioi fun s hs ↦ ?_
        rw [mul_left_comm]
        gcongr ENNReal.ofReal s * ?_
        exact key s hs
    _ = _ := by rw [hVint, AnalysisToolkit.lintegral_eq_lintegral_circleMap 0 hVm]

/-- **Rigidity** in the sub-mean value property: if there is equality and the weight is positive,
`f` is constant. -/
theorem eq_const_of_lintegral_le {R : ℝ≥0∞} {f : ℂ → ℂ} {p : ℝ} {ρ : ℝ → ℝ} (hp : 0 < p)
    (hf : DifferentiableOn ℂ f {z | ‖z‖ₑ < R}) (hρ : Measurable ρ)
    (hpos : ∀ r : ℝ, 0 ≤ r → ENNReal.ofReal r < R → 0 < ρ r)
    (hone : ∫⁻ z in {z : ℂ | ‖z‖ₑ < R}, ENNReal.ofReal (ρ ‖z‖) = 1)
    (hle : ∫⁻ z in {z : ℂ | ‖z‖ₑ < R}, ENNReal.ofReal (‖f z‖ ^ p * ρ ‖z‖) ≤
      ENNReal.ofReal (‖f 0‖ ^ p)) :
    ∀ z : ℂ, ‖z‖ₑ < R → f z = f 0 := by
  intro z₁ hz₁
  set B := {z : ℂ | ‖z‖ₑ < R} with hB
  have hBo : IsOpen B := isOpen_setOf_enorm_lt R
  have hBm : MeasurableSet B := hBo.measurableSet
  set w : ℂ → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (ρ ‖z‖)
  have hwm : Measurable w := (hρ.comp measurable_norm).ennreal_ofReal
  set μ : Measure ℂ := (volume.restrict B).withDensity w
  have hμ1 : μ univ = 1 := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]; exact hone
  set g : ℂ → ℝ := fun z ↦ ‖f z‖ ^ (p / 2)
  have hgc : ContinuousOn g B :=
    hf.continuousOn.norm.rpow_const fun _ _ ↦ Or.inr (by positivity)
  have hgm : AEMeasurable g μ :=
    (hgc.aemeasurable hBm).mono_ac (withDensity_absolutelyContinuous _ _)
  set A : ℝ := ‖f 0‖ ^ (p / 2) with hA
  have : 0 ≤ A := by positivity
  have hsq (z : ℂ) : g z ^ 2 = ‖f z‖ ^ p := by
    simp only [g]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (norm_nonneg _)]
    norm_num
  have hAsq : A ^ 2 = ‖f 0‖ ^ p := by rw [hA]; exact hsq 0
  -- integrals for `μ`
  have hint (h : ℂ → ℝ) (hh : ∀ z, 0 ≤ h z) (hhm : AEMeasurable h (volume.restrict B)) :
      ∫⁻ z, ENNReal.ofReal (h z) ∂μ = ∫⁻ z in B, ENNReal.ofReal (h z * ρ ‖z‖) := by
    rw [lintegral_withDensity_eq_lintegral_mul₀ hwm.aemeasurable hhm.ennreal_ofReal]
    exact lintegral_congr fun z ↦ by
      rw [Pi.mul_apply, mul_comm, ← ENNReal.ofReal_mul (hh z)]
  have hmean : ENNReal.ofReal A ≤ ∫⁻ z, ENNReal.ofReal (g z) ∂μ := by
    rw [hint g (fun z ↦ by positivity) (hgc.aemeasurable hBm)]
    exact ofReal_norm_rpow_le_lintegral (half_pos hp) hf hρ hone
  have hmean2 : ∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂μ ≤ ENNReal.ofReal (A ^ 2) := by
    rw [hint _ (fun z ↦ sq_nonneg _) ((hgc.pow 2).aemeasurable hBm), hAsq]
    simpa only [hsq] using hle
  -- the variance of `g` vanishes
  have hvar : ∫⁻ z, ENNReal.ofReal ((g z - A) ^ 2) ∂μ = 0 := by
    have hsum : (∫⁻ z, ENNReal.ofReal ((g z - A) ^ 2) ∂μ) +
        ENNReal.ofReal (2 * A) * ∫⁻ z, ENNReal.ofReal (g z) ∂μ =
        (∫⁻ z, ENNReal.ofReal (g z ^ 2) ∂μ) + ENNReal.ofReal (A ^ 2) := by
      rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← lintegral_add_left' ((hgm.sub_const A).pow_const 2).ennreal_ofReal]
      conv_rhs => rw [← mul_one (ENNReal.ofReal (A ^ 2)), ← hμ1, ← lintegral_const]
      rw [← lintegral_add_right _ measurable_const]
      refine lintegral_congr fun z ↦ ?_
      have : 0 ≤ g z := by positivity
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (sq_nonneg _)
        (by positivity), ← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
      congr 1
      ring
    have h2 : (∫⁻ z, ENNReal.ofReal ((g z - A) ^ 2) ∂μ) +
        (ENNReal.ofReal (A ^ 2) + ENNReal.ofReal (A ^ 2)) ≤
        0 + (ENNReal.ofReal (A ^ 2) + ENNReal.ofReal (A ^ 2)) := by
      rw [zero_add]
      refine le_trans ?_ (hsum.le.trans (add_le_add_left hmean2 _))
      gcongr
      rw [← ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _),
        show A ^ 2 + A ^ 2 = 2 * A * A by ring, ENNReal.ofReal_mul (by positivity)]
      gcongr
    exact nonpos_iff_eq_zero.1 ((ENNReal.add_le_add_iff_right (by finiteness)).1 h2)
  have hae : ∀ᵐ z ∂μ, ‖f z‖ = ‖f 0‖ := by
    filter_upwards [(lintegral_eq_zero_iff'
      ((hgm.sub_const A).pow_const 2).ennreal_ofReal).1 hvar] with z hz
    have h0 : (g z - A) ^ 2 = 0 :=
      le_antisymm (ENNReal.ofReal_eq_zero.1 hz) (sq_nonneg _)
    have hgA : g z = A := sub_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 h0)
    exact (Real.rpow_left_inj (norm_nonneg _) (norm_nonneg _) (half_pos hp).ne').1 hgA
  have hae' : ∀ᵐ z ∂volume.restrict B, ‖f z‖ = ‖f 0‖ := by
    rw [ae_withDensity_iff hwm] at hae
    filter_upwards [hae, ae_restrict_mem hBm] with z hz hzB
    refine hz (ENNReal.ofReal_pos.2 (hpos _ (norm_nonneg z) ?_)).ne'
    rwa [ofReal_norm]
  have hnorm : EqOn (fun z ↦ ‖f z‖) (fun _ ↦ ‖f 0‖) B :=
    Measure.eqOn_open_of_ae_eq hae' hBo hf.continuousOn.norm continuousOn_const
  -- maximum modulus
  have h0B : (0 : ℂ) ∈ B := by
    simpa [hB] using lt_of_le_of_lt zero_le hz₁
  have hconn : IsPreconnected B := by
    rcases eq_or_ne R ⊤ with h | h
    · have : B = univ := by
        ext z; simp [hB, h]
      exact this ▸ isPreconnected_univ
    · have : B = ball 0 R.toReal := by
        ext z
        rw [mem_ball_zero_iff, hB, mem_ofPred_eq, ← ofReal_norm,
          ENNReal.ofReal_lt_iff_lt_toReal (norm_nonneg z) h]
      exact this ▸ (convex_ball _ _).isPreconnected
  exact Complex.eqOn_of_isPreconnected_of_isMaxOn_norm hconn hBo hf h0B
    (fun z hz ↦ (hnorm hz).le) hz₁

end Monotonicity
