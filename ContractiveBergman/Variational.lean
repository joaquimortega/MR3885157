/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Defs
public import ContractiveBergman.Variational.Radial
import ContractiveBergman.OneVar
import ContractiveBergman.Variational.Rearrangement

/-!
# The variational problem of Section 2: Lemma 5

The sharp Sobolev inequality of the hyperbolic plane (`sobolev_inequality`) and Lemma 5 (`lemma5`):
for `α > 1` the functional (11), under the constraint (12), has a minimiser which is smooth in the
disc, namely `(1 - |w|²)^{α/2}`.

The inequality is proved for smooth functions with compact support by decreasing rearrangement
(`exists_hypRearrangement`) and the one-dimensional inequality `radial_sobolev`, and passed to
`W^{1,2}(𝔻)` by Fatou's lemma. The minimiser is approximated by smooth cut-offs.

Reference: O. F. Brevig, J. Ortega-Cerdà, K. Seip and J. Zhao, *Contractive inequalities for Hardy
spaces*, Lemma 5 (MR3885157).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ContDiff Topology

namespace ContractiveBergman

variable {α : ℝ}

/-- `u` belongs to the Sobolev space `W^{1,2}(𝔻)` of the hyperbolic plane, with gradient `G`: it is
the limit of smooth functions with compact support in the disc, in the norm
`(∫ |u|² dμ + ∫ |∇_H u|² dμ)^{1/2}`. -/
def IsSobolevPair (u : ℂ → ℝ) (G : ℂ → ℂ →L[ℝ] ℝ) : Prop :=
  ∃ U : ℕ → ℂ → ℝ, (∀ n, ContDiff ℝ ∞ (U n) ∧ HasCompactSupport (U n) ∧ tsupport (U n) ⊆ ball 0 1) ∧
    Tendsto (fun n ↦ eLpNorm (U n - u) 2 moebiusMeasure) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ eLpNorm (fderiv ℝ (U n) - G) 2 (volume.restrict (ball 0 1))) atTop (𝓝 0)

/-- The functional (11), `(α-2)/(α-1) ∫ |u|² dμ + 4/(α(α-1)) ∫ |∇_H u|² dμ`, for a function `u` with
gradient `G`. -/
def sobolevEnergy (α : ℝ) (u : ℂ → ℝ) (G : ℂ → ℂ →L[ℝ] ℝ) : ℝ :=
  (α - 2) / (α - 1) * ∫ w, u w ^ 2 ∂moebiusMeasure +
    4 / (α * (α - 1)) * ∫ w, ((1 - ‖w‖ ^ 2) / 2 * ‖G w‖) ^ 2 ∂moebiusMeasure

/-- The constraint (12), `α ∫ |u|^{2q/p} dμ = 1`, where `2q/p = 2(α+1)/α`. -/
def IsNormalizedSobolev (α : ℝ) (u : ℂ → ℝ) : Prop :=
  ENNReal.ofReal α * ∫⁻ w, ‖u w‖ₑ ^ (2 * (α + 1) / α) ∂moebiusMeasure = 1

/-! ### The measure `μ` -/

private lemma integrable_moebiusMeasure {f : ℂ → ℝ} (hf : Continuous f) {K : Set ℂ}
    (hK : IsCompact K) (h : K ⊆ ball 0 1) (h0 : ∀ w ∉ K, f w = 0) :
    Integrable f moebiusMeasure := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hf.continuousOn
  have h1 : IntegrableOn f K moebiusMeasure :=
    Measure.integrableOn_of_bounded (moebiusMeasure_lt_top_of_isCompact hK h).ne
      hf.aestronglyMeasurable
      (ae_restrict_of_forall_mem hK.measurableSet hC)
  exact (integrableOn_iff_integrable_of_support_subset
    fun w hw ↦ by_contra fun hwK ↦ hw (h0 w hwK)).1 h1

private lemma ae_moebiusMeasure_mem_ball : ∀ᵐ w ∂moebiusMeasure, w ∈ ball (0 : ℂ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_ball)

/-- The Dirichlet integral is conformally invariant: it is Euclidean, up to a constant. -/
private lemma integral_hypGrad_sq (G : ℂ → ℂ →L[ℝ] ℝ) :
    ∫ w, ((1 - ‖w‖ ^ 2) / 2 * ‖G w‖) ^ 2 ∂moebiusMeasure =
      (4 * Real.pi)⁻¹ * ∫ w in ball 0 1, ‖G w‖ ^ 2 := by
  rw [moebiusMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  have h := one_sub_sq_norm_pos (mem_ball_zero_iff.1 hw)
  have := Real.pi_pos
  rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]
  field_simp
  ring

/-! ### The inequality for smooth functions -/

private lemma enorm_rpow_eq_ofReal (x : ℝ) {k : ℝ} (hk : 0 ≤ k) :
    ‖x‖ₑ ^ k = ENNReal.ofReal (|x| ^ k) := by
  rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hk]

/-- The sharp inequality for smooth functions with compact support, by rearrangement. -/
private lemma sobolev_smooth (hα : 1 < α) {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u)
    (hcs : HasCompactSupport u) (hsub : tsupport u ⊆ ball 0 1) :
    (ENNReal.ofReal α * ∫⁻ w, ‖u w‖ₑ ^ (2 * (α + 1) / α) ∂moebiusMeasure) ^ (α / (α + 1)) ≤
      ENNReal.ofReal (4 / α * ((∫ w, hypGradNorm u w ^ 2 ∂moebiusMeasure) +
        α * (α - 2) / 4 * ∫ w, u w ^ 2 ∂moebiusMeasure)) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  set s := 2 * (α + 1) / α with hs
  have hs0 : 0 < s := by positivity
  obtain ⟨v, M, C, hv, h0, hC, hM, hL, hder, heq⟩ := exists_hypRearrangement hu hcs hsub
  have hFint : Integrable (fun w ↦ hypGradNorm u w ^ 2) moebiusMeasure := by
    have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
    refine integrable_moebiusMeasure (by unfold hypGradNorm; fun_prop) hcs hsub fun w hw ↦ ?_
    have : fderiv ℝ u w = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hw (tsupport_fderiv_subset ℝ h)
    simp [hypGradNorm, this]
  have huint : Integrable (fun w ↦ u w ^ 2) moebiusMeasure :=
    integrable_moebiusMeasure (hu.continuous.pow 2) hcs hsub fun w hw ↦ by
      simp [image_eq_zero_of_notMem_tsupport hw]
  have hsint : Integrable (fun w ↦ |u w| ^ s) moebiusMeasure :=
    integrable_moebiusMeasure (hu.continuous.abs.rpow_const fun _ ↦ Or.inr hs0.le) hcs hsub
      fun w hw ↦ by simp [image_eq_zero_of_notMem_tsupport hw, Real.zero_rpow hs0.ne']
  have hFl := ofReal_integral_eq_lintegral_ofReal hFint (ae_of_all _ fun _ ↦ sq_nonneg _)
  have hD := ne_top_of_le_ne_top (hFl ▸ ENNReal.ofReal_ne_top) hder
  have hDle : (∫⁻ σ in Ioi 0, ENNReal.ofReal (σ * (1 + σ) * deriv v σ ^ 2)).toReal ≤
      ∫ w, hypGradNorm u w ^ 2 ∂moebiusMeasure :=
    ENNReal.toReal_le_of_le_ofReal (integral_nonneg fun _ ↦ sq_nonneg _) (hder.trans hFl.ge)
  -- the integrals of the powers
  have hpow : ∀ k : ℝ, 0 < k → Integrable (fun w ↦ |u w| ^ k) moebiusMeasure →
      ∫ σ in Ioi 0, v σ ^ k = ∫ w, |u w| ^ k ∂moebiusMeasure := by
    intro k hk hint
    have hvm : AEStronglyMeasurable (fun σ ↦ v σ ^ k) (volume.restrict (Ioi 0)) :=
      ((aemeasurable_restrict_of_antitoneOn measurableSet_Ioi hv).pow_const k).aestronglyMeasurable
    rw [integral_eq_lintegral_of_nonneg_ae
        (ae_restrict_of_forall_mem measurableSet_Ioi fun σ hσ ↦ Real.rpow_nonneg (h0 σ hσ) _) hvm,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) hint.aestronglyMeasurable,
      heq k hk]
  have h2 : ∫ σ in Ioi 0, v σ ^ 2 = ∫ w, u w ^ 2 ∂moebiusMeasure := by
    have h := hpow 2 two_pos (by simpa only [Real.rpow_two, sq_abs] using huint)
    simpa only [Real.rpow_two, sq_abs] using h
  have key := radial_sobolev hα hv h0 hC hM hL hD
  rw [← hs, hpow s hs0 hsint, h2] at key
  set I := ∫ w, |u w| ^ s ∂moebiusMeasure with hI
  have hI0 : 0 ≤ I := integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _
  have hIl : ∫⁻ w, ‖u w‖ₑ ^ s ∂moebiusMeasure = ENNReal.ofReal I := by
    rw [hI, ofReal_integral_eq_lintegral_ofReal hsint
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
    exact lintegral_congr fun w ↦ enorm_rpow_eq_ofReal _ hs0.le
  rw [hIl, ← ENNReal.ofReal_mul hα0.le,
    ENNReal.ofReal_rpow_of_nonneg (mul_nonneg hα0.le hI0) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [div_mul_eq_mul_div, le_div_iff₀ hα0]
  linarith

/-! ### Passage to the limit -/

private lemma tendsto_integral_norm_sq {E : Type*} [NormedAddCommGroup E] {m : Measure ℂ}
    {f : ℕ → ℂ → E} {g : ℂ → E} (hf : ∀ n, MemLp (f n) 2 m) (hg : MemLp g 2 m)
    (h : Tendsto (fun n ↦ eLpNorm (f n - g) 2 m) atTop (𝓝 0)) :
    Tendsto (fun n ↦ ∫ x, ‖f n x‖ ^ 2 ∂m) atTop (𝓝 (∫ x, ‖g x‖ ^ 2 ∂m)) := by
  have key : ∀ (k : ℂ → E) (hk : MemLp k 2 m), ‖hk.toLp k‖ ^ 2 = ∫ x, ‖k x‖ ^ 2 ∂m := by
    intro k hk
    have h0 : 0 ≤ ∫ x, ‖k x‖ ^ 2 ∂m := integral_nonneg fun _ ↦ sq_nonneg _
    rw [Lp.norm_toLp, hk.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top]
    simp only [ENNReal.toReal_ofNat, Real.rpow_two]
    rw [ENNReal.toReal_ofReal (Real.rpow_nonneg h0 _), ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have h1 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' f hf g hg).2 h
  simpa only [key] using h1.norm.pow 2

private lemma memLp_of_tendsto {E : Type*} [NormedAddCommGroup E] {m : Measure ℂ}
    {f : ℕ → ℂ → E} {g : ℂ → E} (hf : ∀ n, MemLp (f n) 2 m)
    (h : Tendsto (fun n ↦ eLpNorm (f n - g) 2 m) atTop (𝓝 0)) : MemLp g 2 m := by
  obtain ⟨n, hn⟩ := (h.eventually_lt_const ENNReal.zero_lt_top).exists
  have : AEStronglyMeasurable (f n - g) m := by
    by_contra hc
    rw [eLpNorm_of_not_aestronglyMeasurable hc] at hn
    exact hn.false
  have h1 : MemLp (f n - g) 2 m := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 hn
  simpa using (hf n).sub h1

/-- The sharp Sobolev inequality behind Lemma 5: the functional (11) is at least `1 / (α - 1)` times
the power `2/s` of `α ∫ |u|^s dμ`, `s = 2(α+1)/α`. -/
theorem sobolev_inequality (hα : 1 < α) {u : ℂ → ℝ} {G : ℂ → ℂ →L[ℝ] ℝ} (h : IsSobolevPair u G) :
    (ENNReal.ofReal α * ∫⁻ w, ‖u w‖ₑ ^ (2 * (α + 1) / α) ∂moebiusMeasure) ^ (α / (α + 1)) ≤
      ENNReal.ofReal ((α - 1) * sobolevEnergy α u G) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : α - 1 ≠ 0 := (sub_pos.2 hα).ne'
  obtain ⟨U, hU, hUu, hUG⟩ := h
  set s := 2 * (α + 1) / α
  set θ := α / (α + 1)
  have hθ0 : 0 < θ := by positivity
  have hUm : ∀ n, MemLp (U n) 2 moebiusMeasure := fun n ↦ by
    obtain ⟨h1, h2, h3⟩ := hU n
    rw [memLp_two_iff_integrable_sq h1.continuous.aestronglyMeasurable]
    exact integrable_moebiusMeasure (h1.continuous.pow 2) h2 h3 fun w hw ↦ by
      simp [image_eq_zero_of_notMem_tsupport hw]
  have hGm : ∀ n, MemLp (fderiv ℝ (U n)) 2 (volume.restrict (ball 0 1)) := fun n ↦ by
    obtain ⟨h1, h2, _⟩ := hU n
    exact ((h1.continuous_fderiv (by simp)).memLp_of_hasCompactSupport (h2.fderiv ℝ)).restrict _
  have hu := memLp_of_tendsto hUm hUu
  have hG := memLp_of_tendsto hGm hUG
  set E : ℕ → ℝ := fun n ↦ (∫ w, hypGradNorm (U n) w ^ 2 ∂moebiusMeasure) +
    α * (α - 2) / 4 * ∫ w, U n w ^ 2 ∂moebiusMeasure with hE
  set E0 : ℝ := (4 * Real.pi)⁻¹ * (∫ w in ball 0 1, ‖G w‖ ^ 2) +
    α * (α - 2) / 4 * ∫ w, u w ^ 2 ∂moebiusMeasure with hE0
  have hlim : Tendsto E atTop (𝓝 E0) := by
    have h1 := tendsto_integral_norm_sq hUm hu hUu
    simp only [Real.norm_eq_abs, sq_abs] at h1
    have h2 := tendsto_integral_norm_sq hGm hG hUG
    refine ((h2.const_mul (4 * Real.pi)⁻¹).add (h1.const_mul (α * (α - 2) / 4))).congr fun n ↦ ?_
    simp only [hE, hypGradNorm, integral_hypGrad_sq]
  have htarget : (α - 1) * sobolevEnergy α u G = 4 / α * E0 := by
    rw [sobolevEnergy, integral_hypGrad_sq, hE0]
    field_simp
    ring
  rw [htarget]
  -- an almost everywhere convergent subsequence, and Fatou's lemma
  obtain ⟨φ, hφ, hae⟩ :=
    (tendstoInMeasure_of_tendsto_eLpNorm two_ne_zero hUu).exists_seq_tendsto_ae
  set c : ℕ → ℝ≥0∞ := fun k ↦ ENNReal.ofReal (4 / α * E (φ k)) ^ θ⁻¹ / ENNReal.ofReal α
  have hbound : ∀ k, ∫⁻ w, ‖U (φ k) w‖ₑ ^ s ∂moebiusMeasure ≤ c k := by
    intro k
    obtain ⟨h1, h2, h3⟩ := hU (φ k)
    have h4 := (ENNReal.le_rpow_inv_iff hθ0).2 (sobolev_smooth hα h1 h2 h3)
    refine (ENNReal.le_div_iff_mul_le (Or.inl ?_) (Or.inl ENNReal.ofReal_ne_top)).2 ?_
    · exact (ENNReal.ofReal_pos.2 hα0).ne'
    · rwa [mul_comm]
  have hc : Tendsto c atTop (𝓝 (ENNReal.ofReal (4 / α * E0) ^ θ⁻¹ / ENNReal.ofReal α)) := by
    refine ENNReal.Tendsto.div_const (Tendsto.ennrpow_const _ (ENNReal.tendsto_ofReal
      ((hlim.comp hφ.tendsto_atTop).const_mul _))) (Or.inr ?_)
    exact (ENNReal.ofReal_pos.2 hα0).ne'
  have hfatou : ∫⁻ w, ‖u w‖ₑ ^ s ∂moebiusMeasure ≤
      ENNReal.ofReal (4 / α * E0) ^ θ⁻¹ / ENNReal.ofReal α := by
    have h1 : ∫⁻ w, ‖u w‖ₑ ^ s ∂moebiusMeasure =
        ∫⁻ w, liminf (fun k ↦ ‖U (φ k) w‖ₑ ^ s) atTop ∂moebiusMeasure := by
      refine lintegral_congr_ae (hae.mono fun w hw ↦ ?_)
      exact ((Tendsto.ennrpow_const s hw.eNorm).liminf_eq).symm
    rw [h1, ← hc.liminf_eq]
    refine (lintegral_liminf_le' fun k ↦ ?_).trans
      (liminf_le_liminf (Eventually.of_forall hbound))
    exact (hUm (φ k)).aestronglyMeasurable.eNorm.pow_const _
  refine (ENNReal.le_rpow_inv_iff hθ0).1 ?_
  rw [mul_comm]
  exact (ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hα0).ne')
    (Or.inl ENNReal.ofReal_ne_top)).1 hfatou

/-! ### The minimizer -/

/-- The minimizer `(1 - |w|²)^{α/2}`. -/
private def groundState (α : ℝ) (w : ℂ) : ℝ := (1 - ‖w‖ ^ 2) ^ (α / 2)

private lemma lintegral_one_sub_sq_rpow {β : ℝ} (hβ : -1 < β) :
    ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ β) =
      ENNReal.ofReal (Real.pi / (β + 1)) := by
  have hβ1 : 0 < β + 1 := by linarith
  have h := (isProbabilityMeasure_bergmanMeasure (β + 2)).measure_univ
  rw [bergmanMeasure, ite_eq_right (by linarith), discMeasure,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] at h
  have e : ∀ w : ℂ, ENNReal.ofReal ((β + 2 - 1) / Real.pi * (1 - ‖w‖ ^ 2) ^ (β + 2 - 2)) =
      ENNReal.ofReal ((β + 1) / Real.pi) * ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ β) := by
    intro w
    rw [← ENNReal.ofReal_mul (by positivity), add_sub_cancel_right,
      show β + 2 - 1 = β + 1 by ring]
  simp_rw [e] at h
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, mul_comm] at h
  rw [ENNReal.eq_inv_of_mul_eq_one_left h, ← ENNReal.ofReal_inv_of_pos (by positivity),
    inv_div]

private lemma integrableOn_one_sub_sq_rpow {β : ℝ} (hβ : -1 < β) :
    IntegrableOn (fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ β) (ball 0 1) := by
  have hm : Measurable fun w : ℂ ↦ (1 - ‖w‖ ^ 2) ^ β := by fun_prop
  refine (lintegral_ofReal_ne_top_iff_integrable hm.aestronglyMeasurable ?_).1 ?_
  · exact ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦
      Real.rpow_nonneg (one_sub_sq_norm_pos (mem_ball_zero_iff.1 hw)).le _
  · rw [lintegral_one_sub_sq_rpow hβ]
    exact ENNReal.ofReal_ne_top

private lemma integral_one_sub_sq_rpow {β : ℝ} (hβ : -1 < β) :
    ∫ w in ball (0 : ℂ) 1, (1 - ‖w‖ ^ 2) ^ β = Real.pi / (β + 1) := by
  have hβ1 : 0 < β + 1 := by linarith
  rw [integral_eq_lintegral_of_nonneg_ae (ae_restrict_of_forall_mem measurableSet_ball
      fun w hw ↦ Real.rpow_nonneg (one_sub_sq_norm_pos (mem_ball_zero_iff.1 hw)).le _)
      (integrableOn_one_sub_sq_rpow hβ).aestronglyMeasurable,
    lintegral_one_sub_sq_rpow hβ, ENNReal.toReal_ofReal (by positivity)]

private lemma lintegral_moebius_rpow {β : ℝ} (hβ : -1 < β) :
    ∫⁻ w, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (β + 2)) ∂moebiusMeasure =
      ENNReal.ofReal (β + 1)⁻¹ := by
  have hβ1 : 0 < β + 1 := by linarith
  have := Real.pi_pos
  rw [moebiusMeasure, lintegral_withDensity_eq_lintegral_mul _ (by fun_prop) (by fun_prop)]
  have e : ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal (Real.pi * (1 - ‖w‖ ^ 2) ^ 2)⁻¹ *
        ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (β + 2)) =
      ∫⁻ w in ball (0 : ℂ) 1, ENNReal.ofReal Real.pi⁻¹ *
        ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ β) := by
    refine setLIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
    have h := one_sub_sq_norm_pos (mem_ball_zero_iff.1 hw)
    rw [← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), Real.rpow_add h, Real.rpow_two]
    congr 1
    field_simp
  simp only [Pi.mul_apply]
  rw [e, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, lintegral_one_sub_sq_rpow hβ,
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  field_simp

private lemma hasFDerivAt_groundState {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    HasFDerivAt (𝕜 := ℝ) (groundState α)
      ((α / 2 * (1 - ‖w‖ ^ 2) ^ (α / 2 - 1)) • -(2 • innerSL ℝ w)) w := by
  have h := ((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_sub 1).rpow_const (p := α / 2)
    (Or.inl (one_sub_sq_norm_pos (mem_ball_zero_iff.1 hw)).ne')
  unfold groundState
  exact h

private lemma norm_fderiv_groundState (hα : 0 < α) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖fderiv ℝ (groundState α) w‖ = α * ‖w‖ * (1 - ‖w‖ ^ 2) ^ (α / 2 - 1) := by
  have h := Real.rpow_nonneg (one_sub_sq_norm_pos (mem_ball_zero_iff.1 hw)).le (α / 2 - 1)
  rw [(hasFDerivAt_groundState hw).fderiv, norm_smul, norm_neg, ← Nat.cast_smul_eq_nsmul ℝ,
    norm_smul, innerSL_apply_norm, Real.norm_of_nonneg (by positivity), Real.norm_natCast]
  push_cast
  ring

private lemma contDiffAt_groundState {w : ℂ} (hw : 0 < 1 - ‖w‖ ^ 2) :
    ContDiffAt ℝ ∞ (groundState α) w :=
  (contDiffAt_const.sub (contDiff_norm_sq ℝ).contDiffAt).rpow_const_of_ne hw.ne'

private lemma groundState_sq {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    groundState α w ^ 2 = (1 - ‖w‖ ^ 2) ^ α := by
  rw [groundState, ← Real.rpow_two,
    ← Real.rpow_mul (one_sub_sq_norm_pos (mem_ball_zero_iff.1 hw)).le]
  congr 1
  ring

private lemma isNormalizedSobolev_groundState (hα : 1 < α) :
    IsNormalizedSobolev α (groundState α) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have e : ∫⁻ w, ‖groundState α w‖ₑ ^ (2 * (α + 1) / α) ∂moebiusMeasure =
      ∫⁻ w, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (α - 1 + 2)) ∂moebiusMeasure := by
    refine lintegral_congr_ae (ae_moebiusMeasure_mem_ball.mono fun w hw ↦ ?_)
    have h := (one_sub_sq_norm_pos (mem_ball_zero_iff.1 hw)).le
    dsimp only
    rw [enorm_rpow_eq_ofReal _ (by positivity), groundState,
      abs_of_nonneg (Real.rpow_nonneg h _), ← Real.rpow_mul h]
    congr 2
    field_simp
    ring
  rw [IsNormalizedSobolev, e, lintegral_moebius_rpow (by linarith), sub_add_cancel,
    ← ENNReal.ofReal_mul hα0.le, mul_inv_cancel₀ hα0.ne', ENNReal.ofReal_one]

private lemma sobolevEnergy_groundState (hα : 1 < α) :
    sobolevEnergy α (groundState α) (fderiv ℝ (groundState α)) = 1 / (α - 1) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  have hα1 : α - 1 ≠ 0 := (sub_pos.2 hα).ne'
  have h2 : ∫ w, groundState α w ^ 2 ∂moebiusMeasure = 1 / (α - 1) := by
    have e : ∫⁻ w, ENNReal.ofReal (groundState α w ^ 2) ∂moebiusMeasure =
        ∫⁻ w, ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (α - 2 + 2)) ∂moebiusMeasure := by
      refine lintegral_congr_ae (ae_moebiusMeasure_mem_ball.mono fun w hw ↦ ?_)
      dsimp only
      rw [groundState_sq hw, sub_add_cancel]
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ sq_nonneg _)
        (by unfold groundState; exact (by fun_prop : Measurable _).aestronglyMeasurable), e,
      lintegral_moebius_rpow (by linarith), show α - 2 + 1 = α - 1 by ring,
      ENNReal.toReal_ofReal (inv_nonneg.2 (sub_pos.2 hα).le), one_div]
  have h3 : ∫ w in ball (0 : ℂ) 1, ‖fderiv ℝ (groundState α) w‖ ^ 2 =
      α ^ 2 * (Real.pi / (α - 1) - Real.pi / α) := by
    have e : ∫ w in ball (0 : ℂ) 1, ‖fderiv ℝ (groundState α) w‖ ^ 2 =
        ∫ w in ball (0 : ℂ) 1, α ^ 2 * ((1 - ‖w‖ ^ 2) ^ (α - 2) - (1 - ‖w‖ ^ 2) ^ (α - 1)) := by
      refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
      have h := one_sub_sq_norm_pos (mem_ball_zero_iff.1 hw)
      rw [norm_fderiv_groundState hα0 hw, mul_pow, mul_pow,
        ← Real.rpow_two ((1 - ‖w‖ ^ 2) ^ (α / 2 - 1)), ← Real.rpow_mul h.le,
        show (α / 2 - 1) * 2 = α - 2 by ring, show α - 1 = α - 2 + 1 by ring,
        Real.rpow_add h (α - 2), Real.rpow_one]
      ring
    rw [e, integral_const_mul, integral_sub (integrableOn_one_sub_sq_rpow (by linarith))
      (integrableOn_one_sub_sq_rpow (by linarith)), integral_one_sub_sq_rpow (by linarith),
      integral_one_sub_sq_rpow (by linarith), show α - 2 + 1 = α - 1 by ring, sub_add_cancel]
  have := Real.pi_pos
  rw [sobolevEnergy, integral_hypGrad_sq, h2, h3]
  field_simp
  ring

/-- Domination gives convergence to `0` in `L²`. -/
private lemma tendsto_eLpNorm_two_zero {E : Type*} [NormedAddCommGroup E] {m : Measure ℂ}
    {f : ℕ → ℂ → E} {g : ℂ → ℝ≥0∞} (hf : ∀ n, AEStronglyMeasurable (f n) m)
    (hg : ∫⁻ x, g x ∂m ≠ ⊤) (hle : ∀ n, ∀ᵐ x ∂m, ‖f n x‖ₑ ^ (2 : ℝ) ≤ g x)
    (h0 : ∀ᵐ x ∂m, ∀ᶠ n in atTop, f n x = 0) :
    Tendsto (fun n ↦ eLpNorm (f n) 2 m) atTop (𝓝 0) := by
  have h1 : Tendsto (fun n ↦ ∫⁻ x, ‖f n x‖ₑ ^ (2 : ℝ) ∂m) atTop (𝓝 (∫⁻ _, 0 ∂m)) := by
    refine tendsto_lintegral_of_dominated_convergence' g
      (fun n ↦ (hf n).eNorm.pow_const _) hle hg (h0.mono fun x hx ↦ ?_)
    refine tendsto_const_nhds.congr' (hx.mono fun n hn ↦ ?_)
    simp [hn]
  rw [lintegral_zero] at h1
  have h2 := h1.ennrpow_const (1 / 2 : ℝ)
  rw [ENNReal.zero_rpow_of_pos (by norm_num)] at h2
  refine h2.congr fun n ↦ ?_
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top (hf n),
    ENNReal.toReal_ofNat]

private lemma exists_deriv_smoothTransition_le :
    ∃ K, 0 ≤ K ∧ (∀ x, ‖deriv Real.smoothTransition x‖ ≤ K) ∧
      ∀ x, 1 < x → deriv Real.smoothTransition x = 0 := by
  have h1 : ∀ x : ℝ, 1 < x → deriv Real.smoothTransition x = 0 := by
    intro x hx
    have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 1 :=
      (eventually_gt_nhds hx).mono fun y hy ↦ Real.smoothTransition.one_of_one_le hy.le
    rw [e.deriv_eq, deriv_const]
  have h0 : ∀ x : ℝ, x < 0 → deriv Real.smoothTransition x = 0 := by
    intro x hx
    have e : Real.smoothTransition =ᶠ[𝓝 x] fun _ ↦ 0 :=
      (eventually_lt_nhds hx).mono fun y hy ↦ Real.smoothTransition.zero_of_nonpos hy.le
    rw [e.deriv_eq, deriv_const]
  have hc : Continuous (deriv Real.smoothTransition) :=
    (Real.smoothTransition.contDiff (n := 1)).continuous_deriv le_rfl
  obtain ⟨K, hK⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    hc.continuousOn
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 (left_mem_Icc.2 zero_le_one))
  refine ⟨K, hK0, fun x ↦ ?_, h1⟩
  rcases lt_or_ge x 0 with hx | hx
  · simpa [h0 x hx] using hK0
  rcases lt_or_ge 1 x with hx' | hx'
  · simpa [h1 x hx'] using hK0
  exact hK x ⟨hx, hx'⟩

/-! ### The ground state belongs to `W^{1,2}` -/

/-- The argument `(n + 1) (1 - |w|²) - 1` of the cut-off. -/
private def cutoffArg (n : ℕ) (w : ℂ) : ℝ := ((n : ℝ) + 1) * (1 - ‖w‖ ^ 2) - 1

/-- A smooth cut-off which is `0` near the unit circle and tends to `1` in the disc. -/
private def cutoff (n : ℕ) (w : ℂ) : ℝ := Real.smoothTransition (cutoffArg n w)

/-- The approximations of the ground state. -/
private def groundStateApprox (α : ℝ) (n : ℕ) (w : ℂ) : ℝ := cutoff n w * groundState α w

private lemma contDiff_cutoffArg (n : ℕ) : ContDiff ℝ ∞ (cutoffArg n) :=
  (contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))).sub contDiff_const

private lemma contDiff_groundStateApprox (n : ℕ) : ContDiff ℝ ∞ (groundStateApprox α n) := by
  refine contDiff_iff_contDiffAt.2 fun w ↦ ?_
  by_cases hw : 0 < 1 - ‖w‖ ^ 2
  · exact (Real.smoothTransition.contDiff.comp (contDiff_cutoffArg n)).contDiffAt.mul
      (contDiffAt_groundState hw)
  have h1 : cutoffArg n w < 0 := by
    have := mul_nonpos_of_nonneg_of_nonpos (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)
      (not_lt.1 hw)
    rw [cutoffArg]
    linarith
  have e : groundStateApprox α n =ᶠ[𝓝 w] fun _ ↦ 0 := by
    filter_upwards [(contDiff_cutoffArg n).continuous.continuousAt.eventually_lt_const h1] with z hz
    rw [groundStateApprox, cutoff, Real.smoothTransition.zero_of_nonpos hz.le, zero_mul]
  exact contDiffAt_const.congr_of_eventuallyEq e

private lemma tsupport_groundStateApprox_subset (n : ℕ) :
    tsupport (groundStateApprox α n) ⊆ ball 0 1 := by
  have h : tsupport (groundStateApprox α n) ⊆ {w | ‖w‖ ^ 2 ≤ 1 - 1 / ((n : ℝ) + 1)} := by
    refine closure_minimal (fun w hw ↦ ?_) (isClosed_le (by fun_prop) continuous_const)
    have h1 : 0 < cutoffArg n w := by
      by_contra! h
      exact hw (by rw [groundStateApprox, cutoff, Real.smoothTransition.zero_of_nonpos h, zero_mul])
    have h2 : 1 / ((n : ℝ) + 1) ≤ 1 - ‖w‖ ^ 2 := by
      rw [div_le_iff₀ (by positivity), mul_comm]
      rw [cutoffArg] at h1
      linarith
    change ‖w‖ ^ 2 ≤ 1 - 1 / ((n : ℝ) + 1)
    linarith
  intro w hw
  have h1 : ‖w‖ ^ 2 ≤ 1 - 1 / ((n : ℝ) + 1) := h hw
  have h2 : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  rw [mem_ball_zero_iff]
  exact (pow_lt_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 (by linarith)

/-- Near a point of the disc the cut-off is eventually `1`. -/
private lemma eventually_groundStateApprox_eq {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ∀ᶠ n in atTop, groundStateApprox α n =ᶠ[𝓝 w] groundState α := by
  have h := one_sub_sq_norm_pos (mem_ball_zero_iff.1 hw)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (2 / (1 - ‖w‖ ^ 2))]
    with n hn
  have h1 : 1 < cutoffArg n w := by
    rw [div_lt_iff₀ h] at hn
    rw [cutoffArg]
    nlinarith
  filter_upwards [(contDiff_cutoffArg n).continuous.continuousAt.eventually_const_lt h1] with z hz
  rw [groundStateApprox, cutoff, Real.smoothTransition.one_of_one_le hz.le, one_mul]

private lemma measurable_groundState : Measurable (groundState α) := by
  unfold groundState
  fun_prop

private lemma tendsto_eLpNorm_groundStateApprox_sub (hα : 1 < α) :
    Tendsto (fun n ↦ eLpNorm (groundStateApprox α n - groundState α) 2 moebiusMeasure)
      atTop (𝓝 0) := by
  refine tendsto_eLpNorm_two_zero
    (g := fun w ↦ ENNReal.ofReal ((1 - ‖w‖ ^ 2) ^ (α - 2 + 2)))
    (fun n ↦ ((contDiff_groundStateApprox n).continuous.measurable.sub
      measurable_groundState).aestronglyMeasurable) ?_ (fun n ↦ ?_) ?_
  · rw [lintegral_moebius_rpow (by linarith)]
    exact ENNReal.ofReal_ne_top
  · refine ae_moebiusMeasure_mem_ball.mono fun w hw ↦ ?_
    rw [enorm_rpow_eq_ofReal _ zero_le_two, Real.rpow_two, sq_abs, sub_add_cancel,
      ← groundState_sq hw]
    refine ENNReal.ofReal_le_ofReal (sq_le_sq.2 ?_)
    have e : (groundStateApprox α n - groundState α) w =
        -((1 - cutoff n w) * groundState α w) := by
      rw [Pi.sub_apply, groundStateApprox]
      ring
    have h1 : cutoff n w ≤ 1 := Real.smoothTransition.le_one _
    have h2 : 0 ≤ cutoff n w := Real.smoothTransition.nonneg _
    rw [e, abs_neg, abs_mul, abs_of_nonneg (sub_nonneg.2 h1)]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  · refine ae_moebiusMeasure_mem_ball.mono fun w hw ↦
      (eventually_groundStateApprox_eq (α := α) hw).mono fun n hn ↦ ?_
    rw [Pi.sub_apply, hn.eq_of_nhds, sub_self]

private lemma hasFDerivAt_cutoff (n : ℕ) (w : ℂ) :
    HasFDerivAt (𝕜 := ℝ) (cutoff n) (deriv Real.smoothTransition (cutoffArg n w) •
      (((n : ℝ) + 1) • -(2 • innerSL ℝ w))) w := by
  have hX : HasFDerivAt (𝕜 := ℝ) (cutoffArg n) (((n : ℝ) + 1) • -(2 • innerSL ℝ w)) w :=
    (((hasStrictFDerivAt_norm_sq w).hasFDerivAt.const_sub 1).const_mul _).sub_const 1
  exact ((Real.smoothTransition.contDiff (n := 1)).differentiable one_ne_zero
    _).hasDerivAt.comp_hasFDerivAt w hX

/-- The gradient of the cut-off is at most `4 K / (1 - |w|²)`, `K` a bound of the derivative of
`Real.smoothTransition`. -/
private lemma norm_fderiv_cutoff_le {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ K)
    (hK1 : ∀ x, 1 < x → deriv Real.smoothTransition x = 0) (n : ℕ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    ‖deriv Real.smoothTransition (cutoffArg n w) • (((n : ℝ) + 1) • -(2 • innerSL ℝ w))‖ *
      (1 - ‖w‖ ^ 2) ≤ 4 * K := by
  have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.1 hw).le
  have h := one_sub_sq_norm_pos (mem_ball_zero_iff.1 hw)
  by_cases h1 : 1 < cutoffArg n w
  · simp [hK1 _ h1, hK0]
  have h2 : ((n : ℝ) + 1) * (1 - ‖w‖ ^ 2) ≤ 2 := by
    rw [cutoffArg] at h1
    linarith
  rw [norm_smul, norm_smul, norm_neg, ← Nat.cast_smul_eq_nsmul ℝ, norm_smul,
    innerSL_apply_norm, Real.norm_natCast,
    Real.norm_of_nonneg (show (0 : ℝ) ≤ (n : ℝ) + 1 by positivity)]
  push_cast
  calc ‖deriv Real.smoothTransition (cutoffArg n w)‖ * (((n : ℝ) + 1) * (2 * ‖w‖)) *
        (1 - ‖w‖ ^ 2)
      = ‖deriv Real.smoothTransition (cutoffArg n w)‖ *
        (((n : ℝ) + 1) * (1 - ‖w‖ ^ 2)) * (2 * ‖w‖) := by ring
    _ ≤ K * 2 * (2 * 1) := by
        gcongr
        exact hK _
    _ = 4 * K := by ring

/-- The gradients of the approximations are dominated by `(1 - |w|²)^{α/2 - 1}`. -/
private lemma norm_fderiv_groundStateApprox_sub_le (hα : 0 < α) {K : ℝ} (hK0 : 0 ≤ K)
    (hK : ∀ x, ‖deriv Real.smoothTransition x‖ ≤ K)
    (hK1 : ∀ x, 1 < x → deriv Real.smoothTransition x = 0) (n : ℕ) {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    ‖(fderiv ℝ (groundStateApprox α n) - fderiv ℝ (groundState α)) w‖ ≤
      (2 * α + 4 * K) * (1 - ‖w‖ ^ 2) ^ (α / 2 - 1) := by
  have h := one_sub_sq_norm_pos (mem_ball_zero_iff.1 hw)
  have hw1 : ‖w‖ ≤ 1 := (mem_ball_zero_iff.1 hw).le
  set P := (1 - ‖w‖ ^ 2) ^ (α / 2 - 1) with hP
  have hP0 : 0 ≤ P := Real.rpow_nonneg h.le _
  have hu0 : groundState α w = P * (1 - ‖w‖ ^ 2) := by
    rw [hP, groundState, ← Real.rpow_add_one h.ne', sub_add_cancel]
  have hg : ‖fderiv ℝ (groundState α) w‖ ≤ α * P := by
    rw [norm_fderiv_groundState hα hw]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right hα.le hw1) hP0
  have hUd := (hasFDerivAt_cutoff n w).mul (hasFDerivAt_groundState (α := α) hw)
  rw [← (hasFDerivAt_groundState (α := α) hw).fderiv] at hUd
  have e : (fderiv ℝ (groundStateApprox α n) - fderiv ℝ (groundState α)) w =
      (cutoff n w - 1) • fderiv ℝ (groundState α) w + groundState α w •
        (deriv Real.smoothTransition (cutoffArg n w) •
          (((n : ℝ) + 1) • -(2 • innerSL ℝ w))) := by
    have e' : fderiv ℝ (groundStateApprox α n) w = _ := hUd.fderiv
    rw [Pi.sub_apply, e', sub_smul, one_smul]
    abel
  have h1 : cutoff n w ≤ 1 := Real.smoothTransition.le_one _
  have h2 : 0 ≤ cutoff n w := Real.smoothTransition.nonneg _
  have h3 : ‖cutoff n w - 1‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith
  rw [e]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul]
  have h4 : ‖cutoff n w - 1‖ * ‖fderiv ℝ (groundState α) w‖ ≤ α * P :=
    (mul_le_of_le_one_left (norm_nonneg _) h3).trans hg
  have h5 : ‖groundState α w‖ * ‖deriv Real.smoothTransition (cutoffArg n w) •
      (((n : ℝ) + 1) • -(2 • innerSL ℝ w))‖ ≤ P * (4 * K) := by
    rw [Real.norm_of_nonneg (hu0 ▸ mul_nonneg hP0 h.le), hu0, mul_assoc, mul_comm (1 - _)]
    exact mul_le_mul_of_nonneg_left (norm_fderiv_cutoff_le hK0 hK hK1 n hw) hP0
  refine (add_le_add h4 h5).trans ?_
  have : 0 ≤ α * P := mul_nonneg hα.le hP0
  linarith

private lemma tendsto_eLpNorm_fderiv_groundStateApprox_sub (hα : 1 < α) :
    Tendsto (fun n ↦ eLpNorm (fderiv ℝ (groundStateApprox α n) - fderiv ℝ (groundState α)) 2
      (volume.restrict (ball 0 1))) atTop (𝓝 0) := by
  have hα0 : 0 < α := zero_lt_one.trans hα
  obtain ⟨K, hK0, hK, hK1⟩ := exists_deriv_smoothTransition_le
  set C := 2 * α + 4 * K
  refine tendsto_eLpNorm_two_zero
    (g := fun w ↦ ENNReal.ofReal (C ^ 2 * (1 - ‖w‖ ^ 2) ^ (α - 2)))
    (fun n ↦ (((contDiff_groundStateApprox n).continuous_fderiv (by simp)).measurable.sub
      (measurable_fderiv ℝ _)).aestronglyMeasurable) ?_ (fun n ↦ ?_) ?_
  · exact ((integrableOn_one_sub_sq_rpow (by linarith)).const_mul (C ^ 2)).lintegral_lt_top.ne
  · refine ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦ ?_
    have h := one_sub_sq_norm_pos (mem_ball_zero_iff.1 hw)
    have hP2 : ((1 - ‖w‖ ^ 2) ^ (α / 2 - 1)) ^ 2 = (1 - ‖w‖ ^ 2) ^ (α - 2) := by
      rw [← Real.rpow_two, ← Real.rpow_mul h.le]
      congr 1
      ring
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two, ← hP2, ← mul_pow]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (norm_fderiv_groundStateApprox_sub_le hα0 hK0 hK hK1 n hw) 2)
  · refine ae_restrict_of_forall_mem measurableSet_ball fun w hw ↦
      (eventually_groundStateApprox_eq (α := α) hw).mono fun n hn ↦ ?_
    rw [Pi.sub_apply, hn.fderiv_eq, sub_self]

/-- The ground state is in `W^{1,2}`: cut it off near the circle. -/
private lemma isSobolevPair_groundState (hα : 1 < α) :
    IsSobolevPair (groundState α) (fderiv ℝ (groundState α)) :=
  ⟨groundStateApprox α,
    fun n ↦ ⟨contDiff_groundStateApprox n,
      (isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_tsupport _)
        ((tsupport_groundStateApprox_subset n).trans ball_subset_closedBall),
      tsupport_groundStateApprox_subset n⟩,
    tendsto_eLpNorm_groundStateApprox_sub hα,
    tendsto_eLpNorm_fderiv_groundStateApprox_sub hα⟩

/-- **Lemma 5**: the constrained variational problem given by (11) and (12) has a minimizer that is
smooth in `𝔻`. -/
theorem lemma5 (hα : 1 < α) :
    ∃ u : ℂ → ℝ, ContDiffOn ℝ ∞ u (ball 0 1) ∧ IsSobolevPair u (fderiv ℝ u) ∧
      IsNormalizedSobolev α u ∧ ∀ (v : ℂ → ℝ) (G : ℂ → ℂ →L[ℝ] ℝ), IsSobolevPair v G →
        IsNormalizedSobolev α v → sobolevEnergy α u (fderiv ℝ u) ≤ sobolevEnergy α v G := by
  refine ⟨groundState α,
      fun w hw ↦ (contDiffAt_groundState
        (one_sub_sq_norm_pos (mem_ball_zero_iff.1 hw))).contDiffWithinAt,
    isSobolevPair_groundState hα, isNormalizedSobolev_groundState hα, fun v G hv hn ↦ ?_⟩
  have h := sobolev_inequality hα hv
  rw [IsNormalizedSobolev] at hn
  rw [hn, ENNReal.one_rpow, ENNReal.one_le_ofReal] at h
  rwa [sobolevEnergy_groundState hα, div_le_iff₀' (sub_pos.2 hα)]

end ContractiveBergman
