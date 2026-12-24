/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.OneVar
public import Monotonicity.Applications.SU11

/-!
# Contractive inclusions of Bergman spaces: Theorem 1 and Corollaries 2 and 3
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {α β p q : ℝ} {f : ℂ → ℂ}

/-- `extIntegral` of a function which is a.e. nonnegative is its lower integral. -/
private lemma extIntegral_of_nonneg {X : Type*} [MeasurableSpace X] {m : Measure X} {g : X → ℝ}
    (hg : ∀ᵐ x ∂m, 0 ≤ g x) :
    Monotonicity.extIntegral m g = ((∫⁻ x, ENNReal.ofReal (g x) ∂m : ℝ≥0∞) : EReal) := by
  have h : ∫⁻ x, ENNReal.ofReal (-g x) ∂m = 0 := by
    rw [lintegral_congr_ae (g := fun _ ↦ 0)]
    · simp
    · exact hg.mono fun x hx ↦ ENNReal.ofReal_of_nonpos (neg_nonpos.2 hx)
  rw [Monotonicity.extIntegral, h, EReal.coe_ennreal_zero, sub_zero]

private lemma ae_mem_ball_invariant :
    ∀ᵐ z ∂Monotonicity.discMeasure, z ∈ ball (0 : ℂ) 1 :=
  (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_ball)

private lemma discDensity_nonneg (α p : ℝ) (f : ℂ → ℂ) :
    ∀ᵐ z ∂Monotonicity.discMeasure, 0 ≤ Monotonicity.discDensity α p f z := by
  filter_upwards [ae_mem_ball_invariant] with z hz
  have hZ : 0 < 1 - ‖z‖ ^ 2 :=
    sub_pos.2 (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) two_ne_zero)
  exact mul_nonneg (by positivity) (Real.rpow_nonneg hZ.le _)

/-- The `p`-th power of the norm as a multiple of the integral of the density. -/
private lemma rpow_eq_const_mul (hα : 1 < α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm α p f ^ p = ENNReal.ofReal (α - 1) *
      ∫⁻ z, ENNReal.ofReal (Monotonicity.discDensity α p f z) ∂Monotonicity.discMeasure := by
  rw [bergmanNorm_rpow_eq_lintegral hα hp hf, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  simp only [ENNReal.ofReal_mul (sub_pos.2 hα).le]

private lemma bergmanNorm_discState (hα : 1 < α) (hp : 0 < p) {a : ℂ} (ha : ‖a‖ < 1) :
    bergmanNorm α p (Monotonicity.discState α p a) = 1 :=
  (isDiscNormalized_iff_bergmanNorm_eq_one hα hp
    (Monotonicity.differentiableOn_discState α p ha)).1
    (Monotonicity.isDiscNormalized_discState hα hp ha)

/-- The key lemma for a function of norm `1`, with the case of equality. -/
private lemma key_normalized (hα : 1 < α) (hαβ : α ≤ β) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (h1 : bergmanNorm α p f = 1) :
    bergmanNorm β (p * β / α) f ≤ 1 ∧
      (α < β → bergmanNorm β (p * β / α) f = 1 →
        ∃ a w : ℂ, ‖a‖ < 1 ∧ ‖w‖ = 1 ∧
          ∀ z, ‖z‖ < 1 → f z = w * Monotonicity.discState α p a z) := by
  have hα0 : 0 < α := one_pos.trans hα
  have hβ : 1 < β := hα.trans_le hαβ
  set q := p * β / α
  have hq0 : 0 < q := div_pos (mul_pos hp (one_pos.trans hβ)) hα0
  set s := β / α with hs
  have hs1 : 1 ≤ s := (one_le_div hα0).2 hαβ
  have hs0 : 0 < s := one_pos.trans_le hs1
  set G : ℝ → ℝ := fun x ↦ x ^ s with hG
  have hGc : ConvexOn ℝ (Icc 0 1) G :=
    (convexOn_rpow hs1).subset Icc_subset_Ici_self (convex_Icc 0 1)
  have hGcont : ContinuousOn G (Icc 0 1) := (Real.continuous_rpow_const hs0.le).continuousOn
  have hG0 : G 0 = 0 := Real.zero_rpow hs0.ne'
  have hnorm := (isDiscNormalized_iff_bergmanNorm_eq_one hα hp hf).2 h1
  have h43 := Monotonicity.theorem4_3 hα hp hGc hGcont hG0 hf hnorm
  have h0 : ‖(0 : ℂ)‖ < 1 := by simp
  -- `G` of the density of `f` and of the coherent state at `0`
  have hGf : (fun z ↦ G (Monotonicity.discDensity α p f z)) =ᵐ[Monotonicity.discMeasure]
      Monotonicity.discDensity β q f := by
    filter_upwards [ae_mem_ball_invariant] with z hz
    have hZ : 0 < 1 - ‖z‖ ^ 2 :=
      sub_pos.2 (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) two_ne_zero)
    simp only [hG, Monotonicity.discDensity]
    rw [Real.mul_rpow (by positivity) (Real.rpow_nonneg hZ.le _), ← Real.rpow_mul (norm_nonneg _),
      ← Real.rpow_mul hZ.le, hs, mul_div_cancel₀ _ hα0.ne', ← mul_div_assoc]
  have hG₀ : (fun z ↦ G (Monotonicity.discDensity α p (Monotonicity.discState α p 0) z))
      =ᵐ[Monotonicity.discMeasure]
      Monotonicity.discDensity β q (Monotonicity.discState β q 0) := by
    filter_upwards [ae_mem_ball_invariant] with z hz
    have hZ : 0 < 1 - ‖z‖ ^ 2 :=
      sub_pos.2 (pow_lt_one₀ (norm_nonneg _) (mem_ball_zero_iff.1 hz) two_ne_zero)
    have h (a b : ℝ) : Monotonicity.discState a b 0 z = 1 := by
      simp [Monotonicity.discState]
    simp only [hG, Monotonicity.discDensity, h, norm_one, Real.one_rpow, one_mul]
    rw [← Real.rpow_mul hZ.le, hs, mul_div_cancel₀ _ hα0.ne']
  have hEf : Monotonicity.extIntegral Monotonicity.discMeasure
        (fun z ↦ G (Monotonicity.discDensity α p f z)) =
      ((∫⁻ z, ENNReal.ofReal (Monotonicity.discDensity β q f z)
        ∂Monotonicity.discMeasure : ℝ≥0∞) : EReal) := by
    rw [extIntegral_of_nonneg]
    · exact congrArg _ (lintegral_congr_ae (hGf.fun_comp ENNReal.ofReal))
    filter_upwards [hGf, discDensity_nonneg β q f] with z hz h
    rwa [hz]
  have hE₀ : Monotonicity.extIntegral Monotonicity.discMeasure
        (fun z ↦ G (Monotonicity.discDensity α p (Monotonicity.discState α p 0) z)) =
      ((∫⁻ z, ENNReal.ofReal (Monotonicity.discDensity β q (Monotonicity.discState β q 0) z)
        ∂Monotonicity.discMeasure : ℝ≥0∞) : EReal) := by
    rw [extIntegral_of_nonneg]
    · exact congrArg _ (lintegral_congr_ae (hG₀.fun_comp ENNReal.ofReal))
    filter_upwards [hG₀, discDensity_nonneg β q (Monotonicity.discState β q 0)] with z hz h
    rwa [hz]
  have hN₀ := rpow_eq_const_mul hβ hq0 (Monotonicity.differentiableOn_discState β q h0)
  rw [bergmanNorm_discState hβ hq0 h0, ENNReal.one_rpow] at hN₀
  have hN := rpow_eq_const_mul hβ hq0 hf
  refine ⟨?_, fun hlt heq ↦ ?_⟩
  · have h := h43.1 0 h0
    rw [hEf, hE₀, EReal.coe_ennreal_le_coe_ennreal_iff] at h
    refine (ENNReal.rpow_le_rpow_iff hq0).1 ?_
    rw [ENNReal.one_rpow, hN, hN₀]
    exact mul_le_mul_right h _
  have hlin : ¬ Monotonicity.IsLinearOn G 1 := by
    rintro ⟨a, ha⟩
    have h2 := ha 1 (right_mem_Icc.2 zero_le_one)
    have h3 := ha (1 / 2) ⟨by norm_num, by norm_num⟩
    simp only [hG, Real.one_rpow, mul_one] at h2 h3
    rw [← h2, one_mul] at h3
    have h4 : (1 / 2 : ℝ) ^ s < (1 / 2 : ℝ) ^ (1 : ℝ) :=
      Real.rpow_lt_rpow_of_exponent_gt (by norm_num) (by norm_num) ((one_lt_div hα0).2 hlt)
    rw [Real.rpow_one] at h4
    exact h4.ne h3
  refine h43.2 hlin 0 h0 ?_ ?_
  · rw [hEf, hE₀, EReal.coe_ennreal_eq_coe_ennreal_iff]
    rw [heq, ENNReal.one_rpow] at hN
    have hc0 : ENNReal.ofReal (β - 1) ≠ 0 := (ENNReal.ofReal_pos.2 (sub_pos.2 hβ)).ne'
    exact (ENNReal.mul_right_inj hc0 ENNReal.ofReal_ne_top).1 (hN.symm.trans hN₀)
  · rw [hEf]
    exact EReal.coe_ennreal_ne_bot _

/-- A function of norm `0` has norm `0` in every space. -/
private lemma eq_zero_of_bergmanNorm_eq_zero (hα : 1 ≤ α) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) (h0 : bergmanNorm α p f = 0) :
    EqOn f 0 (ball 0 1) := by
  intro w hw
  have h := enorm_apply_le_bergmanNorm hα hp hf (mem_ball_zero_iff.1 hw)
  rw [h0, mul_zero, nonpos_iff_eq_zero, eNorm_eq_zero] at h
  exact h

/-- Normalization of a function with a finite nonzero norm. -/
private lemma exists_normalized (hf : DifferentiableOn ℂ f (ball 0 1))
    (h0 : bergmanNorm α p f ≠ 0) (htop : bergmanNorm α p f ≠ ∞) :
    ∃ (c : ℂ) (g : ℂ → ℂ), DifferentiableOn ℂ g (ball 0 1) ∧ bergmanNorm α p g = 1 ∧
      (f = fun z ↦ c * g z) ∧ ‖c‖ₑ = bergmanNorm α p f := by
  set c : ℝ := (bergmanNorm α p f).toReal
  have hc0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (ENNReal.toReal_pos h0 htop).ne'
  have hcN : ‖(c : ℂ)‖ₑ = bergmanNorm α p f := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal htop]
  refine ⟨c, fun z ↦ (c : ℂ)⁻¹ * f z, hf.const_mul _, ?_, ?_, hcN⟩
  · rw [bergmanNorm_const_mul, eNorm_inv hc0, hcN, ENNReal.inv_mul_cancel h0 htop]
  · funext z
    rw [mul_inv_cancel_left₀ hc0]

/-- The key lemma: `‖f‖_{β, pβ/α} ≤ ‖f‖_{α, p}` for `1 < α ≤ β`. -/
private lemma bergmanNorm_key (hα : 1 < α) (hαβ : α ≤ β) (hp : 0 < p)
    (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm β (p * β / α) f ≤ bergmanNorm α p f := by
  rcases eq_or_ne (bergmanNorm α p f) ∞ with htop | htop
  · rw [htop]
    exact le_top
  rcases eq_or_ne (bergmanNorm α p f) 0 with h0 | h0
  · have hz := eq_zero_of_bergmanNorm_eq_zero hα.le hp hf h0
    have h : EqOn f (fun z ↦ 0 * f z) (ball 0 1) := fun z hzb ↦ by simp [hz hzb]
    rw [bergmanNorm_congr h, bergmanNorm_const_mul, eNorm_zero, zero_mul]
    exact zero_le
  obtain ⟨c, g, hg, hg1, hfg, hcN⟩ := exists_normalized hf h0 htop
  rw [← hcN, hfg, bergmanNorm_const_mul]
  exact mul_le_of_le_one_right' (key_normalized hα hαβ hp hg hg1).1

/-- **Theorem 1**, the inequality, for every `α > 1` (in the paper `α ≥ α₀`). -/
theorem bergmanNorm_add_one_le (hα : 1 < α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm (α + 1) (p * (α + 1) / α) f ≤ bergmanNorm α p f := by
  exact bergmanNorm_key hα (by linarith) hp hf

/-- **Theorem 1**, the case of equality, for every `α > 1` (in the paper `α > α₀`). -/
theorem bergmanNorm_add_one_eq_iff (hα : 1 < α) (hp : 0 < p) (hf : MemBergman α p f) :
    bergmanNorm (α + 1) (p * (α + 1) / α) f = bergmanNorm α p f ↔
      ∃ C ξ : ℂ, ‖ξ‖ < 1 ∧ ∀ w ∈ ball (0 : ℂ) 1,
        f w = C / (1 - conj ξ * w) ^ ((2 * α / p : ℝ) : ℂ) := by
  have hα0 : 0 < α := one_pos.trans hα
  have hβ : 1 < α + 1 := by linarith
  set q := p * (α + 1) / α with hq
  have hq0 : 0 < q := div_pos (mul_pos hp (one_pos.trans hβ)) hα0
  have hfd := hf.differentiableOn
  have hexp : (α + 1) / q = α / p := by
    rw [hq]
    have := hα0.ne'
    have := (one_pos.trans hβ).ne'
    field_simp
  have hstate (a : ℂ) : Monotonicity.discState (α + 1) q a = Monotonicity.discState α p a := by
    funext z
    simp only [Monotonicity.discState, mul_div_assoc, hexp]
  constructor
  · intro heq
    rcases eq_or_ne (bergmanNorm α p f) 0 with h0 | h0
    · refine ⟨0, 0, by simp, fun w hw ↦ ?_⟩
      rw [zero_div, eq_zero_of_bergmanNorm_eq_zero hα.le hp hfd h0 hw, Pi.zero_apply]
    have htop := hf.norm_lt_top.ne
    obtain ⟨c, g, hg, hg1, hfg, hcN⟩ := exists_normalized hfd h0 htop
    have hg2 : bergmanNorm (α + 1) q g = 1 := by
      have h : bergmanNorm (α + 1) q f = ‖c‖ₑ * bergmanNorm (α + 1) q g := by
        rw [hfg, bergmanNorm_const_mul]
      rw [heq, ← hcN] at h
      have hc0 : ‖c‖ₑ ≠ 0 := hcN ▸ h0
      exact (ENNReal.mul_right_inj hc0 eNorm_ne_top).1 (h.symm.trans (mul_one _).symm)
    obtain ⟨a, w, ha, _, hgw⟩ :=
      (key_normalized hα (by linarith) hp hg hg1).2 (by linarith) hg2
    refine ⟨c * w * ((1 - ‖a‖ ^ 2) ^ (α / p) : ℝ), a, ha, fun z hz ↦ ?_⟩
    rw [hfg]
    simp only [hgw z (mem_ball_zero_iff.1 hz), Monotonicity.discState]
    ring
  · rintro ⟨C, ξ, hξ, hfC⟩
    have hZ : 0 < 1 - ‖ξ‖ ^ 2 := sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hξ two_ne_zero)
    set c : ℂ := C / ((1 - ‖ξ‖ ^ 2) ^ (α / p) : ℝ) with hc
    have h : EqOn f (fun z ↦ c * Monotonicity.discState α p ξ z) (ball 0 1) := by
      intro z hz
      have : (((1 - ‖ξ‖ ^ 2) ^ (α / p) : ℝ) : ℂ) ≠ 0 :=
        Complex.ofReal_ne_zero.2 (Real.rpow_pos_of_pos hZ _).ne'
      simp only [hfC z hz, hc, Monotonicity.discState]
      rw [← mul_div_assoc, div_mul_cancel₀ _ this]
    have h1 : bergmanNorm (α + 1) q (Monotonicity.discState α p ξ) = 1 := by
      rw [← hstate]
      exact bergmanNorm_discState hβ hq0 hξ
    rw [bergmanNorm_congr h, bergmanNorm_congr h, bergmanNorm_const_mul, bergmanNorm_const_mul,
      h1, bergmanNorm_discState hα hp hξ]

/-- The number `α₀` of the paper is greater than `1`. -/
theorem one_lt_alphaZero : 1 < alphaZero := by
  have h : (3 : ℝ) < √17 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
  unfold alphaZero
  linarith

/-- The answer to the **Question** after Theorem 1: the inclusion of `A^p_α(𝔻)` in `A^q_β(𝔻)` is
contractive whenever it exists. -/
theorem bergmanNorm_le_bergmanNorm (hp : 0 < p) (hpq : p ≤ q) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (h : q / β ≤ p / α) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm β q f ≤ bergmanNorm α p f := by
  have hα0 : 0 < α := one_pos.trans_le hα
  have hβ0 : 0 < β := one_pos.trans_le hβ
  have hq : 0 < q := hp.trans_le hpq
  set β' := α * q / p with hβ'
  have hαβ' : α ≤ β' := by
    rw [hβ', le_div_iff₀ hp]
    exact mul_le_mul_of_nonneg_left hpq hα0.le
  have hβ'β : β' ≤ β := by
    rw [hβ', div_le_iff₀ hp]
    rw [div_le_div_iff₀ hβ0 hα0] at h
    linarith
  have hqβ' : p * β' / α = q := by
    rw [hβ']
    have := hα0.ne'
    have := hp.ne'
    field_simp
  refine (bergmanNorm_antitone hq (hα.trans hαβ') hβ'β hf).trans ?_
  rcases hα.eq_or_lt with h1 | h1
  swap
  · rw [← hqβ']
    exact bergmanNorm_key h1 hαβ' hp hf
  subst h1
  refine iSup₂_le fun r hr ↦ ?_
  set g : ℂ → ℂ := fun w ↦ f (r * w)
  have hmaps : MapsTo (fun w : ℂ ↦ (r : ℂ) * w) (closedBall 0 1) (ball 0 1) := by
    intro w hw
    rw [mem_ball_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.1.le]
    exact (mul_le_of_le_one_right hr.1.le (mem_closedBall_zero_iff.1 hw)).trans_lt hr.2
  have hgc : ContinuousOn g (closedBall 0 1) := hf.continuousOn.comp (by fun_prop) hmaps
  have hgd : DifferentiableOn ℂ g (ball 0 1) :=
    hf.comp (by fun_prop) (hmaps.mono_left ball_subset_closedBall)
  rw [← bergmanNorm_eq_of_continuousOn hαβ' hq hgd hgc]
  refine le_trans ?_ (bergmanNorm_dilate_le le_rfl hp hf (Ioo_subset_Icc_self hr))
  change bergmanNorm β' q g ≤ bergmanNorm 1 p g
  have hβ'1 : β' = q / p := by rw [hβ', one_mul]
  have hqp : 1 ≤ q / p := (one_le_div hp).2 hpq
  have hR : Tendsto (fun γ ↦ bergmanNorm γ p g) (𝓝[>] 1) (𝓝 (bergmanNorm 1 p g)) :=
    (continuousOn_bergmanNorm hp hgd hgc 1 self_mem_Ici).mono Ioi_subset_Ici_self
  have hL : Tendsto (fun γ ↦ bergmanNorm (γ * (q / p)) q g) (𝓝[>] 1)
      (𝓝 (bergmanNorm (q / p) q g)) := by
    have h2 : Tendsto (fun γ : ℝ ↦ γ * (q / p)) (𝓝[>] 1) (𝓝[Ici 1] (q / p)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, eventually_mem_nhdsWithin.mono fun γ hγ ↦ ?_⟩
      · have h3 := (tendsto_id (α := ℝ) (x := 𝓝 1)).mul_const (q / p)
        rw [one_mul] at h3
        exact h3.mono_left nhdsWithin_le_nhds
      · exact one_le_mul_of_one_le_of_one_le (mem_Ioi.1 hγ).le hqp
    exact (continuousOn_bergmanNorm hq hgd hgc (q / p) hqp).tendsto.comp h2
  rw [hβ'1]
  refine le_of_tendsto_of_tendsto hL hR (eventually_mem_nhdsWithin.mono fun γ hγ ↦ ?_)
  have hγ1 : 1 < γ := hγ
  have h4 : p * (γ * (q / p)) / γ = q := by
    have := (one_pos.trans hγ1).ne'
    have := hp.ne'
    field_simp
  have h5 := bergmanNorm_key hγ1 (le_mul_of_one_le_right (one_pos.trans hγ1).le hqp) hp hgd
  rwa [h4] at h5

/-- Carleman's inequality (7). -/
theorem carleman (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm 2 2 f ≤ bergmanNorm 1 1 f := by
  exact bergmanNorm_le_bergmanNorm one_pos one_le_two le_rfl one_le_two (by norm_num) hf

/-- Burbea's inequality (8). -/
theorem burbea (hp : 0 < p) (n : ℕ) (hf : DifferentiableOn ℂ f (ball 0 1)) :
    bergmanNorm (1 + n) (p * (1 + n)) f ≤ bergmanNorm 1 p f := by
  have hn : (1 : ℝ) ≤ 1 + n := le_add_of_nonneg_right n.cast_nonneg
  refine bergmanNorm_le_bergmanNorm hp (le_mul_of_one_le_right hp.le hn) le_rfl hn ?_ hf
  rw [mul_div_cancel_right₀ _ (one_pos.trans_le hn).ne', div_one]

/-- **Corollary 2**: the norms `‖f‖_{A^k_k(𝔻)}`, `k = 1, 2, …`, decrease. -/
theorem corollary2 (hf : DifferentiableOn ℂ f (ball 0 1)) :
    Antitone fun k : ℕ ↦ bergmanNorm (k + 1) (k + 1) f := by
  intro k l hkl
  have hk : (1 : ℝ) ≤ k + 1 := le_add_of_nonneg_left k.cast_nonneg
  have hl : (1 : ℝ) ≤ l + 1 := le_add_of_nonneg_left l.cast_nonneg
  have h : (k : ℝ) + 1 ≤ l + 1 := by exact_mod_cast Nat.succ_le_succ hkl
  refine bergmanNorm_le_bergmanNorm (one_pos.trans_le hk) h hk hl ?_ hf
  rw [div_self (one_pos.trans_le hl).ne', div_self (one_pos.trans_le hk).ne']

/-- **Corollary 3**. -/
theorem corollary3 (n : ℕ) {a : ℕ → ℂ}
    (hf : ∀ w ∈ ball (0 : ℂ) 1, HasSum (fun j ↦ a j * w ^ j) (f w)) :
    bergmanNorm (n + 2) 2 f = (∑' j, ‖a j‖ₑ ^ 2 / ENNReal.ofReal (binomCoeff (n + 2) j)) ^
        (1 / 2 : ℝ) ∧
      bergmanNorm (n + 2) 2 f ≤ bergmanNorm 2 (2 / (1 + n / 2)) f := by
  have : (0 : ℝ) ≤ n := n.cast_nonneg
  have h2 : (1 : ℝ) ≤ n + 2 := by linarith
  have hd := differentiableOn_of_hasSum hf
  refine ⟨?_, ?_⟩
  · rw [← bergmanNorm_two_sq h2 hf, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  have h3 : (0 : ℝ) < 1 + n / 2 := by positivity
  refine bergmanNorm_le_bergmanNorm (div_pos two_pos h3) ?_ one_le_two h2 (le_of_eq ?_) hd
  · exact div_le_self zero_le_two (le_add_of_nonneg_right (by positivity))
  · have h4 : (n : ℝ) + 2 ≠ 0 := by positivity
    have := h3.ne'
    field_simp
    ring

end ContractiveBergman
