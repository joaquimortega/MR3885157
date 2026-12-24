/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The sharp radial Sobolev inequality (Bliss)

Step 6 of the blueprint of Lemma 5. For a real number `N > 2`, `s = 2N/(N - 2)` and
`f ≥ 0` bounded, locally Lipschitz on `(0, ∞)`, positive exactly on `(0, R)`,
`N (N - 2) Z^{2/N} (∫ f^s r^{N-1})^{2/s} ≤ ∫ f'² r^{N-1}`, where `Z = ∫ (1 + r²)^{-N} r^{N-1}`.
The proof is one-dimensional optimal transport (Cordero-Erausquin, Nazaret, Villani).
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ContractiveBergman

variable {N : ℝ}

/-- The total mass `∫₀^∞ (1 + r²)^{-N} r^{N-1} dr` of the extremal profile. -/
def blissMass (N : ℝ) : ℝ := ∫ r in Ioi (0 : ℝ), (1 + r ^ 2) ^ (-N) * r ^ (N - 1)

/-- A function `T` defined by `U (T y) = F y` with `U` strictly increasing is continuous. -/
lemma continuousAt_of_strictMonoOn_comp {U F T : ℝ → ℝ} {r : ℝ} (hU : StrictMonoOn U (Ioi 0))
    (hF : ContinuousAt F r) (hT : ∀ᶠ y in 𝓝 r, 0 < T y ∧ U (T y) = F y) : ContinuousAt T r := by
  have h0 := hT.self_of_nhds
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
  · have ha' : max a (T r / 2) < T r := max_lt ha (half_lt_self h0.1)
    have hm : 0 < max a (T r / 2) := lt_max_of_lt_right (half_pos h0.1)
    have h1 : U (max a (T r / 2)) < F r := h0.2 ▸ hU hm h0.1 ha'
    filter_upwards [hT, hF.eventually_const_lt h1] with y hy h2
    exact (le_max_left _ _).trans_lt ((hU.lt_iff_lt hm hy.1).1 (hy.2.symm ▸ h2))
  · have hb0 : 0 < b := h0.1.trans hb
    have h1 : F r < U b := h0.2 ▸ hU h0.1 hb0 hb
    filter_upwards [hT, hF.eventually_lt_const h1] with y hy h2
    exact (hU.lt_iff_lt hy.1 hb0).1 (hy.2.symm ▸ h2)

/-- The derivative of a function `T` defined by `U (T y) = F y`. -/
lemma hasDerivAt_of_comp_eventuallyEq {U F T : ℝ → ℝ} {r U' F' : ℝ} (hT : ContinuousAt T r)
    (hU : HasDerivAt U U' (T r)) (hU' : U' ≠ 0) (hF : HasDerivAt F F' r)
    (h : ∀ᶠ y in 𝓝 r, U (T y) = F y) : HasDerivAt T (F' / U') r := by
  have h1 : Tendsto (fun y ↦ dslope U (T r) (T y)) (𝓝[≠] r) (𝓝 U') := by
    have := (continuousAt_dslope_same.2 hU.differentiableAt).tendsto.comp hT.tendsto
    rw [dslope_same, hU.deriv] at this
    exact this.mono_left nhdsWithin_le_nhds
  refine hasDerivAt_iff_tendsto_slope.2 (((hasDerivAt_iff_tendsto_slope.1 hF).div h1 hU').congr' ?_)
  filter_upwards [h1.eventually_ne hU', nhdsWithin_le_nhds h, self_mem_nhdsWithin] with y hy h2 h3
  have h4 : F y - F r = (T y - T r) * dslope U (T r) (T y) := by
    rw [← h2, ← h.self_of_nhds, ← smul_eq_mul, sub_smul_dslope]
  have : y - r ≠ 0 := sub_ne_zero.2 h3
  rw [Pi.div_apply, slope_def_field, slope_def_field, h4]
  field_simp

private lemma integrableOn_one_add_sq {p q : ℝ} (hq : -1 < q) (hp : q - 2 * p < -1)
    (hp0 : 0 ≤ p) : IntegrableOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-p) * r ^ q) (Ioi 0) := by
  have hm : ∀ s : Set ℝ, AEStronglyMeasurable (fun r : ℝ ↦ (1 + r ^ 2) ^ (-p) * r ^ q)
      (volume.restrict s) := fun s ↦ by
    exact (Measurable.aestronglyMeasurable (by fun_prop))
  rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
  refine IntegrableOn.union ?_ ?_
  · have h : IntegrableOn (fun r : ℝ ↦ r ^ q) (Ioc 0 1) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
        (intervalIntegral.intervalIntegrable_rpow' hq)
    refine h.mono' (hm _) ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun r hr ↦ ?_))
    have h1 : (1 + r ^ 2) ^ (-p) ≤ 1 :=
      Real.rpow_le_one_of_one_le_of_nonpos (by nlinarith) (neg_nonpos.2 hp0)
    have h2 : 0 ≤ r ^ q := Real.rpow_nonneg hr.1.le _
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _) h2)]
    exact mul_le_of_le_one_left h2 h1
  · refine (integrableOn_Ioi_rpow_of_lt hp one_pos).mono' (hm _)
      ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr ↦ ?_))
    have hr0 : (0 : ℝ) < r := one_pos.trans hr
    rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
      (Real.rpow_nonneg hr0.le _))]
    have h1 : (1 + r ^ 2) ^ (-p) ≤ (r ^ 2) ^ (-p) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (neg_nonpos.2 hp0)
    rw [← Real.rpow_natCast_mul hr0.le] at h1
    refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr0.le _)).trans_eq ?_
    rw [← Real.rpow_add hr0]
    congr 1
    push_cast
    ring

lemma integrableOn_blissMass (hN : 0 < N) :
    IntegrableOn (fun r : ℝ ↦ (1 + r ^ 2) ^ (-N) * r ^ (N - 1)) (Ioi 0) :=
  integrableOn_one_add_sq (by linarith) (by linarith) hN.le

lemma blissMass_pos (hN : 0 < N) : 0 < blissMass N := by
  have hpos : ∀ r ∈ Ioi (0 : ℝ), 0 < (1 + r ^ 2) ^ (-N) * r ^ (N - 1) := fun r hr ↦
    mul_pos (Real.rpow_pos_of_pos (by positivity) _) (Real.rpow_pos_of_pos hr _)
  rw [blissMass, setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun r hr ↦ (hpos r hr).le))
    (integrableOn_blissMass hN)]
  have : Ioi (0 : ℝ) ⊆ Function.support (fun r ↦ (1 + r ^ 2) ^ (-N) * r ^ (N - 1)) ∩ Ioi 0 :=
    fun r hr ↦ ⟨(hpos r hr).ne', hr⟩
  exact lt_of_lt_of_le (by simp) (measure_mono this)

/-- The two identities between the moments of the extremal profile. -/
private lemma moments (hN : 2 < N) :
    ∫ r in Ioi (0 : ℝ), (1 + r ^ 2) ^ (-N) * r ^ (N + 1) = N * blissMass N / (N - 2) ∧
    ∫ r in Ioi (0 : ℝ), (1 + r ^ 2) ^ (-(N - 1)) * r ^ (N - 1) =
      2 * (N - 1) / (N - 2) * blissMass N := by
  have hN0 : 0 < N := by linarith
  set P : ℝ → ℝ := fun r ↦ (1 + r ^ 2) ^ (-(N - 1)) * r ^ N with hP
  set a := fun r : ℝ ↦ (1 + r ^ 2) ^ (-N) * r ^ (N - 1) with ha
  set b := fun r : ℝ ↦ (1 + r ^ 2) ^ (-N) * r ^ (N + 1) with hb
  set d := fun r : ℝ ↦ (1 + r ^ 2) ^ (-(N - 1)) * r ^ (N - 1) with hd
  have ia : IntegrableOn a (Ioi 0) := integrableOn_blissMass hN0
  have ib : IntegrableOn b (Ioi 0) :=
    integrableOn_one_add_sq (by linarith) (by linarith) hN0.le
  have hsplit : ∀ r > 0, d r = a r + b r := by
    intro r hr
    have h1 : (0 : ℝ) < 1 + r ^ 2 := by positivity
    simp only [ha, hb, hd]
    rw [show -(N - 1) = -N + 1 by ring, Real.rpow_add_one h1.ne',
      show N + 1 = N - 1 + (2 : ℕ) by push_cast; ring, Real.rpow_add_natCast hr.ne']
    ring
  have hder : ∀ r ∈ Ioi (0 : ℝ), HasDerivAt P (N * a r - (N - 2) * b r) r := by
    intro r (hr : 0 < r)
    have h1 : (0 : ℝ) < 1 + r ^ 2 := by positivity
    have d1 := (((hasDerivAt_pow 2 r).const_add 1).rpow_const (p := -(N - 1)) (Or.inl h1.ne'))
    have d2 := Real.hasDerivAt_rpow_const (p := N) (Or.inl hr.ne')
    refine (d1.mul d2).congr_deriv ?_
    have e1 : (1 + r ^ 2) ^ (-(N - 1)) = (1 + r ^ 2) ^ (-N) * (1 + r ^ 2) := by
      rw [← Real.rpow_add_one h1.ne']; ring_nf
    have e2 : (1 + r ^ 2) ^ (-(N - 1) - 1) = (1 + r ^ 2) ^ (-N) := by ring_nf
    have e3 : r ^ N = r ^ (N - 1) * r := by
      rw [← Real.rpow_add_one hr.ne']; ring_nf
    have e4 : r ^ (N + 1) = r ^ (N - 1) * r ^ 2 := by
      rw [← Real.rpow_add_natCast hr.ne']; push_cast; ring_nf
    simp only [ha, hb, e1, e2, e3, e4]
    push_cast
    ring
  have hc : ContinuousWithinAt P (Ici 0) 0 := by
    have c1 : Continuous fun r : ℝ ↦ (1 + r ^ 2) ^ (-(N - 1)) :=
      (continuous_const.add (continuous_pow 2)).rpow_const
        fun r ↦ Or.inl (show (0 : ℝ) < 1 + r ^ 2 by positivity).ne'
    exact (c1.mul (Real.continuous_rpow_const hN0.le)).continuousWithinAt
  have hlim : Tendsto P atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (y := N - 2) (by linarith)
    refine squeeze_zero' ?_ ?_ h
    · filter_upwards [eventually_gt_atTop 0] with r hr
      exact mul_nonneg (Real.rpow_nonneg (by positivity) _) (Real.rpow_nonneg hr.le _)
    · filter_upwards [eventually_gt_atTop 0] with r hr
      have h1 : (1 + r ^ 2) ^ (-(N - 1)) ≤ (r ^ 2) ^ (-(N - 1)) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
      rw [← Real.rpow_natCast_mul hr.le] at h1
      refine (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hr.le _)).trans_eq ?_
      rw [← Real.rpow_add hr]
      congr 1
      push_cast
      ring
  have hFTC := integral_Ioi_of_hasDerivAt_of_tendsto hc hder
    ((ia.const_mul N).sub (ib.const_mul (N - 2))) hlim
  have hP0 : P 0 = 0 := by simp [hP, Real.zero_rpow hN0.ne']
  rw [integral_sub (ia.const_mul N) (ib.const_mul (N - 2)), integral_const_mul,
    integral_const_mul, hP0, sub_zero] at hFTC
  have h2 : (0 : ℝ) < N - 2 := by linarith
  have hb' : ∫ r in Ioi 0, b r = N * blissMass N / (N - 2) := by
    rw [eq_div_iff h2.ne', blissMass]
    linear_combination -hFTC
  refine ⟨hb', ?_⟩
  rw [setIntegral_congr_fun measurableSet_Ioi hsplit, integral_add ia ib, hb']
  change blissMass N + _ = _
  field_simp
  ring

/-- The monotone transport map between two probability densities on `(0, R)` and `(0, ∞)`. -/
private lemma exists_transport {w k : ℝ → ℝ} {R : ℝ} (hR : 0 < R)
    (hwi : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable w volume a b)
    (hwc : ∀ r > 0, ContinuousAt w r) (hw0 : ∀ r ∈ Ioo 0 R, 0 < w r)
    (h1 : ∫ r in (0 : ℝ)..R, w r = 1) (hkc : Continuous k) (hk0 : ∀ t > 0, 0 < k t)
    (hGlim : Tendsto (fun t ↦ ∫ x in (0 : ℝ)..t, k x) atTop (𝓝 1)) :
    ∃ T : ℝ → ℝ, (∀ r ∈ Ioo 0 R, 0 < T r) ∧
      (∀ r ∈ Ioo 0 R, HasDerivAt T (w r / k (T r)) r) ∧ StrictMonoOn T (Ioo 0 R) ∧
      ∀ L > 0, ∃ ρ ∈ Ioo 0 R, T ρ = L := by
  set G : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, k x
  set F : ℝ → ℝ := fun t ↦ ∫ x in (0 : ℝ)..t, w x
  have hGd : ∀ t, HasDerivAt G (k t) t := fun t ↦ (hkc.integral_hasStrictDerivAt 0 t).hasDerivAt
  have hGc : Continuous G := continuous_iff_continuousAt.2 fun t ↦ (hGd t).continuousAt
  have hGm : StrictMonoOn G (Ici 0) := by
    refine strictMonoOn_of_deriv_pos (convex_Ici 0) hGc.continuousOn fun t ht ↦ ?_
    rw [interior_Ici] at ht
    rw [(hGd t).deriv]
    exact hk0 t ht
  have hGm' : StrictMonoOn G (Ioi 0) := hGm.mono Ioi_subset_Ici_self
  have hG0 : G 0 = 0 := intervalIntegral.integral_same
  have hFd : ∀ r > 0, HasDerivAt F (w r) r := by
    intro r hr
    refine intervalIntegral.integral_hasDerivAt_right (hwi 0 r le_rfl hr.le) ?_ (hwc r hr)
    exact ContinuousAt.stronglyMeasurableAtFilter isOpen_Ioi (fun x hx ↦ hwc x hx) r hr
  have hFpos : ∀ r ∈ Ioo 0 R, 0 < F r ∧ F r < 1 := by
    intro r hr
    have p : ∀ a b, 0 ≤ a → a < b → b ≤ R → 0 < ∫ x in a..b, w x := fun a b ha hab hbR ↦
      intervalIntegral.intervalIntegral_pos_of_pos_on (hwi a b ha (ha.trans hab.le))
        (fun x hx ↦ hw0 x ⟨ha.trans_lt hx.1, hx.2.trans_le hbR⟩) hab
    have hsum := intervalIntegral.integral_add_adjacent_intervals (hwi 0 r le_rfl hr.1.le)
      (hwi r R hr.1.le hR.le)
    refine ⟨p 0 r le_rfl hr.1 hr.2.le, ?_⟩
    have := p r R hr.1.le hr.2 le_rfl
    change (∫ x in (0 : ℝ)..r, w x) < 1
    linarith
  -- the transport map
  have hex : ∀ r ∈ Ioo 0 R, ∃ t, 0 < t ∧ G t = F r := by
    intro r hr
    obtain ⟨b, hb1, hb0⟩ := ((hGlim.eventually_const_lt (hFpos r hr).2).and
      (eventually_gt_atTop 0)).exists
    obtain ⟨t, ht, hGt⟩ := intermediate_value_Ioo hb0.le hGc.continuousOn
      (show F r ∈ Ioo (G 0) (G b) from ⟨hG0.symm ▸ (hFpos r hr).1, hb1⟩)
    exact ⟨t, ht.1, hGt⟩
  choose! T hT0 hTG using hex
  have hTd : ∀ r ∈ Ioo 0 R, HasDerivAt T (w r / k (T r)) r := by
    intro r hr
    have hn : Ioo 0 R ∈ 𝓝 r := Ioo_mem_nhds hr.1 hr.2
    have hev : ∀ᶠ y in 𝓝 r, 0 < T y ∧ G (T y) = F y := by
      filter_upwards [hn] with y hy using ⟨hT0 y hy, hTG y hy⟩
    have hTc := continuousAt_of_strictMonoOn_comp hGm' (hFd r hr.1).continuousAt hev
    exact hasDerivAt_of_comp_eventuallyEq hTc (hGd _) (hk0 _ (hT0 r hr)).ne' (hFd r hr.1)
      (hev.mono fun y hy ↦ hy.2)
  have hTc : ContinuousOn T (Ioo 0 R) := fun r hr ↦ (hTd r hr).continuousAt.continuousWithinAt
  have hTm : StrictMonoOn T (Ioo 0 R) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo 0 R) hTc fun r hr ↦ ?_
    rw [interior_Ioo] at hr
    rw [(hTd r hr).deriv]
    exact div_pos (hw0 r hr) (hk0 _ (hT0 r hr))
  have hFR : F R = 1 := h1
  -- `T` takes all positive values
  have hTsurj : ∀ L > 0, ∃ ρ ∈ Ioo 0 R, T ρ = L := by
    intro L hL0
    have hFc : ContinuousOn F (Icc 0 R) := by
      have := intervalIntegral.continuousOn_primitive_interval' (hwi 0 R le_rfl hR.le)
        (a := 0) left_mem_uIcc
      rwa [uIcc_of_le hR.le] at this
    have hGL : 0 < G L ∧ G L < 1 := by
      refine ⟨hG0 ▸ hGm self_mem_Ici hL0.le hL0, ?_⟩
      refine (hGm (a := L) hL0.le (b := L + 1) (mem_Ici.2 (by linarith)) (by linarith)).trans_le ?_
      refine ge_of_tendsto hGlim ?_
      filter_upwards [eventually_ge_atTop (L + 1)] with x hx
      exact hGm.monotoneOn (mem_Ici.2 (by linarith)) (mem_Ici.2 (by linarith)) hx
    have hF0 : F 0 = 0 := intervalIntegral.integral_same
    obtain ⟨ρ, hρ, hFρ⟩ := intermediate_value_Ioo hR.le hFc
      (show G L ∈ Ioo (F 0) (F R) by rw [hF0, hFR]; exact hGL)
    exact ⟨ρ, hρ, hGm'.injOn (hT0 ρ hρ) hL0 ((hTG ρ hρ).trans hFρ)⟩
  exact ⟨T, hT0, hTd, hTm, hTsurj⟩

/-- The inequality of the arithmetic and geometric means in the transport argument. -/
private lemma mean_bound {s β f t r g b : ℝ} (hN0 : 0 < N) (hN1 : 1 ≤ N)
    (hsN : s * (1 - 1 / N) = β) (hr0 : 0 < r) (hf : 0 < f) (ht : 0 < t) (hg : 0 < g)
    (hb0 : 0 < b) (e : f ^ s * r ^ (N - 1) = b * (g * t ^ (N - 1))) :
    b * (g ^ (1 - 1 / N) * t ^ (N - 1)) ≤
      1 / N * (f ^ β * ((N - 1) * r ^ (N - 2) * t + r ^ (N - 1) * b)) := by
  set a := t / r with ha
  have ha0 : 0 < a := div_pos ht hr0
  have hAM := Real.geom_mean_le_arith_mean2_weighted (w₁ := 1 - 1 / N) (w₂ := 1 / N)
    (p₁ := a) (p₂ := b) (by rw [sub_nonneg, div_le_one hN0]; linarith) (by positivity)
    ha0.le hb0.le (by ring)
  have e' : t ^ (N - 1) = a ^ (N - 1) * r ^ (N - 1) := by
    rw [← Real.mul_rpow ha0.le hr0.le, ha, div_mul_cancel₀ _ hr0.ne']
  have hfs : f ^ s = b * g * a ^ (N - 1) := by
    refine mul_right_cancel₀ (Real.rpow_pos_of_pos hr0 (N - 1)).ne' ?_
    rw [e, e']; ring
  have hQe : f ^ β = (f ^ s) ^ (1 - 1 / N) := by
    rw [← Real.rpow_mul hf.le, hsN]
  have hkey : b * (g ^ (1 - 1 / N) * t ^ (N - 1)) =
      f ^ β * r ^ (N - 1) * (a ^ (1 - 1 / N) * b ^ (1 / N)) := by
    have hl : Real.log (b * (g ^ (1 - 1 / N) * t ^ (N - 1))) =
        Real.log (f ^ β * r ^ (N - 1) * (a ^ (1 - 1 / N) * b ^ (1 / N))) := by
      rw [e', hQe, hfs]
      simp (disch := positivity) only [Real.log_mul, Real.log_rpow]
      field_simp
      ring
    have := Real.rpow_pos_of_pos hf β
    have := Real.rpow_pos_of_pos hr0 (N - 1)
    have := Real.rpow_pos_of_pos ht (N - 1)
    exact Real.log_injOn_pos (mem_Ioi.2 (by positivity)) (mem_Ioi.2 (by positivity)) hl
  have hWa : r ^ (N - 1) * a = r ^ (N - 2) * t := by
    have : r ^ (N - 1) = r ^ (N - 2) * r := by
      rw [← Real.rpow_add_one hr0.ne']; ring_nf
    rw [this, ha]; field_simp
  have h0 : 0 ≤ f ^ β * r ^ (N - 1) :=
    mul_nonneg (Real.rpow_nonneg hf.le _) (Real.rpow_nonneg hr0.le _)
  rw [hkey]
  refine (mul_le_mul_of_nonneg_left hAM h0).trans_eq ?_
  have hde : (N - 1) * r ^ (N - 2) * t = (N - 1) * (r ^ (N - 1) * a) := by
    rw [hWa]; ring
  rw [hde]
  field_simp

private lemma setLIntegral_Ioo_ofReal {a b : ℝ} {φ : ℝ → ℝ} (hab : a ≤ b)
    (hi : IntervalIntegrable φ volume a b) (h0 : ∀ r ∈ Ioo a b, 0 ≤ φ r) :
    ∫⁻ r in Ioo a b, ENNReal.ofReal (φ r) = ENNReal.ofReal (∫ r in a..b, φ r) := by
  rw [intervalIntegral.integral_of_le hab, integral_Ioc_eq_integral_Ioo,
    ofReal_integral_eq_lintegral_ofReal]
  · exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hab).1 hi
  · exact (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ h0)

/-- The integration by parts on `[ε, ρ]` with `T`, and on `[ρ, R]` with the constant `T ρ`. -/
private lemma parts_bound {f T T' : ℝ → ℝ} {β ε ρ R B L : ℝ} (hN1 : 0 < N - 1) (hβ1 : 1 ≤ β)
    (hε0 : 0 < ε) (hερ : ε < ρ) (hρR : ρ < R) (hL0 : 0 < L) (hf0 : ∀ r > 0, 0 ≤ f r)
    (hB : ∀ r > 0, f r ≤ B) (hzero : ∀ r ≥ R, f r = 0) (hlip : ∃ K, LipschitzOnWith K f (Icc ε R))
    (hT0 : ∀ r ∈ Ioo 0 R, 0 < T r) (hTd : ∀ r ∈ Ioo 0 R, HasDerivAt T (T' r) r)
    (hT'0 : ∀ r ∈ Ioo 0 R, 0 ≤ T' r) (hT'c : ContinuousOn T' (Ioo 0 R))
    (hTm : StrictMonoOn T (Ioo 0 R)) (hρ : ρ ∈ Ioo 0 R) (hTρ : T ρ = L) :
    ∫⁻ r in Ioo ε ρ, ENNReal.ofReal
        (f r ^ β * ((N - 1) * r ^ (N - 2) * T r + r ^ (N - 1) * T' r)) ≤
      ∫⁻ r in Ioo 0 R, ENNReal.ofReal
        (|deriv (fun x ↦ f x ^ β) r| * r ^ (N - 1) * T r) := by
  set Q : ℝ → ℝ := fun r ↦ f r ^ β with hQ
  set W : ℝ → ℝ := fun r ↦ r ^ (N - 1) with hW
  set d : ℝ → ℝ := fun r ↦ (N - 1) * r ^ (N - 2) * T r + W r * T' r with hd
  change ∫⁻ r in Ioo ε ρ, ENNReal.ofReal (Q r * d r) ≤
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal (|deriv Q r| * W r * T r)
  have hQ0 : ∀ r > 0, 0 ≤ Q r := fun r hr ↦ Real.rpow_nonneg (hf0 r hr) _
  have hWd : ∀ r > 0, HasDerivAt W ((N - 1) * r ^ (N - 2)) r := by
    intro r hr
    have := Real.hasDerivAt_rpow_const (p := N - 1) (Or.inl hr.ne')
    rwa [show N - 1 - 1 = N - 2 by ring] at this
  have hd0 : ∀ r ∈ Ioo 0 R, 0 ≤ d r := by
    intro r hr
    have := hT'0 r hr
    have := hr.1
    have := hT0 r hr
    simp only [hd, hW]
    positivity
  have hdc : ContinuousOn d (Ioo 0 R) := by
    have c1 : ContinuousOn (fun r : ℝ ↦ r ^ (N - 2)) (Ioo 0 R) := fun r hr ↦
      (Real.continuousAt_rpow_const _ _ (Or.inl hr.1.ne')).continuousWithinAt
    have cT : ContinuousOn T (Ioo 0 R) := fun r hr ↦ (hTd r hr).continuousAt.continuousWithinAt
    exact ((continuousOn_const.mul c1).mul cT).add
      ((Real.continuous_rpow_const hN1.le).continuousOn.mul hT'c)
  obtain ⟨K, hK⟩ := hlip
  have hQac : AbsolutelyContinuousOnInterval Q ε R := by
    have hC : ContDiff ℝ 1 (fun x : ℝ ↦ x ^ β) :=
      Real.contDiff_rpow_const_of_le (by exact_mod_cast hβ1)
    obtain ⟨K', hK'⟩ := hC.contDiffOn.exists_lipschitzOnWith one_ne_zero (convex_Icc 0 B)
      isCompact_Icc
    have h : LipschitzOnWith (K' * K) Q (Icc ε R) := hK'.comp hK fun x hx ↦
      ⟨hf0 x (hε0.trans_le hx.1), hB x (hε0.trans_le hx.1)⟩
    rw [← uIcc_of_le (hερ.trans hρR).le] at h
    exact h.absolutelyContinuousOnInterval
  have hQR : Q R = 0 := by
    simp only [hQ, hzero R le_rfl]
    exact Real.zero_rpow (by linarith)
  have hρ0 := hρ.1
  have huI : uIcc ε R = Icc ε R := uIcc_of_le (hερ.trans hρR).le
  have hsubρ : Icc ε ρ ⊆ Ioo 0 R := fun r hr ↦ ⟨hε0.trans_le hr.1, hr.2.trans_lt hρR⟩
  have hsubε : Ioo ε ρ ⊆ Ioo 0 R := fun r hr ↦ hsubρ (Ioo_subset_Icc_self hr)
  have hsubR : Ioo ρ R ⊆ Ioo 0 R := Ioo_subset_Ioo_left hρ0.le
  have hQac1 : AbsolutelyContinuousOnInterval Q ε ρ :=
    hQac.mono (uIcc_subset_uIcc left_mem_uIcc (huI ▸ ⟨hερ.le, hρR.le⟩))
  have hQac2 : AbsolutelyContinuousOnInterval Q ρ R :=
    hQac.mono (uIcc_subset_uIcc (huI ▸ ⟨hερ.le, hρR.le⟩) right_mem_uIcc)
  set V : ℝ → ℝ := fun r ↦ W r * T r with hV
  have hVd : ∀ r ∈ Icc ε ρ, HasDerivAt V (d r) r := fun r hr ↦
    (hWd r (hsubρ hr).1).mul (hTd r (hsubρ hr))
  have hVac : AbsolutelyContinuousOnInterval V ε ρ := by
    have : ContDiffOn ℝ 1 V (Icc ε ρ) := by
      rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hερ)]
      refine ⟨fun r hr ↦ (hVd r hr).differentiableAt.differentiableWithinAt,
        (hdc.mono hsubρ).congr fun r hr ↦ ?_⟩
      exact (hVd r hr).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hερ r hr)
    obtain ⟨K', hK'⟩ := this.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    rw [← uIcc_of_le hερ.le] at hK'
    exact hK'.absolutelyContinuousOnInterval
  have hWac : AbsolutelyContinuousOnInterval W ρ R := by
    have hWc : ContDiffOn ℝ 1 W (Icc ρ R) := fun r hr ↦
      (Real.contDiffAt_rpow_const_of_ne (hρ0.trans_le hr.1).ne').contDiffWithinAt
    obtain ⟨K', hK'⟩ := hWc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
    rw [← uIcc_of_le hρR.le] at hK'
    exact hK'.absolutelyContinuousOnInterval
  have ibp1 := hQac1.integral_mul_deriv_eq_deriv_mul hVac
  have ibp2 := hQac2.integral_mul_deriv_eq_deriv_mul hWac
  have dV : ∫ r in ε..ρ, Q r * deriv V r = ∫ r in ε..ρ, Q r * d r := by
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hερ.le] at hr
    simp only [(hVd r hr).deriv]
  have dW : 0 ≤ ∫ r in ρ..R, Q r * deriv W r := by
    refine intervalIntegral.integral_nonneg hρR.le fun r hr ↦ ?_
    have hr0 := hρ0.trans_le hr.1
    rw [(hWd r hr0).deriv]
    exact mul_nonneg (hQ0 r hr0) (mul_nonneg hN1.le (Real.rpow_nonneg hr0.le _))
  -- bounds of the integrals containing `Q'`
  set m : ℝ → ℝ := fun r ↦ |deriv Q r| * W r * T r with hm
  have hQ'1 : IntervalIntegrable (deriv Q) volume ε ρ := hQac1.intervalIntegrable_deriv
  have hQ'2 : IntervalIntegrable (deriv Q) volume ρ R := hQac2.intervalIntegrable_deriv
  have hmi1 : IntervalIntegrable m volume ε ρ := by
    refine (hQ'1.abs.mul_continuousOn hVac.continuousOn).congr fun r _ ↦ ?_
    simp only [hm, hV]; ring
  have hbd1 : -∫ r in ε..ρ, deriv Q r * V r ≤ ∫ r in ε..ρ, m r := by
    rw [← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_mono_on hερ.le
      (hQ'1.mul_continuousOn hVac.continuousOn).neg hmi1 fun r hr ↦ ?_
    have hrR := hsubρ hr
    have : 0 ≤ V r := mul_nonneg (Real.rpow_nonneg hrR.1.le _) (hT0 r hrR).le
    refine (neg_le_abs _).trans_eq ?_
    rw [abs_mul, abs_of_nonneg this]
    simp only [hm, hV]; ring
  have hQ'3 : IntervalIntegrable (fun r ↦ deriv Q r * W r) volume ρ R :=
    hQ'2.mul_continuousOn hWac.continuousOn
  have hbd2 : -(L * ∫ r in ρ..R, deriv Q r * W r) ≤ ∫ r in ρ..R, |deriv Q r * W r| * L := by
    rw [intervalIntegral.integral_mul_const, mul_comm _ L, ← mul_neg]
    refine mul_le_mul_of_nonneg_left ?_ hL0.le
    exact (neg_le_abs _).trans (intervalIntegral.abs_integral_le_integral_abs hρR.le)
  have htot : ∫ r in ε..ρ, Q r * d r ≤
      (∫ r in ε..ρ, m r) + ∫ r in ρ..R, |deriv Q r * W r| * L := by
    have hVρ : V ρ = W ρ * L := by simp only [hV, hTρ]
    have hQV : 0 ≤ Q ε * V ε := mul_nonneg (hQ0 ε hε0)
      (mul_nonneg (Real.rpow_nonneg hε0.le _) (hT0 ε (hsubρ (left_mem_Icc.2 hερ.le))).le)
    rw [← dV, ibp1, hVρ]
    rw [hQR, zero_mul, zero_sub] at ibp2
    have h8 : L * ∫ r in ρ..R, Q r * deriv W r =
        -(Q ρ * W ρ * L) - L * ∫ r in ρ..R, deriv Q r * W r := by
      rw [ibp2]; ring
    have h9 := mul_nonneg hL0.le dW
    linarith
  -- conclusion
  have hm0 : ∀ r ∈ Ioo 0 R, 0 ≤ m r := fun r hr ↦
    mul_nonneg (mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hr.1.le _)) (hT0 r hr).le
  have hQd1 : IntervalIntegrable (fun r ↦ Q r * d r) volume ε ρ := by
    refine ContinuousOn.intervalIntegrable ?_
    rw [uIcc_of_le hερ.le]
    exact (hQac1.continuousOn.mono (by rw [uIcc_of_le hερ.le])).mul (hdc.mono hsubρ)
  have hi2 : IntervalIntegrable (fun r ↦ |deriv Q r * W r| * L) volume ρ R :=
    hQ'3.abs.mul_const _
  have hsecondpart : ∫⁻ r in Ioo ρ R, ENNReal.ofReal (|deriv Q r * W r| * L) ≤
      ∫⁻ r in Ioo ρ R, ENNReal.ofReal (m r) := by
    refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun r hr ↦ ?_)
    have hrR := hsubR hr
    have hW0 : 0 ≤ W r := Real.rpow_nonneg hrR.1.le _
    refine ENNReal.ofReal_le_ofReal ?_
    rw [abs_mul, abs_of_nonneg hW0]
    refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (abs_nonneg _) hW0)
    exact hTρ ▸ (hTm hρ hrR hr.1).le
  calc ∫⁻ r in Ioo ε ρ, ENNReal.ofReal (Q r * d r)
      = ENNReal.ofReal (∫ r in ε..ρ, Q r * d r) :=
        setLIntegral_Ioo_ofReal hερ.le hQd1 fun r hr ↦
          mul_nonneg (hQ0 r (hsubε hr).1) (hd0 r (hsubε hr))
    _ ≤ ENNReal.ofReal (∫ r in ε..ρ, m r) +
          ENNReal.ofReal (∫ r in ρ..R, |deriv Q r * W r| * L) :=
        (ENNReal.ofReal_le_ofReal htot).trans ENNReal.ofReal_add_le
    _ = (∫⁻ r in Ioo ε ρ, ENNReal.ofReal (m r)) +
          ∫⁻ r in Ioo ρ R, ENNReal.ofReal (|deriv Q r * W r| * L) := by
        rw [setLIntegral_Ioo_ofReal hερ.le hmi1 fun r hr ↦ hm0 r (hsubε hr),
          setLIntegral_Ioo_ofReal hρR.le hi2 fun r _ ↦ mul_nonneg (abs_nonneg _) hL0.le]
    _ ≤ (∫⁻ r in Ioc ε ρ, ENNReal.ofReal (m r)) + ∫⁻ r in Ioo ρ R, ENNReal.ofReal (m r) :=
        add_le_add (lintegral_mono_set Ioo_subset_Ioc_self) hsecondpart
    _ = ∫⁻ r in Ioo ε R, ENNReal.ofReal (m r) := by
        rw [← lintegral_union measurableSet_Ioo, Ioc_union_Ioo_eq_Ioo hερ.le hρR]
        exact disjoint_left.2 fun r h h' ↦ (h.2.trans_lt h'.1).false
    _ ≤ ∫⁻ r in Ioo 0 R, ENNReal.ofReal (m r) :=
        lintegral_mono_set (Ioo_subset_Ioo_left hε0.le)

/-- Cauchy-Schwarz for the right side of the integration by parts. -/
private lemma cauchySchwarz_bound {f T Q' : ℝ → ℝ} {β s R c : ℝ} {D : ℝ≥0∞} (hN1 : 0 < N - 1)
    (hβ0 : 0 ≤ β) (hs0 : 0 ≤ s) (hfc : ∀ r > 0, ContinuousAt f r) (hf0 : ∀ r > 0, 0 ≤ f r)
    (hT0 : ∀ r ∈ Ioo 0 R, 0 ≤ T r) (hTc : ∀ r ∈ Ioo 0 R, ContinuousAt T r)
    (hQ' : ∀ᵐ r, r ∈ Ioo 0 R → |Q' r| = β * f r ^ (s / 2) * |deriv f r|)
    (hsecond : ∫⁻ r in Ioo 0 R, ENNReal.ofReal (f r ^ s * r ^ (N - 1) * T r ^ 2) ≤
      ENNReal.ofReal c)
    (hD : D = ∫⁻ r in Ioi 0, ENNReal.ofReal (deriv f r ^ 2 * r ^ (N - 1)) := by rfl) :
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal (|Q' r| * r ^ (N - 1) * T r) ≤
      ENNReal.ofReal β * D ^ (1 / 2 : ℝ) * ENNReal.ofReal c ^ (1 / 2 : ℝ) := by
  set u : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (|deriv f r| * r ^ ((N - 1) / 2)) with hu
  set v : ℝ → ℝ≥0∞ := fun r ↦ ENNReal.ofReal (f r ^ (s / 2) * r ^ ((N - 1) / 2) * T r) with hv
  have hum : AEMeasurable u (volume.restrict (Ioo 0 R)) :=
    (((measurable_deriv f).norm.mul (measurable_id.pow_const _)).ennreal_ofReal).aemeasurable
  have hvm : AEMeasurable v (volume.restrict (Ioo 0 R)) := by
    refine (ContinuousOn.aemeasurable (fun r hr ↦ ?_) measurableSet_Ioo).ennreal_ofReal
    exact ((((hfc r hr.1).rpow_const (Or.inr (by positivity))).mul
      (Real.continuous_rpow_const (by linarith)).continuousAt).mul
        (hTc r hr)).continuousWithinAt
  have e1 : ∫⁻ r in Ioo 0 R, ENNReal.ofReal (|Q' r| * r ^ (N - 1) * T r) =
      ENNReal.ofReal β * ∫⁻ r in Ioo 0 R, (u * v) r := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ((ae_restrict_iff' measurableSet_Ioo).2 ?_)
    filter_upwards [hQ'] with r hr hrI
    have hr0 := hrI.1
    have h3 : r ^ (N - 1) = r ^ ((N - 1) / 2) * r ^ ((N - 1) / 2) := by
      rw [← Real.rpow_add hr0, add_halves]
    have := Real.rpow_nonneg hr0.le ((N - 1) / 2)
    simp only [Pi.mul_apply, hu, hv]
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hβ0, hr hrI, h3]
    congr 1
    ring
  have hsq : ∀ a : ℝ, 0 ≤ a → ENNReal.ofReal a ^ (2 : ℝ) = ENNReal.ofReal (a ^ 2) := by
    intro a ha
    rw [ENNReal.rpow_two, ENNReal.ofReal_pow ha]
  have hhalf : ∀ r : ℝ, 0 < r → (r ^ ((N - 1) / 2)) ^ 2 = r ^ (N - 1) := by
    intro r hr
    rw [← Real.rpow_mul_natCast hr.le]; push_cast; ring_nf
  have e2 : ∫⁻ r in Ioo 0 R, u r ^ (2 : ℝ) ≤ D := by
    rw [hD]
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_))
      (lintegral_mono_set Ioo_subset_Ioi_self)
    have := Real.rpow_nonneg hr.1.le ((N - 1) / 2)
    simp only [hu]
    rw [hsq _ (by positivity), mul_pow, sq_abs, hhalf r hr.1]
  have e3 : ∫⁻ r in Ioo 0 R, v r ^ (2 : ℝ) ≤ ENNReal.ofReal c := by
    refine le_trans (le_of_eq (setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_)) hsecond
    have h4 := Real.rpow_nonneg hr.1.le ((N - 1) / 2)
    have h5 := Real.rpow_nonneg (hf0 r hr.1) (s / 2)
    have h6 := hT0 r hr
    have h7 : (f r ^ (s / 2)) ^ 2 = f r ^ s := by
      rw [← Real.rpow_mul_natCast (hf0 r hr.1)]; push_cast; ring_nf
    simp only [hv]
    rw [hsq _ (by positivity), mul_pow, mul_pow, h7, hhalf r hr.1]
  rw [e1, mul_assoc]
  gcongr
  exact (ENNReal.lintegral_mul_le_Lp_mul_Lq _ Real.HolderConjugate.two_two hum hvm).trans
    (by gcongr)

/-- The computation of the constant. -/
private lemma constant_bound {Z : ℝ} {D : ℝ≥0∞} (hN : 2 < N) (hZ0 : 0 < Z) (htop : D ≠ ∞)
    (h : ENNReal.ofReal (2 * (N - 1) / (N - 2) * Z / Z ^ (1 - 1 / N)) ≤
      ENNReal.ofReal (1 / N) * (ENNReal.ofReal (2 * (N - 1) / (N - 2)) * D ^ (1 / 2 : ℝ) *
        ENNReal.ofReal (N * Z / (N - 2) / Z) ^ (1 / 2 : ℝ))) :
    ENNReal.ofReal (N * (N - 2) * Z ^ (2 / N)) ≤ D := by
  have hN0 : 0 < N := by linarith
  have hN2 : 0 < N - 2 := by linarith
  set β := 2 * (N - 1) / (N - 2)
  have hβ0 : 0 < β := div_pos (by linarith) hN2
  obtain ⟨d, hd0, rfl⟩ : ∃ d : ℝ, 0 ≤ d ∧ D = ENNReal.ofReal d :=
    ⟨D.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal htop).symm⟩
  have hI2Z : N * Z / (N - 2) / Z = N / (N - 2) := by field_simp
  rw [hI2Z, ENNReal.ofReal_rpow_of_nonneg hd0 (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul hβ0.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity),
    ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h
  refine ENNReal.ofReal_le_ofReal ?_
  have hZN : β * Z / Z ^ (1 - 1 / N) = β * Z ^ (1 / N) := by
    rw [mul_div_assoc]
    congr 1
    rw [div_eq_iff (Real.rpow_pos_of_pos hZ0 _).ne', ← Real.rpow_add hZ0]
    rw [show 1 / N + (1 - 1 / N) = 1 by ring, Real.rpow_one]
  have hZ2 : Z ^ (2 / N) = (Z ^ (1 / N)) ^ 2 := by
    rw [← Real.rpow_mul_natCast hZ0.le]; push_cast; ring_nf
  rw [hZN] at h
  have h10 : N * Z ^ (1 / N) ≤ √d * √(N / (N - 2)) := by
    have : β * (N * Z ^ (1 / N)) ≤ β * (√d * √(N / (N - 2))) := by
      have := mul_le_mul_of_nonneg_left h hN0.le
      calc β * (N * Z ^ (1 / N)) = N * (β * Z ^ (1 / N)) := by ring
        _ ≤ N * (1 / N * (β * √d * √(N / (N - 2)))) := this
        _ = β * (√d * √(N / (N - 2))) := by field_simp
    exact le_of_mul_le_mul_left this hβ0
  have h11 := pow_le_pow_left₀ (mul_nonneg hN0.le (Real.rpow_nonneg hZ0.le _)) h10 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hd0, Real.sq_sqrt (by positivity), ← hZ2] at h11
  rw [mul_div_assoc', le_div_iff₀ hN2] at h11
  refine le_of_mul_le_mul_left ?_ hN0
  calc N * (N * (N - 2) * Z ^ (2 / N)) = N ^ 2 * Z ^ (2 / N) * (N - 2) := by ring
    _ ≤ d * N := h11
    _ = N * d := mul_comm _ _

/-- The second moment of the transport map. -/
private lemma second_moment {w k T : ℝ → ℝ} {R : ℝ} (hN : 2 < N)
    (hcv : ∀ (E : Set ℝ), MeasurableSet E → E ⊆ Ioo 0 R → ∀ φ : ℝ → ℝ≥0∞,
      ∫⁻ t in T '' E, φ t = ∫⁻ r in E, ENNReal.ofReal (w r / k (T r)) * φ (T r))
    (hw0 : ∀ r ∈ Ioo 0 R, 0 ≤ w r) (hT0 : ∀ r ∈ Ioo 0 R, 0 < T r) (hk0 : ∀ t > 0, 0 < k t)
    (hk : ∀ t, k t = (1 + t ^ 2) ^ (-N) / blissMass N * t ^ (N - 1)) :
    ∫⁻ r in Ioo 0 R, ENNReal.ofReal (w r * T r ^ 2) ≤
      ENNReal.ofReal (N * blissMass N / (N - 2) / blissMass N) := by
  have hN0 : 0 < N := by linarith
  have hZ0 := blissMass_pos hN0
  have e1 : ∫⁻ r in Ioo 0 R, ENNReal.ofReal (w r * T r ^ 2) =
      ∫⁻ t in T '' Ioo 0 R, ENNReal.ofReal (k t * t ^ 2) := by
    rw [hcv _ measurableSet_Ioo Subset.rfl]
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have := hk0 _ (hT0 r hr)
    have := hw0 r hr
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have e2 : T '' Ioo 0 R ⊆ Ioi 0 := by
    rintro _ ⟨r, hr, rfl⟩; exact hT0 r hr
  have e3 : ∀ t ∈ Ioi (0 : ℝ),
      k t * t ^ 2 = (1 + t ^ 2) ^ (-N) * t ^ (N + 1) / blissMass N := by
    intro t (ht : 0 < t)
    rw [show N + 1 = N - 1 + (2 : ℕ) by push_cast; ring, Real.rpow_add_natCast ht.ne', hk]
    ring
  have i2 : IntegrableOn (fun t : ℝ ↦ (1 + t ^ 2) ^ (-N) * t ^ (N + 1) / blissMass N)
      (Ioi 0) :=
    (integrableOn_one_add_sq (by linarith) (by linarith) hN0.le).div_const _
  rw [e1]
  refine (lintegral_mono_set e2).trans_eq ?_
  rw [setLIntegral_congr_fun measurableSet_Ioi (fun t ht ↦ congrArg ENNReal.ofReal (e3 t ht)),
    ← ofReal_integral_eq_lintegral_ofReal i2, integral_div, (moments hN).1]
  refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) ↦ ?_)
  exact div_nonneg (mul_nonneg (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_nonneg ht.le _)) hZ0.le

private lemma ae_abs_deriv_rpow {f : ℝ → ℝ} {β γ R : ℝ} (hβ1 : 1 ≤ β) (hγ : β - 1 = γ)
    (hf0 : ∀ r > 0, 0 ≤ f r) (hL : ∀ a b, 0 < a → ∃ K, LipschitzOnWith K f (Icc a b)) :
    ∀ᵐ r, r ∈ Ioo 0 R → |deriv (fun x ↦ f x ^ β) r| = β * f r ^ γ * |deriv f r| := by
  have : ∀ᵐ r, r ∈ Ioo 0 R → DifferentiableAt ℝ f r := by
    have key : ∀ n : ℕ, ∀ᵐ r, r ∈ Ioo (1 / (n + 1) : ℝ) R → DifferentiableAt ℝ f r := by
      intro n
      obtain ⟨K, hK⟩ := hL (1 / (n + 1)) R (by positivity)
      filter_upwards [hK.ae_differentiableWithinAt_of_mem (μ := volume)] with r hr hrI
      exact (hr (Ioo_subset_Icc_self hrI)).differentiableAt (Icc_mem_nhds hrI.1 hrI.2)
    filter_upwards [ae_all_iff.2 key] with r hr hrI
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt hrI.1
    exact hr n ⟨hn, hrI.2⟩
  filter_upwards [this] with r hr hrI
  have d : HasDerivAt (fun x ↦ f x ^ β) (deriv f r * β * f r ^ (β - 1)) r :=
    (hr hrI).hasDerivAt.rpow_const (Or.inr hβ1)
  have := Real.rpow_nonneg (hf0 r hrI.1) (β - 1)
  rw [d.deriv, abs_mul, abs_mul, abs_of_nonneg this, abs_of_nonneg (zero_le_one.trans hβ1), ← hγ]
  ring

/-- **The sharp radial Sobolev inequality for normalised functions.** -/
private lemma bliss_normalized (hN : 2 < N) {f : ℝ → ℝ} {R B : ℝ} (hR : 0 < R)
    (hpos : ∀ r ∈ Ioo 0 R, 0 < f r) (hzero : ∀ r ≥ R, f r = 0) (hB : ∀ r > 0, f r ≤ B)
    (hL : ∀ a b, 0 < a → ∃ K, LipschitzOnWith K f (Icc a b))
    (h1 : ∫ r in (0 : ℝ)..R, f r ^ (2 * N / (N - 2)) * r ^ (N - 1) = 1) :
    ENNReal.ofReal (N * (N - 2) * blissMass N ^ (2 / N)) ≤
      ∫⁻ r in Ioi 0, ENNReal.ofReal (deriv f r ^ 2 * r ^ (N - 1)) := by
  set s := 2 * N / (N - 2) with hs
  set Z := blissMass N
  set Dr := ∫⁻ r in Ioi 0, ENNReal.ofReal (deriv f r ^ 2 * r ^ (N - 1))
  rcases eq_or_ne Dr ∞ with htop | htop
  · simp [htop]
  have hN0 : 0 < N := by linarith
  have hN1 : 0 < N - 1 := by linarith
  have hN2 : 0 < N - 2 := by linarith
  have hZ0 : 0 < Z := blissMass_pos hN0
  have hs0 : 0 < s := div_pos (by linarith) hN2
  -- continuity and positivity of `f`
  have hfc : ∀ r > 0, ContinuousAt f r := by
    intro r hr
    obtain ⟨K, hK⟩ := hL (r / 2) (2 * r) (half_pos hr)
    exact hK.continuousOn.continuousAt (Icc_mem_nhds (by linarith) (by linarith))
  have hf0 : ∀ r > 0, 0 ≤ f r := fun r hr ↦ by
    rcases lt_or_ge r R with h | h
    · exact (hpos r ⟨hr, h⟩).le
    · exact (hzero r h).ge
  -- the two distribution functions
  set w : ℝ → ℝ := fun r ↦ f r ^ s * r ^ (N - 1) with hw
  set g : ℝ → ℝ := fun t ↦ (1 + t ^ 2) ^ (-N) / Z with hg
  have hg0 : ∀ t, 0 < g t := fun t ↦ div_pos (Real.rpow_pos_of_pos (by positivity) _) hZ0
  have hgc : Continuous g := ((continuous_const.add (continuous_pow 2)).rpow_const
    fun r ↦ Or.inl (show (0 : ℝ) < 1 + r ^ 2 by positivity).ne').div_const _
  set k : ℝ → ℝ := fun t ↦ g t * t ^ (N - 1) with hk
  have hkc : Continuous k := hgc.mul (Real.continuous_rpow_const hN1.le)
  have hk0 : ∀ t > 0, 0 < k t := fun t ht ↦ mul_pos (hg0 t) (Real.rpow_pos_of_pos ht _)
  have hGlim : Tendsto (fun t ↦ ∫ x in (0 : ℝ)..t, k x) atTop (𝓝 1) := by
    have hk' : k = fun t ↦ (1 + t ^ 2) ^ (-N) * t ^ (N - 1) / Z := by
      funext t; simp only [hk, hg]; ring
    have hi : IntegrableOn k (Ioi 0) := by
      rw [hk']; exact (integrableOn_blissMass hN0).div_const _
    have := intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id
    have e : ∫ t in Ioi 0, k t = 1 := by
      rw [hk', integral_div]
      exact div_self hZ0.ne'
    rwa [e] at this
  -- integrability of `w` near `0`
  have : 0 ≤ B := (hf0 R hR).trans (hB R hR)
  have hwi : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → IntervalIntegrable w volume a b := by
    intro a b ha hb
    have hr : IntervalIntegrable (fun r : ℝ ↦ B ^ s * r ^ (N - 1)) volume a b :=
      ((Real.continuous_rpow_const hN1.le).const_mul _).intervalIntegrable _ _
    have hsub : uIoc a b ⊆ Ioi 0 := fun r hr ↦ (le_min ha hb).trans_lt hr.1
    refine hr.mono_fun' ?_ ((ae_restrict_iff' measurableSet_uIoc).2 (ae_of_all _ fun r hr ↦ ?_))
    · refine (ContinuousOn.aestronglyMeasurable (fun r hr ↦ ?_) measurableSet_uIoc)
      have hr0 : 0 < r := hsub hr
      exact (((hfc r hr0).rpow_const (Or.inr hs0.le)).mul
        (Real.continuous_rpow_const hN1.le).continuousAt).continuousWithinAt
    · have hr0 : 0 < r := hsub hr
      have hr1 : 0 ≤ r ^ (N - 1) := Real.rpow_nonneg hr0.le _
      simp only [hw]
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (hf0 r hr0) _) hr1)]
      exact mul_le_mul_of_nonneg_right (Real.rpow_le_rpow (hf0 r hr0) (hB r hr0) hs0.le) hr1
  have hwc : ∀ r > 0, ContinuousAt w r := fun r hr ↦
    ((hfc r hr).rpow_const (Or.inr hs0.le)).mul (Real.continuous_rpow_const hN1.le).continuousAt
  have hw0 : ∀ r ∈ Ioo 0 R, 0 < w r := fun r hr ↦
    mul_pos (Real.rpow_pos_of_pos (hpos r hr) _) (Real.rpow_pos_of_pos hr.1 _)
  obtain ⟨T, hT0, hTd, hTm, hTsurj⟩ := exists_transport (w := w) (k := k) hR hwi hwc hw0 h1
    hkc hk0 hGlim
  -- change of variables
  have hcv : ∀ (E : Set ℝ), MeasurableSet E → E ⊆ Ioo 0 R → ∀ φ : ℝ → ℝ≥0∞,
      ∫⁻ t in T '' E, φ t = ∫⁻ r in E, ENNReal.ofReal (w r / k (T r)) * φ (T r) := by
    intro E hE hsub φ
    rw [lintegral_image_eq_lintegral_abs_deriv_mul hE
      (fun r hr ↦ (hTd r (hsub hr)).hasDerivWithinAt) (hTm.injOn.mono hsub)]
    refine setLIntegral_congr_fun hE fun r hr ↦ ?_
    rw [abs_of_pos (div_pos (hw0 r (hsub hr)) (hk0 _ (hT0 r (hsub hr))))]
  -- the second moment
  set I2 := N * Z / (N - 2)
  have hmom := moments hN
  have hsecond : ∫⁻ r in Ioo 0 R, ENNReal.ofReal (w r * T r ^ 2) ≤ ENNReal.ofReal (I2 / Z) :=
    second_moment (k := k) hN hcv (fun r hr ↦ (hw0 r hr).le) hT0 hk0 fun t ↦ by
      simp only [hk, hg]; rfl
  -- the integration by parts
  set β := 2 * (N - 1) / (N - 2) with hβ
  have hβ1 : 1 ≤ β := by
    rw [hβ, one_le_div hN2]; linarith
  have hsβ : β - 1 = s / 2 := by
    rw [hβ, hs]; field_simp; ring
  have hsN : s * (1 - 1 / N) = β := by
    rw [hβ, hs]; field_simp
  set Q : ℝ → ℝ := fun r ↦ f r ^ β
  have hQd : ∀ᵐ r, r ∈ Ioo 0 R → |deriv Q r| = β * f r ^ (s / 2) * |deriv f r| :=
    ae_abs_deriv_rpow hβ1 hsβ hf0 hL
  set J := ∫⁻ r in Ioo 0 R, ENNReal.ofReal (|deriv Q r| * r ^ (N - 1) * T r)
  -- Cauchy-Schwarz
  have hCS : J ≤ ENNReal.ofReal β * Dr ^ (1 / 2 : ℝ) * ENNReal.ofReal (I2 / Z) ^ (1 / 2 : ℝ) :=
    cauchySchwarz_bound hN1 (zero_le_one.trans hβ1) (by positivity) hfc hf0
      (fun r hr ↦ (hT0 r hr).le) (fun r hr ↦ (hTd r hr).continuousAt)
      hQd hsecond
  -- the main estimate on a bounded interval
  have hmain : ∀ L > 0, ∫⁻ t in Ioo 0 L, ENNReal.ofReal (g t ^ (1 - 1 / N) * t ^ (N - 1)) ≤
      ENNReal.ofReal (1 / N) * J := by
    intro L hL0
    obtain ⟨ρ, hρ, hTρ⟩ := hTsurj L hL0
    set W : ℝ → ℝ := fun r ↦ r ^ (N - 1)
    set d : ℝ → ℝ := fun r ↦ (N - 1) * r ^ (N - 2) * T r + W r * (w r / k (T r))
    -- change of variables and the inequality of the means
    have himg : T '' Ioo 0 ρ = Ioo 0 L := by
      apply Subset.antisymm
      · rintro _ ⟨r, hr, rfl⟩
        have hrR : r ∈ Ioo 0 R := ⟨hr.1, hr.2.trans hρ.2⟩
        exact ⟨hT0 r hrR, hTρ ▸ hTm hrR hρ hr.2⟩
      · intro t ht
        obtain ⟨r, hr, rfl⟩ := hTsurj t ht.1
        exact ⟨r, ⟨hr.1, (hTm.lt_iff_lt hr hρ).1 (hTρ.symm ▸ ht.2)⟩, rfl⟩
    have hstep1 : ∫⁻ t in Ioo 0 L, ENNReal.ofReal (g t ^ (1 - 1 / N) * t ^ (N - 1)) ≤
        ENNReal.ofReal (1 / N) * ∫⁻ r in Ioo 0 ρ, ENNReal.ofReal (Q r * d r) := by
      rw [← himg, hcv _ measurableSet_Ioo (Ioo_subset_Ioo_right hρ.2.le),
        ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      refine setLIntegral_mono_ae' measurableSet_Ioo (ae_of_all _ fun r hr ↦ ?_)
      have hrR : r ∈ Ioo 0 R := ⟨hr.1, hr.2.trans hρ.2⟩
      have hr0 := hr.1
      have hf := hpos r hrR
      have ht := hT0 r hrR
      have hw' := hw0 r hrR
      have : 0 ≤ Q r := Real.rpow_nonneg hf.le _
      rw [← ENNReal.ofReal_mul (div_nonneg hw'.le (hk0 _ ht).le),
        ← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hQd' : Q r * d r = f r ^ β *
          ((N - 1) * r ^ (N - 2) * T r + r ^ (N - 1) * (w r / k (T r))) := rfl
      rw [hQd']
      refine mean_bound (s := s) hN0 (by linarith) hsN hr0 hf ht (hg0 (T r))
        (div_pos hw' (hk0 _ ht)) ?_
      exact (div_mul_cancel₀ _ (hk0 _ ht).ne').symm
    refine hstep1.trans (mul_le_mul_right ?_ _)
    -- integration by parts on `[ε, ρ]` and `[ρ, R]`
    have hsub : Ioo 0 ρ = ⋃ n : ℕ, Ioo (ρ / (n + 2)) ρ := by
      ext r
      simp only [mem_iUnion, mem_Ioo]
      constructor
      · rintro ⟨h0, h2⟩
        obtain ⟨n, hn⟩ := exists_nat_gt (ρ / r)
        refine ⟨n, ?_, h2⟩
        rw [div_lt_iff₀ (by positivity)]
        rw [div_lt_iff₀ h0] at hn
        nlinarith
      · rintro ⟨n, h0, h2⟩
        exact ⟨(div_pos hρ.1 (by positivity)).trans h0, h2⟩
    have hmono : Monotone fun n : ℕ ↦ Ioo (ρ / (n + 2)) ρ := by
      intro n m hnm
      refine Ioo_subset_Ioo_left ?_
      have := hρ.1
      gcongr
    rw [hsub, setLIntegral_iUnion_of_directed _ hmono.directed_le]
    refine iSup_le fun n ↦ ?_
    set ε := ρ / (n + 2) with hε
    have hε0 : 0 < ε := div_pos hρ.1 (by positivity)
    have hερ : ε < ρ := by
      rw [hε, div_lt_iff₀ (by positivity)]
      have := hρ.1
      have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    exact parts_bound (f := f) (T := T) (T' := fun r ↦ w r / k (T r)) hN1 hβ1 hε0 hερ hρ.2
      hL0 hf0 hB hzero (hL ε R hε0) hT0 hTd
      (fun r hr ↦ (div_pos (hw0 r hr) (hk0 _ (hT0 r hr))).le)
      (fun r hr ↦ ((hwc r hr.1).div (hkc.continuousAt.comp (hTd r hr).continuousAt)
        (hk0 _ (hT0 r hr)).ne').continuousWithinAt) hTm hρ hTρ
  -- let `L → ∞`
  set I1 := ∫ t in Ioi (0 : ℝ), (1 + t ^ 2) ^ (-(N - 1)) * t ^ (N - 1)
  have hI1v : I1 = β * Z := hmom.2
  have hleft : ∫⁻ t in Ioi 0, ENNReal.ofReal (g t ^ (1 - 1 / N) * t ^ (N - 1)) =
      ENNReal.ofReal (I1 / Z ^ (1 - 1 / N)) := by
    have e : ∀ t : ℝ, g t ^ (1 - 1 / N) * t ^ (N - 1) =
        (1 + t ^ 2) ^ (-(N - 1)) * t ^ (N - 1) / Z ^ (1 - 1 / N) := by
      intro t
      have h2 : (0 : ℝ) < 1 + t ^ 2 := by positivity
      simp only [hg]
      rw [Real.div_rpow (Real.rpow_nonneg h2.le _) hZ0.le, ← Real.rpow_mul h2.le,
        show -N * (1 - 1 / N) = -(N - 1) by field_simp]
      ring
    have i1 : IntegrableOn (fun t : ℝ ↦
        (1 + t ^ 2) ^ (-(N - 1)) * t ^ (N - 1) / Z ^ (1 - 1 / N)) (Ioi 0) :=
      (integrableOn_one_add_sq (by linarith) (by linarith) hN1.le).div_const _
    simp only [e]
    rw [← ofReal_integral_eq_lintegral_ofReal i1, integral_div]
    refine (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ fun t (ht : 0 < t) ↦ ?_)
    have := Real.rpow_nonneg ht.le (N - 1)
    have := Real.rpow_nonneg (show (0 : ℝ) ≤ 1 + t ^ 2 by positivity) (-(N - 1))
    have := Real.rpow_nonneg hZ0.le (1 - 1 / N)
    positivity
  have hlim : ENNReal.ofReal (I1 / Z ^ (1 - 1 / N)) ≤ ENNReal.ofReal (1 / N) * J := by
    have hU : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioo (0 : ℝ) (n + 1) := by
      ext t
      simp only [mem_iUnion, mem_Ioo, mem_Ioi]
      constructor
      · intro ht
        obtain ⟨n, hn⟩ := exists_nat_gt t
        exact ⟨n, ht, by linarith⟩
      · rintro ⟨_, ht, _⟩; exact ht
    have hmono : Monotone fun n : ℕ ↦ Ioo (0 : ℝ) (n + 1) := fun n m hnm ↦
      Ioo_subset_Ioo_right (by gcongr)
    rw [← hleft, hU, setLIntegral_iUnion_of_directed _ hmono.directed_le]
    exact iSup_le fun n ↦ hmain _ (by positivity)
  -- the constant
  have hfin := hlim.trans (mul_le_mul_right hCS _)
  rw [hI1v] at hfin
  exact constant_bound hN hZ0 htop hfin

/-- **The sharp radial Sobolev inequality** (Bliss), with equality for `(1 + r²)^{-(N-2)/2}`. -/
theorem bliss_sobolev (hN : 2 < N) {f : ℝ → ℝ} {R B : ℝ} (hR : 0 < R)
    (hpos : ∀ r ∈ Ioo 0 R, 0 < f r) (hzero : ∀ r ≥ R, f r = 0) (hB : ∀ r > 0, f r ≤ B)
    (hL : ∀ a b, 0 < a → ∃ K, LipschitzOnWith K f (Icc a b)) :
    ENNReal.ofReal (N * (N - 2) * blissMass N ^ (2 / N) *
        (∫ r in (0 : ℝ)..R, f r ^ (2 * N / (N - 2)) * r ^ (N - 1)) ^ ((N - 2) / N)) ≤
      ∫⁻ r in Ioi 0, ENNReal.ofReal (deriv f r ^ 2 * r ^ (N - 1)) := by
  set s := 2 * N / (N - 2) with hs
  set A := ∫ r in (0 : ℝ)..R, f r ^ s * r ^ (N - 1) with hA
  have hN0 : 0 < N := by linarith
  have hN2 : 0 < N - 2 := by linarith
  have hs0 : 0 < s := div_pos (by linarith) hN2
  have hf0 : ∀ r > 0, 0 ≤ f r := fun r hr ↦ by
    rcases lt_or_ge r R with h | h
    · exact (hpos r ⟨hr, h⟩).le
    · exact (hzero r h).ge
  rcases le_or_gt A 0 with hA0 | hA0
  · have : A = 0 := by
      refine le_antisymm hA0 (intervalIntegral.integral_nonneg_of_ae_restrict hR.le ?_)
      rw [← restrict_Ioo_eq_restrict_Icc]
      refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun r hr ↦ ?_)
      exact mul_nonneg (Real.rpow_nonneg (hf0 r hr.1) _) (Real.rpow_nonneg hr.1.le _)
    rw [this, Real.zero_rpow (div_pos hN2 hN0).ne']
    simp
  set c := A ^ (-s⁻¹) with hc
  have hc0 : 0 < c := Real.rpow_pos_of_pos hA0 _
  have hcs : c ^ s = A⁻¹ := by
    rw [hc, ← Real.rpow_mul hA0.le, neg_mul, inv_mul_cancel₀ hs0.ne', Real.rpow_neg_one]
  have hc2 : c ^ 2 = (A ^ ((N - 2) / N))⁻¹ := by
    rw [hc, ← Real.rpow_mul_natCast hA0.le, ← Real.rpow_neg hA0.le]
    congr 1
    rw [hs]; push_cast; field_simp
  have key := bliss_normalized hN (f := fun r ↦ c * f r) (B := c * B) hR
    (fun r hr ↦ mul_pos hc0 (hpos r hr)) (fun r hr ↦ by simp [hzero r hr])
    (fun r hr ↦ mul_le_mul_of_nonneg_left (hB r hr) hc0.le)
    (fun a b ha ↦ by
      obtain ⟨K, hK⟩ := hL a b ha
      exact ⟨‖c‖₊ * K, (lipschitzWith_smul c).comp_lipschitzOnWith hK⟩)
    (by
      have : ∫ r in (0 : ℝ)..R, (c * f r) ^ s * r ^ (N - 1) =
          ∫ r in (0 : ℝ)..R, c ^ s * (f r ^ s * r ^ (N - 1)) := by
        refine intervalIntegral.integral_congr_ae (ae_of_all _ fun r hr ↦ ?_)
        rw [uIoc_of_le hR.le] at hr
        rw [Real.mul_rpow hc0.le (hf0 r hr.1), mul_assoc]
      rw [← hs, this, intervalIntegral.integral_const_mul, ← hA, hcs, inv_mul_cancel₀ hA0.ne'])
  have hD : ∫⁻ r in Ioi 0, ENNReal.ofReal (deriv (fun r ↦ c * f r) r ^ 2 * r ^ (N - 1)) =
      ENNReal.ofReal (c ^ 2) *
        ∫⁻ r in Ioi 0, ENNReal.ofReal (deriv f r ^ 2 * r ^ (N - 1)) := by
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr fun r ↦ ?_
    rw [deriv_const_mul_field, mul_pow, mul_assoc, ENNReal.ofReal_mul (sq_nonneg c)]
  rw [hD] at key
  have hP : 0 < A ^ ((N - 2) / N) := Real.rpow_pos_of_pos hA0 _
  have := mul_le_mul_right key (ENNReal.ofReal (A ^ ((N - 2) / N)))
  rw [← mul_assoc, ← ENNReal.ofReal_mul hP.le, ← ENNReal.ofReal_mul hP.le, hc2,
    mul_inv_cancel₀ hP.ne', ENNReal.ofReal_one, one_mul, mul_comm] at this
  exact this

end ContractiveBergman
