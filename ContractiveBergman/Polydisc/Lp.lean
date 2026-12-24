/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# `L^p` facts for all `0 < p < ∞`

The Bergman spaces `A^p_α(𝔻^ι)` are used for all `0 < p < ∞`, also below `p = 1`, where `‖·‖_p` is
not a norm. This file gives one triangle inequality valid for every `p`, for `‖·‖_p ^ min p 1`, and
the completeness of `L^p` (Borel-Cantelli and Fatou; Mathlib has it for `p ≥ 1`).
-/

@[expose] public section

open MeasureTheory Filter
open scoped ENNReal NNReal Topology

namespace ContractiveBergman

variable {X : Type*} {m : MeasurableSpace X} {μ : Measure X} {p : ℝ}

/-- The triangle inequality for `‖·‖_p ^ min p 1`. -/
theorem eLpNorm_rpow_min_add_le (hp : 0 < p) {f g : X → ℂ} (hf : AEStronglyMeasurable f μ)
    (hg : AEStronglyMeasurable g μ) :
    eLpNorm (f + g) (ENNReal.ofReal p) μ ^ min p 1 ≤
      eLpNorm f (ENNReal.ofReal p) μ ^ min p 1 + eLpNorm g (ENNReal.ofReal p) μ ^ min p 1 := by
  rcases le_total 1 p with h | h
  · rw [min_eq_right h]
    simp only [ENNReal.rpow_one]
    exact eLpNorm_add_le (ENNReal.one_le_ofReal.2 h)
  · rw [min_eq_left h]
    have key : ∀ u : X → ℂ, AEStronglyMeasurable u μ →
        eLpNorm u (ENNReal.ofReal p) μ ^ p = ∫⁻ x, ‖u x‖ₑ ^ p ∂μ := by
      intro u hu
      have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := p.toNNReal) (f := u)
        (by simpa using hp) hu
      rwa [Real.coe_toNNReal p hp.le] at h
    rw [key _ (hf.add hg), key _ hf, key _ hg, ← lintegral_add_left' (hf.eNorm.pow_const p)]
    refine lintegral_mono fun x ↦ ?_
    exact (ENNReal.rpow_le_rpow (eNorm_add_le _ _) hp.le).trans
      (ENNReal.rpow_add_le_add_rpow _ _ hp.le h)

/-- A quantity whose positive power is bounded by a null family is null. -/
theorem tendsto_zero_of_rpow_le {Y : Type*} {l : Filter Y} {q : ℝ} (hq : 0 < q) {u v : Y → ℝ≥0∞}
    (h : ∀ᶠ y in l, u y ^ q ≤ v y) (hv : Tendsto v l (𝓝 0)) : Tendsto u l (𝓝 0) := by
  have h1 : Tendsto (fun y ↦ v y ^ q⁻¹) l (𝓝 0) := by
    have := hv.ennrpow_const q⁻¹
    rwa [ENNReal.zero_rpow_of_pos (inv_pos.2 hq)] at this
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h1
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [h] with y hy
  have := ENNReal.rpow_le_rpow hy (inv_pos.2 hq).le
  rwa [ENNReal.rpow_rpow_inv hq.ne'] at this

/-- A positive power of a family which tends to `0` tends to `0`. -/
theorem tendsto_rpow_zero {Y : Type*} {l : Filter Y} {q : ℝ} (hq : 0 < q) {u : Y → ℝ≥0∞}
    (hu : Tendsto u l (𝓝 0)) : Tendsto (fun y ↦ u y ^ q) l (𝓝 0) := by
  have := hu.ennrpow_const q
  rwa [ENNReal.zero_rpow_of_pos hq] at this

/-- Completeness of `L^p` for every `0 < p < ∞`. -/
theorem exists_tendsto_eLpNorm_of_cauchy (hp : 0 < p) {Q : ℕ → X → ℂ}
    (hQ : ∀ k, AEStronglyMeasurable (Q k) μ)
    (h : Tendsto (fun x : ℕ × ℕ ↦ eLpNorm (Q x.1 - Q x.2) (ENNReal.ofReal p) μ) atTop (𝓝 0)) :
    ∃ G : X → ℂ, Tendsto (fun k ↦ eLpNorm (Q k - G) (ENNReal.ofReal p) μ) atTop (𝓝 0) := by
  have hN : ∀ n : ℕ, ∃ N, ∀ k ≥ N, ∀ l ≥ N,
      eLpNorm (Q k - Q l) (ENNReal.ofReal p) μ ≤ (4⁻¹ : ℝ≥0∞) ^ n := by
    intro n
    have h0 : (0 : ℝ≥0∞) < (4⁻¹) ^ n := ENNReal.pow_pos (by simp) n
    obtain ⟨⟨N, N'⟩, hN⟩ := eventually_atTop.1 (h.eventually (ge_mem_nhds h0))
    exact ⟨max N N', fun k hk l hl ↦ hN (k, l)
      ⟨(le_max_left _ _).trans hk, (le_max_right _ _).trans hl⟩⟩
  choose N hN using hN
  set s : ℕ → ℕ := fun n ↦ ∑ j ∈ Finset.range (n + 1), (N j + 1) with hs
  have hsN : ∀ n, N n ≤ s n := fun n ↦ by
    have := Finset.single_le_sum (f := fun j ↦ N j + 1) (fun _ _ ↦ Nat.zero_le _)
      (Finset.self_mem_range_succ n)
    simp only [hs]
    omega
  have hsm : StrictMono s := strictMono_nat_of_lt_succ fun n ↦ by
    simp only [hs, Finset.sum_range_succ _ (n + 1)]
    omega
  -- Borel–Cantelli
  have hmeas : ∀ n, μ {x | (2⁻¹ : ℝ≥0∞) ^ n ≤ ‖(Q (s (n + 1)) - Q (s n)) x‖ₑ} ≤
      ((2⁻¹ : ℝ≥0∞) ^ p) ^ n := by
    intro n
    have h1 := meas_ge_le_mul_pow_eLpNorm_eNorm (μ := μ) (p := ENNReal.ofReal p)
      (by simpa using hp) ENNReal.ofReal_ne_top (f := Q (s (n + 1)) - Q (s n))
      (ε := (2⁻¹ : ℝ≥0∞) ^ n) (pow_ne_zero _ (by simp))
      (fun h ↦ absurd h (ENNReal.pow_ne_top (by simp)))
    rw [ENNReal.toReal_ofReal hp.le] at h1
    refine h1.trans ?_
    have h2 := hN n (s (n + 1)) ((hsN n).trans (hsm.monotone n.le_succ)) (s n) (hsN n)
    refine (mul_le_mul_right (ENNReal.rpow_le_rpow h2 hp.le) _).trans_eq ?_
    rw [← ENNReal.mul_rpow_of_nonneg _ _ hp.le, ENNReal.inv_pow, inv_inv, ← mul_pow]
    have h3 : (2 : ℝ≥0∞) * 4⁻¹ = 2⁻¹ := by
      have e : (4 : ℝ≥0∞) = 2 * 2 := by norm_num
      rw [e, ENNReal.mul_inv (by simp) (by simp), ← mul_assoc,
        ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top, one_mul]
    rw [h3, ← ENNReal.rpow_natCast, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ← ENNReal.rpow_mul, mul_comm]
  have hsum : ∑' n, μ {x | (2⁻¹ : ℝ≥0∞) ^ n ≤ ‖(Q (s (n + 1)) - Q (s n)) x‖ₑ} ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hmeas)
    rw [ENNReal.tsum_geometric]
    refine ENNReal.inv_ne_top.2 (tsub_pos_of_lt ?_).ne'
    exact ENNReal.rpow_lt_one (ENNReal.inv_lt_one.2 (by norm_num)) hp
  have hae : ∀ᵐ x ∂μ, ∃ c : ℂ, Tendsto (fun n ↦ Q (s n) x) atTop (𝓝 c) := by
    filter_upwards [ae_eventually_notMem hsum] with x hx
    refine cauchySeq_tendsto_of_complete (cauchySeq_of_summable_dist ?_)
    refine Summable.of_norm_bounded_eventually_nat summable_geometric_two ?_
    filter_upwards [hx] with n hn
    simp only [not_le, Pi.sub_apply] at hn
    rw [Real.norm_of_nonneg dist_nonneg, dist_comm, dist_eq_norm, one_div]
    have := ENNReal.toReal_mono (ENNReal.pow_ne_top (by simp)) hn.le
    simpa using this
  obtain ⟨G, hGm, hG⟩ := exists_stronglyMeasurable_limit_of_tendsto_ae (fun n ↦ hQ (s n)) hae
  refine ⟨G, ?_⟩
  rw [ENNReal.tendsto_atTop_zero]
  intro ε hε
  obtain ⟨⟨M, M'⟩, hM⟩ := eventually_atTop.1 (h.eventually (ge_mem_nhds hε))
  refine ⟨max M M', fun k hk ↦ ?_⟩
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ (Q k - Q (s n)) x) atTop (𝓝 ((Q k - G) x)) := by
    filter_upwards [hG] with x hx
    exact tendsto_const_nhds.sub hx
  refine (Lp.eLpNorm_lim_le_liminf_eLpNorm (fun n ↦ (hQ k).sub (hQ (s n))) _
    ((hQ k).sub hGm.aestronglyMeasurable) hlim).trans ?_
  refine liminf_le_of_frequently_le' (Eventually.frequently ?_)
  filter_upwards [eventually_ge_atTop (max M M')] with n hn
  exact hM (k, s n) ⟨(le_max_left _ _).trans hk,
    (le_max_right _ _).trans (hn.trans hsm.le_apply)⟩

end ContractiveBergman
