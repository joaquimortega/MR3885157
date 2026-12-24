/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Rearrangement

/-!
# Theorems 1.3 and 5.1 for `F(t) = K exp(p t)`

In the three applications `F(t) = K exp(p t)` and `t₀ = 0`, and the extremal functions have the
distribution function `ν`. This file states Theorems 1.3 and 5.1 in terms of `exp(p u)`, by applying
them to the function `x ↦ G(x / K)`.

As in `Monotonicity.Rearrangement`, and unlike in the paper, linear `G` is not excluded in the case
of equality `|Ω| = |M|`: then there is equality for every `u`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {u u₀ : X → ℝ} {G ν : ℝ → ℝ} {K p : ℝ}

/-! ### The function `x ↦ G (x / K)` on `[0, K]` -/

/-- If `G` is convex on `[0, 1]`, then `x ↦ G(x / K)` is convex on `[0, K]`. -/
private lemma convexOn_div (hK : 0 < K) (hG : ConvexOn ℝ (Icc 0 1) G) :
    ConvexOn ℝ (Icc 0 K) fun x ↦ G (x / K) := by
  have h := hG.comp_linearMap (LinearMap.mulRight ℝ K⁻¹)
  have e : LinearMap.mulRight ℝ K⁻¹ ⁻¹' Icc 0 1 = Icc 0 K := by
    ext x
    simp only [mem_preimage, LinearMap.mulRight_apply, ← div_eq_mul_inv, mem_Icc,
      le_div_iff₀ hK, div_le_iff₀ hK, zero_mul, one_mul]
  rw [e] at h
  exact h

/-- If `G` is continuous on `[0, 1]`, then `x ↦ G(x / K)` is continuous on `[0, K]`. -/
private lemma continuousOn_div (hK : 0 < K) (hGc : ContinuousOn G (Icc 0 1)) :
    ContinuousOn (fun x ↦ G (x / K)) (Icc 0 K) := by
  refine hGc.comp (continuousOn_id.div_const K) fun x hx ↦ ?_
  exact ⟨div_nonneg hx.1 hK.le, (div_le_one hK).2 hx.2⟩

/-- `x ↦ G(x / K)` is linear on `[0, K]` if and only if `G` is linear on `[0, 1]`. -/
private lemma isLinearOn_div_iff (hK : 0 < K) :
    IsLinearOn (fun x ↦ G (x / K)) K ↔ IsLinearOn G 1 := by
  constructor
  · rintro ⟨a, ha⟩
    refine ⟨a * K, fun y hy ↦ ?_⟩
    have h := ha (K * y) ⟨mul_nonneg hK.le hy.1, mul_le_of_le_one_right hK.le hy.2⟩
    simp only [mul_div_cancel_left₀ _ hK.ne'] at h
    rw [h, mul_assoc]
  · rintro ⟨a, ha⟩
    refine ⟨a / K, fun x hx ↦ ?_⟩
    simp only
    rw [ha _ ⟨div_nonneg hx.1 hK.le, (div_le_one hK).2 hx.2⟩]
    ring

/-- The hypotheses of Theorem 1.3 on the function `x ↦ G(x / K)` and `F(t) = K exp(p t)`. -/
private lemma hypotheses_div (hK : 0 < K) (hG : ConvexOn ℝ (Icc 0 1) G)
    (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0) :
    ConvexOn ℝ (Icc 0 (K * Real.exp (p * 0))) (fun x ↦ G (x / K)) ∧
      ContinuousOn (fun x ↦ G (x / K)) (Icc 0 (K * Real.exp (p * 0))) ∧
      (fun x ↦ G (x / K)) 0 = 0 := by
  have hF0 : K * Real.exp (p * 0) = K := by simp
  rw [hF0]
  exact ⟨convexOn_div hK hG, continuousOn_div hK hGc, by simp [hG0]⟩

/-! ### The theorems -/

/-- A crossing property is transferred to another space with a proportional distribution
function. -/
theorem SingleCrossing.transfer {Y : Type*} [MeasurableSpace Y] {n : Measure Y} {v : Y → ℝ}
    {t₀ k : ℝ} (hk : 0 < k) (hcr : SingleCrossing m u (fun t ↦ k * ν t) t₀) (hv : AEMeasurable v n)
    (h : ∀ t : ℝ, m {x | t ≤ u x} = ENNReal.ofReal k * n {y | t ≤ v y}) :
    SingleCrossing n v ν t₀ := by
  have hk0 : ENNReal.ofReal k ≠ 0 := (ENNReal.ofReal_pos.2 hk).ne'
  have hreal : ∀ t : ℝ, m.real {x | t ≤ u x} = k * n.real {y | t ≤ v y} := fun t ↦ by
    rw [measureReal_def, h t, ENNReal.toReal_mul, ENNReal.toReal_ofReal hk.le, ← measureReal_def]
  refine ⟨hv, fun t ↦ ?_, fun s t hst ht hle ↦ ?_, fun s t hst ht hlt ↦ ?_⟩
  · have h1 := hcr.lt_top t
    rw [h t] at h1
    refine lt_top_iff_ne_top.2 fun htop ↦ ?_
    rw [htop, ENNReal.mul_top hk0] at h1
    exact lt_irrefl _ h1
  · have h1 := hcr.le_of_le hst ht (by rw [hreal]; exact mul_le_mul_of_nonneg_left hle hk.le)
    rw [hreal] at h1
    exact le_of_mul_le_mul_left h1 hk
  · have h1 := hcr.lt_of_lt hst ht (by rw [hreal]; exact mul_lt_mul_of_pos_left hlt hk)
    rw [hreal] at h1
    exact lt_of_mul_lt_mul_left h1 hk.le

/-- The pointwise bound: `exp(p u) ≤ 1` almost everywhere. -/
theorem SingleCrossing.ae_exp_le_one (hp : 0 < p) (hcr : SingleCrossing m u ν 0)
    (hF : IsNormalizedProfile (fun t ↦ K * Real.exp (p * t)) ν 0)
    (hnorm : ∫⁻ x, ENNReal.ofReal (K * Real.exp (p * u x)) ∂m = 1) :
    ∀ᵐ x ∂m, Real.exp (p * u x) ≤ 1 := by
  refine (measure_eq_zero_iff_ae_notMem.1 (hcr.measure_eq_zero hF hnorm)).mono fun x hx ↦ ?_
  have h : u x < 0 := not_le.1 hx
  exact Real.exp_le_one_iff.2 (mul_nonpos_of_nonneg_of_nonpos hp.le h.le)

/-- Theorem 1.3 for `F(t) = K exp(p t)`: the functional is largest at `u₀`. -/
theorem SingleCrossing.extIntegral_exp_le (hK : 0 < K) (hcr : SingleCrossing m u ν 0)
    (hF : IsNormalizedProfile (fun t ↦ K * Real.exp (p * t)) ν 0)
    (hnorm : ∫⁻ x, ENNReal.ofReal (K * Real.exp (p * u x)) ∂m = 1) (hu₀ : AEMeasurable u₀ m)
    (h₀ : ∀ t < 0, m {x | t ≤ u₀ x} = ENNReal.ofReal (ν t))
    (hG : ConvexOn ℝ (Icc 0 1) G) (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0) :
    extIntegral m (fun x ↦ G (Real.exp (p * u x))) ≤
      extIntegral m (fun x ↦ G (Real.exp (p * u₀ x))) := by
  have e : ∀ w : X → ℝ, (fun x ↦ G (K * Real.exp (p * w x) / K)) =
      fun x ↦ G (Real.exp (p * w x)) := fun w ↦
    funext fun x ↦ by rw [mul_div_cancel_left₀ _ hK.ne']
  obtain ⟨hGv, hGcv, hGv0⟩ := hypotheses_div (p := p) hK hG hGc hG0
  have h1 := hcr.extIntegral_le (G := fun x ↦ G (x / K)) hF hnorm hGv hGcv hGv0
  have h2 := extIntegral_eq_of_measure_eq (G := fun x ↦ G (x / K)) hu₀ hF h₀ hGv hGcv hGv0
  rw [e] at h1 h2
  rwa [h2]

/-- Theorem 1.3 for `F(t) = K exp(p t)`, the case of equality. -/
theorem SingleCrossing.eq_of_extIntegral_exp_eq (hK : 0 < K) (hcr : SingleCrossing m u ν 0)
    (hF : IsNormalizedProfile (fun t ↦ K * Real.exp (p * t)) ν 0)
    (hnorm : ∫⁻ x, ENNReal.ofReal (K * Real.exp (p * u x)) ∂m = 1) (hu₀ : AEMeasurable u₀ m)
    (h₀ : ∀ t < 0, m {x | t ≤ u₀ x} = ENNReal.ofReal (ν t))
    (hG : ConvexOn ℝ (Icc 0 1) G) (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0)
    (hlin : ¬ IsLinearOn G 1)
    (heq : extIntegral m (fun x ↦ G (Real.exp (p * u x))) =
      extIntegral m (fun x ↦ G (Real.exp (p * u₀ x))))
    (hbot : extIntegral m (fun x ↦ G (Real.exp (p * u x))) ≠ ⊥) :
    ∀ t < 0, m.real {x | t ≤ u x} = ν t := by
  have hF0 : K * Real.exp (p * 0) = K := by simp
  have e : ∀ w : X → ℝ, (fun x ↦ G (K * Real.exp (p * w x) / K)) =
      fun x ↦ G (Real.exp (p * w x)) := fun w ↦
    funext fun x ↦ by rw [mul_div_cancel_left₀ _ hK.ne']
  obtain ⟨hGv, hGcv, hGv0⟩ := hypotheses_div (p := p) hK hG hGc hG0
  have h2 := extIntegral_eq_of_measure_eq (G := fun x ↦ G (x / K)) hu₀ hF h₀ hGv hGcv hGv0
  refine hcr.eq_of_extIntegral_eq (G := fun x ↦ G (x / K)) hF hnorm hGv hGcv hGv0 ?_ ?_ ?_
  · rw [hF0, isLinearOn_div_iff hK]
    exact hlin
  · rw [e, heq, ← h2, e]
  · rwa [e]

/-- The right-hand side of the local estimates: the integral of `G(q(s))` for `0 < s < a`. -/
noncomputable def localBound (G q : ℝ → ℝ) (a : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in massInterval a, ENNReal.ofReal (G (q s))

/-- Theorem 5.1 for `F(t) = K exp(p t)`, where `q(ν(t)) = exp(p t)`: the inequality and the cases of
equality. -/
theorem SingleCrossing.setLIntegral_exp_le (hK : 0 < K) (hcr : SingleCrossing m u ν 0)
    (hF : IsNormalizedProfile (fun t ↦ K * Real.exp (p * t)) ν 0) (hanti : StrictAntiOn ν (Iio 0))
    (hbij : BijOn ν (Iio 0) (massInterval (m univ))) {q : ℝ → ℝ}
    (hq : ∀ t < 0, q (ν t) = Real.exp (p * t))
    (hnorm : ∫⁻ x, ENNReal.ofReal (K * Real.exp (p * u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 1) G) (hGc : ContinuousOn G (Icc 0 1)) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 1, 0 < G x) {Ω : Set X} (hΩ : MeasurableSet Ω) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (Real.exp (p * u x))) ∂m ≤ localBound G q (m Ω) ∧
      (m Ω ≠ 0 → m Ω < m univ →
        (∫⁻ x in Ω, ENNReal.ofReal (G (Real.exp (p * u x))) ∂m = localBound G q (m Ω) ↔
          (∀ t < 0, m.real {x | t ≤ u x} = ν t) ∧
            Ω =ᵐ[m] {x | q (m Ω).toReal ≤ Real.exp (p * u x)})) ∧
      (¬ IsLinearOn G 1 → m Ω = m univ →
        (∫⁻ x in Ω, ENNReal.ofReal (G (Real.exp (p * u x))) ∂m = localBound G q (m Ω) ↔
          (∀ t < 0, m.real {x | t ≤ u x} = ν t) ∧ Ω =ᵐ[m] univ)) ∧
      (IsLinearOn G 1 → m Ω = m univ →
        (∫⁻ x in Ω, ENNReal.ofReal (G (Real.exp (p * u x))) ∂m = localBound G q (m Ω) ↔
          Ω =ᵐ[m] univ)) := by
  have hF0 : K * Real.exp (p * 0) = K := by simp
  have hp : 0 < p := by
    have h : K * Real.exp (p * 0) < K * Real.exp (p * 1) := hF.strictMono zero_lt_one
    have h' := Real.exp_lt_exp.1 (lt_of_mul_lt_mul_left h hK.le)
    simpa using h'
  have e : ∀ x, G (K * Real.exp (p * u x) / K) = G (Real.exp (p * u x)) := fun x ↦ by
    rw [mul_div_cancel_left₀ _ hK.ne']
  obtain ⟨hGv, hGcv, hGv0⟩ := hypotheses_div (p := p) hK hG hGc hG0
  have hGvpos : ∀ x ∈ Ioc 0 (K * Real.exp (p * 0)), 0 < (fun x ↦ G (x / K)) x := by
    rw [hF0]
    exact fun x hx ↦ hGpos _ ⟨div_pos hx.1 hK, (div_le_one hK).2 hx.2⟩
  have hinv : ∀ s ∈ massInterval (m univ),
      Function.invFunOn ν (Iio 0) s < 0 ∧ ν (Function.invFunOn ν (Iio 0) s) = s := fun s hs ↦
    ⟨Function.invFunOn_mem (hbij.surjOn hs), Function.invFunOn_eq (hbij.surjOn hs)⟩
  have hbound : profileIntegral (fun t ↦ K * Real.exp (p * t)) (fun x ↦ G (x / K)) ν 0 (m Ω) =
      localBound G q (m Ω) := by
    refine setLIntegral_congr_fun (measurableSet_massInterval _) fun s hs ↦ ?_
    obtain ⟨h1, h2⟩ := hinv s ⟨hs.1, hs.2.trans_le (measure_mono (subset_univ Ω))⟩
    have h3 := hq _ h1
    rw [h2] at h3
    simp only [mul_div_cancel_left₀ _ hK.ne', h3]
  refine ⟨?_, fun h0 h1 ↦ ?_, fun hlin h1 ↦ ?_, fun hlin h1 ↦ ?_⟩
  · have h := hcr.setLIntegral_le (G := fun x ↦ G (x / K)) hF hanti hbij hnorm hGv hGcv hGv0
      hGvpos Ω
    simpa only [e, hbound] using h
  · have h := hcr.setLIntegral_eq_iff (G := fun x ↦ G (x / K)) hF hanti hbij hnorm hGv hGcv hGv0
      hGvpos hΩ h0 h1
    have hfin : m Ω ≠ ⊤ := h1.ne_top
    have hmem : (m Ω).toReal ∈ massInterval (m univ) :=
      ⟨ENNReal.toReal_pos h0 hfin, by rwa [ENNReal.ofReal_toReal hfin]⟩
    obtain ⟨h2, h3⟩ := hinv _ hmem
    have h4 := hq _ h2
    rw [h3] at h4
    have hset : {x | q (m Ω).toReal ≤ Real.exp (p * u x)} =
        {x | Function.invFunOn ν (Iio 0) (m Ω).toReal ≤ u x} := by
      ext x
      simp only [mem_ofPred_eq, h4, Real.exp_le_exp, mul_le_mul_iff_right₀ hp]
    rw [hset]
    simpa only [e, hbound] using h
  · have h := hcr.setLIntegral_eq_iff_of_measure_eq (G := fun x ↦ G (x / K)) hF hanti hbij hnorm
      hGv hGcv hGv0 hGvpos (by rwa [hF0, isLinearOn_div_iff hK]) hΩ h1
    simpa only [e, hbound] using h
  · have h := hcr.setLIntegral_eq_iff_of_isLinearOn (G := fun x ↦ G (x / K)) hF hanti hbij hnorm
      hGvpos (by rwa [hF0, isLinearOn_div_iff hK]) hΩ h1
    simpa only [e, hbound] using h

end Monotonicity
