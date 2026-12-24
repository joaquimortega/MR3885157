/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Distribution
public import Monotonicity.Rearrangement

/-!
# The main theorems

Theorems 1.1, 1.2, 1.3 and 5.1 of the paper, with Remarks 1.4 and 2.1. Theorems 1.1 and 1.2 follow
from `Monotonicity.Distribution`. They give that the distribution function crosses a solution of
(1.3) at most once, and Theorems 1.3 and 5.1 follow from the results on such crossings in
`Monotonicity.Crossing` and `Monotonicity.Rearrangement`.

Deviations from the paper: if `M` is compact, Theorem 1.2 asks for dimension at least `2`, and in
Theorem 1.3 the solution `μ₀` takes values less than `|M|`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

variable [Nontrivial E] {u : M → ℝ} {U : Set M} {τ : EReal} {c : ℝ} {h : ℝ → ℝ}

/-- Theorem 1.2 gives the hypothesis of the theorems of `Monotonicity.Crossing`: the distribution
function of `u` crosses a solution of (1.3) at most once. -/
theorem IsSuperlevelAdmissible.singleCrossing (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U ⊥ c) {ν : ℝ → ℝ} {t₀ : ℝ}
    (hν : IsODESolution h c ν (Iio t₀))
    (hνV : ∀ t < t₀, ν t ∈ massInterval (volumeMeasure I M univ)) :
    SingleCrossing ((volumeMeasure I M).restrict U) u ν t₀ := by
  have hh := hiso.contDiffOn.continuousOn
  have hreal : ∀ t : ℝ, ((volumeMeasure I M).restrict U).real {x | t ≤ u x} =
      superlevelVolume I u U t := fun t ↦ by
    rw [measureReal_def, Measure.restrict_apply' hu.isOpen.measurableSet, inter_comm]
    rfl
  have hfin : ∀ t : ℝ, volumeMeasure I M {x ∈ U | t ≤ u x} < ⊤ := fun t ↦
    (hu.isCompact t (EReal.bot_lt_coe t)).measure_lt_top
  -- the restriction of the solution to `[s, t]`
  have hsol : ∀ s t : ℝ, t < t₀ → IsODESolution h c ν (Icc s t) := fun s t ht r hr ↦
    (hν r (hr.2.trans_lt ht)).mono fun x hx ↦ hx.2.trans_lt ht
  have hmass : ∀ s t : ℝ, t < t₀ → ∀ r ∈ Icc s t, ν r ∈ massInterval (volumeMeasure I M univ) :=
    fun s t ht r hr ↦ hνV r (hr.2.trans_lt ht)
  refine ⟨hu.contMDiffOn.continuousOn.aemeasurable hu.isOpen.measurableSet, fun t ↦ ?_,
    fun s t hst ht hle ↦ ?_, fun s t hst ht hlt ↦ ?_⟩
  · rw [Measure.restrict_apply' hu.isOpen.measurableSet, inter_comm]
    exact hfin t
  · rw [hreal] at hle ⊢
    exact hu.isODESolution_le hiso hc (EReal.bot_lt_coe s) hst (hsol s t ht) (hmass s t ht) hle
  · rw [hreal] at hlt ⊢
    have hνs := hmass s t ht s (left_mem_Icc.2 hst.le)
    have hνt := hmass s t ht t (right_mem_Icc.2 hst.le)
    have htpos : 0 < superlevelVolume I u U t := hνt.1.trans hlt
    have hμle : superlevelVolume I u U t ≤ superlevelVolume I u U s :=
      ENNReal.toReal_mono (hfin s).ne (measure_mono fun x hx ↦ ⟨hx.1, hst.le.trans hx.2⟩)
    by_cases hV : superlevelVolume I u U s ∈ massInterval (volumeMeasure I M univ)
    · have htm : superlevelVolume I u U t ∈ massInterval (volumeMeasure I M univ) :=
        ⟨htpos, (ENNReal.ofReal_le_ofReal hμle).trans_lt hV.2⟩
      have h1 := hu.le_integral hiso hc (EReal.bot_lt_coe s) hst htpos hV
      have h2 := (hsol s t ht).integral_eq hc hh hiso.pos ordConnected_Icc (hmass s t ht)
        (left_mem_Icc.2 hst.le) (right_mem_Icc.2 hst.le)
      by_contra hcon
      push Not at hcon
      have h3 := hiso.integral_div_nonneg hV hνs hcon
      have h4 : 0 < ∫ y in (ν t)..(superlevelVolume I u U t), y / h y := by
        refine intervalIntegral.intervalIntegral_pos_of_pos_on
          (hiso.intervalIntegrable_div hνt htm) (fun y hy ↦ ?_) hlt
        have hy0 : 0 < y := hνt.1.trans hy.1
        exact div_pos hy0 (hiso.pos y
          ⟨hy0, (ENNReal.ofReal_le_ofReal hy.2.le).trans_lt htm.2⟩)
      have h5 := intervalIntegral.integral_add_adjacent_intervals
        (hiso.intervalIntegrable_div hνt htm) (hiso.intervalIntegrable_div htm hV)
      have h6 := intervalIntegral.integral_add_adjacent_intervals
        (hiso.intervalIntegrable_div hνt hV) (hiso.intervalIntegrable_div hV hνs)
      linarith
    · -- `{u ≥ s}` has full measure
      have hsle : volumeMeasure I M univ ≤ volumeMeasure I M {x ∈ U | s ≤ u x} := by
        by_contra hcon
        push Not at hcon
        refine hV ⟨htpos.trans_le hμle, ?_⟩
        rwa [superlevelVolume, ENNReal.ofReal_toReal (hfin s).ne]
      have hVtop := ne_top_of_le_ne_top (hfin s).ne hsle
      exact ((ENNReal.ofReal_lt_iff_lt_toReal hνs.1.le hVtop).1 hνs.2).trans_le
        (ENNReal.toReal_mono (hfin s).ne hsle)

/-- **Theorem 1.1.** Let `u` be a Morse function of class `C²` with compact superlevel sets and
`Δu ≥ -c`. Then `μ(t) = |{u ≥ t}|` is locally absolutely continuous and `μ' ≤ -H(μ) / (c μ)` for
almost all `t < t₀ = sup u`. -/
theorem theorem1_1 (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hmorse : ∀ x, mfderiv I 𝓘(ℝ) u x = 0 → IsManifoldNondegenerateCriticalPoint I u x)
    (hcomp : ∀ t : ℝ, IsCompact {x | t ≤ u x}) (hΔ : ∀ x, -c ≤ laplacian I u x) :
    (∀ a b : ℝ, AbsolutelyContinuousOnInterval (superlevelVolume I u univ) a b) ∧
      ∀ᵐ t : ℝ, (∃ x, t < u x) → ∃ d, HasDerivAt (superlevelVolume I u univ) d t ∧
        d ≤ -(h (superlevelVolume I u univ t) / (c * superlevelVolume I u univ t)) := by
  have hadm : IsSuperlevelAdmissible I u univ ⊥ c :=
    ⟨isOpen_univ, hu.contMDiffOn, fun t _ ↦ by simpa using hcomp t, fun x _ _ ↦ hΔ x⟩
  refine ⟨fun a b ↦ hadm.absolutelyContinuousOnInterval (fun x _ ↦ hmorse x)
    (EReal.bot_lt_coe a) (EReal.bot_lt_coe b), ?_⟩
  filter_upwards [hadm.ae_deriv_le hiso hc] with t ht ⟨x, hx⟩
  exact ht (EReal.bot_lt_coe t) ⟨x, mem_univ x, hx⟩

/-- **Theorem 1.2.** Let `u` be of class `C²` with compact superlevel sets and `Δu ≥ -c`. For
`t₁ < t₂ < t₀ = sup u`, the solution of (1.3) with `g(t₂) = μ(t₂)` exists on `[t₁, t₂]`, and
`g(t₁) ≤ μ(t₁)`. If `M` is compact, its dimension must be at least `2`. -/
theorem theorem1_2 (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hdim : CompactSpace M → 2 ≤ finrank ℝ E) (hu : ContMDiff I 𝓘(ℝ) 2 u)
    (hcomp : ∀ t : ℝ, IsCompact {x | t ≤ u x}) (hΔ : ∀ x, -c ≤ laplacian I u x)
    {t₁ t₂ : ℝ} (h12 : t₁ < t₂) (h2 : ∃ x, t₂ < u x) :
    ∃ g : ℝ → ℝ, g t₂ = superlevelVolume I u univ t₂ ∧ IsODESolution h c g (Icc t₁ t₂) ∧
      ∀ t ∈ Icc t₁ t₂, 0 < g t ∧ g t ≤ superlevelVolume I u univ t := by
  have hadm : IsSuperlevelAdmissible I u univ ⊥ c :=
    ⟨isOpen_univ, hu.contMDiffOn, fun t _ ↦ by simpa using hcomp t, fun x _ _ ↦ hΔ x⟩
  obtain ⟨x, hx⟩ := h2
  exact hadm.exists_isODESolution hiso hc hdim (EReal.bot_lt_coe t₁) h12 ⟨x, mem_univ x, hx⟩

/-- **Theorem 1.3**, with Remark 1.4: `u` is of class `C²` on an open set `U`, with compact
superlevel sets and `Δu ≥ -c`. Here `U = M`, or `U = {u > -∞}` for a function with values in
`[-∞, ∞)`. The function `μ₀` is a solution of (1.3) on `(-∞, t₀)`, with `∫ F' μ₀ = 1` and limit `0`
at `t₀`; the condition `μ₀ < |M|` loses nothing in dimension at least `2`. Then `u ≤ t₀`, the
inequality (1.6) holds, and if `G` is not linear there is equality only if the two sides are `-∞` or
`μ = μ₀`. -/
theorem theorem1_3 (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U ⊥ c) {F G μ₀ : ℝ → ℝ} {t₀ : ℝ} (hF : ContDiff ℝ 1 F)
    (hFm : StrictMono F) (hF0 : Tendsto F atBot (𝓝 0)) (hG : ConvexOn ℝ (Icc 0 (F t₀)) G)
    (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hnorm : ∫⁻ x in U, ENNReal.ofReal (F (u x)) ∂volumeMeasure I M = 1)
    (hμ : IsODESolution h c μ₀ (Iio t₀))
    (hμV : ∀ t < t₀, μ₀ t ∈ massInterval (volumeMeasure I M univ))
    (hμ0 : Tendsto μ₀ (𝓝[<] t₀) (𝓝 0)) (hμ1 : ∫ t in Iio t₀, deriv F t * μ₀ t = 1) :
    (∀ x ∈ U, u x ≤ t₀) ∧
      extIntegral ((volumeMeasure I M).restrict U) (fun x ↦ G (F (u x))) ≤
        extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * μ₀ t) ∧
      (¬ IsLinearOn G (F t₀) →
        extIntegral ((volumeMeasure I M).restrict U) (fun x ↦ G (F (u x))) =
          extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * μ₀ t) →
        extIntegral ((volumeMeasure I M).restrict U) (fun x ↦ G (F (u x))) = ⊥ ∨
          ∀ t < t₀, superlevelVolume I u U t = μ₀ t) := by
  have hF' : IsNormalizedProfile F μ₀ t₀ :=
    ⟨hF, hFm, hF0, fun t ht ↦ (hμ t ht).continuousWithinAt, fun t ht ↦ (hμV t ht).1, hμ0, hμ1⟩
  have hcr := hu.singleCrossing hiso hc hμ hμV
  refine ⟨fun x hx ↦ ?_, hcr.extIntegral_le hF' hnorm hG hGc hG0, fun hlin heq ↦ ?_⟩
  · by_contra hlt
    push Not at hlt
    have ho : IsOpen (U ∩ u ⁻¹' Ioi t₀) :=
      hu.contMDiffOn.continuousOn.isOpen_inter_preimage hu.isOpen isOpen_Ioi
    refine (ho.measure_pos (volumeMeasure I M) ⟨x, hx, hlt⟩).ne' ?_
    have h0 := hcr.measure_eq_zero hF' hnorm
    rw [Measure.restrict_apply' hu.isOpen.measurableSet] at h0
    refine measure_mono_null (fun y hy ↦ ?_) h0
    exact ⟨le_of_lt (show t₀ < u y from hy.2), hy.1⟩
  · refine or_iff_not_imp_left.2 fun hbot t ht ↦ ?_
    rw [← hcr.eq_of_extIntegral_eq hF' hnorm hG hGc hG0 hlin heq hbot t ht, measureReal_def,
      Measure.restrict_apply' hu.isOpen.measurableSet, inter_comm]
    rfl

/-- **Theorem 5.1.** Under the assumptions of Theorem 1.3, with `|M \ U| = 0` and `G > 0` on
`(0, F(t₀)]`, the inequality (5.1) holds for every measurable set `Ω`. For `0 < |Ω| < |M|` there is
equality if and only if `μ = μ₀` and `Ω` is a superlevel set of `u`, up to null sets. For
`|Ω| = |M|` the same holds with `Ω = M` if `G` is not linear; if `G` is linear, there is equality
for every `u` if and only if `Ω = M` up to a null set. -/
theorem theorem5_1 (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U ⊥ c) (hU : volumeMeasure I M Uᶜ = 0)
    {F G μ₀ : ℝ → ℝ} {t₀ : ℝ} (hF : ContDiff ℝ 1 F)
    (hFm : StrictMono F) (hF0 : Tendsto F atBot (𝓝 0)) (hG : ConvexOn ℝ (Icc 0 (F t₀)) G)
    (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0) (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x)
    (hnorm : ∫⁻ x in U, ENNReal.ofReal (F (u x)) ∂volumeMeasure I M = 1)
    (hμ : IsODESolution h c μ₀ (Iio t₀))
    (hμV : ∀ t < t₀, μ₀ t ∈ massInterval (volumeMeasure I M univ))
    (hμ0 : Tendsto μ₀ (𝓝[<] t₀) (𝓝 0)) (hμ1 : ∫ t in Iio t₀, deriv F t * μ₀ t = 1)
    {Ω : Set M} (hΩ : MeasurableSet Ω) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂volumeMeasure I M ≤
        profileIntegral F G μ₀ t₀ (volumeMeasure I M Ω) ∧
      (volumeMeasure I M Ω ≠ 0 → volumeMeasure I M Ω < volumeMeasure I M univ →
        (∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂volumeMeasure I M =
            profileIntegral F G μ₀ t₀ (volumeMeasure I M Ω) ↔
          (∀ t < t₀, superlevelVolume I u U t = μ₀ t) ∧ Ω =ᵐ[volumeMeasure I M]
            {x | Function.invFunOn μ₀ (Iio t₀) (volumeMeasure I M Ω).toReal ≤ u x})) ∧
      (¬ IsLinearOn G (F t₀) → volumeMeasure I M Ω = volumeMeasure I M univ →
        (∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂volumeMeasure I M =
            profileIntegral F G μ₀ t₀ (volumeMeasure I M Ω) ↔
          (∀ t < t₀, superlevelVolume I u U t = μ₀ t) ∧ Ω =ᵐ[volumeMeasure I M] univ)) ∧
      (IsLinearOn G (F t₀) → volumeMeasure I M Ω = volumeMeasure I M univ →
        (∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂volumeMeasure I M =
            profileIntegral F G μ₀ t₀ (volumeMeasure I M Ω) ↔
          Ω =ᵐ[volumeMeasure I M] univ)) := by
  have hF' : IsNormalizedProfile F μ₀ t₀ :=
    ⟨hF, hFm, hF0, fun t ht ↦ (hμ t ht).continuousWithinAt, fun t ht ↦ (hμV t ht).1, hμ0, hμ1⟩
  have hae : ∀ᵐ x ∂volumeMeasure I M, x ∈ U := mem_ae_iff.2 hU
  have hm : (volumeMeasure I M).restrict U = volumeMeasure I M :=
    Measure.restrict_eq_self_of_ae_mem hae
  have hcr := hm ▸ hu.singleCrossing hiso hc hμ hμV
  rw [hm] at hnorm
  have hh := hiso.contDiffOn.continuousOn
  have hanti := hμ.strictAntiOn hc hh hiso.pos ordConnected_Iio hμV
  have hbij : BijOn μ₀ (Iio t₀) (massInterval (volumeMeasure I M univ)) :=
    ⟨hμV, hanti.injOn, hμ.surjOn hc hh hiso.pos hμV hμ0⟩
  have hreal : ∀ t : ℝ, (volumeMeasure I M).real {x | t ≤ u x} = superlevelVolume I u U t := by
    intro t
    rw [measureReal_def, superlevelVolume]
    congr 1
    refine measure_congr (eventuallyEqSet_iff.2 ?_)
    filter_upwards [hae] with x hx
    exact ⟨fun h ↦ ⟨hx, h⟩, And.right⟩
  refine ⟨hcr.setLIntegral_le hF' hanti hbij hnorm hG hGc hG0 hGpos Ω, fun h0 h1 ↦ ?_,
    fun hlin h1 ↦ ?_, fun hlin h1 ↦ ?_⟩
  · simpa only [hreal] using
      hcr.setLIntegral_eq_iff hF' hanti hbij hnorm hG hGc hG0 hGpos hΩ h0 h1
  · simpa only [hreal] using
      hcr.setLIntegral_eq_iff_of_measure_eq hF' hanti hbij hnorm hG hGc hG0 hGpos hlin hΩ h1
  · exact hcr.setLIntegral_eq_iff_of_isLinearOn hF' hanti hbij hnorm hGpos hlin hΩ h1

end Monotonicity
