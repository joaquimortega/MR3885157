/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Crossing

/-!
# Theorem 5.1 as a statement about distribution functions

The local estimate (5.1) with its cases of equality, for a measure on any space and a distribution
function that crosses `ν` at most once. The case of equality for a set `Ω` of full measure is
different for linear `G`: then there is equality for every `u`.

Since `G > 0`, the right derivative `g` of `G` is positive, and both sides of (5.1) are integrals of
the kernel `k = g(F) F'`: the left one against `t ↦ m(Ω ∩ {u ≥ t})`, the right one against
`min(m(Ω), ν)`. The estimate follows from `∫ k min(a, μ) ≤ ∫ k min(a, ν)`, which is proved with the
crossing point of Lemma 3.1 and, for large `a`, with Theorem 1.3.

## Deviation from the paper

The paper excludes linear `G` in the case of equality `|Ω| = |M|` by mistake: then equality holds
for every `u` (`SingleCrossing.setLIntegral_eq_iff_of_isLinearOn`).
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {u : X → ℝ} {F G ν : ℝ → ℝ} {t₀ : ℝ}

/-- The right-hand side of (5.1): the integral of `G(F(ν⁻¹(s)))` for `0 < s < a`. -/
noncomputable def profileIntegral (F G ν : ℝ → ℝ) (t₀ : ℝ) (a : ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ s in massInterval a, ENNReal.ofReal (G (F (Function.invFunOn ν (Iio t₀) s)))

omit [MeasurableSpace X] in
/-- The superlevel sets decrease with the level. -/
private lemma superlevel_subset {s t : ℝ} (h : s ≤ t) : {x | t ≤ u x} ⊆ {x | s ≤ u x} :=
  ofPred_subset_ofPred.2 fun _ hx ↦ h.trans hx

/-! ### The kernel `k = g(F) F'`, where `g` is the right derivative of `G` -/

/-- The right derivative of `G` is positive inside the interval. -/
private lemma rderiv_pos {b x : ℝ} (hG : ConvexOn ℝ (Icc 0 b) G) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 b, 0 < G x) (hx : x ∈ Ioo 0 b) : 0 < rderiv G x := by
  have hxi : x ∈ interior (Icc 0 b) := by rwa [interior_Icc]
  refine lt_of_lt_of_le ?_ ((hG.slope_le_leftDeriv_of_mem_interior
    (left_mem_Icc.2 (hx.1.trans hx.2).le) hxi hx.1).trans
    (hG.leftDeriv_le_rightDeriv_of_mem_interior hxi))
  rw [slope_def_field, hG0, sub_zero, sub_zero]
  exact div_pos (hGpos x ⟨hx.1, hx.2.le⟩) hx.1

/-- `∫_{-∞}^y k = G(F(y))` for `y ≤ t₀`. -/
private lemma setLIntegral_posKernel (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {y : ℝ} (hy : y ≤ t₀) :
    ∫⁻ t in Iic y, posKernel F G t = ENNReal.ofReal (G (F y)) := by
  have hb := hF.apply_pos t₀
  have hFy := hF.strictMono.monotone hy
  have hint : IntegrableOn (rderiv G) (Ioc 0 (F y)) :=
    (integrableOn_rderiv hb hG hGc).mono_set (Ioc_subset_Ioc_right hFy)
  have h0 : ∀ᵐ z ∂volume.restrict (Ioc 0 (F y)), 0 ≤ rderiv G z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioc, ae_restrict_of_ae
      (Measure.ae_ne volume (F t₀))] with z hz hne
    exact (rderiv_pos hG hG0 hGpos ⟨hz.1, (hz.2.trans hFy).lt_of_ne hne⟩).le
  have e : ∫⁻ t in Iic y, posKernel F G t = ∫⁻ z in Ioc 0 (F y), ENNReal.ofReal (rderiv G z) :=
    hF.setLIntegral_deriv_mul_comp (fun z ↦ ENNReal.ofReal (rderiv G z)) y
  rw [e, ← ofReal_integral_eq_lintegral_ofReal hint h0,
    ← intervalIntegral.integral_of_le (hF.apply_pos y).le,
    eq_integral_rderiv hb hG hGc hG0 ⟨(hF.apply_pos y).le, hFy⟩]

/-- **Layer cake** with the kernel `k`, for a function with values in `(-∞, t₀]`. -/
private lemma lintegral_comp_eq_kernel [SFinite m] (hu : AEMeasurable u m)
    (hle : ∀ᵐ x ∂m, u x ≤ t₀) (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {P : ℝ → ℝ≥0∞}
    (hP : ∀ t < t₀, m {x | t ≤ u x} = P t) (h0 : ∀ t, t₀ < t → m {x | t ≤ u x} = 0) :
    ∫⁻ x, ENNReal.ofReal (G (F (u x))) ∂m = ∫⁻ t in Iio t₀, posKernel F G t * P t := by
  have h1 : ∫⁻ x, ENNReal.ofReal (G (F (u x))) ∂m =
      ∫⁻ x, (∫⁻ t in Iic (u x), posKernel F G t) ∂m :=
    lintegral_congr_ae (hle.mono fun x hx ↦
      (setLIntegral_posKernel hF hG hGc hG0 hGpos hx).symm)
  rw [h1, lintegral_setLIntegral_Iic_eq hu (measurable_posKernel hF).aemeasurable,
    setLIntegral_congr Iio_ae_eq_Iic, ← lintegral_indicator measurableSet_Iic]
  refine lintegral_congr_ae ((Measure.ae_ne volume t₀).mono fun t ht ↦ ?_)
  dsimp only
  rcases ht.lt_or_gt with h | h
  · rw [indicator_of_mem (mem_Iic.2 h.le), hP t h]
  · rw [indicator_of_notMem (mt mem_Iic.1 h.not_ge), h0 t h, mul_zero]

/-- Every interval below `t₀` has a set of positive measure where `k > 0`, so an almost everywhere
property of the points with `k ≠ 0` holds somewhere in it. -/
private lemma exists_of_ae_posKernel (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {P : ℝ → Prop} {p q : ℝ} (hpq : p < q) (hq : q ≤ t₀)
    (h : ∀ᵐ t, t ∈ Iio t₀ → posKernel F G t ≠ 0 → P t) : ∃ t ∈ Ioo p q, P t := by
  obtain ⟨t, ht, -, hP⟩ := hF.exists_of_ae_deriv_pos (P := P) hpq
    (h.mono fun s hs hsm hd ↦ hs (hsm.2.trans_le hq) (mul_ne_zero
      (ENNReal.ofReal_pos.2 hd).ne' (ENNReal.ofReal_pos.2 (rderiv_pos hG hG0 hGpos
        (hF.apply_mem_Ioo (hsm.2.trans_le hq)))).ne'))
  exact ⟨t, ht, hP⟩

/-- Strict monotonicity of `∫ k ·`, if the inequality is strict on an interval. -/
private lemma setLIntegral_kernel_mul_lt (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hG0 : G 0 = 0) (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x)
    {f g : ℝ → ℝ≥0∞} (hg : AEMeasurable g (volume.restrict (Iio t₀)))
    (hfin : ∫⁻ t in Iio t₀, posKernel F G t * f t ≠ ⊤) (hfg : ∀ t < t₀, f t ≤ g t) {p q : ℝ}
    (hpq : p < q) (hq : q ≤ t₀) (hlt : ∀ t ∈ Ioo p q, f t < g t) :
    ∫⁻ t in Iio t₀, posKernel F G t * f t < ∫⁻ t in Iio t₀, posKernel F G t * g t := by
  have hle : (fun t ↦ posKernel F G t * f t) ≤ᵐ[volume.restrict (Iio t₀)]
      fun t ↦ posKernel F G t * g t :=
    (ae_restrict_mem measurableSet_Iio).mono fun t ht ↦ mul_le_mul_right (hfg t ht) _
  refine (lintegral_mono_ae hle).lt_of_ne fun heq ↦ ?_
  have hae := ae_eq_of_ae_le_of_lintegral_le hle hfin
    ((measurable_posKernel hF).aemeasurable.mul hg) heq.ge
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio] at hae
  obtain ⟨t, ht, h⟩ := exists_of_ae_posKernel (P := fun t ↦ f t = g t) hF hG hG0 hGpos hpq hq
    (hae.mono fun t h htm hk ↦
      (ENNReal.mul_right_inj hk (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        ENNReal.ofReal_ne_top)).1 (h htm))
  exact (hlt t ht).ne h

/-! ### The right-hand side of (5.1) -/

/-- The interval `(0, a)` of masses, `a ∈ [0, ∞]`, is measurable. -/
theorem measurableSet_massInterval (a : ℝ≥0∞) : MeasurableSet (massInterval a) :=
  (measurableSet_lt measurable_const measurable_id).inter
    (measurableSet_lt ENNReal.measurable_ofReal measurable_const)

/-- `|{s < a : s ≤ y}| = min(a, y)`. -/
private lemma volume_massInterval_inter_Iic (a : ℝ≥0∞) (y : ℝ) :
    volume (Iic y ∩ massInterval a) = min a (ENNReal.ofReal y) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · have : Iic y ∩ massInterval ⊤ = Ioc 0 y := by
      ext s
      simp [massInterval, and_comm]
    rw [this, Real.volume_Ioc, sub_zero, min_eq_right le_top]
  have : massInterval a = Ioo 0 a.toReal := by
    ext s
    exact and_congr_right fun hs ↦ ENNReal.ofReal_lt_iff_lt_toReal hs.le ha
  rw [this]
  conv_rhs => rw [← ENNReal.ofReal_toReal ha]
  rcases lt_or_ge y a.toReal with h | h
  · have e : Iic y ∩ Ioo 0 a.toReal = Ioc 0 y := by
      ext s
      exact ⟨fun hs ↦ ⟨hs.2.1, hs.1⟩, fun hs ↦ ⟨hs.2, hs.1, hs.2.trans_lt h⟩⟩
    rw [e, Real.volume_Ioc, sub_zero, min_eq_right (ENNReal.ofReal_le_ofReal h.le)]
  · have e : Iic y ∩ Ioo 0 a.toReal = Ioo 0 a.toReal :=
      inter_eq_right.2 fun s hs ↦ hs.2.le.trans h
    rw [e, Real.volume_Ioo, sub_zero, min_eq_left (ENNReal.ofReal_le_ofReal h)]

/-- `∫_0^a G(F(ν⁻¹)) = ∫ k min(a, ν)`. -/
private lemma profileIntegral_eq (hF : IsNormalizedProfile F ν t₀)
    (hanti : StrictAntiOn ν (Iio t₀)) {V : ℝ≥0∞} (hbij : BijOn ν (Iio t₀) (massInterval V))
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {a : ℝ≥0∞} (ha : a ≤ V) :
    profileIntegral F G ν t₀ a =
      ∫⁻ t in Iio t₀, posKernel F G t * min a (ENNReal.ofReal (ν t)) := by
  set w := Function.invFunOn ν (Iio t₀)
  have hsub : massInterval a ⊆ massInterval V := fun s hs ↦ ⟨hs.1, hs.2.trans_le ha⟩
  have hw : ∀ s ∈ massInterval a, w s < t₀ ∧ ν (w s) = s := fun s hs ↦
    ⟨Function.invFunOn_mem (hbij.surjOn (hsub hs)), Function.invFunOn_eq (hbij.surjOn (hsub hs))⟩
  have hwanti : AntitoneOn w (massInterval a) := fun r hr s hs hrs ↦
    (hanti.le_iff_ge (hw r hr).1 (hw s hs).1).1 (by rwa [(hw r hr).2, (hw s hs).2])
  have hwm : AEMeasurable w (volume.restrict (massInterval a)) :=
    aemeasurable_restrict_of_antitoneOn (measurableSet_massInterval a) hwanti
  have hset : ∀ t, volume.restrict (massInterval a) {s | t ≤ w s} =
      volume ({s | t ≤ w s} ∩ massInterval a) := fun t ↦
    Measure.restrict_apply' (measurableSet_massInterval a)
  refine lintegral_comp_eq_kernel (m := volume.restrict (massInterval a)) hwm
    ((ae_restrict_mem (measurableSet_massInterval a)).mono fun s hs ↦ (hw s hs).1.le) hF hG hGc
    hG0 hGpos (fun t ht ↦ ?_) fun t ht ↦ ?_
  · have : {s | t ≤ w s} ∩ massInterval a = Iic (ν t) ∩ massInterval a := by
      ext s
      refine and_congr_left fun hs ↦ ?_
      have h := hanti.le_iff_ge (hw s hs).1 (show t ∈ Iio t₀ from ht)
      rw [(hw s hs).2] at h
      exact h.symm
    rw [hset, this, volume_massInterval_inter_Iic]
  · have : {s | t ≤ w s} ∩ massInterval a = ∅ :=
      eq_empty_of_forall_notMem fun s hs ↦ (hs.1.trans_lt (hw s hs.2).1).not_ge ht.le
    rw [hset, this, measure_empty]

/-! ### The left-hand side of (5.1) -/

/-- `∫_Ω G(F(u)) = ∫ k m(Ω ∩ {u ≥ t})`. -/
private lemma setLIntegral_eq_kernel (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) (Ω : Set X) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂m =
      ∫⁻ t in Iio t₀, posKernel F G t * m.restrict Ω {x | t ≤ u x} := by
  have := sigmaFinite_of_measure_superlevel_lt_top hcr.lt_top
  have h0 := hcr.measure_eq_zero hF hnorm
  have hle : ∀ᵐ x ∂m, u x ≤ t₀ :=
    (measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx ↦ (not_le.1 hx).le
  refine lintegral_comp_eq_kernel hcr.aemeasurable.restrict (ae_restrict_of_ae hle) hF hG hGc
    hG0 hGpos (fun _ _ ↦ rfl) fun t ht ↦ ?_
  refine le_antisymm ((Measure.restrict_apply_le _ _).trans ?_) zero_le
  exact (antitone_measure_superlevel ht.le).trans h0.le

/-- **Theorem 1.3** in terms of the kernel: `∫ k μ ≤ ∫ k ν`, with equality only if `μ = ν` when
`G` is not linear. -/
private lemma kernel_mu_le_nu (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) :
    ∫⁻ t in Iio t₀, posKernel F G t * m {x | t ≤ u x} ≤
        ∫⁻ t in Iio t₀, posKernel F G t * ENNReal.ofReal (ν t) ∧
      (¬ IsLinearOn G (F t₀) →
        ∫⁻ t in Iio t₀, posKernel F G t * m {x | t ≤ u x} =
          ∫⁻ t in Iio t₀, posKernel F G t * ENNReal.ofReal (ν t) →
        ∀ t < t₀, m.real {x | t ≤ u x} = ν t) := by
  set w := Function.invFunOn ν (Iio t₀)
  set J := massInterval (m univ)
  have hw : ∀ s ∈ J, w s < t₀ ∧ ν (w s) = s := fun s hs ↦
    ⟨Function.invFunOn_mem (hbij.surjOn hs), Function.invFunOn_eq (hbij.surjOn hs)⟩
  have hwanti : AntitoneOn w J := fun r hr s hs hrs ↦
    (hanti.le_iff_ge (hw r hr).1 (hw s hs).1).1 (by rwa [(hw r hr).2, (hw s hs).2])
  have hwm : AEMeasurable w (volume.restrict J) :=
    aemeasurable_restrict_of_antitoneOn (measurableSet_massInterval _) hwanti
  have heq : ∀ t < t₀, volume.restrict J {s | t ≤ w s} = ENNReal.ofReal (ν t) := by
    intro t ht
    have : {s | t ≤ w s} ∩ J = Iic (ν t) ∩ J := by
      ext s
      refine and_congr_left fun hs ↦ ?_
      have h := hanti.le_iff_ge (hw s hs).1 (show t ∈ Iio t₀ from ht)
      rw [(hw s hs).2] at h
      exact h.symm
    rw [Measure.restrict_apply' (measurableSet_massInterval _), this,
      volume_massInterval_inter_Iic, min_eq_right (hbij.mapsTo ht).2.le]
  -- the right-hand side of (1.6) is the integral of `G(F(ν⁻¹))`
  have hR : extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * ν t) =
      ((∫⁻ t in Iio t₀, posKernel F G t * ENNReal.ofReal (ν t) : ℝ≥0∞) : EReal) := by
    rw [← extIntegral_eq_of_measure_eq hwm hF heq hG hGc hG0]
    have hpos : ∀ᵐ s ∂volume.restrict J, 0 ≤ G (F (w s)) :=
      (ae_restrict_mem (measurableSet_massInterval _)).mono fun s hs ↦
        (hGpos _ ⟨hF.apply_pos _, hF.strictMono.monotone (hw s hs).1.le⟩).le
    have hprof := profileIntegral_eq hF hanti hbij hG hGc hG0 hGpos (le_refl (m univ))
    have e : ∫⁻ t in Iio t₀, posKernel F G t * min (m univ) (ENNReal.ofReal (ν t)) =
        ∫⁻ t in Iio t₀, posKernel F G t * ENNReal.ofReal (ν t) :=
      setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ by
        simp only [min_eq_right (hbij.mapsTo ht).2.le]
    rw [extIntegral_eq_lintegral_of_nonneg_ae hpos, ← e, ← hprof]
    rfl
  have hL : extIntegral m (fun x ↦ G (F (u x))) =
      ((∫⁻ t in Iio t₀, posKernel F G t * m {x | t ≤ u x} : ℝ≥0∞) : EReal) := by
    have hle : ∀ᵐ x ∂m, u x ≤ t₀ :=
      (measure_eq_zero_iff_ae_notMem.1 (hcr.measure_eq_zero hF hnorm)).mono fun x hx ↦
        (not_le.1 hx).le
    have hpos : ∀ᵐ x ∂m, 0 ≤ G (F (u x)) := hle.mono fun x hx ↦
      (hGpos _ ⟨hF.apply_pos _, hF.strictMono.monotone hx⟩).le
    have h := setLIntegral_eq_kernel hcr hF hnorm hG hGc hG0 hGpos univ
    rw [Measure.restrict_univ] at h
    rw [extIntegral_eq_lintegral_of_nonneg_ae hpos, h]
  refine ⟨?_, fun hlin h ↦ ?_⟩
  · have := hcr.extIntegral_le hF hnorm hG hGc hG0
    rwa [hL, hR, EReal.coe_ennreal_le_coe_ennreal_iff] at this
  · refine hcr.eq_of_extIntegral_eq hF hnorm hG hGc hG0 hlin (by rw [hL, hR, h]) ?_
    rw [hL]
    exact EReal.coe_ennreal_ne_bot _

/-- `ν` decreases, with values in `[0, ∞]`. -/
private lemma antitone_ofReal_nu (hanti : StrictAntiOn ν (Iio t₀)) {s t : ℝ} (hst : s ≤ t)
    (ht : t < t₀) : ENNReal.ofReal (ν t) ≤ ENNReal.ofReal (ν s) :=
  ENNReal.ofReal_le_ofReal (hanti.antitoneOn (hst.trans_lt ht) ht hst)

/-- `ϕ(a) ≥ 0` and `ϕ(a) > 0` for `a > 0`, in the case (i) `a ≤ ν(t₁)` of the paper. -/
private lemma kernel_min_le_of_le (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {a : ℝ≥0∞} {t₁ : ℝ} (ht₁ : t₁ < t₀)
    (hlt : ∀ t, t₁ < t → t < t₀ → m {x | t ≤ u x} < ENNReal.ofReal (ν t))
    (ha : a ≤ ENNReal.ofReal (ν t₁)) :
    ∫⁻ t in Iio t₀, posKernel F G t * min a (m {x | t ≤ u x}) ≤
        ∫⁻ t in Iio t₀, posKernel F G t * min a (ENNReal.ofReal (ν t)) ∧
      (a ≠ 0 → ∫⁻ t in Iio t₀, posKernel F G t * min a (m {x | t ≤ u x}) <
          ∫⁻ t in Iio t₀, posKernel F G t * min a (ENNReal.ofReal (ν t))) := by
  have hle : ∀ t < t₀, min a (m {x | t ≤ u x}) ≤ min a (ENNReal.ofReal (ν t)) := by
    intro t ht
    rcases le_or_gt t t₁ with h | h
    · rw [min_eq_left (ha.trans (antitone_ofReal_nu hanti h ht₁))]
      exact min_le_left _ _
    · exact min_le_min_left _ (hlt t h ht).le
  refine ⟨setLIntegral_mono' measurableSet_Iio fun t ht ↦ mul_le_mul_right (hle t ht) _,
    fun ha0 ↦ ?_⟩
  have hev : ∀ᶠ t in 𝓝[<] t₀, ENNReal.ofReal (ν t) < a ∧ t ∈ Ioo t₁ t₀ := by
    have hlim : Tendsto (fun t ↦ ENNReal.ofReal (ν t)) (𝓝[<] t₀) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hF.tendsto_nhdsLT
    exact (hlim.eventually (gt_mem_nhds (pos_iff_ne_zero.2 ha0))).and (Ioo_mem_nhdsLT ht₁)
  obtain ⟨p, hp, hpt⟩ := hev.exists
  have hfin : ∫⁻ t in Iio t₀, posKernel F G t * min a (m {x | t ≤ u x}) ≠ ⊤ :=
    ne_top_of_le_ne_top (hcr.setLIntegral_posKernel_mul_measure_ne_top hF hnorm hG hGc)
      (lintegral_mono fun t ↦ mul_le_mul_right (min_le_right _ _) _)
  refine setLIntegral_kernel_mul_lt hF hG hG0 hGpos
    (aemeasurable_const.min hF.aemeasurable_nu.ennreal_ofReal) hfin hle hpt.2 le_rfl fun t ht ↦ ?_
  have hta : ENNReal.ofReal (ν t) < a := (antitone_ofReal_nu hanti ht.1.le ht.2).trans_lt hp
  rw [min_eq_right hta.le]
  exact (min_le_right _ _).trans_lt (hlt t (hpt.1.trans ht.1) ht.2)

/-- `ϕ(a) ≥ 0` and `ϕ(a) > 0` for `a < |M|`, in the case (ii) `a > ν(t₁)` of the paper. -/
private lemma kernel_min_le_of_lt (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {a : ℝ≥0∞} {t₁ t₂ : ℝ}
    (hge : ∀ t ≤ t₁, ENNReal.ofReal (ν t) ≤ m {x | t ≤ u x})
    (hlt : ∀ t, t₁ < t → t < t₀ → m {x | t ≤ u x} < ENNReal.ofReal (ν t))
    (hgt : ∀ t < t₂, ENNReal.ofReal (ν t) < m {x | t ≤ u x})
    (ha : ENNReal.ofReal (ν t₁) < a) :
    ∫⁻ t in Iio t₀, posKernel F G t * min a (m {x | t ≤ u x}) ≤
        ∫⁻ t in Iio t₀, posKernel F G t * min a (ENNReal.ofReal (ν t)) ∧
      (a < m univ → ∫⁻ t in Iio t₀, posKernel F G t * min a (m {x | t ≤ u x}) <
          ∫⁻ t in Iio t₀, posKernel F G t * min a (ENNReal.ofReal (ν t))) := by
  set μ : ℝ → ℝ≥0∞ := fun t ↦ m {x | t ≤ u x}
  set n : ℝ → ℝ≥0∞ := fun t ↦ ENNReal.ofReal (ν t)
  have hle : ∀ t < t₀, min a (μ t) + n t ≤ min a (n t) + μ t := by
    intro t ht
    rcases le_or_gt t t₁ with h | h
    · rcases le_total a (n t) with h' | h'
      · rw [min_eq_left h', min_eq_left (h'.trans (hge t h))]
        exact add_le_add le_rfl (hge t h)
      · rw [min_eq_right h', add_comm (n t)]
        exact add_le_add (min_le_right _ _) le_rfl
    · have hna : n t ≤ a := (antitone_ofReal_nu hanti h.le ht).trans ha.le
      rw [min_eq_right hna, min_eq_right ((hlt t h ht).le.trans hna), add_comm]
  have hsum : ∀ f g : ℝ → ℝ≥0∞, AEMeasurable g (volume.restrict (Iio t₀)) →
      ∫⁻ t in Iio t₀, posKernel F G t * (f t + g t) =
        (∫⁻ t in Iio t₀, posKernel F G t * f t) + ∫⁻ t in Iio t₀, posKernel F G t * g t := by
    intro f g hg
    simp only [mul_add]
    exact lintegral_add_right' _ ((measurable_posKernel hF).aemeasurable.mul hg)
  have hμm : AEMeasurable μ (volume.restrict (Iio t₀)) :=
    (Antitone.measurable fun s t hst ↦ antitone_measure_superlevel hst).aemeasurable
  have hνm : AEMeasurable n (volume.restrict (Iio t₀)) := hF.aemeasurable_nu.ennreal_ofReal
  have h13 : ∫⁻ t in Iio t₀, posKernel F G t * μ t ≤ ∫⁻ t in Iio t₀, posKernel F G t * n t :=
    (kernel_mu_le_nu hcr hF hanti hbij hnorm hG hGc hG0 hGpos).1
  have hνfin : ∫⁻ t in Iio t₀, posKernel F G t * n t ≠ ⊤ :=
    setLIntegral_posKernel_mul_nu_ne_top hF hG hGc
  have hfin : ∫⁻ t in Iio t₀, posKernel F G t * (min a (μ t) + n t) ≠ ⊤ := by
    rw [hsum _ _ hνm]
    refine ENNReal.add_ne_top.2 ⟨?_, hνfin⟩
    exact ne_top_of_le_ne_top (hcr.setLIntegral_posKernel_mul_measure_ne_top hF hnorm hG hGc)
      (lintegral_mono fun t ↦ mul_le_mul_right (min_le_right _ _) _)
  have hgm : AEMeasurable (fun t ↦ min a (n t) + μ t) (volume.restrict (Iio t₀)) :=
    (aemeasurable_const.min hνm).add hμm
  refine ⟨?_, fun haV ↦ ?_⟩
  · have h : ∫⁻ t in Iio t₀, posKernel F G t * (min a (μ t) + n t) ≤
        ∫⁻ t in Iio t₀, posKernel F G t * (min a (n t) + μ t) :=
      setLIntegral_mono' measurableSet_Iio fun t ht ↦ mul_le_mul_right (hle t ht) _
    rw [hsum _ _ hνm, hsum _ _ hμm] at h
    exact (ENNReal.add_le_add_iff_right hνfin).1 (h.trans (add_le_add le_rfl h13))
  · obtain ⟨s, has, hsV⟩ := exists_between haV
    have hstop : s ≠ ⊤ := ne_top_of_lt hsV
    have hsJ : s.toReal ∈ massInterval (m univ) :=
      ⟨ENNReal.toReal_pos (ne_bot_of_gt has) hstop, by rwa [ENNReal.ofReal_toReal hstop]⟩
    obtain ⟨r, hr, hνr⟩ := hbij.surjOn hsJ
    set q := min r t₂
    have hq : q ≤ t₀ := (min_le_left _ _).trans (le_of_lt hr)
    have hstrict : ∀ t ∈ Ioo (q - 1) q, min a (μ t) + n t < min a (n t) + μ t := by
      intro t ht
      have htr : t ≤ r := ht.2.le.trans (min_le_left _ _)
      have han : a < n t := by
        refine has.trans_le ?_
        rw [← ENNReal.ofReal_toReal hstop, ← hνr]
        exact antitone_ofReal_nu hanti htr hr
      have hnμ : n t < μ t := hgt t (ht.2.trans_le (min_le_right _ _))
      rw [min_eq_left han.le, min_eq_left (han.trans hnμ).le]
      exact (ENNReal.add_lt_add_iff_left (ne_top_of_lt han)).2 hnμ
    have h := setLIntegral_kernel_mul_lt hF hG hG0 hGpos hgm hfin hle (sub_one_lt q) hq hstrict
    rw [hsum _ _ hνm, hsum _ _ hμm] at h
    exact (ENNReal.add_lt_add_iff_right hνfin).1 (h.trans_le (add_le_add le_rfl h13))

/-- The function `ϕ` of the paper is nonnegative, and positive for `0 < a < |M|` if `μ ≠ ν`. -/
private lemma kernel_min_le (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) (a : ℝ≥0∞) :
    ∫⁻ t in Iio t₀, posKernel F G t * min a (m {x | t ≤ u x}) ≤
        ∫⁻ t in Iio t₀, posKernel F G t * min a (ENNReal.ofReal (ν t)) ∧
      ((∃ t < t₀, m.real {x | t ≤ u x} ≠ ν t) → a ≠ 0 → a < m univ →
        ∫⁻ t in Iio t₀, posKernel F G t * min a (m {x | t ≤ u x}) <
          ∫⁻ t in Iio t₀, posKernel F G t * min a (ENNReal.ofReal (ν t))) := by
  have hofReal : ∀ t, ENNReal.ofReal (m.real {x | t ≤ u x}) = m {x | t ≤ u x} := fun t ↦
    ofReal_measureReal (hcr.lt_top t).ne
  by_cases hne : ∃ t < t₀, m.real {x | t ≤ u x} ≠ ν t
  swap
  · push Not at hne
    refine ⟨(setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_).le, fun h ↦ absurd h ?_⟩
    · have h : m {x | t ≤ u x} = ENNReal.ofReal (ν t) := by rw [← hofReal, hne t ht]
      simp only [h]
    · exact fun ⟨t, ht, h⟩ ↦ h (hne t ht)
  obtain ⟨t₁, ht₁, h1, h2, t₂, _, h3⟩ := hcr.exists_crossing hF hnorm hne
  have hge : ∀ t ≤ t₁, ENNReal.ofReal (ν t) ≤ m {x | t ≤ u x} := fun t ht ↦
    hofReal t ▸ ENNReal.ofReal_le_ofReal (h1 t ht)
  have hlt : ∀ t, t₁ < t → t < t₀ → m {x | t ≤ u x} < ENNReal.ofReal (ν t) := fun t h h' ↦
    hofReal t ▸ (ENNReal.ofReal_lt_ofReal_iff (hF.pos t h')).2 (h2 t h h')
  rcases le_or_gt a (ENNReal.ofReal (ν t₁)) with ha | ha
  · have h := kernel_min_le_of_le hcr hF hanti hnorm hG hGc hG0 hGpos ht₁ hlt ha
    exact ⟨h.1, fun _ ha0 _ ↦ h.2 ha0⟩
  · have h := kernel_min_le_of_lt (t₂ := min t₂ t₀) hcr hF hanti hbij hnorm hG hGc hG0 hGpos
      hge hlt (fun t ht ↦ ?_) ha
    · exact ⟨h.1, fun _ _ haV ↦ h.2 haV⟩
    have hlt₂ := h3 t (ht.trans_le (min_le_left _ _))
    rw [← hofReal]
    exact (ENNReal.ofReal_lt_ofReal_iff
      ((hF.pos t (ht.trans_le (min_le_right _ _))).trans hlt₂)).2 hlt₂

/-- `m(Ω ∩ {u ≥ t}) ≤ min(m(Ω), μ(t))`. -/
private lemma restrict_superlevel_le_min (Ω : Set X) (t : ℝ) :
    m.restrict Ω {x | t ≤ u x} ≤ min (m Ω) (m {x | t ≤ u x}) :=
  le_min ((measure_mono (subset_univ _)).trans_eq (Measure.restrict_apply_univ _))
    (Measure.restrict_apply_le _ _)

/-- If `∫ k m(Ω ∩ {u ≥ t})` attains a finite upper bound `∫ k P`, then they agree a.e. where
`k ≠ 0`. -/
private lemma ae_eq_of_setLIntegral_kernel_le (hF : IsNormalizedProfile F ν t₀)
    {P Q : ℝ → ℝ≥0∞} (hP : AEMeasurable P (volume.restrict (Iio t₀)))
    (hle : ∀ t, Q t ≤ P t) (hfin : ∫⁻ t in Iio t₀, posKernel F G t * Q t ≠ ⊤)
    (h : ∫⁻ t in Iio t₀, posKernel F G t * P t ≤ ∫⁻ t in Iio t₀, posKernel F G t * Q t) :
    ∀ᵐ t, t ∈ Iio t₀ → posKernel F G t ≠ 0 → Q t = P t := by
  have hae := ae_eq_of_ae_le_of_lintegral_le
    (ae_of_all (volume.restrict (Iio t₀)) fun t ↦ mul_le_mul_right (hle t) (posKernel F G t))
    hfin ((measurable_posKernel hF).aemeasurable.mul hP) h
  rw [Filter.EventuallyEq, ae_restrict_iff' measurableSet_Iio] at hae
  exact hae.mono fun t h htm hk ↦ (ENNReal.mul_right_inj hk
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)).1 (h htm)

/-- **Theorem 5.1**, the inequality (5.1), for distribution functions. -/
theorem SingleCrossing.setLIntegral_le (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) (Ω : Set X) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂m ≤ profileIntegral F G ν t₀ (m Ω) := by
  have haV : m Ω ≤ m univ := measure_mono (subset_univ Ω)
  rw [setLIntegral_eq_kernel hcr hF hnorm hG hGc hG0 hGpos,
    profileIntegral_eq hF hanti hbij hG hGc hG0 hGpos haV]
  refine le_trans (lintegral_mono fun t ↦ ?_)
    (kernel_min_le hcr hF hanti hbij hnorm hG hGc hG0 hGpos (m Ω)).1
  exact mul_le_mul_right (restrict_superlevel_le_min Ω t) _

/-- The right-hand side of (5.1) is finite. -/
theorem IsNormalizedProfile.profileIntegral_lt_top (hF : IsNormalizedProfile F ν t₀)
    (hanti : StrictAntiOn ν (Iio t₀)) {V : ℝ≥0∞} (hbij : BijOn ν (Iio t₀) (massInterval V))
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {a : ℝ≥0∞} (ha : a ≤ V) :
    profileIntegral F G ν t₀ a < ⊤ := by
  rw [profileIntegral_eq hF hanti hbij hG hGc hG0 hGpos ha]
  refine lt_of_le_of_lt (lintegral_mono fun t ↦ ?_)
    (setLIntegral_posKernel_mul_nu_ne_top hF hG hGc).lt_top
  exact mul_le_mul_right (min_le_right _ _) _

/-- **Theorem 5.1**, the case of equality for `0 < |Ω| < |M|`, for distribution functions. -/
theorem SingleCrossing.setLIntegral_eq_iff (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) {Ω : Set X} (hΩ : MeasurableSet Ω) (h0 : m Ω ≠ 0)
    (h1 : m Ω < m univ) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂m = profileIntegral F G ν t₀ (m Ω) ↔
      (∀ t < t₀, m.real {x | t ≤ u x} = ν t) ∧
        Ω =ᵐ[m] {x | Function.invFunOn ν (Iio t₀) (m Ω).toReal ≤ u x} := by
  have haV : m Ω ≤ m univ := h1.le
  have hatop : m Ω ≠ ⊤ := ne_top_of_lt h1
  have haJ : (m Ω).toReal ∈ massInterval (m univ) :=
    ⟨ENNReal.toReal_pos h0 hatop, by rwa [ENNReal.ofReal_toReal hatop]⟩
  set r := Function.invFunOn ν (Iio t₀) (m Ω).toReal
  have hr : r < t₀ := Function.invFunOn_mem (hbij.surjOn haJ)
  have hνr : ENNReal.ofReal (ν r) = m Ω := by
    rw [Function.invFunOn_eq (hbij.surjOn haJ), ENNReal.ofReal_toReal hatop]
  have hofReal : ∀ t, ENNReal.ofReal (m.real {x | t ≤ u x}) = m {x | t ≤ u x} := fun t ↦
    ofReal_measureReal (hcr.lt_top t).ne
  rw [setLIntegral_eq_kernel hcr hF hnorm hG hGc hG0 hGpos,
    profileIntegral_eq hF hanti hbij hG hGc hG0 hGpos haV]
  constructor
  · intro heq
    have hmin := kernel_min_le hcr hF hanti hbij hnorm hG hGc hG0 hGpos (m Ω)
    have hQ : ∫⁻ t in Iio t₀, posKernel F G t * m.restrict Ω {x | t ≤ u x} ≤
        ∫⁻ t in Iio t₀, posKernel F G t * min (m Ω) (m {x | t ≤ u x}) :=
      lintegral_mono fun t ↦ mul_le_mul_right (restrict_superlevel_le_min Ω t) _
    have hμν : ∀ t < t₀, m.real {x | t ≤ u x} = ν t := by
      by_contra hne
      push Not at hne
      exact (hQ.trans_lt (hmin.2 hne h0 h1)).ne heq
    have hμ : ∀ t < t₀, m {x | t ≤ u x} = ENNReal.ofReal (ν t) := fun t ht ↦ by
      rw [← hofReal, hμν t ht]
    refine ⟨hμν, ?_⟩
    have hfin : ∫⁻ t in Iio t₀, posKernel F G t * m.restrict Ω {x | t ≤ u x} ≠ ⊤ := by
      rw [heq, ← profileIntegral_eq hF hanti hbij hG hGc hG0 hGpos haV]
      exact (hF.profileIntegral_lt_top hanti hbij hG hGc hG0 hGpos haV).ne
    have hae := ae_eq_of_setLIntegral_kernel_le hF
      (aemeasurable_const.min hF.aemeasurable_nu.ennreal_ofReal)
      (fun t ↦ (restrict_superlevel_le_min Ω t).trans (min_le_min_left _
        (show m {x | t ≤ u x} ≤ ENNReal.ofReal (ν t) from ?_))) hfin heq.ge
    swap
    · rcases lt_or_ge t t₀ with ht | ht
      · exact (hμ t ht).le
      · refine (show m {x | t ≤ u x} ≤ m {x | t₀ ≤ u x} from
          antitone_measure_superlevel ht).trans ?_
        rw [hcr.measure_eq_zero hF hnorm]
        exact zero_le
    have hfull : ∀ t < r, ∀ᵐ x ∂m, x ∈ Ω → t ≤ u x := by
      intro t ht
      obtain ⟨s, hs, hQs⟩ := exists_of_ae_posKernel hF hG hG0 hGpos ht hr.le hae
      have hs₀ : s < t₀ := hs.2.trans hr
      have hsa : m Ω ≤ ENNReal.ofReal (ν s) :=
        hνr ▸ ENNReal.ofReal_le_ofReal (hanti.antitoneOn hs₀ hr hs.2.le)
      rw [min_eq_left hsa] at hQs
      have h : m.restrict Ω {x | t ≤ u x}ᶜ = 0 := by
        have hfin' : m.restrict Ω {x | s ≤ u x} ≠ ⊤ := hQs ▸ hatop
        have hc := measure_compl₀ (nullMeasurableSet_le aemeasurable_const
          hcr.aemeasurable.restrict : NullMeasurableSet {x | s ≤ u x} (m.restrict Ω)) hfin'
        rw [Measure.restrict_apply_univ _, hQs, tsub_self] at hc
        exact measure_mono_null (compl_subset_compl.2 (superlevel_subset hs.1.le)) hc
      exact (ae_restrict_iff' hΩ).1 (ae_iff.2 h)
    have hsub : Ω ≤ᵐ[m] {x | r ≤ u x} := by
      have hall : ∀ᵐ x ∂m, ∀ n : ℕ, x ∈ Ω → r - 1 / (n + 1) ≤ u x :=
        ae_all_iff.2 fun n ↦ hfull _ (sub_lt_self r Nat.one_div_pos_of_nat)
      refine hall.mono fun x hx hxΩ ↦ show r ≤ u x from ?_
      have hlim : Tendsto (fun n : ℕ ↦ r - 1 / ((n : ℝ) + 1)) atTop (𝓝 r) := by
        simpa using tendsto_one_div_add_atTop_nhds_zero_nat.const_sub r
      exact le_of_tendsto' hlim fun n ↦ hx n hxΩ
    exact ae_eq_of_ae_subset_of_measure_ge hsub (by rw [hμ r hr, hνr]) hΩ.nullMeasurableSet
      (hcr.lt_top r).ne
  · rintro ⟨hμν, hΩr⟩
    refine setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_
    have hmax : max t r < t₀ := max_lt ht hr
    have h : m.restrict Ω {x | t ≤ u x} = m {x | max t r ≤ u x} := by
      rw [Measure.restrict_congr_set hΩr, Measure.restrict_apply₀
        (nullMeasurableSet_le aemeasurable_const hcr.aemeasurable.restrict)]
      congr 1
      ext x
      exact max_le_iff.symm
    have hν : ν (max t r) = min (ν t) (ν r) :=
      (show AntitoneOn ν (Iio t₀) from hanti.antitoneOn).map_max ht hr
    rw [h, ← hofReal, hμν _ hmax, hν, ENNReal.ofReal_min, hνr, min_comm]

/-- **Theorem 5.1**, the case of equality for `|Ω| = |M|` and `G` not linear, for distribution
functions. -/
theorem SingleCrossing.setLIntegral_eq_iff_of_measure_eq (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) (hlin : ¬ IsLinearOn G (F t₀)) {Ω : Set X}
    (hΩ : MeasurableSet Ω) (h1 : m Ω = m univ) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂m = profileIntegral F G ν t₀ (m Ω) ↔
      (∀ t < t₀, m.real {x | t ≤ u x} = ν t) ∧ Ω =ᵐ[m] univ := by
  have hofReal : ∀ t, ENNReal.ofReal (m.real {x | t ≤ u x}) = m {x | t ≤ u x} := fun t ↦
    ofReal_measureReal (hcr.lt_top t).ne
  have h13 := kernel_mu_le_nu hcr hF hanti hbij hnorm hG hGc hG0 hGpos
  have hprof : ∫⁻ t in Iio t₀, posKernel F G t * min (m Ω) (ENNReal.ofReal (ν t)) =
      ∫⁻ t in Iio t₀, posKernel F G t * ENNReal.ofReal (ν t) :=
    setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ by
      simp only [h1, min_eq_right (hbij.mapsTo ht).2.le]
  rw [setLIntegral_eq_kernel hcr hF hnorm hG hGc hG0 hGpos,
    profileIntegral_eq hF hanti hbij hG hGc hG0 hGpos h1.le, hprof]
  constructor
  · intro heq
    have hQ : ∫⁻ t in Iio t₀, posKernel F G t * m.restrict Ω {x | t ≤ u x} ≤
        ∫⁻ t in Iio t₀, posKernel F G t * m {x | t ≤ u x} :=
      lintegral_mono fun t ↦ mul_le_mul_right (Measure.restrict_apply_le _ _) _
    have hμν := h13.2 hlin (le_antisymm h13.1 (heq.ge.trans hQ))
    refine ⟨hμν, ?_⟩
    have hfin : ∫⁻ t in Iio t₀, posKernel F G t * m.restrict Ω {x | t ≤ u x} ≠ ⊤ :=
      heq ▸ setLIntegral_posKernel_mul_nu_ne_top hF hG hGc
    have hae := ae_eq_of_setLIntegral_kernel_le (P := fun t ↦ m {x | t ≤ u x}) hF
      (Antitone.measurable fun s t hst ↦
        antitone_measure_superlevel hst).aemeasurable
      (fun t ↦ Measure.restrict_apply_le _ _) hfin (h13.1.trans heq.ge)
    have hfull : ∀ t < t₀, ∀ᵐ x ∂m, t ≤ u x → x ∈ Ω := by
      intro t ht
      obtain ⟨s, hs, hQs⟩ := exists_of_ae_posKernel hF hG hG0 hGpos (sub_one_lt t) ht.le hae
      rw [Measure.restrict_apply₀ (nullMeasurableSet_le aemeasurable_const
        hcr.aemeasurable.restrict)] at hQs
      have h : {x | s ≤ u x} ∩ Ω =ᵐ[m] {x | s ≤ u x} :=
        ae_eq_of_subset_of_measure_ge inter_subset_left hQs.ge
          ((nullMeasurableSet_le aemeasurable_const hcr.aemeasurable).inter
            hΩ.nullMeasurableSet)
          (hcr.lt_top s).ne
      filter_upwards [eventuallyEqSet_iff.1 h] with x hx hxt
      exact (hx.2 (hs.2.le.trans hxt)).2
    have hall : ∀ᵐ x ∂m, ∀ n : ℕ, t₀ - 1 - n ≤ u x → x ∈ Ω :=
      ae_all_iff.2 fun n ↦ hfull _ (by linarith [n.cast_nonneg (α := ℝ)])
    refine eventuallyEqSet_univ.2 (hall.mono fun x hx ↦ ?_)
    obtain ⟨n, hn⟩ := exists_nat_ge (t₀ - 1 - u x)
    exact hx n (by linarith)
  · rintro ⟨hμν, hΩu⟩
    refine setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_
    simp only [Measure.restrict_congr_set hΩu, Measure.restrict_univ, ← hofReal, hμν t ht]

/-- For linear `G` and `|Ω| = |M|` there is equality in (5.1) for every `u`, if `Ω` has full
measure. The paper excludes this case by mistake. -/
theorem SingleCrossing.setLIntegral_eq_iff_of_isLinearOn (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hanti : StrictAntiOn ν (Iio t₀))
    (hbij : BijOn ν (Iio t₀) (massInterval (m univ)))
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hGpos : ∀ x ∈ Ioc 0 (F t₀), 0 < G x) (hlin : IsLinearOn G (F t₀)) {Ω : Set X}
    (hΩ : MeasurableSet Ω) (h1 : m Ω = m univ) :
    ∫⁻ x in Ω, ENNReal.ofReal (G (F (u x))) ∂m = profileIntegral F G ν t₀ (m Ω) ↔
      Ω =ᵐ[m] univ := by
  obtain ⟨c, hc⟩ := hlin
  have hb := hF.apply_pos t₀
  have hc0 : 0 < c :=
    pos_of_mul_pos_left (hc _ (right_mem_Icc.2 hb.le) ▸ hGpos _ (right_mem_Ioc.2 hb)) hb.le
  have hG : ConvexOn ℝ (Icc 0 (F t₀)) G :=
    ((LinearMap.mulLeft ℝ c).convexOn (convex_Icc _ _)).congr fun x hx ↦ (hc x hx).symm
  have hGc : ContinuousOn G (Icc 0 (F t₀)) := (continuousOn_const.mul continuousOn_id).congr hc
  have hG0 : G 0 = 0 := by rw [hc 0 (left_mem_Icc.2 hb.le), mul_zero]
  have hle : ∀ᵐ x ∂m, u x ≤ t₀ :=
    (measure_eq_zero_iff_ae_notMem.1 (hcr.measure_eq_zero hF hnorm)).mono fun x hx ↦
      (not_le.1 hx).le
  have hGF : (fun x ↦ ENNReal.ofReal (G (F (u x)))) =ᵐ[m]
      fun x ↦ ENNReal.ofReal c * ENNReal.ofReal (F (u x)) := hle.mono fun x hx ↦ by
    simp only [hc _ ⟨(hF.apply_pos _).le, hF.strictMono.monotone hx⟩,
      ENNReal.ofReal_mul hc0.le]
  have htot : ∫⁻ x, ENNReal.ofReal (G (F (u x))) ∂m = ENNReal.ofReal c := by
    rw [lintegral_congr_ae hGF, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hnorm, mul_one]
  have hprof : profileIntegral F G ν t₀ (m Ω) = ENNReal.ofReal c := by
    rw [profileIntegral_eq hF hanti hbij hG hGc hG0 hGpos h1.le]
    have e : EqOn (fun t ↦ posKernel F G t * min (m Ω) (ENNReal.ofReal (ν t)))
        (fun t ↦ ENNReal.ofReal c * (ENNReal.ofReal (deriv F t) * ENNReal.ofReal (ν t)))
        (Iio t₀) := by
      intro t ht
      have htF : F t ∈ Ioo 0 (F t₀) := ⟨hF.apply_pos t, hF.strictMono ht⟩
      have hd : derivWithin G (Ioi (F t)) (F t) = c := by
        have h : G =ᶠ[𝓝 (F t)] fun x ↦ c * x :=
          (isOpen_Ioo.eventually_mem htF).mono fun x hx ↦ hc x (Ioo_subset_Icc_self hx)
        rw [(h.filter_mono nhdsWithin_le_nhds).derivWithin_eq h.self_of_nhds]
        exact ((hasDerivAt_const_mul c).hasDerivWithinAt).derivWithin (uniqueDiffWithinAt_Ioi _)
      simp only [posKernel, rderiv, hd, h1, min_eq_right (hbij.mapsTo ht).2.le]
      ring
    rw [setLIntegral_congr_fun measurableSet_Iio e,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hF.lintegral_deriv_mul_nu, mul_one]
  rw [hprof]
  constructor
  · intro heq
    have h := lintegral_add_compl (μ := m) (fun x ↦ ENNReal.ofReal (G (F (u x)))) hΩ
    rw [heq, htot] at h
    have h0 : ∫⁻ x in Ωᶜ, ENNReal.ofReal (G (F (u x))) ∂m = 0 :=
      (ENNReal.add_right_inj ENNReal.ofReal_ne_top).1 (h.trans (add_zero _).symm)
    have hm : AEMeasurable (fun x ↦ ENNReal.ofReal c * ENNReal.ofReal (F (u x))) m :=
      (hF.contDiff.continuous.measurable.comp_aemeasurable
        hcr.aemeasurable).ennreal_ofReal.const_mul _
    rw [lintegral_congr_ae (ae_restrict_of_ae hGF), lintegral_eq_zero_iff' hm.restrict,
      Filter.EventuallyEq, ae_restrict_iff' hΩ.compl] at h0
    refine eventuallyEqSet_univ.2 (h0.mono fun x hx ↦ by_contra fun hxΩ ↦ ?_)
    exact (mul_ne_zero (ENNReal.ofReal_pos.2 hc0).ne'
      (ENNReal.ofReal_pos.2 (hF.apply_pos _)).ne') (hx hxΩ)
  · intro h
    rw [Measure.restrict_congr_set h, Measure.restrict_univ, htot]

end Monotonicity
