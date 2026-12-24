/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Defs

/-!
# Theorem 1.3 as a statement about distribution functions

The geometry enters in Theorem 1.3 only through a comparison of the distribution function
`μ(t) = m {u ≥ t}` with the solution `ν` of (1.3): if `μ ≥ ν` at some point, then `μ ≥ ν` before it,
and the same with strict inequalities. Here `m` is a measure on any space. This file has Lemma 3.1
and Theorem 1.3 in this form.

Lemma 3.1 (`SingleCrossing.exists_crossing`) gives a point `t₁` where `μ - ν` changes sign. For
the inequality (1.6), `G` is written as the integral of its right derivative `g`, and both sides are
expressed by the layer-cake formula as integrals of `g(F) F'` against `μ` and `ν`. Their difference
is then the integral of `(g(F) - g(F(t₁))) F' (ν - μ) ≥ 0`, since `∫ F' μ = ∫ F' ν = 1`. The case
of equality follows from the sign of the integrand.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {X : Type*} [MeasurableSpace X] {m : Measure X} {u : X → ℝ} {F G ν : ℝ → ℝ} {t₀ : ℝ}

/-! ### The layer-cake formula -/

/-- A measure for which all the superlevel sets of one function are finite is σ-finite. -/
theorem sigmaFinite_of_measure_superlevel_lt_top (h : ∀ t : ℝ, m {x | t ≤ u x} < ⊤) :
    SigmaFinite m := by
  refine ⟨⟨⟨fun n ↦ toMeasurable m {x | -(n : ℝ) ≤ u x}, fun _ ↦ trivial, fun n ↦ ?_, ?_⟩⟩⟩
  · rw [measure_toMeasurable]
    exact h _
  · refine eq_univ_of_forall fun x ↦ ?_
    obtain ⟨n, hn⟩ := exists_nat_ge (-u x)
    exact mem_iUnion.2 ⟨n, subset_toMeasurable _ _ (show -(n : ℝ) ≤ u x by linarith)⟩

/-- **Layer cake** for an antiderivative given as an integral:
`∫ (∫_{-∞}^{u} k) dm = ∫ k(t) m{t ≤ u} dt`. -/
theorem lintegral_setLIntegral_Iic_eq [SFinite m] (hu : AEMeasurable u m) {k : ℝ → ℝ≥0∞}
    (hk : AEMeasurable k) :
    ∫⁻ x, (∫⁻ t in Iic (u x), k t) ∂m = ∫⁻ t, k t * m {x | t ≤ u x} := by
  obtain ⟨v, hv, huv⟩ := hu
  obtain ⟨j, hj, hkj⟩ := hk
  have hS : MeasurableSet {p : X × ℝ | p.2 ≤ v p.1} :=
    measurableSet_le measurable_snd (hv.comp measurable_fst)
  have hf : Measurable fun p : X × ℝ ↦ {p : X × ℝ | p.2 ≤ v p.1}.indicator (fun p ↦ j p.2) p :=
    (hj.comp measurable_snd).indicator hS
  have h1 : ∫⁻ x, (∫⁻ t in Iic (u x), k t) ∂m = ∫⁻ x, (∫⁻ t in Iic (v x), j t) ∂m := by
    refine lintegral_congr_ae (huv.mono fun x hx ↦ ?_)
    simp only [hx]
    exact lintegral_congr_ae (ae_restrict_of_ae hkj)
  have h2 : ∫⁻ t, k t * m {x | t ≤ u x} = ∫⁻ t, j t * m {x | t ≤ v x} := by
    refine lintegral_congr_ae (hkj.mono fun t ht ↦ ?_)
    have : m {x | t ≤ u x} = m {x | t ≤ v x} :=
      measure_congr (eventuallyEqSet_iff.2 (huv.mono fun x hx ↦ by simp [hx]))
    simp only [ht, this]
  rw [h1, h2]
  calc ∫⁻ x, (∫⁻ t in Iic (v x), j t) ∂m
      = ∫⁻ x, ∫⁻ t, {p : X × ℝ | p.2 ≤ v p.1}.indicator (fun p ↦ j p.2) (x, t) ∂volume ∂m := by
        refine lintegral_congr fun x ↦ ?_
        rw [← lintegral_indicator measurableSet_Iic]
        rfl
    _ = ∫⁻ t, ∫⁻ x, {p : X × ℝ | p.2 ≤ v p.1}.indicator (fun p ↦ j p.2) (x, t) ∂m :=
        lintegral_lintegral_swap hf.aemeasurable
    _ = ∫⁻ t, j t * m {x | t ≤ v x} := by
        refine lintegral_congr fun t ↦ ?_
        rw [← lintegral_indicator_const (measurableSet_le measurable_const hv)]
        rfl

/-- If `K' = k ≥ 0` and `K → 0` at `-∞`, then `K(y) = ∫_{-∞}^y k`. -/
theorem setLIntegral_Iic_ofReal_of_hasDerivAt {K k : ℝ → ℝ} (hK : ∀ t, HasDerivAt K (k t) t)
    (h0 : ∀ t, 0 ≤ k t) (hlim : Tendsto K atBot (𝓝 0)) (y : ℝ) :
    ∫⁻ t in Iic y, ENNReal.ofReal (k t) = ENNReal.ofReal (K y) := by
  have hcont : Continuous K := continuous_iff_continuousAt.2 fun t ↦ (hK t).continuousAt
  have hmono : Monotone K := monotone_of_hasDerivAt_nonneg hK h0
  have hK0 : ∀ t, 0 ≤ K t := fun t ↦
    le_of_tendsto hlim ((eventually_le_atBot t).mono fun s hs ↦ hmono hs)
  have hint : ∀ a, IntegrableOn k (Ioc a y) := fun a ↦
    intervalIntegral.integrableOn_deriv_of_nonneg hcont.continuousOn (fun t _ ↦ hK t)
      fun t _ ↦ h0 t
  have hI : IntegrableOn k (Iic y) := by
    refine integrableOn_Iic_of_intervalIntegral_norm_bounded (l := atBot) (a := id) (K y) y
      hint tendsto_id ((eventually_le_atBot y).mono fun a ha ↦ ?_)
    have h1 : ∫ t in a..y, ‖k t‖ = ∫ t in a..y, k t :=
      intervalIntegral.integral_congr fun t _ ↦ Real.norm_of_nonneg (h0 t)
    rw [id, h1, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ ↦ hK t)
      ((intervalIntegrable_iff_integrableOn_Ioc_of_le ha).2 (hint a))]
    linarith [hK0 a]
  rw [← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ h0),
    integral_Iic_of_hasDerivAt_of_tendsto' (fun t _ ↦ hK t) hI hlim, sub_zero]

/-- **Layer cake**: if `K' = k ≥ 0` and `K → 0` at `-∞`, then
`∫ K(u) dm = ∫ k(t) m{t ≤ u} dt`. -/
theorem lintegral_ofReal_comp_eq_of_hasDerivAt [SFinite m] (hu : AEMeasurable u m) {K k : ℝ → ℝ}
    (hK : ∀ t, HasDerivAt K (k t) t) (h0 : ∀ t, 0 ≤ k t) (hlim : Tendsto K atBot (𝓝 0)) :
    ∫⁻ x, ENNReal.ofReal (K (u x)) ∂m = ∫⁻ t, ENNReal.ofReal (k t) * m {x | t ≤ u x} := by
  have hk : k = deriv K := funext fun t ↦ (hK t).deriv.symm
  have hkm : Measurable fun t ↦ ENNReal.ofReal (k t) :=
    hk ▸ (measurable_deriv K).ennreal_ofReal
  rw [← lintegral_setLIntegral_Iic_eq hu hkm.aemeasurable]
  exact lintegral_congr fun x ↦ (setLIntegral_Iic_ofReal_of_hasDerivAt hK h0 hlim _).symm

/-- For an integrable function `extIntegral` is the Bochner integral. -/
theorem extIntegral_eq_integral {f : X → ℝ} (hf : Integrable f m) :
    extIntegral m f = ((∫ x, f x ∂m : ℝ) : EReal) := by
  rw [extIntegral, integral_eq_lintegral_pos_part_sub_lintegral_neg_part hf, EReal.coe_sub,
    EReal.coe_ennreal_toReal hf.lintegral_lt_top.ne]
  have h := hf.neg.lintegral_lt_top.ne
  simp only [Pi.neg_apply] at h
  rw [EReal.coe_ennreal_toReal h]

/-- For an almost everywhere nonnegative function `extIntegral` is the lower integral. -/
theorem extIntegral_eq_lintegral_of_nonneg_ae {f : X → ℝ} (hf : ∀ᵐ x ∂m, 0 ≤ f x) :
    extIntegral m f = ((∫⁻ x, ENNReal.ofReal (f x) ∂m : ℝ≥0∞) : EReal) := by
  have h : ∫⁻ x, ENNReal.ofReal (-f x) ∂m = 0 :=
    lintegral_eq_zero_of_ae_eq_zero (hf.mono fun x hx ↦
      ENNReal.ofReal_of_nonpos (neg_nonpos.2 hx))
  rw [extIntegral, h, EReal.coe_ennreal_zero, sub_zero]

/-- `extIntegral` depends only on the values almost everywhere. -/
theorem extIntegral_congr_ae {f g : X → ℝ} (h : f =ᵐ[m] g) :
    extIntegral m f = extIntegral m g := by
  unfold extIntegral
  have h1 : (fun x ↦ ENNReal.ofReal (f x)) =ᵐ[m] fun x ↦ ENNReal.ofReal (g x) :=
    h.fun_comp ENNReal.ofReal
  have h2 : (fun x ↦ ENNReal.ofReal (-f x)) =ᵐ[m] fun x ↦ ENNReal.ofReal (-g x) :=
    h.fun_comp fun y ↦ ENNReal.ofReal (-y)
  rw [lintegral_congr_ae h1, lintegral_congr_ae h2]

/-- The distribution function `μ(t) = m {u ≥ t}` crosses `ν` at most once on `(-∞, t₀)`. -/
structure SingleCrossing (m : Measure X) (u : X → ℝ) (ν : ℝ → ℝ) (t₀ : ℝ) : Prop where
  aemeasurable : AEMeasurable u m
  lt_top : ∀ t : ℝ, m {x | t ≤ u x} < ⊤
  le_of_le : ∀ ⦃s t : ℝ⦄, s < t → t < t₀ → ν t ≤ m.real {x | t ≤ u x} →
    ν s ≤ m.real {x | s ≤ u x}
  lt_of_lt : ∀ ⦃s t : ℝ⦄, s < t → t < t₀ → ν t < m.real {x | t ≤ u x} →
    ν s < m.real {x | s ≤ u x}

/-- The function `F` of Theorem 1.3, and the solution `ν` of (1.3) with its normalization. -/
structure IsNormalizedProfile (F ν : ℝ → ℝ) (t₀ : ℝ) : Prop where
  contDiff : ContDiff ℝ 1 F
  strictMono : StrictMono F
  tendsto_atBot : Tendsto F atBot (𝓝 0)
  continuousOn : ContinuousOn ν (Iio t₀)
  pos : ∀ t < t₀, 0 < ν t
  tendsto_nhdsLT : Tendsto ν (𝓝[<] t₀) (𝓝 0)
  integral_eq_one : ∫ t in Iio t₀, deriv F t * ν t = 1

/-! ### Facts on the profile `F`, `ν` -/

namespace IsNormalizedProfile

/-- `F'` is the derivative of `F`. -/
theorem hasDerivAt (hF : IsNormalizedProfile F ν t₀) (t : ℝ) :
    HasDerivAt F (deriv F t) t :=
  (hF.contDiff.differentiable one_ne_zero t).hasDerivAt

/-- `F' ≥ 0`. -/
theorem deriv_nonneg (hF : IsNormalizedProfile F ν t₀) (t : ℝ) : 0 ≤ deriv F t :=
  hF.strictMono.monotone.deriv_nonneg

/-- The function `F` is positive. -/
theorem apply_pos (hF : IsNormalizedProfile F ν t₀) (t : ℝ) : 0 < F t := by
  have h1 : 0 ≤ F (t - 1) := le_of_tendsto hF.tendsto_atBot
    ((eventually_le_atBot (t - 1)).mono fun s hs ↦ hF.strictMono.monotone hs)
  exact h1.trans_lt (hF.strictMono (by linarith))

/-- `F(t)` lies in `(0, F(t₀))` for `t < t₀`. -/
theorem apply_mem_Ioo (hF : IsNormalizedProfile F ν t₀) {t : ℝ} (ht : t < t₀) :
    F t ∈ Ioo 0 (F t₀) :=
  ⟨hF.apply_pos t, hF.strictMono ht⟩

/-- Every value in `(0, F(t₀))` is taken by `F` before `t₀`. -/
theorem exists_apply_eq (hF : IsNormalizedProfile F ν t₀) {x : ℝ} (hx : x ∈ Ioo 0 (F t₀)) :
    ∃ t < t₀, F t = x := by
  obtain ⟨a, ha, ha0⟩ := ((hF.tendsto_atBot.eventually (gt_mem_nhds hx.1)).and
    (eventually_le_atBot t₀)).exists
  obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc ha0 hF.contDiff.continuous.continuousOn
    ⟨ha.le, hx.2.le⟩
  exact ⟨t, ht.2.lt_of_ne (fun h ↦ hx.2.ne (h ▸ rfl)), rfl⟩

/-- `F` maps `(-∞, y]` onto `(0, F(y)]`. -/
theorem image_Iic (hF : IsNormalizedProfile F ν t₀) (y : ℝ) :
    F '' Iic y = Ioc 0 (F y) := by
  apply Subset.antisymm
  · rintro x ⟨t, ht, rfl⟩
    exact ⟨hF.apply_pos t, hF.strictMono.monotone ht⟩
  · rintro x ⟨hx0, hx⟩
    rcases hx.eq_or_lt with rfl | hlt
    · exact mem_image_of_mem F self_mem_Iic
    obtain ⟨a, ha, ha0⟩ := ((hF.tendsto_atBot.eventually (gt_mem_nhds hx0)).and
      (eventually_le_atBot y)).exists
    obtain ⟨t, ht, rfl⟩ := intermediate_value_Icc ha0 hF.contDiff.continuous.continuousOn
      ⟨ha.le, hlt.le⟩
    exact mem_image_of_mem F ht.2

/-- The change of variables `x = F(t)`: `∫_{-∞}^y F' φ(F) = ∫_0^{F(y)} φ`. -/
theorem setLIntegral_deriv_mul_comp (hF : IsNormalizedProfile F ν t₀) (φ : ℝ → ℝ≥0∞) (y : ℝ) :
    ∫⁻ t in Iic y, ENNReal.ofReal (deriv F t) * φ (F t) = ∫⁻ x in Ioc 0 (F y), φ x := by
  rw [← hF.image_Iic, lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Iic
    (fun t _ ↦ (hF.hasDerivAt t).hasDerivWithinAt) hF.strictMono.injective.injOn]
  exact lintegral_congr fun t ↦ by rw [abs_of_nonneg (hF.deriv_nonneg t)]

/-- `F' > 0` somewhere in every interval. -/
private lemma exists_deriv_pos (hF : IsNormalizedProfile F ν t₀) {p q : ℝ} (hpq : p < q) :
    ∃ t ∈ Ioo p q, 0 < deriv F t := by
  obtain ⟨t, ht, h⟩ := exists_deriv_eq_slope F hpq hF.contDiff.continuous.continuousOn
    (hF.contDiff.differentiable one_ne_zero).differentiableOn
  exact ⟨t, ht, h ▸ div_pos (sub_pos.2 (hF.strictMono hpq)) (sub_pos.2 hpq)⟩

/-- An almost everywhere property of the points with `F' > 0` holds somewhere in every
interval. -/
theorem exists_of_ae_deriv_pos (hF : IsNormalizedProfile F ν t₀) {P : ℝ → Prop} {p q : ℝ}
    (hpq : p < q) (h : ∀ᵐ t, t ∈ Ioo p q → 0 < deriv F t → P t) :
    ∃ t ∈ Ioo p q, 0 < deriv F t ∧ P t := by
  by_contra hcon
  have hopen : IsOpen (Ioo p q ∩ {t | 0 < deriv F t}) :=
    isOpen_Ioo.inter (isOpen_lt continuous_const (hF.contDiff.continuous_deriv le_rfl))
  obtain ⟨t, ht, ht'⟩ := hF.exists_deriv_pos hpq
  refine hopen.measure_ne_zero volume ⟨t, ht, ht'⟩ (measure_eq_zero_iff_ae_notMem.2 ?_)
  exact h.mono fun s hs hsm ↦ hcon ⟨s, hsm.1, hsm.2, hs hsm.1 hsm.2⟩

/-- `ν` is almost everywhere measurable on `(-∞, t₀)`. -/
theorem aemeasurable_nu (hF : IsNormalizedProfile F ν t₀) :
    AEMeasurable ν (volume.restrict (Iio t₀)) :=
  hF.continuousOn.aemeasurable measurableSet_Iio

/-- `F' ν` is integrable on `(-∞, t₀)`. -/
private lemma integrableOn_nu (hF : IsNormalizedProfile F ν t₀) :
    IntegrableOn (fun t ↦ deriv F t * ν t) (Iio t₀) :=
  Integrable.of_integral_ne_zero (by rw [hF.integral_eq_one]; exact one_ne_zero)

/-- The normalization `∫ F' ν = 1`, as a lower integral. -/
theorem lintegral_deriv_mul_nu (hF : IsNormalizedProfile F ν t₀) :
    ∫⁻ t in Iio t₀, ENNReal.ofReal (deriv F t) * ENNReal.ofReal (ν t) = 1 := by
  have h0 : ∀ᵐ t ∂volume.restrict (Iio t₀), 0 ≤ deriv F t * ν t :=
    (ae_restrict_mem measurableSet_Iio).mono fun t ht ↦
      mul_nonneg (hF.deriv_nonneg t) (hF.pos t ht).le
  rw [← ENNReal.ofReal_one, ← hF.integral_eq_one,
    ofReal_integral_eq_lintegral_ofReal hF.integrableOn_nu h0]
  exact lintegral_congr fun t ↦ (ENNReal.ofReal_mul (hF.deriv_nonneg t)).symm

end IsNormalizedProfile

/-! ### The distribution function -/

/-- The measure of the superlevel set `{u ≥ t}` decreases with `t`. -/
theorem antitone_measure_superlevel : Antitone fun t : ℝ ↦ m {x | t ≤ u x} :=
  fun _ _ hst ↦ measure_mono fun _ hx ↦ hst.trans hx

/-- The distribution function, with real values, decreases. -/
private lemma antitone_real (hlt : ∀ t : ℝ, m {x | t ≤ u x} < ⊤) :
    Antitone fun t : ℝ ↦ m.real {x | t ≤ u x} :=
  fun _ _ hst ↦ ENNReal.toReal_mono (hlt _).ne (antitone_measure_superlevel hst)

/-- The distribution function is continuous from the left. -/
private lemma tendsto_real_nhdsLT (hu : AEMeasurable u m) (hlt : ∀ t : ℝ, m {x | t ≤ u x} < ⊤)
    (t : ℝ) : Tendsto (fun s ↦ m.real {x | s ≤ u x}) (𝓝[<] t) (𝓝 (m.real {x | t ≤ u x})) := by
  refine (ENNReal.tendsto_toReal (hlt t).ne).comp ?_
  rw [← tendsto_comp_coe_Iio_atTop]
  have hInter : ⋂ s : Iio t, {x | (s : ℝ) ≤ u x} = {x | t ≤ u x} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, Subtype.forall, mem_Iio]
    exact ⟨fun h ↦ le_of_forall_lt_imp_le_of_dense h, fun h s hs ↦ hs.le.trans h⟩
  rw [← hInter]
  have : Nonempty (Iio t) := ⟨⟨t - 1, sub_one_lt t⟩⟩
  refine tendsto_measure_iInter_atTop (fun s ↦ ?_) (fun a b hab x hx ↦ ?_)
    ⟨⟨t - 1, sub_one_lt t⟩, (hlt _).ne⟩
  · exact nullMeasurableSet_le aemeasurable_const hu
  · exact (Subtype.coe_le_coe.2 hab).trans hx

namespace SingleCrossing

/-- The normalization `∫ F(u) dm = 1` in terms of the distribution function: `∫ F' μ = 1`. -/
private lemma lintegral_mu (hcr : SingleCrossing m u ν t₀) (hF : IsNormalizedProfile F ν t₀)
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1) :
    ∫⁻ t, ENNReal.ofReal (deriv F t) * m {x | t ≤ u x} = 1 := by
  have := sigmaFinite_of_measure_superlevel_lt_top hcr.lt_top
  rw [← hnorm, lintegral_ofReal_comp_eq_of_hasDerivAt hcr.aemeasurable hF.hasDerivAt
    hF.deriv_nonneg hF.tendsto_atBot]

end SingleCrossing

/-- If two integrable functions are ordered and their integrals are ordered in the opposite way,
they are equal almost everywhere. -/
private lemma ae_eq_of_le_of_integral_le {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} (hf : Integrable f μ) (hg : Integrable g μ) (hfg : f ≤ᵐ[μ] g)
    (h : ∫ x, g x ∂μ ≤ ∫ x, f x ∂μ) : f =ᵐ[μ] g := by
  have h1 : 0 ≤ᵐ[μ] fun x ↦ g x - f x := hfg.mono fun x hx ↦ sub_nonneg.2 hx
  have h2 : ∫ x, g x - f x ∂μ = 0 := by
    refine le_antisymm ?_ (integral_nonneg_of_ae h1)
    rw [integral_sub hg hf]
    linarith
  exact ((integral_eq_zero_iff_of_nonneg_ae h1 (hg.sub hf)).1 h2).mono fun x hx ↦
    (sub_eq_zero.1 hx).symm

/-- **Lemma 3.1**, last part: `μ(t) = 0` for `t ≥ t₀`. -/
theorem SingleCrossing.measure_eq_zero (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1) :
    m {x | t₀ ≤ u x} = 0 := by
  by_contra hne
  have hδ : 0 < m.real {x | t₀ ≤ u x} := ENNReal.toReal_pos hne (hcr.lt_top _).ne
  have hgt : ∀ t < t₀, ν t < m.real {x | t ≤ u x} := by
    intro t ht
    have hev : ∀ᶠ s in 𝓝[<] t₀, ν s < m.real {x | t₀ ≤ u x} ∧ s ∈ Ioo t t₀ :=
      (hF.tendsto_nhdsLT.eventually (gt_mem_nhds hδ)).and (Ioo_mem_nhdsLT ht)
    obtain ⟨s, hs, hst⟩ := hev.exists
    exact hcr.lt_of_lt hst.1 hst.2
      (hs.trans_le (antitone_real hcr.lt_top hst.2.le))
  set μ : ℝ → ℝ := fun t ↦ m.real {x | t ≤ u x} with hμ
  have hμm : Measurable μ := (antitone_real hcr.lt_top).measurable
  have h0 : 0 ≤ᵐ[volume.restrict (Iio t₀)] fun t ↦ deriv F t * μ t :=
    ae_of_all _ fun t ↦ mul_nonneg (hF.deriv_nonneg t) measureReal_nonneg
  have hmeas : AEStronglyMeasurable (fun t ↦ deriv F t * μ t) (volume.restrict (Iio t₀)) :=
    ((measurable_deriv F).mul hμm).aestronglyMeasurable
  have h1 : ∫⁻ t in Iio t₀, ENNReal.ofReal (deriv F t * μ t) ≤ 1 := by
    rw [← hcr.lintegral_mu hF hnorm]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun t ↦ ?_)
    rw [ENNReal.ofReal_mul (hF.deriv_nonneg t), hμ]
    exact mul_le_mul_right (ofReal_measureReal (hcr.lt_top t).ne).le _
  have hint : IntegrableOn (fun t ↦ deriv F t * μ t) (Iio t₀) :=
    ⟨hmeas, (hasFiniteIntegral_iff_ofReal h0).2 (h1.trans_lt ENNReal.one_lt_top)⟩
  have h2 : ∫ t in Iio t₀, deriv F t * μ t ≤ ∫ t in Iio t₀, deriv F t * ν t := by
    rw [hF.integral_eq_one, integral_eq_lintegral_of_nonneg_ae h0 hmeas]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by rwa [ENNReal.ofReal_one])
  have h3 := ae_eq_of_le_of_integral_le hF.integrableOn_nu hint
    ((ae_restrict_mem measurableSet_Iio).mono fun t ht ↦
      mul_le_mul_of_nonneg_left (hgt t ht).le (hF.deriv_nonneg t)) h2
  have h4 : ∫ t in Iio t₀, deriv F t * ν t = 0 := by
    refine integral_eq_zero_of_ae ?_
    filter_upwards [h3, ae_restrict_mem measurableSet_Iio] with t ht htt
    have : deriv F t * (μ t - ν t) = 0 := by
      rw [mul_sub]
      exact sub_eq_zero.2 ht.symm
    rcases mul_eq_zero.1 this with h | h
    · simp [h]
    · exact absurd h (sub_pos.2 (hgt t htt)).ne'
  rw [hF.integral_eq_one] at h4
  exact one_ne_zero h4

namespace SingleCrossing

/-- The two functions `F' μ` and `F' ν` are integrable on `(-∞, t₀)` with integral `1`. -/
private lemma integral_mu (hcr : SingleCrossing m u ν t₀) (hF : IsNormalizedProfile F ν t₀)
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1) :
    IntegrableOn (fun t ↦ deriv F t * m.real {x | t ≤ u x}) (Iio t₀) ∧
      ∫ t in Iio t₀, deriv F t * m.real {x | t ≤ u x} = 1 := by
  have hmeas : AEStronglyMeasurable (fun t ↦ deriv F t * m.real {x | t ≤ u x})
      (volume.restrict (Iio t₀)) :=
    ((measurable_deriv F).mul (antitone_real hcr.lt_top).measurable).aestronglyMeasurable
  have h0 : 0 ≤ᵐ[volume.restrict (Iio t₀)] fun t ↦ deriv F t * m.real {x | t ≤ u x} :=
    ae_of_all _ fun t ↦ mul_nonneg (hF.deriv_nonneg t) measureReal_nonneg
  have h1 : ∫⁻ t in Iio t₀, ENNReal.ofReal (deriv F t * m.real {x | t ≤ u x}) = 1 := by
    rw [← hcr.lintegral_mu hF hnorm]
    conv_rhs => rw [← lintegral_add_compl _ (measurableSet_Iio (a := t₀))]
    have h2 : ∫⁻ t in (Iio t₀)ᶜ, ENNReal.ofReal (deriv F t) * m {x | t ≤ u x} = 0 := by
      refine setLIntegral_eq_zero measurableSet_Iio.compl fun t ht ↦ ?_
      have ht' : t₀ ≤ t := not_lt.1 ht
      have : m {x | t ≤ u x} = 0 :=
        measure_mono_null (fun x hx ↦ ht'.trans hx) (hcr.measure_eq_zero hF hnorm)
      simp [this]
    rw [h2, add_zero]
    refine lintegral_congr fun t ↦ ?_
    rw [ENNReal.ofReal_mul (hF.deriv_nonneg t), ofReal_measureReal (hcr.lt_top t).ne]
  refine ⟨⟨hmeas, (hasFiniteIntegral_iff_ofReal h0).2 (h1 ▸ ENNReal.one_lt_top)⟩, ?_⟩
  rw [integral_eq_lintegral_of_nonneg_ae h0 hmeas, h1, ENNReal.toReal_one]

end SingleCrossing

/-- **Lemma 3.1.** If `μ ≠ ν` at some point, there is `t₁ < t₀` with `μ ≥ ν` on `(-∞, t₁]` and
`μ < ν` on `(t₁, t₀)`; moreover `μ > ν` near `-∞`. -/
theorem SingleCrossing.exists_crossing (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hne : ∃ t < t₀, m.real {x | t ≤ u x} ≠ ν t) :
    ∃ t₁ < t₀, (∀ t ≤ t₁, ν t ≤ m.real {x | t ≤ u x}) ∧
      (∀ t, t₁ < t → t < t₀ → m.real {x | t ≤ u x} < ν t) ∧
      ∃ t₂ ≤ t₁, ∀ t < t₂, ν t < m.real {x | t ≤ u x} := by
  set μ : ℝ → ℝ := fun t ↦ m.real {x | t ≤ u x}
  obtain ⟨hμint, hμ1⟩ := hcr.integral_mu hF hnorm
  have hνint := hF.integrableOn_nu
  have hν1 := hF.integral_eq_one
  have hF0 := hF.deriv_nonneg
  -- equality a.e. on `{F' > 0}` implies equality
  have hD : ∀ q ≤ t₀, (∀ᵐ t, t < q → 0 < deriv F t → μ t = ν t) →
      ∀ t ≤ q, t < t₀ → μ t = ν t := by
    intro q _ hae t htq ht0
    have hfreq : ∃ᶠ s in 𝓝[<] t, μ s = ν s := by
      rw [(nhdsLT_basis t).frequently_iff]
      intro p hp
      obtain ⟨s, hs, _, hs'⟩ := hF.exists_of_ae_deriv_pos (P := fun s ↦ μ s = ν s) hp
        (hae.mono fun s h hs h' ↦ h (hs.2.trans_le htq) h')
      exact ⟨s, hs, hs'⟩
    have hνc : ContinuousAt ν t := hF.continuousOn.continuousAt (Iio_mem_nhds ht0)
    exact tendsto_nhds_unique_of_frequently_eq
      (tendsto_real_nhdsLT hcr.aemeasurable hcr.lt_top t) (hνc.mono_left nhdsWithin_le_nhds)
      hfreq
  have hall : ∀ f g : ℝ → ℝ, IntegrableOn (fun t ↦ deriv F t * f t) (Iio t₀) →
      IntegrableOn (fun t ↦ deriv F t * g t) (Iio t₀) → (∀ t < t₀, f t ≤ g t) →
      ∫ t in Iio t₀, deriv F t * g t ≤ ∫ t in Iio t₀, deriv F t * f t →
      ∀ᵐ t, t < t₀ → 0 < deriv F t → f t = g t := by
    intro f g hf hg hfg hle
    have h := ae_eq_of_le_of_integral_le hf hg
      ((ae_restrict_mem measurableSet_Iio).mono fun t ht ↦
        mul_le_mul_of_nonneg_left (hfg t ht) (hF0 t)) hle
    exact ((ae_restrict_iff' measurableSet_Iio).1 h).mono fun t ht htt hpos ↦
      mul_left_cancel₀ hpos.ne' (ht htt)
  have hcontra : (∀ᵐ t, t < t₀ → 0 < deriv F t → μ t = ν t) → False := by
    intro h
    obtain ⟨t, ht, hn⟩ := hne
    exact hn (hD t₀ le_rfl h t ht.le ht)
  set T : Set ℝ := {t | t < t₀ ∧ ν t ≤ μ t}
  have hTne : T.Nonempty := by
    by_contra h
    refine hcontra (hall μ ν hμint hνint (fun t ht ↦ ?_) (by rw [hμ1, hν1]))
    exact (lt_of_not_ge fun h' ↦ h ⟨t, ht, h'⟩).le
  obtain ⟨c, hc0, hc⟩ : ∃ c < t₀, c ∉ T := by
    by_contra h
    push Not at h
    refine hcontra ((hall ν μ hνint hμint (fun t ht ↦ (h t ht).2) (by rw [hμ1, hν1])).mono
      fun t ht htt hpos ↦ (ht htt hpos).symm)
  have hlower : ∀ s t, s < t → t ∈ T → s ∈ T := fun s t hst ht ↦
    ⟨hst.trans ht.1, hcr.le_of_le hst ht.1 ht.2⟩
  have hTc : c ∈ upperBounds T := fun a ha ↦ by
    by_contra h
    exact hc (hlower c a (not_le.1 h) ha)
  have hbdd : BddAbove T := ⟨c, hTc⟩
  set t₁ := sSup T
  have ht₁0 : t₁ < t₀ := (csSup_le hTne hTc).trans_lt hc0
  have hbelow : ∀ s < t₁, s ∈ T := fun s hs ↦ by
    obtain ⟨a, ha, hsa⟩ := exists_lt_of_lt_csSup hTne hs
    exact hlower s a hsa ha
  have ht₁T : ν t₁ ≤ μ t₁ := by
    have hνc : ContinuousAt ν t₁ := hF.continuousOn.continuousAt (Iio_mem_nhds ht₁0)
    refine le_of_tendsto_of_tendsto (hνc.mono_left nhdsWithin_le_nhds)
      (tendsto_real_nhdsLT hcr.aemeasurable hcr.lt_top t₁) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs using (hbelow s hs).2
  have h1 : ∀ t ≤ t₁, ν t ≤ μ t := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | h
    · exact ht₁T
    · exact (hbelow t h).2
  have h2 : ∀ t, t₁ < t → t < t₀ → μ t < ν t := fun t ht ht0 ↦
    lt_of_not_ge fun h ↦ (le_csSup hbdd ⟨ht0, h⟩).not_gt ht
  refine ⟨t₁, ht₁0, h1, h2, ?_⟩
  obtain ⟨t₂, ht₂, hlt⟩ : ∃ t₂ ≤ t₁, ν t₂ < μ t₂ := by
    by_contra h
    push Not at h
    have hle : ∀ t < t₀, μ t ≤ ν t := fun t ht ↦ by
      rcases le_or_gt t t₁ with h' | h'
      · exact h t h'
      · exact (h2 t h' ht).le
    have hae := hall μ ν hμint hνint hle (by rw [hμ1, hν1])
    obtain ⟨t, ht, _, heq⟩ := hF.exists_of_ae_deriv_pos (P := fun t ↦ μ t = ν t) ht₁0
      (hae.mono fun t h ht hpos ↦ h ht.2 hpos)
    exact (h2 t ht.1 ht.2).ne heq
  exact ⟨t₂, ht₂, fun t ht ↦ hcr.lt_of_lt ht (ht₂.trans_lt ht₁0) hlt⟩

/-! ### The convex function `G`

Below `g` is the right derivative of `G`, and `kp`, `kn` are the positive and negative parts of
`g(F) F'`. -/

/-- The right derivative of `G`. -/
noncomputable def rderiv (G : ℝ → ℝ) (x : ℝ) : ℝ := derivWithin G (Ioi x) x

/-- The positive part of `g(F(t)) F'(t)`, for the right derivative `g` of `G`. -/
noncomputable def posKernel (F G : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (deriv F t) * ENNReal.ofReal (rderiv G (F t))

/-- The negative part of `g(F(t)) F'(t)`, for the right derivative `g` of `G`. -/
private noncomputable def negKernel (F G : ℝ → ℝ) (t : ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal (deriv F t) * ENNReal.ofReal (-rderiv G (F t))

/-- The right derivative of a function is measurable. -/
private lemma measurable_rderiv : Measurable (rderiv G) := measurable_derivWithin_Ioi G

/-- The positive kernel is measurable. -/
theorem measurable_posKernel (hF : IsNormalizedProfile F ν t₀) :
    Measurable (posKernel F G) :=
  (measurable_deriv F).ennreal_ofReal.mul
    (measurable_rderiv.comp hF.contDiff.continuous.measurable).ennreal_ofReal

/-- The negative kernel is measurable. -/
private lemma measurable_negKernel (hF : IsNormalizedProfile F ν t₀) :
    Measurable (negKernel F G) :=
  (measurable_deriv F).ennreal_ofReal.mul
    (measurable_rderiv.comp hF.contDiff.continuous.measurable).neg.ennreal_ofReal

/-- The right derivative of a convex function increases inside the interval. -/
theorem monotoneOn_rderiv {b : ℝ} (hG : ConvexOn ℝ (Icc 0 b) G) :
    MonotoneOn (rderiv G) (Ioo 0 b) := by
  have := hG.monotoneOn_rightDeriv
  rwa [interior_Icc] at this

/-- The right derivative of a convex function is integrable on a compact subinterval of `(0, b)`,
with integral the increment of the function. -/
private lemma integral_rderiv {b x y : ℝ} (hG : ConvexOn ℝ (Icc 0 b) G)
    (hGc : ContinuousOn G (Icc 0 b)) (hx : x ∈ Ioo 0 b) (hy : y ∈ Ioo 0 b) (hxy : x ≤ y) :
    IntervalIntegrable (rderiv G) volume x y ∧ ∫ z in x..y, rderiv G z = G y - G x := by
  have hsub : Icc x y ⊆ Ioo 0 b := fun z hz ↦ ⟨hx.1.trans_le hz.1, hz.2.trans_lt hy.2⟩
  have hint : IntervalIntegrable (rderiv G) volume x y := by
    refine MonotoneOn.intervalIntegrable ?_
    rw [uIcc_of_le hxy]
    exact (monotoneOn_rderiv hG).mono hsub
  refine ⟨hint, intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le hxy
    (hGc.mono (hsub.trans Ioo_subset_Icc_self)) (fun z hz ↦ ?_) hint⟩
  have hz' : z ∈ interior (Icc 0 b) := by
    rw [interior_Icc]
    exact hsub (Ioo_subset_Icc_self hz)
  exact (hG.differentiableWithinAt_Ioi_of_mem_interior hz').hasDerivWithinAt

/-- The right derivative of a continuous convex function on `[0, b]` is integrable up to the end
points. -/
theorem integrableOn_rderiv {b : ℝ} (hb : 0 < b) (hG : ConvexOn ℝ (Icc 0 b) G)
    (hGc : ContinuousOn G (Icc 0 b)) : IntegrableOn (rderiv G) (Ioc 0 b) := by
  set x₁ := b / 2 with hx₁
  set κ := rderiv G x₁
  have hx₁m : x₁ ∈ Ioo 0 b := ⟨by positivity, by linarith⟩
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hGc
  set a : ℕ → ℝ := fun n ↦ b / (n + 3)
  have ha0 : Tendsto a atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_div_atTop b
  have ham : ∀ n, a n ∈ Ioo 0 b ∧ a n ≤ x₁ ∧ x₁ ≤ b - a n := by
    intro n
    have h1 : 0 < a n := by positivity
    have h2 : a n ≤ b / 2 :=
      div_le_div_of_nonneg_left hb.le two_pos (by linarith [n.cast_nonneg (α := ℝ)])
    exact ⟨⟨h1, by linarith⟩, h2, by linarith⟩
  have hsub : ∀ n, Icc (a n) (b - a n) ⊆ Ioo 0 b := fun n z hz ↦
    ⟨(ham n).1.1.trans_le hz.1, hz.2.trans_lt (by linarith [(ham n).1.1])⟩
  have hbm : ∀ n, b - a n ∈ Ioo 0 b := fun n ↦
    hsub n ⟨(ham n).2.1.trans (ham n).2.2, le_rfl⟩
  have hdiff : IntegrableOn (fun z ↦ rderiv G z - κ) (Ioc 0 b) := by
    refine integrableOn_Ioc_of_intervalIntegral_norm_bounded (l := atTop) (a := a)
      (b := fun n ↦ b - a n) (I := 4 * C + 2 * |κ| * b) (a₀ := 0) (b₀ := b) (fun n ↦ ?_) ha0
      (by simpa using ha0.const_sub b) (Eventually.of_forall fun n ↦ ?_)
    · have h := (integral_rderiv hG hGc (ham n).1 (hbm n) ((ham n).2.1.trans (ham n).2.2)).1
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ((ham n).2.1.trans (ham n).2.2)).1
        (h.sub intervalIntegrable_const)
    obtain ⟨han, h1, h2⟩ := ham n
    have hl := integral_rderiv hG hGc han hx₁m h1
    have hr := integral_rderiv hG hGc hx₁m (hbm n) h2
    have hil : IntervalIntegrable (fun z ↦ ‖rderiv G z - κ‖) volume (a n) x₁ :=
      (hl.1.sub intervalIntegrable_const).norm
    have hir : IntervalIntegrable (fun z ↦ ‖rderiv G z - κ‖) volume x₁ (b - a n) :=
      (hr.1.sub intervalIntegrable_const).norm
    have el : ∫ z in (a n)..x₁, ‖rderiv G z - κ‖ = κ * (x₁ - a n) - (G x₁ - G (a n)) := by
      have : ∫ z in (a n)..x₁, ‖rderiv G z - κ‖ = ∫ z in (a n)..x₁, (κ - rderiv G z) := by
        refine intervalIntegral.integral_congr fun z hz ↦ ?_
        rw [uIcc_of_le h1] at hz
        have hzm : z ∈ Ioo 0 b := hsub n ⟨hz.1, hz.2.trans h2⟩
        have : rderiv G z ≤ κ := monotoneOn_rderiv hG hzm hx₁m hz.2
        rw [Real.norm_of_nonpos (by linarith), neg_sub]
      rw [this, intervalIntegral.integral_sub intervalIntegrable_const hl.1, hl.2,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    have er : ∫ z in x₁..(b - a n), ‖rderiv G z - κ‖ =
        G (b - a n) - G x₁ - κ * (b - a n - x₁) := by
      have : ∫ z in x₁..(b - a n), ‖rderiv G z - κ‖ = ∫ z in x₁..(b - a n), (rderiv G z - κ) := by
        refine intervalIntegral.integral_congr fun z hz ↦ ?_
        rw [uIcc_of_le h2] at hz
        have hzm : z ∈ Ioo 0 b := hsub n ⟨h1.trans hz.1, hz.2⟩
        have : κ ≤ rderiv G z := monotoneOn_rderiv hG hx₁m hzm hz.1
        rw [Real.norm_of_nonneg (by linarith)]
      rw [this, intervalIntegral.integral_sub hr.1 intervalIntegrable_const, hr.2,
        intervalIntegral.integral_const, smul_eq_mul, mul_comm]
    rw [← intervalIntegral.integral_of_le (h1.trans h2),
      ← intervalIntegral.integral_add_adjacent_intervals hil hir, el, er]
    have hbound : ∀ z ∈ Ioo 0 b, |G z| ≤ C := fun z hz ↦ hC z (Ioo_subset_Icc_self hz)
    have k1 := abs_le.1 (hbound _ han)
    have k2 := abs_le.1 (hbound _ hx₁m)
    have k3 := abs_le.1 (hbound _ (hbm n))
    have k4 : κ * (x₁ - a n) ≤ |κ| * b :=
      mul_le_mul (le_abs_self κ) (by linarith [hx₁m.2, han.1]) (by linarith) (abs_nonneg κ)
    have k5 : -κ * (b - a n - x₁) ≤ |κ| * b :=
      mul_le_mul (neg_le_abs κ) (by linarith [hx₁m.1, han.1]) (by linarith) (abs_nonneg κ)
    linarith
  have hconst : IntegrableOn (fun _ : ℝ ↦ κ) (Ioc 0 b) := integrableOn_const (by simp)
  exact IntegrableOn.congr_fun (hdiff.add hconst)
    (fun z _ ↦ by simp only [Pi.add_apply, sub_add_cancel]) measurableSet_Ioc

/-- A continuous convex function `G` on `[0, b]` with `G(0) = 0` is the integral of its right
derivative. -/
theorem eq_integral_rderiv {b y : ℝ} (hb : 0 < b) (hG : ConvexOn ℝ (Icc 0 b) G)
    (hGc : ContinuousOn G (Icc 0 b)) (hG0 : G 0 = 0) (hy : y ∈ Icc 0 b) :
    ∫ z in (0 : ℝ)..y, rderiv G z = G y := by
  have hint : IntegrableOn (rderiv G) (uIcc 0 b) := by
    rw [uIcc_of_le hb.le, integrableOn_Icc_iff_integrableOn_Ioc]
    exact integrableOn_rderiv hb hG hGc
  have hprim := intervalIntegral.continuousOn_primitive_interval hint
  rw [uIcc_of_le hb.le] at hprim
  have hin : ∀ y ∈ Ioo 0 b, ∫ z in (0 : ℝ)..y, rderiv G z = G y := by
    intro y hy
    have hsub : Icc 0 y ⊆ Icc 0 b := Icc_subset_Icc_right hy.2.le
    have hint' : IntegrableOn (rderiv G) (uIcc 0 y) := by
      refine hint.mono_set ?_
      rwa [uIcc_of_le hy.1.le, uIcc_of_le hb.le]
    have hc1 := intervalIntegral.continuousOn_primitive_interval_left hint'
    rw [uIcc_of_le hy.1.le] at hc1
    have heq : EqOn (fun x ↦ ∫ z in x..y, rderiv G z) (fun x ↦ G y - G x) (Ioo 0 y) :=
      fun x hx ↦ (integral_rderiv hG hGc ⟨hx.1, hx.2.trans hy.2⟩ hy hx.2.le).2
    have h := heq.of_subset_closure hc1 (continuousOn_const.sub (hGc.mono hsub))
      Ioo_subset_Icc_self (by rw [closure_Ioo hy.1.ne])
    simpa [hG0] using h (left_mem_Icc.2 hy.1.le)
  have heq : EqOn (fun y ↦ ∫ z in (0 : ℝ)..y, rderiv G z) G (Ioo 0 b) := hin
  exact heq.of_subset_closure hprim hGc Ioo_subset_Icc_self (by rw [closure_Ioo hb.ne]) hy

/-- The positive and negative parts of the right derivative have finite integrals. -/
private lemma lintegral_rderiv_lt_top {b y : ℝ} (hb : 0 < b) (hG : ConvexOn ℝ (Icc 0 b) G)
    (hGc : ContinuousOn G (Icc 0 b)) (hy : y ≤ b) :
    ∫⁻ z in Ioc 0 y, ENNReal.ofReal (rderiv G z) < ⊤ ∧
      ∫⁻ z in Ioc 0 y, ENNReal.ofReal (-rderiv G z) < ⊤ := by
  have h : IntegrableOn (rderiv G) (Ioc 0 y) :=
    (integrableOn_rderiv hb hG hGc).mono_set (Ioc_subset_Ioc_right hy)
  exact ⟨h.lintegral_lt_top, h.neg.lintegral_lt_top⟩

/-- `G(F(y)) = ∫_{-∞}^y (g(F) F')⁺ - ∫_{-∞}^y (g(F) F')⁻`. -/
private lemma comp_eq_sub (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    {y : ℝ} (hy : y ≤ t₀) :
    ∫⁻ t in Iic y, posKernel F G t ≠ ⊤ ∧ ∫⁻ t in Iic y, negKernel F G t ≠ ⊤ ∧
      G (F y) = (∫⁻ t in Iic y, posKernel F G t).toReal -
        (∫⁻ t in Iic y, negKernel F G t).toReal := by
  have hb := hF.apply_pos t₀
  have hFy := hF.strictMono.monotone hy
  have e1 : ∫⁻ t in Iic y, posKernel F G t = ∫⁻ z in Ioc 0 (F y), ENNReal.ofReal (rderiv G z) :=
    hF.setLIntegral_deriv_mul_comp (fun z ↦ ENNReal.ofReal (rderiv G z)) y
  have e2 : ∫⁻ t in Iic y, negKernel F G t = ∫⁻ z in Ioc 0 (F y), ENNReal.ofReal (-rderiv G z) :=
    hF.setLIntegral_deriv_mul_comp (fun z ↦ ENNReal.ofReal (-rderiv G z)) y
  have hfin := lintegral_rderiv_lt_top hb hG hGc hFy
  rw [e1, e2]
  refine ⟨hfin.1.ne, hfin.2.ne, ?_⟩
  have h : IntegrableOn (rderiv G) (Ioc 0 (F y)) :=
    (integrableOn_rderiv hb hG hGc).mono_set (Ioc_subset_Ioc_right hFy)
  rw [← integral_eq_lintegral_pos_part_sub_lintegral_neg_part h,
    ← intervalIntegral.integral_of_le (hF.apply_pos y).le,
    eq_integral_rderiv hb hG hGc hG0 ⟨(hF.apply_pos y).le, hFy⟩]

/-- If `f = β - α` with `β, α ≥ 0` and `∫ β < ∞`, then `∫ f = ∫ β - ∫ α` in `[-∞, ∞)`. -/
private lemma extIntegral_eq_sub {f : X → ℝ} {α β : X → ℝ≥0∞} (hα : AEMeasurable α m)
    (hβ : AEMeasurable β m) (hβi : ∫⁻ x, β x ∂m ≠ ⊤)
    (h : ∀ᵐ x ∂m, α x ≠ ⊤ ∧ β x ≠ ⊤ ∧ f x = (β x).toReal - (α x).toReal) :
    extIntegral m f = ((∫⁻ x, β x ∂m : ℝ≥0∞) : EReal) - ((∫⁻ x, α x ∂m : ℝ≥0∞) : EReal) := by
  by_cases hαi : ∫⁻ x, α x ∂m = ⊤
  · have hneg : ∫⁻ x, ENNReal.ofReal (-f x) ∂m = ⊤ := by
      have hle : ∫⁻ x, α x ∂m ≤ ∫⁻ x, ENNReal.ofReal (-f x) + β x ∂m := by
        refine lintegral_mono_ae (h.mono fun x hx ↦ ?_)
        have h1 : (α x).toReal = -f x + (β x).toReal := by rw [hx.2.2]; ring
        rw [← ENNReal.ofReal_toReal hx.1, h1]
        exact ENNReal.ofReal_add_le.trans_eq (by rw [ENNReal.ofReal_toReal hx.2.1])
      rw [hαi, lintegral_add_right' _ hβ, top_le_iff, ENNReal.add_eq_top] at hle
      exact hle.resolve_right hβi
    rw [extIntegral, hneg, hαi, EReal.coe_ennreal_top, EReal.sub_top, EReal.sub_top]
  · have hβt : Integrable (fun x ↦ (β x).toReal) m :=
      integrable_toReal_of_lintegral_ne_top hβ hβi
    have hαt : Integrable (fun x ↦ (α x).toReal) m :=
      integrable_toReal_of_lintegral_ne_top hα hαi
    have hfe : f =ᵐ[m] fun x ↦ (β x).toReal - (α x).toReal := h.mono fun x hx ↦ hx.2.2
    have hsub : extIntegral m (fun x ↦ (β x).toReal - (α x).toReal) =
        ((∫ x, (β x).toReal - (α x).toReal ∂m : ℝ) : EReal) :=
      extIntegral_eq_integral (hβt.sub hαt)
    rw [extIntegral_congr_ae hfe, hsub, integral_sub hβt hαt,
      integral_toReal hβ (h.mono fun x hx ↦ hx.2.1.lt_top),
      integral_toReal hα (h.mono fun x hx ↦ hx.1.lt_top), EReal.coe_sub,
      EReal.coe_ennreal_toReal hβi, EReal.coe_ennreal_toReal hαi]

/-- The left-hand side of (1.6) in terms of the distribution function. -/
private lemma extIntegral_comp_eq (hu : AEMeasurable u m) (hlt : ∀ t : ℝ, m {x | t ≤ u x} < ⊤)
    (h0 : m {x | t₀ ≤ u x} = 0) (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hfin : ∫⁻ t in Iio t₀, posKernel F G t * m {x | t ≤ u x} ≠ ⊤) :
    extIntegral m (fun x ↦ G (F (u x))) =
      ((∫⁻ t in Iio t₀, posKernel F G t * m {x | t ≤ u x} : ℝ≥0∞) : EReal) -
        ((∫⁻ t in Iio t₀, negKernel F G t * m {x | t ≤ u x} : ℝ≥0∞) : EReal) := by
  have := sigmaFinite_of_measure_superlevel_lt_top hlt
  have hcake : ∀ k : ℝ → ℝ≥0∞, Measurable k →
      AEMeasurable (fun x ↦ ∫⁻ t in Iic (u x), k t) m ∧
        ∫⁻ x, (∫⁻ t in Iic (u x), k t) ∂m = ∫⁻ t in Iio t₀, k t * m {x | t ≤ u x} := by
    intro k hk
    have hmono : Monotone fun y : ℝ ↦ ∫⁻ t in Iic y, k t := fun a b hab ↦
      lintegral_mono_set (Iic_subset_Iic.2 hab)
    refine ⟨hmono.measurable.comp_aemeasurable hu, ?_⟩
    rw [lintegral_setLIntegral_Iic_eq hu hk.aemeasurable, ← lintegral_indicator measurableSet_Iio]
    refine lintegral_congr fun t ↦ ?_
    by_cases ht : t < t₀
    · rw [indicator_of_mem (mem_Iio.2 ht)]
    · have : m {x | t ≤ u x} = 0 := measure_mono_null (fun x hx ↦ (not_lt.1 ht).trans hx) h0
      rw [indicator_of_notMem (mt mem_Iio.1 ht), this, mul_zero]
  have hp := hcake _ (measurable_posKernel (G := G) hF)
  have hn := hcake _ (measurable_negKernel (G := G) hF)
  have hae : ∀ᵐ x ∂m, u x ≤ t₀ := by
    refine (measure_eq_zero_iff_ae_notMem.1 h0).mono fun x hx ↦ ?_
    exact (not_le.1 hx).le
  rw [extIntegral_eq_sub (f := fun x ↦ G (F (u x))) hn.1 hp.1 (hp.2 ▸ hfin)
    (hae.mono fun x hx ↦ ?_), hp.2, hn.2]
  obtain ⟨h1, h2, h3⟩ := comp_eq_sub hF hG hGc hG0 hx
  exact ⟨h2, h1, h3⟩

/-- The integrals in (1.6) against a nonnegative function `ρ`. -/
private lemma extIntegral_density_eq (hF : IsNormalizedProfile F ν t₀) {ρ : ℝ → ℝ}
    (hρ : ∀ t < t₀, 0 ≤ ρ t) :
    extIntegral (volume.restrict (Iio t₀)) (fun t ↦ rderiv G (F t) * deriv F t * ρ t) =
      ((∫⁻ t in Iio t₀, posKernel F G t * ENNReal.ofReal (ρ t) : ℝ≥0∞) : EReal) -
        ((∫⁻ t in Iio t₀, negKernel F G t * ENNReal.ofReal (ρ t) : ℝ≥0∞) : EReal) := by
  unfold extIntegral posKernel negKernel
  congr 2
  all_goals
    refine setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ ?_
    have h1 := hF.deriv_nonneg t
    simp only [← neg_mul]
    rw [ENNReal.ofReal_mul' (hρ t ht), ENNReal.ofReal_mul' h1,
      mul_comm (ENNReal.ofReal (deriv F t))]

/-- The right-hand side of (1.6) does not change if `deriv G` is replaced by the right
derivative. -/
private lemma extIntegral_deriv_eq (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0) :
    extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * ν t) =
      extIntegral (volume.restrict (Iio t₀)) (fun t ↦ rderiv G (F t) * deriv F t * ν t) := by
  have hb := hF.apply_pos t₀
  have hN : MeasurableSet {z | deriv G z ≠ rderiv G z} :=
    (measurableSet_eq_fun (measurable_deriv G) measurable_rderiv).compl
  have hae : ∀ᵐ z, z ∈ Ioo 0 (F t₀) → deriv G z = rderiv G z := by
    have hint : IntervalIntegrable (rderiv G) volume 0 (F t₀) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.le).2 (integrableOn_rderiv hb hG hGc)
    filter_upwards [hint.ae_hasDerivAt_integral] with z hz hzm
    have hzu : z ∈ uIcc 0 (F t₀) := by
      rw [uIcc_of_le hb.le]
      exact Ioo_subset_Icc_self hzm
    refine ((hz hzu 0 left_mem_uIcc).congr_of_eventuallyEq ?_).deriv
    filter_upwards [isOpen_Ioo.mem_nhds hzm] with y hy
    exact (eq_integral_rderiv hb hG hGc hG0 (Ioo_subset_Icc_self hy)).symm
  have hzero : ∫⁻ t in Iic t₀, ENNReal.ofReal (deriv F t) *
      (Ioo 0 (F t₀) ∩ {z | deriv G z ≠ rderiv G z}).indicator 1 (F t) = 0 := by
    rw [hF.setLIntegral_deriv_mul_comp, lintegral_indicator_one (measurableSet_Ioo.inter hN)]
    refine le_antisymm ((Measure.restrict_apply_le _ _).trans_eq ?_) zero_le
    exact measure_eq_zero_iff_ae_notMem.2 (hae.mono fun z hz hzm ↦ hzm.2 (hz hzm.1))
  have hm : Measurable fun t ↦ ENNReal.ofReal (deriv F t) *
      (Ioo 0 (F t₀) ∩ {z | deriv G z ≠ rderiv G z}).indicator (1 : ℝ → ℝ≥0∞) (F t) :=
    (measurable_deriv F).ennreal_ofReal.mul
      ((measurable_one.indicator (measurableSet_Ioo.inter hN)).comp
        hF.contDiff.continuous.measurable)
  rw [lintegral_eq_zero_iff hm] at hzero
  refine extIntegral_congr_ae ?_
  have h := ae_restrict_of_ae_restrict_of_subset (Iio_subset_Iic_self (a := t₀)) hzero
  filter_upwards [h, ae_restrict_mem measurableSet_Iio] with t ht htm
  by_cases hd : deriv G (F t) = rderiv G (F t)
  · rw [hd]
  · rw [indicator_of_mem (mem_inter (hF.apply_mem_Ioo htm) hd), Pi.one_apply, mul_one,
      Pi.zero_apply, ENNReal.ofReal_eq_zero] at ht
    have : deriv F t = 0 := le_antisymm ht (hF.deriv_nonneg t)
    simp [this]

/-- The positive kernel is integrable up to `t₀`. -/
private lemma setLIntegral_posKernel_Iic_ne_top (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) :
    ∫⁻ t in Iic t₀, posKernel F G t ≠ ⊤ := by
  have e : ∫⁻ t in Iic t₀, posKernel F G t =
      ∫⁻ z in Ioc 0 (F t₀), ENNReal.ofReal (rderiv G z) :=
    hF.setLIntegral_deriv_mul_comp (fun z ↦ ENNReal.ofReal (rderiv G z)) t₀
  rw [e]
  exact (lintegral_rderiv_lt_top (hF.apply_pos t₀) hG hGc le_rfl).1.ne

/-- The integral of the positive part is finite if `ρ` has `∫ F' ρ < ∞` and is bounded near
`t₀`. -/
private lemma setLIntegral_posKernel_ne_top (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) {ρ : ℝ → ℝ≥0∞}
    (hρ : ∫⁻ t in Iio t₀, ENNReal.ofReal (deriv F t) * ρ t ≠ ⊤)
    (hbdd : ∀ s < t₀, ∃ C ≠ ⊤, ∀ t ∈ Ico s t₀, ρ t ≤ C) :
    ∫⁻ t in Iio t₀, posKernel F G t * ρ t ≠ ⊤ := by
  have hb := hF.apply_pos t₀
  have hx₁ : F t₀ / 2 ∈ Ioo 0 (F t₀) := ⟨by positivity, by linarith⟩
  obtain ⟨s, hs, hFs⟩ := hF.exists_apply_eq hx₁
  obtain ⟨C, hC, hρC⟩ := hbdd s hs
  rw [← Iio_union_Ico_eq_Iio hs.le]
  refine ne_top_of_le_ne_top (ENNReal.add_ne_top.2 ⟨?_, ?_⟩) (lintegral_union_le _ _ _)
  · have hle : ∫⁻ t in Iio s, posKernel F G t * ρ t ≤
        ∫⁻ t in Iio s, ENNReal.ofReal (rderiv G (F t₀ / 2)) *
          (ENNReal.ofReal (deriv F t) * ρ t) := by
      refine setLIntegral_mono' measurableSet_Iio fun t ht ↦ ?_
      have htF : F t ∈ Ioo 0 (F t₀) := hF.apply_mem_Ioo (ht.trans hs)
      have : rderiv G (F t) ≤ rderiv G (F t₀ / 2) :=
        monotoneOn_rderiv hG htF hx₁ (hFs ▸ (hF.strictMono ht).le)
      rw [posKernel, mul_comm (ENNReal.ofReal (deriv F t)), mul_assoc]
      exact mul_le_mul_left (ENNReal.ofReal_le_ofReal this) _
    refine ne_top_of_le_ne_top ?_ hle
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ne_top_of_le_ne_top hρ (lintegral_mono_set (Iio_subset_Iio hs.le)))
  · have hle : ∫⁻ t in Ico s t₀, posKernel F G t * ρ t ≤
        ∫⁻ t in Ico s t₀, posKernel F G t * C :=
      setLIntegral_mono' measurableSet_Ico fun t ht ↦ mul_le_mul_right (hρC t ht) _
    refine ne_top_of_le_ne_top ?_ hle
    rw [lintegral_mul_const' _ _ hC]
    refine ENNReal.mul_ne_top
      (ne_top_of_le_ne_top (setLIntegral_posKernel_Iic_ne_top hF hG hGc) ?_) hC
    exact lintegral_mono_set fun t ht ↦ ht.2.le

/-- The integral of the positive kernel against `ν` is finite. -/
theorem setLIntegral_posKernel_mul_nu_ne_top (hF : IsNormalizedProfile F ν t₀)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) :
    ∫⁻ t in Iio t₀, posKernel F G t * ENNReal.ofReal (ν t) ≠ ⊤ := by
  refine setLIntegral_posKernel_ne_top hF hG hGc (by rw [hF.lintegral_deriv_mul_nu]; simp)
    fun s hs ↦ ?_
  have hev : ∀ᶠ t in 𝓝[<] t₀, ν t < 1 := hF.tendsto_nhdsLT.eventually (gt_mem_nhds one_pos)
  obtain ⟨a, ha, hsub⟩ := mem_nhdsLT_iff_exists_Ico_subset.1 hev
  have hsa : Icc s (max s a) ⊆ Iio t₀ := fun t ht ↦ ht.2.trans_lt (max_lt hs ha)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn (hF.continuousOn.mono hsa)
  refine ⟨ENNReal.ofReal (max C 1), ENNReal.ofReal_ne_top, fun t ht ↦
    ENNReal.ofReal_le_ofReal ?_⟩
  rcases le_or_gt t (max s a) with h | h
  · exact ((le_abs_self _).trans (hC t ⟨ht.1, h⟩)).trans (le_max_left _ _)
  · have : ν t < 1 := hsub ⟨(le_max_right s a).trans h.le, ht.2⟩
    exact this.le.trans (le_max_right _ _)

/-- The integral of the positive kernel against the distribution function is finite. -/
theorem SingleCrossing.setLIntegral_posKernel_mul_measure_ne_top (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) :
    ∫⁻ t in Iio t₀, posKernel F G t * m {x | t ≤ u x} ≠ ⊤ := by
  refine setLIntegral_posKernel_ne_top hF hG hGc ?_ fun s _ ↦
    ⟨_, (hcr.lt_top s).ne, fun t ht ↦ antitone_measure_superlevel ht.1⟩
  refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
  rw [← hcr.lintegral_mu hF hnorm]
  exact setLIntegral_le_lintegral _ _

/-- A difference `a - b` in `[-∞, ∞]` with `a, b ∈ [0, ∞]` and `a` finite is not `+∞`. -/
private lemma coe_sub_ne_top {a : ℝ≥0∞} (ha : a ≠ ⊤) (b : ℝ≥0∞) :
    (a : EReal) - (b : EReal) ≠ ⊤ := by
  by_cases hb : b = ⊤
  · rw [hb, EReal.coe_ennreal_top, EReal.sub_top]
    exact bot_ne_top
  · rw [← EReal.coe_ennreal_toReal ha, ← EReal.coe_ennreal_toReal hb, ← EReal.coe_sub]
    exact EReal.coe_ne_top _

/-- If `μ = ν`, the two sides of (1.6) are equal. -/
theorem extIntegral_eq_of_measure_eq (hu : AEMeasurable u m) (hF : IsNormalizedProfile F ν t₀)
    (heq : ∀ t < t₀, m {x | t ≤ u x} = ENNReal.ofReal (ν t))
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0) :
    extIntegral m (fun x ↦ G (F (u x))) =
      extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * ν t) := by
  have hlt : ∀ t : ℝ, m {x | t ≤ u x} < ⊤ := fun t ↦ by
    have h : min t (t₀ - 1) < t₀ := (min_le_right _ _).trans_lt (sub_one_lt t₀)
    refine (antitone_measure_superlevel (min_le_left t (t₀ - 1))).trans_lt ?_
    change m {x | min t (t₀ - 1) ≤ u x} < ⊤
    rw [heq _ h]
    exact ENNReal.ofReal_lt_top
  have h0 : m {x | t₀ ≤ u x} = 0 := by
    have hlim : Tendsto (fun t ↦ ENNReal.ofReal (ν t)) (𝓝[<] t₀) (𝓝 0) := by
      simpa using ENNReal.tendsto_ofReal hF.tendsto_nhdsLT
    refine le_antisymm (ge_of_tendsto hlim ?_) zero_le
    filter_upwards [self_mem_nhdsWithin] with t ht
    rw [← heq t ht]
    exact antitone_measure_superlevel (le_of_lt ht)
  have e : ∀ k : ℝ → ℝ≥0∞, ∫⁻ t in Iio t₀, k t * m {x | t ≤ u x} =
      ∫⁻ t in Iio t₀, k t * ENNReal.ofReal (ν t) := fun k ↦
    setLIntegral_congr_fun measurableSet_Iio fun t ht ↦ by simp only [heq t ht]
  rw [extIntegral_comp_eq hu hlt h0 hF hG hGc hG0 
    (e _ ▸ setLIntegral_posKernel_mul_nu_ne_top hF hG hGc), e, e,
    extIntegral_deriv_eq hF hG hGc hG0,
    extIntegral_density_eq hF (fun t ht ↦ (hF.pos t ht).le)]

/-- `g(F) F' ρ` is integrable if the integrals of its two parts are finite. -/
private lemma integrableOn_density (hF : IsNormalizedProfile F ν t₀) {ρ : ℝ → ℝ}
    (hρ : ∀ t < t₀, 0 ≤ ρ t) (hρm : AEMeasurable ρ (volume.restrict (Iio t₀)))
    (hp : ∫⁻ t in Iio t₀, posKernel F G t * ENNReal.ofReal (ρ t) ≠ ⊤)
    (hn : ∫⁻ t in Iio t₀, negKernel F G t * ENNReal.ofReal (ρ t) ≠ ⊤) :
    IntegrableOn (fun t ↦ rderiv G (F t) * deriv F t * ρ t) (Iio t₀) := by
  refine ⟨(((measurable_rderiv.comp hF.contDiff.continuous.measurable).mul
    (measurable_deriv F)).aemeasurable.mul hρm).aestronglyMeasurable, ?_⟩
  have e : ∀ t ∈ Iio t₀, ‖rderiv G (F t) * deriv F t * ρ t‖ₑ =
      posKernel F G t * ENNReal.ofReal (ρ t) + negKernel F G t * ENNReal.ofReal (ρ t) := by
    intro t ht
    have habs : ∀ a : ℝ, ENNReal.ofReal |a| = ENNReal.ofReal a + ENNReal.ofReal (-a) := by
      intro a
      rcases le_total 0 a with h | h
      · rw [abs_of_nonneg h, ENNReal.ofReal_of_nonpos (neg_nonpos.2 h), add_zero]
      · rw [abs_of_nonpos h, ENNReal.ofReal_of_nonpos h, zero_add]
    rw [Real.eNorm_eq_ofReal_abs, abs_mul, abs_mul, abs_of_nonneg (hF.deriv_nonneg t),
      abs_of_nonneg (hρ t ht), ENNReal.ofReal_mul' (hρ t ht),
      ENNReal.ofReal_mul' (hF.deriv_nonneg t), habs, posKernel, negKernel]
    ring
  change ∫⁻ t in Iio t₀, ‖rderiv G (F t) * deriv F t * ρ t‖ₑ < ⊤
  have hm : AEMeasurable (fun t ↦ posKernel F G t * ENNReal.ofReal (ρ t))
      (volume.restrict (Iio t₀)) :=
    (measurable_posKernel hF).aemeasurable.mul hρm.ennreal_ofReal
  rw [setLIntegral_congr_fun measurableSet_Iio e, lintegral_add_left' hm]
  exact ENNReal.add_lt_top.2 ⟨hp.lt_top, hn.lt_top⟩

namespace SingleCrossing

/-- Both sides of (1.6) in terms of the positive and negative kernels. -/
private lemma sides (hcr : SingleCrossing m u ν t₀) (hF : IsNormalizedProfile F ν t₀)
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0) :
    extIntegral m (fun x ↦ G (F (u x))) =
        ((∫⁻ t in Iio t₀, posKernel F G t * m {x | t ≤ u x} : ℝ≥0∞) : EReal) -
          ((∫⁻ t in Iio t₀, negKernel F G t * m {x | t ≤ u x} : ℝ≥0∞) : EReal) ∧
      extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * ν t) =
        ((∫⁻ t in Iio t₀, posKernel F G t * ENNReal.ofReal (ν t) : ℝ≥0∞) : EReal) -
          ((∫⁻ t in Iio t₀, negKernel F G t * ENNReal.ofReal (ν t) : ℝ≥0∞) : EReal) := by
  refine ⟨extIntegral_comp_eq hcr.aemeasurable hcr.lt_top (hcr.measure_eq_zero hF hnorm) hF hG
    hGc hG0 (hcr.setLIntegral_posKernel_mul_measure_ne_top hF hnorm hG hGc), ?_⟩
  rw [extIntegral_deriv_eq hF hG hGc hG0,
    extIntegral_density_eq hF (fun t ht ↦ (hF.pos t ht).le)]

/-- The argument of the paper: if `μ ≠ ν` and the left-hand side is finite, the difference of the
two sides of (1.6) is the integral of `(g(F) - κ) F' (ν - μ) ≥ 0`. -/
private lemma difference (hcr : SingleCrossing m u ν t₀) (hF : IsNormalizedProfile F ν t₀)
    (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hneg : ∫⁻ t in Iio t₀, negKernel F G t * m {x | t ≤ u x} ≠ ⊤) {t₁ : ℝ} (ht₁ : t₁ < t₀)
    (h1 : ∀ t ≤ t₁, ν t ≤ m.real {x | t ≤ u x})
    (h2 : ∀ t, t₁ < t → t < t₀ → m.real {x | t ≤ u x} < ν t) :
    ∃ A B : ℝ, extIntegral m (fun x ↦ G (F (u x))) = (A : EReal) ∧
      extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * ν t) =
        (B : EReal) ∧
      (∀ t < t₀, 0 ≤ (rderiv G (F t) - rderiv G (F t₁)) * deriv F t *
        (ν t - m.real {x | t ≤ u x})) ∧
      IntegrableOn (fun t ↦ (rderiv G (F t) - rderiv G (F t₁)) * deriv F t *
        (ν t - m.real {x | t ≤ u x})) (Iio t₀) ∧
      ∫ t in Iio t₀, (rderiv G (F t) - rderiv G (F t₁)) * deriv F t *
        (ν t - m.real {x | t ≤ u x}) = B - A := by
  set μ : ℝ → ℝ := fun t ↦ m.real {x | t ≤ u x}
  set κ := rderiv G (F t₁)
  have hμof : ∀ t, m {x | t ≤ u x} = ENNReal.ofReal (μ t) := fun t ↦
    (ofReal_measureReal (hcr.lt_top t).ne).symm
  have hmono : ∀ s t, s ≤ t → t < t₀ → rderiv G (F s) ≤ rderiv G (F t) := fun s t hst ht ↦
    monotoneOn_rderiv hG (hF.apply_mem_Ioo (hst.trans_lt ht)) (hF.apply_mem_Ioo ht)
      (hF.strictMono.monotone hst)
  -- the negative part against `ν`
  have hnegν : ∫⁻ t in Iio t₀, negKernel F G t * ENNReal.ofReal (ν t) ≠ ⊤ := by
    have hle : ∫⁻ t in Iio t₀, negKernel F G t * ENNReal.ofReal (ν t) ≤
        ∫⁻ t in Iio t₀, negKernel F G t * m {x | t ≤ u x} +
          ENNReal.ofReal (-κ) * (ENNReal.ofReal (deriv F t) * ENNReal.ofReal (ν t)) := by
      refine setLIntegral_mono' measurableSet_Iio fun t ht ↦ ?_
      rcases le_or_gt t t₁ with h | h
      · refine le_add_right (mul_le_mul_right ?_ _)
        rw [hμof]
        exact ENNReal.ofReal_le_ofReal (h1 t h)
      · refine le_add_left ?_
        rw [negKernel, mul_comm (ENNReal.ofReal (deriv F t)), mul_assoc]
        exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (neg_le_neg (hmono t₁ t h.le ht))) _
    refine ne_top_of_le_ne_top ?_ hle
    have hm : Measurable fun t ↦ negKernel F G t * m {x | t ≤ u x} :=
      (measurable_negKernel hF).mul antitone_measure_superlevel.measurable
    rw [lintegral_add_left hm,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, hF.lintegral_deriv_mul_nu, mul_one]
    exact ENNReal.add_ne_top.2 ⟨hneg, ENNReal.ofReal_ne_top⟩
  have eμ : ∀ k : ℝ → ℝ≥0∞, ∫⁻ t in Iio t₀, k t * m {x | t ≤ u x} =
      ∫⁻ t in Iio t₀, k t * ENNReal.ofReal (μ t) := fun k ↦ by simp only [← hμof]
  have hμm : Measurable μ := (antitone_real hcr.lt_top).measurable
  have hiμ := integrableOn_density (G := G) hF (ρ := μ) (fun _ _ ↦ measureReal_nonneg)
    hμm.aemeasurable
    (eμ _ ▸ hcr.setLIntegral_posKernel_mul_measure_ne_top hF hnorm hG hGc) (eμ _ ▸ hneg)
  have hiν := integrableOn_density (G := G) hF (ρ := ν) (fun t ht ↦ (hF.pos t ht).le)
    hF.aemeasurable_nu
    (setLIntegral_posKernel_mul_nu_ne_top hF hG hGc) hnegν
  obtain ⟨hμint, hμ1⟩ := hcr.integral_mu hF hnorm
  have hL : extIntegral m (fun x ↦ G (F (u x))) =
      ((∫ t in Iio t₀, rderiv G (F t) * deriv F t * μ t : ℝ) : EReal) := by
    rw [(hcr.sides hF hnorm hG hGc hG0).1, eμ, eμ,
      ← extIntegral_density_eq hF (ρ := μ) (fun _ _ ↦ measureReal_nonneg),
      extIntegral_eq_integral hiμ]
  have hR : extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * ν t) =
      ((∫ t in Iio t₀, rderiv G (F t) * deriv F t * ν t : ℝ) : EReal) := by
    rw [extIntegral_deriv_eq hF hG hGc hG0, extIntegral_eq_integral hiν]
  have e : (fun t ↦ (rderiv G (F t) - κ) * deriv F t * (ν t - μ t)) = fun t ↦
      (rderiv G (F t) * deriv F t * ν t - rderiv G (F t) * deriv F t * μ t) -
        (κ * (deriv F t * ν t) - κ * (deriv F t * μ t)) := by
    funext t
    ring
  have hi1 : IntegrableOn (fun t ↦ κ * (deriv F t * ν t)) (Iio t₀) :=
    hF.integrableOn_nu.const_mul κ
  have hi2 : IntegrableOn (fun t ↦ κ * (deriv F t * μ t)) (Iio t₀) := hμint.const_mul κ
  have i1 : IntegrableOn (fun t ↦ rderiv G (F t) * deriv F t * ν t -
      rderiv G (F t) * deriv F t * μ t) (Iio t₀) := hiν.sub hiμ
  have i2 : IntegrableOn (fun t ↦ κ * (deriv F t * ν t) - κ * (deriv F t * μ t)) (Iio t₀) :=
    hi1.sub hi2
  refine ⟨_, _, hL, hR, fun t ht ↦ ?_, ?_, ?_⟩
  · have hF' := hF.deriv_nonneg t
    rcases le_or_gt t t₁ with h | h
    · exact mul_nonneg_of_nonpos_of_nonpos
        (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hmono t t₁ h ht₁)) hF')
        (sub_nonpos.2 (h1 t h))
    · exact mul_nonneg (mul_nonneg (sub_nonneg.2 (hmono t₁ t h.le ht)) hF')
        (sub_nonneg.2 (h2 t h ht).le)
  · rw [e]
    exact i1.sub i2
  · rw [e, integral_sub i1 i2, integral_sub hiν hiμ, integral_sub hi1 hi2,
      integral_const_mul, integral_const_mul, hF.integral_eq_one, hμ1, sub_self, sub_zero]

end SingleCrossing

/-- **Theorem 1.3**, the inequality (1.6), for distribution functions. -/
theorem SingleCrossing.extIntegral_le (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0) :
    extIntegral m (fun x ↦ G (F (u x))) ≤
      extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * ν t) := by
  obtain ⟨hL, _⟩ := hcr.sides hF hnorm hG hGc hG0
  by_cases hneg : ∫⁻ t in Iio t₀, negKernel F G t * m {x | t ≤ u x} = ⊤
  · rw [hL, hneg, EReal.coe_ennreal_top, EReal.sub_top]
    exact bot_le
  by_cases hne : ∃ t < t₀, m.real {x | t ≤ u x} ≠ ν t
  · obtain ⟨t₁, ht₁, h1, h2, _⟩ := hcr.exists_crossing hF hnorm hne
    obtain ⟨A, B, hA, hB, h0, _, hint⟩ := hcr.difference hF hnorm hG hGc hG0 hneg ht₁ h1 h2
    rw [hA, hB, EReal.coe_le_coe_iff, ← sub_nonneg, ← hint]
    exact setIntegral_nonneg measurableSet_Iio h0
  · push Not at hne
    refine (extIntegral_eq_of_measure_eq hcr.aemeasurable hF (fun t ht ↦ ?_) hG hGc hG0).le
    rw [← hne t ht, ofReal_measureReal (hcr.lt_top t).ne]

/-- **Theorem 1.3**, the case of equality in (1.6), for distribution functions. -/
theorem SingleCrossing.eq_of_extIntegral_eq (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0)
    (hlin : ¬ IsLinearOn G (F t₀))
    (heq : extIntegral m (fun x ↦ G (F (u x))) =
      extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * ν t))
    (hbot : extIntegral m (fun x ↦ G (F (u x))) ≠ ⊥) :
    ∀ t < t₀, m.real {x | t ≤ u x} = ν t := by
  by_contra hne
  push Not at hne
  obtain ⟨t₁, ht₁, h1, h2, t₂, _, h3⟩ := hcr.exists_crossing hF hnorm hne
  have hneg : ∫⁻ t in Iio t₀, negKernel F G t * m {x | t ≤ u x} ≠ ⊤ := by
    intro h
    refine hbot ?_
    rw [(hcr.sides hF hnorm hG hGc hG0).1, h, EReal.coe_ennreal_top, EReal.sub_top]
  obtain ⟨A, B, hA, hB, h0, hi, hint⟩ := hcr.difference hF hnorm hG hGc hG0 hneg ht₁ h1 h2
  rw [hA, hB, EReal.coe_eq_coe_iff] at heq
  set μ : ℝ → ℝ := fun t ↦ m.real {x | t ≤ u x}
  set κ := rderiv G (F t₁) with hκ
  rw [heq, sub_self, setIntegral_eq_zero_iff_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Iio).mono h0) hi] at hint
  have hae : ∀ᵐ t, t < t₀ → 0 < deriv F t → μ t ≠ ν t → rderiv G (F t) = κ := by
    refine ((ae_restrict_iff' measurableSet_Iio).1 hint).mono fun t ht htt hpos hμν ↦ ?_
    rcases mul_eq_zero.1 (ht htt) with h | h
    · rcases mul_eq_zero.1 h with h | h
      · exact sub_eq_zero.1 h
      · exact absurd h hpos.ne'
    · exact absurd (sub_eq_zero.1 h).symm hμν
  have hgood : ∀ p q : ℝ, p < q → q ≤ t₀ → (∀ t ∈ Ioo p q, μ t ≠ ν t) →
      ∃ t ∈ Ioo p q, rderiv G (F t) = κ := by
    intro p q hpq hq hμν
    obtain ⟨t, ht, _, h⟩ := hF.exists_of_ae_deriv_pos (P := fun t ↦ rderiv G (F t) = κ) hpq
      (hae.mono fun t h ht hpos ↦ h (ht.2.trans_le hq) hpos (hμν t ht))
    exact ⟨t, ht, h⟩
  have hmono : ∀ s t, s ≤ t → t < t₀ → rderiv G (F s) ≤ rderiv G (F t) := fun s t hst ht ↦
    monotoneOn_rderiv hG (hF.apply_mem_Ioo (hst.trans_lt ht)) (hF.apply_mem_Ioo ht)
      (hF.strictMono.monotone hst)
  have hconst : ∀ a b : ℝ, rderiv G (F a) = κ → rderiv G (F b) = κ → b < t₀ → ∀ t,
      a ≤ t → t ≤ b → rderiv G (F t) = κ := fun a b ha hb hbt t hat htb ↦
    le_antisymm (hb ▸ hmono t b htb hbt) (ha ▸ hmono a t hat (htb.trans_lt hbt))
  -- `g(F) = κ` on all of `(-∞, t₀)`
  have hall : ∀ t < t₀, rderiv G (F t) = κ := by
    intro t ht
    have hright : ∃ b ∈ Ioo (max t t₁) t₀, rderiv G (F b) = κ :=
      hgood _ _ (max_lt ht ht₁) le_rfl fun s hs ↦
        (h2 s ((le_max_right _ _).trans_lt hs.1) hs.2).ne
    have hleft : ∃ a ∈ Ioo (min t t₂ - 1) (min t t₂), rderiv G (F a) = κ := by
      have hle : min t t₂ ≤ t₀ := (min_le_left _ _).trans ht.le
      exact hgood _ _ (sub_one_lt _) hle fun s hs ↦
        (h3 s (hs.2.trans_le (min_le_right _ _))).ne'
    obtain ⟨a, ha, hae'⟩ := hleft
    obtain ⟨b, hb, hbe⟩ := hright
    exact hconst a b hae' hbe hb.2 t (ha.2.le.trans (min_le_left _ _))
      ((le_max_left _ _).trans hb.1.le)
  have hg : ∀ z ∈ Ioo 0 (F t₀), rderiv G z = κ := by
    intro z hz
    obtain ⟨t, ht, rfl⟩ := hF.exists_apply_eq hz
    exact hall t ht
  refine hlin ⟨κ, fun x hx ↦ ?_⟩
  rw [← eq_integral_rderiv (hF.apply_pos t₀) hG hGc hG0 hx]
  have : ∫ z in (0 : ℝ)..x, rderiv G z = ∫ _ in (0 : ℝ)..x, κ := by
    refine intervalIntegral.integral_congr_ae ?_
    have hb0 : ∀ᵐ z : ℝ, z ≠ F t₀ := Measure.ae_ne volume (F t₀)
    refine hb0.mono fun z hz hzm ↦ ?_
    rw [uIoc_of_le hx.1] at hzm
    exact hg z ⟨hzm.1, (hzm.2.trans hx.2).lt_of_ne hz⟩
  rw [this, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_comm]

/-- The two sides of (1.6) are never `+∞`. -/
theorem SingleCrossing.extIntegral_ne_top (hcr : SingleCrossing m u ν t₀)
    (hF : IsNormalizedProfile F ν t₀) (hnorm : ∫⁻ x, ENNReal.ofReal (F (u x)) ∂m = 1)
    (hG : ConvexOn ℝ (Icc 0 (F t₀)) G) (hGc : ContinuousOn G (Icc 0 (F t₀))) (hG0 : G 0 = 0) :
    extIntegral m (fun x ↦ G (F (u x))) ≠ ⊤ ∧
      extIntegral (volume.restrict (Iio t₀)) (fun t ↦ deriv G (F t) * deriv F t * ν t) ≠ ⊤ := by
  obtain ⟨hL, hR⟩ := hcr.sides hF hnorm hG hGc hG0
  rw [hL, hR]
  exact ⟨coe_sub_ne_top (hcr.setLIntegral_posKernel_mul_measure_ne_top hF hnorm hG hGc) _,
    coe_sub_ne_top (setLIntegral_posKernel_mul_nu_ne_top hF hG hGc) _⟩

end Monotonicity
