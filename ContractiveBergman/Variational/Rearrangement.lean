/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Defs
public import Monotonicity.Isoperimetric.Hyperbolic
public import Monotonicity.Isoperimetric.HyperbolicArea
public import Monotonicity.Geometry.Coarea
public import Monotonicity.Geometry.Bridge
import ContractiveBergman.OneVar
import TauCeti.Analysis.Calculus.Sard.OutermostStratum

/-!
# Decreasing rearrangement in the hyperbolic plane

For a smooth function `u` with compact support in the disc, the decreasing rearrangement `v` of
`|u|` with respect to the hyperbolic measure `μ` satisfies
`∫ σ(1+σ) v'² dσ ≤ ∫ |∇_H u|² dμ` and `∫ v^k dσ = ∫ |u|^k dμ` (`exists_hypRearrangement`).

The disc is transported to the upper half-plane by the Cayley map, where the coarea formula and
the isoperimetric inequality are available. They give a band inequality for `v`, which bounds the
difference quotients of `v` by those of the Dirichlet integral over the superlevel sets.

This is the reduction to radial functions in the proof of Lemma 5 of O. F. Brevig,
J. Ortega-Cerdà, K. Seip and J. Zhao, *Contractive inequalities for Hardy spaces* (MR3885157).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter TauCeti TauCeti.Manifold UpperHalfPlane Bundle
open scoped ENNReal NNReal ContDiff Topology Manifold ComplexConjugate

namespace ContractiveBergman

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

/-! ### The decreasing rearrangement -/

section Rearr

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → ℝ}

/-- The decreasing rearrangement `inf {t ≥ 0 | μ {t < f} ≤ σ}` of a function `f ≥ 0`. -/
private def decRearr (μ : Measure X) (f : X → ℝ) (σ : ℝ) : ℝ :=
  sInf {t : ℝ | 0 ≤ t ∧ μ {x | t < f x} ≤ ENNReal.ofReal σ}

private lemma decRearr_bddBelow (σ : ℝ) :
    BddBelow {t : ℝ | 0 ≤ t ∧ μ {x | t < f x} ≤ ENNReal.ofReal σ} :=
  ⟨0, fun _ ht ↦ ht.1⟩

private lemma decRearr_mem {C : ℝ} (hC : ∀ x, f x ≤ C) (σ : ℝ) :
    max C 0 ∈ {t : ℝ | 0 ≤ t ∧ μ {x | t < f x} ≤ ENNReal.ofReal σ} := by
  refine ⟨le_max_right _ _, ?_⟩
  have : {x | max C 0 < f x} = ∅ :=
    eq_empty_of_forall_notMem fun x hx ↦ (hx.trans_le ((hC x).trans (le_max_left _ _))).false
  rw [this, measure_empty]
  exact zero_le

private lemma decRearr_nonneg (σ : ℝ) : 0 ≤ decRearr μ f σ := Real.sInf_nonneg fun _ ht ↦ ht.1

private lemma decRearr_le {C : ℝ} (hC : ∀ x, f x ≤ C) (σ : ℝ) : decRearr μ f σ ≤ max C 0 :=
  csInf_le (decRearr_bddBelow σ) (decRearr_mem hC σ)

private lemma antitone_decRearr {C : ℝ} (hC : ∀ x, f x ≤ C) : Antitone (decRearr μ f) :=
  fun _ _ h ↦ csInf_le_csInf (decRearr_bddBelow _) ⟨_, decRearr_mem hC _⟩
    fun _ ht ↦ ⟨ht.1, ht.2.trans (ENNReal.ofReal_le_ofReal h)⟩

private lemma lt_decRearr_iff {C : ℝ} (hC : ∀ x, f x ≤ C) {t σ : ℝ} (ht : 0 ≤ t) :
    t < decRearr μ f σ ↔ ENNReal.ofReal σ < μ {x | t < f x} := by
  constructor
  · intro h
    by_contra hle
    exact (csInf_le (decRearr_bddBelow σ) ⟨ht, not_lt.1 hle⟩).not_gt h
  · intro h
    have hU : {x | t < f x} = ⋃ n : ℕ, {x | t + 1 / ((n : ℝ) + 1) < f x} := by
      ext x
      simp only [mem_iUnion, mem_ofPred_eq]
      constructor
      · intro hx
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.2 hx)
        exact ⟨n, by linarith⟩
      · rintro ⟨n, hn⟩
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
    have hmono : Monotone fun n : ℕ ↦ {x | t + 1 / ((n : ℝ) + 1) < f x} := by
      intro m n hmn x hx
      have : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by gcongr
      simp only [mem_ofPred_eq] at hx ⊢
      linarith
    rw [hU, hmono.measure_iUnion, lt_iSup_iff] at h
    obtain ⟨n, hn⟩ := h
    have h1 : t + 1 / ((n : ℝ) + 1) ≤ decRearr μ f σ := by
      refine le_csInf ⟨_, decRearr_mem hC σ⟩ fun s hs ↦ ?_
      by_contra! hlt
      exact (hn.trans_le ((measure_mono fun x hx ↦ hlt.trans hx).trans hs.2)).false
    have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
    linarith

private lemma measure_decRearr_lt {C : ℝ} (hC : ∀ x, f x ≤ C) (σ : ℝ) :
    μ {x | decRearr μ f σ < f x} ≤ ENNReal.ofReal σ :=
  not_lt.1 fun h ↦ ((lt_decRearr_iff hC (decRearr_nonneg σ)).2 h).false

private lemma decRearr_eq_zero {σ : ℝ} (h : μ {x | 0 < f x} ≤ ENNReal.ofReal σ) :
    decRearr μ f σ = 0 :=
  le_antisymm (csInf_le (decRearr_bddBelow σ) ⟨le_rfl, h⟩) (decRearr_nonneg σ)

private lemma ofReal_le_measure_decRearr_le {C : ℝ} (hC : ∀ x, f x ≤ C) (hf : Measurable f)
    (hfin : μ {x | 0 < f x} ≠ ⊤) {σ : ℝ} (hpos : 0 < decRearr μ f σ) :
    ENNReal.ofReal σ ≤ μ {x | decRearr μ f σ ≤ f x} := by
  set v := decRearr μ f σ
  set t : ℕ → ℝ := fun n ↦ v - v / ((n : ℝ) + 2) with ht
  have ht0 : ∀ n, 0 < t n := fun n ↦
    sub_pos.2 (div_lt_self hpos (by have := n.cast_nonneg (α := ℝ); linarith))
  have htv : ∀ n, t n < v := fun n ↦ sub_lt_self _ (by positivity)
  have hanti : Antitone fun n ↦ {x | t n < f x} := by
    intro m n hmn x hx
    have : t m ≤ t n := by
      simp only [ht]
      gcongr
    exact this.trans_lt hx
  have hI : {x | v ≤ f x} = ⋂ n, {x | t n < f x} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    refine ⟨fun hx n ↦ (htv n).trans_le hx, fun hx ↦ ?_⟩
    have hlim : Tendsto t atTop (𝓝 (v - 0)) := by
      refine tendsto_const_nhds.sub (Tendsto.const_div_atTop ?_ v)
      exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop
    rw [sub_zero] at hlim
    exact le_of_tendsto' hlim fun n ↦ (hx n).le
  have h := tendsto_measure_iInter_atTop (μ := μ)
    (fun n ↦ (measurableSet_lt measurable_const hf).nullMeasurableSet) hanti
    ⟨0, ne_top_of_le_ne_top hfin (measure_mono fun x hx ↦ (ht0 0).trans hx)⟩
  rw [hI]
  exact ge_of_tendsto' h fun n ↦ ((lt_decRearr_iff hC (ht0 n).le).1 (htv n)).le

/-- The band between the values of the rearrangement at `x < y` has measure at most `y - x`. -/
private lemma measure_band_decRearr_le {C : ℝ} (hC : ∀ x, f x ≤ C) (hf : Measurable f)
    (hfin : μ {x | 0 < f x} ≠ ⊤) {x y : ℝ} (hx : 0 < x) (h : decRearr μ f y < decRearr μ f x) :
    μ {w | decRearr μ f y < f w ∧ f w < decRearr μ f x} ≤ ENNReal.ofReal (y - x) := by
  set S := {w | decRearr μ f y < f w ∧ f w < decRearr μ f x}
  have hpos : 0 < decRearr μ f x := (decRearr_nonneg y).trans_lt h
  have h2 := ofReal_le_measure_decRearr_le hC hf hfin hpos
  have h3 := measure_decRearr_lt (μ := μ) hC y
  have h4 : μ S + μ {w | decRearr μ f x ≤ f w} ≤ μ {w | decRearr μ f y < f w} := by
    rw [← measure_union _ (measurableSet_le measurable_const hf)]
    · exact measure_mono (union_subset (fun w hw ↦ hw.1) fun w hw ↦ h.trans_le hw)
    · exact Set.disjoint_left.2 fun w hw hw' ↦ (hw.2.trans_le hw').false
  rw [ENNReal.ofReal_sub _ hx.le]
  exact ENNReal.le_sub_of_add_le_right ENNReal.ofReal_ne_top
    ((add_le_add le_rfl h2).trans (h4.trans h3))

/-- The rearrangement is equimeasurable with `f`. -/
private lemma lintegral_decRearr_rpow {C : ℝ} (hC : ∀ x, f x ≤ C) (hf : Measurable f)
    (h0 : ∀ x, 0 ≤ f x) (hfin : μ {x | 0 < f x} ≠ ⊤) {k : ℝ} (hk : 0 < k) :
    ∫⁻ σ in Ioi 0, ENNReal.ofReal (decRearr μ f σ ^ k) =
      ∫⁻ x, ENNReal.ofReal (f x ^ k) ∂μ := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul (volume.restrict (Ioi 0))
      (ae_of_all _ fun σ ↦ decRearr_nonneg σ)
      (antitone_decRearr hC).measurable.aemeasurable hk,
    lintegral_rpow_eq_lintegral_meas_lt_mul μ (ae_of_all _ h0) hf.aemeasurable hk]
  congr 1
  refine setLIntegral_congr_fun measurableSet_Ioi fun t ht ↦ ?_
  have htop : μ {x | t < f x} ≠ ⊤ :=
    ne_top_of_le_ne_top hfin (measure_mono fun x hx ↦ (mem_Ioi.1 ht).trans hx)
  have hset : {σ | t < decRearr μ f σ} ∩ Ioi 0 = Ioo 0 (μ {x | t < f x}).toReal := by
    ext σ
    simp only [mem_inter_iff, mem_ofPred_eq, mem_Ioi, mem_Ioo, and_comm (b := 0 < σ),
      and_congr_right_iff]
    intro hσ
    rw [lt_decRearr_iff hC (le_of_lt ht), ENNReal.ofReal_lt_iff_lt_toReal hσ.le htop]
  rw [Measure.restrict_apply' measurableSet_Ioi, hset, Real.volume_Ioo, sub_zero,
    ENNReal.ofReal_toReal htop]

end Rearr

/-! ### The band inequality, abstractly -/

/-- The replacement of the area formula: a band inequality for the monotone functions `v` and `D`
gives `∫ p v'² ≤ D b - D a`. -/
private lemma lintegral_mul_deriv_sq_le {a b : ℝ} (hab : a ≤ b) {p v D : ℝ → ℝ}
    (hp : ∀ x ∈ Icc a b, 0 ≤ p x) (hv : AntitoneOn v (Icc a b)) (hD : MonotoneOn D (Icc a b))
    (h : ∀ x ∈ Icc a b, ∀ y ∈ Icc a b, x < y →
      p x * (v x - v y) ^ 2 ≤ (D y - D x) * (y - x)) :
    ∫⁻ x in Icc a b, ENNReal.ofReal (p x * deriv v x ^ 2) ≤ ENNReal.ofReal (D b - D a) := by
  have h1 : ∀ᵐ x ∂volume.restrict (Icc a b), p x * deriv v x ^ 2 ≤ deriv D x := by
    rw [← restrict_Ioo_eq_restrict_Icc, ae_restrict_iff' measurableSet_Ioo]
    have e1 := hv.neg.ae_differentiableWithinAt measurableSet_Icc
    have e2 := hD.ae_differentiableWithinAt measurableSet_Icc
    rw [ae_restrict_iff' measurableSet_Icc] at e1 e2
    filter_upwards [e1, e2] with x h1 h2 hx
    have hn := Icc_mem_nhds hx.1 hx.2
    have d1 : DifferentiableAt ℝ v x := by
      simpa using ((h1 (Ioo_subset_Icc_self hx)).differentiableAt hn).neg
    have d2 := (h2 (Ioo_subset_Icc_self hx)).differentiableAt hn
    have t1 := (hasDerivAt_iff_tendsto_slope.1 d1.hasDerivAt).mono_left
      (nhdsWithin_mono x (s := Ioi x) fun y hy ↦ (ne_of_gt (mem_Ioi.1 hy) : y ≠ x))
    have t2 := (hasDerivAt_iff_tendsto_slope.1 d2.hasDerivAt).mono_left
      (nhdsWithin_mono x (s := Ioi x) fun y hy ↦ (ne_of_gt (mem_Ioi.1 hy) : y ≠ x))
    refine le_of_tendsto_of_tendsto ((t1.pow 2).const_mul (p x)) t2 ?_
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds hn] with y hy hyI
    have hy' : 0 < y - x := sub_pos.2 hy
    have := h x (Ioo_subset_Icc_self hx) y hyI hy
    simp only [slope_def_field, div_pow]
    rw [mul_div_assoc', div_le_div_iff₀ (by positivity) hy']
    nlinarith
  refine (lintegral_mono_ae (h1.mono fun x hx ↦ ENNReal.ofReal_le_ofReal hx)).trans ?_
  have hi : IntervalIntegrable (deriv D) volume a b :=
    MonotoneOn.intervalIntegrable_deriv (by rwa [uIcc_of_le hab])
  have hm := MonotoneOn.intervalIntegral_deriv_mem_uIcc (f := D) (a := a) (b := b)
    (by rwa [uIcc_of_le hab])
  have h0 : D a ≤ D b := hD (left_mem_Icc.2 hab) (right_mem_Icc.2 hab) hab
  rw [uIcc_of_le (by linarith)] at hm
  rw [← restrict_Ioc_eq_restrict_Icc, ← ofReal_integral_eq_lintegral_ofReal hi.1]
  · rw [← intervalIntegral.integral_of_le hab]
    exact ENNReal.ofReal_le_ofReal hm.2
  · rw [restrict_Ioc_eq_restrict_Icc]
    filter_upwards [h1, ae_restrict_mem measurableSet_Icc] with x hx hxI
    exact (mul_nonneg (hp x hxI) (sq_nonneg _)).trans hx

/-! ### Transport to the upper half-plane -/

/-- The Cayley map of the upper half-plane onto the disc. -/
private def cayleyDisc (τ : ℍ) : ℂ := UpperHalfPlane.discCoordinate UpperHalfPlane.I τ

private lemma cayleyDisc_eq (τ : ℍ) :
    cayleyDisc τ = ((τ : ℂ) - Complex.I) / ((τ : ℂ) + Complex.I) := by
  rw [cayleyDisc, UpperHalfPlane.discCoordinate_def, UpperHalfPlane.coe_I, Complex.conj_I,
    sub_neg_eq_add]

private lemma continuous_cayleyDisc : Continuous cayleyDisc :=
  UpperHalfPlane.continuous_discCoordinate _

private lemma isCompact_preimage_cayleyDisc {K : Set ℂ} (hK : IsCompact K) (h : K ⊆ ball 0 1) :
    IsCompact (cayleyDisc ⁻¹' K) := by
  have h1 : IsCompact ((↑) ⁻¹' K : Set (ball (0 : ℂ) 1)) := by
    rw [Subtype.isCompact_iff, Subtype.image_preimage_coe, inter_eq_right.2 h]
    exact hK
  have e : cayleyDisc ⁻¹' K =
      UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I ⁻¹' ((↑) ⁻¹' K) := by
    ext τ
    rw [mem_preimage, mem_preimage, mem_preimage,
      UpperHalfPlane.coe_discCoordinateHomeomorph_apply, cayleyDisc]
  rw [e]
  exact (UpperHalfPlane.discCoordinateHomeomorph UpperHalfPlane.I).isCompact_preimage.2 h1

private lemma volume_preimage_cayleyDisc {s : Set ℂ} (hs : MeasurableSet s) :
    riemannianVolume 𝓘(ℝ, ℂ) ℍ (cayleyDisc ⁻¹' s) =
      ENNReal.ofReal (4 * Real.pi) * moebiusMeasure s := by
  have h := congrArg (fun m : Measure ℂ ↦ m s)
    Monotonicity.map_riemannianVolume_upperHalfPlane_eq
  rwa [Measure.map_apply (by exact continuous_cayleyDisc.measurable) hs] at h

private lemma setLIntegral_preimage_cayleyDisc {s : Set ℂ} (hs : MeasurableSet s)
    {F : ℂ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ τ in cayleyDisc ⁻¹' s, F (cayleyDisc τ) ∂riemannianVolume 𝓘(ℝ, ℂ) ℍ =
      ENNReal.ofReal (4 * Real.pi) * ∫⁻ w in s, F w ∂moebiusMeasure := by
  rw [← setLIntegral_map hs hF continuous_cayleyDisc.measurable]
  have h : (riemannianVolume 𝓘(ℝ, ℂ) ℍ).map cayleyDisc =
      ENNReal.ofReal (4 * Real.pi) • moebiusMeasure :=
    Monotonicity.map_riemannianVolume_upperHalfPlane_eq
  rw [h, Measure.restrict_smul, lintegral_smul_measure, smul_eq_mul]

/-- A compact subset of the disc has finite hyperbolic area. -/
lemma moebiusMeasure_lt_top_of_isCompact {K : Set ℂ} (hK : IsCompact K) (h : K ⊆ ball 0 1) :
    moebiusMeasure K < ⊤ := by
  have h1 := (isCompact_preimage_cayleyDisc hK h).measure_lt_top
    (μ := riemannianVolume 𝓘(ℝ, ℂ) ℍ)
  rw [volume_preimage_cayleyDisc hK.measurableSet] at h1
  refine lt_top_iff_ne_top.2 fun htop ↦ ?_
  rw [htop, ENNReal.mul_top (by simp [Real.pi_pos])] at h1
  exact h1.false

private lemma volume_univ_eq_top : riemannianVolume 𝓘(ℝ, ℂ) ℍ univ = ⊤ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun c ↦ ?_
  set y : ℝ := 1 + c / (2 * Real.pi) with hy
  have hy1 : 1 ≤ y := le_add_of_nonneg_right (by positivity)
  refine le_trans ?_ (measure_mono (subset_univ (Metric.ball UpperHalfPlane.I (Real.arcosh y))))
  rw [Monotonicity.riemannianVolume_upperHalfPlane_ball _ (Real.arcosh_nonneg hy1),
    Real.cosh_arcosh hy1, hy, add_sub_cancel_left, mul_div_cancel₀ _ Real.two_pi_pos.ne',
    ENNReal.ofReal_coe_nnreal]

/-! ### The length of the gradient -/

private lemma hasMFDerivAt_coe (z : ℍ) : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) UpperHalfPlane.coe z
    (ContinuousLinearMap.id ℝ ℂ) := by
  refine ⟨UpperHalfPlane.continuous_coe.continuousAt, ?_⟩
  refine (hasFDerivWithinAt_id _ _).congr_of_eventuallyEq ?_ ?_
  · filter_upwards [extChartAt_target_mem_nhdsWithin (I := 𝓘(ℝ, ℂ)) z] with w hw
    exact (extChartAt 𝓘(ℝ, ℂ) z).right_inv hw
  · exact (extChartAt 𝓘(ℝ, ℂ) z).right_inv (mem_extChartAt_target z)

private lemma coe_add_I_ne_zero (τ : ℍ) : (τ : ℂ) + Complex.I ≠ 0 := by
  intro h0
  have := congrArg Complex.im h0
  simp only [Complex.add_im, Complex.I_im, Complex.zero_im] at this
  have := τ.coe_im_pos
  linarith

private lemma contMDiffAt_abs_cayleyDisc {u : ℂ → ℝ} {n : ℕ∞} (hu : ContDiff ℝ n u) {τ : ℍ}
    (h : u (cayleyDisc τ) ≠ 0) :
    ContMDiffAt 𝓘(ℝ, ℂ) 𝓘(ℝ) n (fun σ ↦ |u (cayleyDisc σ)|) τ := by
  have h1 : ContDiffAt ℝ n (fun z ↦ u ((z - Complex.I) / (z + Complex.I))) τ := by
    refine hu.contDiffAt.comp _ ?_
    have : ContDiffAt ℂ n (fun z : ℂ ↦ (z - Complex.I) / (z + Complex.I)) τ :=
      (contDiffAt_id.sub contDiffAt_const).div (contDiffAt_id.add contDiffAt_const)
        (coe_add_I_ne_zero τ)
    exact this.restrict_scalars ℝ
  rw [cayleyDisc_eq] at h
  have e : (fun σ : ℍ ↦ |u (cayleyDisc σ)|) =
      (fun z ↦ |u ((z - Complex.I) / (z + Complex.I))|) ∘ UpperHalfPlane.coe :=
    funext fun σ ↦ by simp [cayleyDisc_eq]
  rw [e]
  exact (h1.abs h).contMDiffAt.comp τ
    (contMDiff_isOpenEmbedding UpperHalfPlane.isOpenEmbedding_coe τ)

/-- The length of the gradient in the Poincaré metric. -/
private lemma norm_mgradient_comp_coe {w : ℂ → ℝ} {z : ℍ} (hw : DifferentiableAt ℝ w z) :
    ‖mgradient 𝓘(ℝ, ℂ) (w ∘ UpperHalfPlane.coe) z‖ = z.im * ‖fderiv ℝ w z‖ := by
  set g := mgradient 𝓘(ℝ, ℂ) (w ∘ UpperHalfPlane.coe) z with hg
  have h1 : ∀ v : TangentSpace 𝓘(ℝ, ℂ) z, inner ℝ g v =
      fderiv ℝ w z (tangentSpaceCastModel 𝓘(ℝ, ℂ) z v) := by
    intro v
    rw [hg, inner_mgradient]
    have h2 := (hw.hasFDerivAt.hasMFDerivAt.comp z (hasMFDerivAt_coe z)).mfderiv
    rw [mvfderiv, h2]
    rfl
  set G : ℂ := tangentSpaceCastModel 𝓘(ℝ, ℂ) z g with hG
  have := z.im_pos
  have h3 : fderiv ℝ w z = innerSL ℝ ((z.im ^ 2)⁻¹ • G) := by
    ext v
    have := h1 ((tangentSpaceCastModel 𝓘(ℝ, ℂ) z).symm v)
    rw [UpperHalfPlane.inner_tangentSpace, ContinuousLinearEquiv.apply_symm_apply] at this
    rw [← this, innerSL_apply_apply, inner_smul_left]
    simp [div_eq_inv_mul, hG]
  rw [h3, innerSL_apply_norm, norm_smul, UpperHalfPlane.norm_tangentSpace, ← hG, norm_inv,
    Real.norm_of_nonneg (by positivity)]
  field_simp

private lemma norm_comp_smul_id (L : ℂ →L[ℝ] ℝ) (a : ℂ) :
    ‖L.comp (a • ContinuousLinearMap.id ℝ ℂ)‖ = ‖a‖ * ‖L‖ := by
  have key : ∀ (M : ℂ →L[ℝ] ℝ) (b : ℂ),
      ‖M.comp (b • ContinuousLinearMap.id ℝ ℂ)‖ ≤ ‖b‖ * ‖M‖ := by
    intro M b
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    refine (M.le_opNorm _).trans_eq ?_
    change ‖M‖ * ‖b • x‖ = ‖b‖ * ‖M‖ * ‖x‖
    rw [norm_smul]
    ring
  rcases eq_or_ne a 0 with rfl | ha
  · have e : L.comp ((0 : ℂ) • ContinuousLinearMap.id ℝ ℂ) = 0 := by
      ext x
      simp
    rw [e, norm_zero, norm_zero, zero_mul]
  refine le_antisymm (key L a) ?_
  have h := key (L.comp (a • ContinuousLinearMap.id ℝ ℂ)) a⁻¹
  have e : (L.comp (a • ContinuousLinearMap.id ℝ ℂ)).comp (a⁻¹ • ContinuousLinearMap.id ℝ ℂ) =
      L := by
    ext x
    simp [ha]
  rw [e, norm_inv, inv_mul_eq_div, le_div_iff₀ (norm_pos_iff.2 ha), mul_comm] at h
  exact h

/-- The length of the gradient of `|u|` transported to the upper half-plane. -/
private lemma norm_mgradient_abs_cayleyDisc {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) {τ : ℍ}
    (h : u (cayleyDisc τ) ≠ 0) :
    ‖mgradient 𝓘(ℝ, ℂ) (fun τ ↦ |u (cayleyDisc τ)|) τ‖ = hypGradNorm u (cayleyDisc τ) := by
  set C : ℂ → ℂ := fun z ↦ (z - Complex.I) / (z + Complex.I) with hC
  have hc : ∀ σ : ℍ, cayleyDisc σ = C σ := cayleyDisc_eq
  have hI := coe_add_I_ne_zero τ
  have hd : HasDerivAt C (2 * Complex.I / ((τ : ℂ) + Complex.I) ^ 2) τ := by
    refine (((hasDerivAt_id (τ : ℂ)).sub_const _).div
      ((hasDerivAt_id (τ : ℂ)).add_const _) hI).congr_deriv ?_
    simp only [id]
    ring
  have hfd : HasFDerivAt (𝕜 := ℝ) C
      ((2 * Complex.I / ((τ : ℂ) + Complex.I) ^ 2) • ContinuousLinearMap.id ℝ ℂ) τ := by
    refine (hd.hasFDerivAt.restrictScalars ℝ).congr_fderiv ?_
    ext
    simp [mul_comm]
  have hud : DifferentiableAt ℝ u (C τ) := hu.differentiable (by simp) _
  have hcomp := hud.hasFDerivAt.comp (τ : ℂ) hfd
  rw [hc] at h ⊢
  have hcont : ContinuousAt (u ∘ C) τ := hcomp.continuousAt
  have habs : DifferentiableAt ℝ (fun z ↦ |u (C z)|) τ ∧
      ‖fderiv ℝ (fun z ↦ |u (C z)|) τ‖ = ‖fderiv ℝ (u ∘ C) τ‖ := by
    rcases lt_or_gt_of_ne h with hneg | hpos
    · have e : (fun z ↦ |u (C z)|) =ᶠ[𝓝 (τ : ℂ)] fun z ↦ -(u ∘ C) z :=
        (hcont.eventually_lt_const hneg).mono fun z hz ↦ abs_of_neg hz
      exact ⟨e.differentiableAt_iff.2 hcomp.differentiableAt.neg, by
        rw [e.fderiv_eq, fderiv_fun_neg, norm_neg]⟩
    · have e : (fun z ↦ |u (C z)|) =ᶠ[𝓝 (τ : ℂ)] (u ∘ C) :=
        (hcont.eventually_const_lt hpos).mono fun z hz ↦ abs_of_pos hz
      exact ⟨e.differentiableAt_iff.2 hcomp.differentiableAt, by rw [e.fderiv_eq]⟩
  have e : (fun σ : ℍ ↦ |u (cayleyDisc σ)|) = (fun z ↦ |u (C z)|) ∘ UpperHalfPlane.coe :=
    funext fun σ ↦ by simp [hc]
  rw [e, norm_mgradient_comp_coe habs.1, habs.2, hcomp.fderiv, norm_comp_smul_id, hypGradNorm]
  have h1 : 1 - ‖C τ‖ ^ 2 = 4 * τ.im / ‖(τ : ℂ) + Complex.I‖ ^ 2 := by
    have h0 : ‖(τ : ℂ) + Complex.I‖ ^ 2 ≠ 0 := pow_ne_zero _ (norm_ne_zero_iff.2 hI)
    simp only [hC]
    rw [norm_div, div_pow, one_sub_div h0, ← UpperHalfPlane.coe_im]
    congr 1
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
      Complex.sub_re, Complex.sub_im, Complex.I_re, Complex.I_im]
    ring
  rw [h1, norm_div, norm_mul, norm_pow, Complex.norm_I, Complex.norm_two]
  ring

/-! ### Smooth boundary of superlevel sets -/

/-- A superlevel set `{x ∈ U | r < u(x)}` at a level without critical points has smooth boundary.
Copied from the private `hasSmoothBoundary_superlevel` of `Monotonicity.Geometry.Morse`
(Apache-2.0), for the upper half-plane. -/
private lemma hasSmoothBoundary_superlevel {u : ℍ → ℝ} {U : Set ℍ} (hUo : IsOpen U)
    (hs : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ u U) {r : ℝ} (hcpt : IsCompact {x ∈ U | r ≤ u x})
    (hr : ∀ x ∈ U, u x = r → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) u x ≠ 0) :
    IsOpen {x ∈ U | r < u x} ∧ IsCompact (closure {x ∈ U | r < u x}) ∧
      Monotonicity.HasSmoothBoundary 𝓘(ℝ, ℂ) {x ∈ U | r < u x} ∧
      frontier {x ∈ U | r < u x} ⊆ {x ∈ U | u x = r} := by
  have hA : IsOpen {x ∈ U | r < u x} := hs.continuousOn.isOpen_inter_preimage hUo isOpen_Ioi
  have hcl : closure {x ∈ U | r < u x} ⊆ {x ∈ U | r ≤ u x} :=
    closure_minimal (fun x hx ↦ ⟨hx.1, hx.2.le⟩) hcpt.isClosed
  have hfr : frontier {x ∈ U | r < u x} ⊆ {x ∈ U | u x = r} := by
    intro p hp
    rw [hA.frontier_eq] at hp
    have h := hcl hp.1
    exact ⟨h.1, le_antisymm (not_lt.1 fun h' ↦ hp.2 ⟨h.1, h'⟩) h.2⟩
  refine ⟨hA, hcpt.of_isClosed_subset isClosed_closure hcl, fun p hp ↦ ?_, hfr⟩
  obtain ⟨hpU, hpr⟩ := hfr hp
  refine ⟨U, hUo, hpU, fun x ↦ r - u x, contMDiffOn_const.sub hs, by simp [hpr], ?_, ?_⟩
  · intro h
    apply hr p hpU hpr
    have h1 : mgradient 𝓘(ℝ, ℂ) (fun x ↦ r - u x) p = 0 := mgradient_eq_zero_iff.2 h
    rw [mgradient_const_sub, neg_eq_zero] at h1
    exact mgradient_eq_zero_iff.1 h1
  · ext x
    exact ⟨fun h ↦ ⟨h.2, sub_neg.2 h.1.2⟩, fun h ↦ ⟨⟨h.1, sub_neg.1 h.2⟩, h.1⟩⟩

/-! ### The band inequality -/

section Band

variable {u : ℂ → ℝ}

/-- The isoperimetric inequality for a regular level set of `|u|`. -/
private lemma le_hypersurfaceMeasure_level (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsub : tsupport u ⊆ ball 0 1) {t s : ℝ} (ht : 0 < t) (hs : 0 < s)
    (hreg : ∀ w, |u w| = t → fderiv ℝ u w ≠ 0)
    (hmass : ENNReal.ofReal s < moebiusMeasure {w | t < |u w|}) :
    ENNReal.ofReal (4 * Real.pi * √(s * (1 + s))) ≤
      Monotonicity.hypersurfaceMeasure 𝓘(ℝ, ℂ) ℍ {τ | |u (cayleyDisc τ)| = t} := by
  set h : ℍ → ℝ := fun τ ↦ |u (cayleyDisc τ)| with hh
  set U : Set ℍ := {τ | u (cayleyDisc τ) ≠ 0}
  have hcont : Continuous fun τ ↦ u (cayleyDisc τ) := hu.continuous.comp continuous_cayleyDisc
  have hUo : IsOpen U := isOpen_ne_fun hcont continuous_const
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) ∞ h U := fun τ hτ ↦
    (contMDiffAt_abs_cayleyDisc hu hτ).contMDiffWithinAt
  have hset : {x ∈ U | t < h x} = cayleyDisc ⁻¹' {w | t < |u w|} := by
    ext τ
    refine ⟨fun hx ↦ hx.2, fun hx ↦ ⟨abs_pos.1 (ht.trans hx), hx⟩⟩
  have hcpt : IsCompact {x ∈ U | t ≤ h x} := by
    have e : {x ∈ U | t ≤ h x} = cayleyDisc ⁻¹' {w | t ≤ |u w|} := by
      ext τ
      exact ⟨fun hx ↦ hx.2, fun hx ↦ ⟨abs_pos.1 (ht.trans_le hx), hx⟩⟩
    have hK : {w | t ≤ |u w|} ⊆ tsupport u := fun w hw ↦
      subset_tsupport u (abs_pos.1 (ht.trans_le hw))
    rw [e]
    exact isCompact_preimage_cayleyDisc
      (hcs.of_isClosed_subset (isClosed_le continuous_const hu.continuous.abs) hK) (hK.trans hsub)
  have hcrit : ∀ x ∈ U, h x = t → mfderiv 𝓘(ℝ, ℂ) 𝓘(ℝ) h x ≠ 0 := by
    intro x hx hxt h0
    have h1 : mgradient 𝓘(ℝ, ℂ) h x = 0 := mgradient_eq_zero_iff.2 h0
    have h2 := norm_mgradient_abs_cayleyDisc hu (show u (cayleyDisc x) ≠ 0 from hx)
    rw [← hh, h1, norm_zero] at h2
    have h3 : 0 < 1 - ‖cayleyDisc x‖ ^ 2 :=
      one_sub_sq_norm_pos (UpperHalfPlane.norm_discCoordinate_lt_one _ _)
    have h4 : 0 < ‖fderiv ℝ u (cayleyDisc x)‖ := norm_pos_iff.2 (hreg _ hxt)
    rw [hypGradNorm] at h2
    exact (mul_pos (half_pos h3) h4).ne h2
  obtain ⟨hA, hAc, hAs, hAf⟩ := hasSmoothBoundary_superlevel hUo hsm hcpt hcrit
  have hvol : riemannianVolume 𝓘(ℝ, ℂ) ℍ {x ∈ U | t < h x} =
      ENNReal.ofReal (4 * Real.pi) * moebiusMeasure {w | t < |u w|} := by
    rw [hset, volume_preimage_cayleyDisc
      (measurableSet_lt measurable_const hu.continuous.abs.measurable)]
  have hfin : moebiusMeasure {w | t < |u w|} ≠ ⊤ := by
    intro htop
    have h1 : riemannianVolume 𝓘(ℝ, ℂ) ℍ {x ∈ U | t < h x} ≠ ⊤ :=
      ne_top_of_le_ne_top hcpt.measure_lt_top.ne (measure_mono fun x hx ↦ ⟨hx.1, hx.2.le⟩)
    rw [hvol, htop, ENNReal.mul_top (by simp [Real.pi_pos])] at h1
    exact h1 rfl
  set m := (moebiusMeasure {w | t < |u w|}).toReal
  have hsm' : s < m := (ENNReal.ofReal_lt_iff_lt_toReal hs.le hfin).1 hmass
  have hV : (Monotonicity.volumeMeasure 𝓘(ℝ, ℂ) ℍ {x ∈ U | t < h x}).toReal =
      4 * Real.pi * m := by
    rw [Monotonicity.volumeMeasure_eq_riemannianVolume, hvol, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity)]
  have hm0 : 0 < m := hs.trans hsm'
  have h1 := Monotonicity.isoperimetricInequality_upperHalfPlane_poincare.le_sq _ hA hAc hAs (by
    rw [hV]
    refine ⟨by positivity, ?_⟩
    rw [Monotonicity.volumeMeasure_eq_riemannianVolume, volume_univ_eq_top]
    exact ENNReal.ofReal_lt_top)
  rw [hV] at h1
  have h2 : ENNReal.ofReal (4 * Real.pi * √(s * (1 + s))) ^ 2 ≤
      Monotonicity.hypersurfaceMeasure 𝓘(ℝ, ℂ) ℍ (frontier {x ∈ U | t < h x}) ^ 2 := by
    refine le_trans ?_ h1
    rw [← ENNReal.ofReal_pow (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    have : s * (1 + s) ≤ m * (1 + m) := by gcongr
    nlinarith [mul_le_mul_of_nonneg_left this (sq_nonneg (4 * Real.pi))]
  refine ((ENNReal.pow_le_pow_left_iff two_ne_zero).1 h2).trans
    (measure_mono fun x hx ↦ (hAf hx).2)

/-- Almost every `t` is a regular value of `|u|`, by Sard's theorem applied to `u` and `-u`. -/
private lemma ae_regular_abs (hu : ContDiff ℝ ∞ u) :
    ∀ᵐ t : ℝ, ∀ w, |u w| = t → fderiv ℝ u w ≠ 0 := by
  have h1 := hu.ae_forall_surjective_fderiv volume (n := ∞) (WithTop.coe_le_coe.2 le_top)
  have h2 := hu.neg.ae_forall_surjective_fderiv volume (n := ∞) (WithTop.coe_le_coe.2 le_top)
  filter_upwards [h1, h2] with t h1 h2 w hw h0
  rcases le_total 0 (u w) with hpos | hneg
  · rw [abs_of_nonneg hpos] at hw
    obtain ⟨z, hz⟩ := h1 w hw 1
    simp [h0] at hz
  · rw [abs_of_nonpos hneg] at hw
    obtain ⟨z, hz⟩ := h2 w hw 1
    simp [h0] at hz

/-- The isoperimetric inequality integrated over the levels in `(t₂, t₁)`. -/
private lemma le_lintegral_level (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsub : tsupport u ⊆ ball 0 1) {t₁ t₂ s : ℝ} (ht₂ : 0 ≤ t₂) (hs : 0 < s)
    (hmass : ∀ t < t₁, 0 ≤ t → ENNReal.ofReal s < moebiusMeasure {w | t < |u w|}) :
    ENNReal.ofReal (4 * Real.pi * √(s * (1 + s))) * ENNReal.ofReal (t₁ - t₂) ≤
      ∫⁻ t : ℝ, ∫⁻ x in {τ | u (cayleyDisc τ) ≠ 0 ∧ 0 < hypGradNorm u (cayleyDisc τ)} ∩
          (fun τ ↦ |u (cayleyDisc τ)|) ⁻¹' {t},
        (cayleyDisc ⁻¹' {w | t₂ < |u w| ∧ |u w| < t₁}).indicator 1 x
          ∂Monotonicity.hypersurfaceMeasure 𝓘(ℝ, ℂ) ℍ := by
  have hcont : Continuous fun τ ↦ u (cayleyDisc τ) := hu.continuous.comp continuous_cayleyDisc
  rw [← Real.volume_Ioo, ← setLIntegral_const]
  refine le_trans ?_ (setLIntegral_le_lintegral (Ioo t₂ t₁) _)
  refine lintegral_mono_ae ?_
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [ae_regular_abs hu] with t ht htI
  have ht0 : 0 < t := ht₂.trans_lt htI.1
  have hset : {τ | u (cayleyDisc τ) ≠ 0 ∧ 0 < hypGradNorm u (cayleyDisc τ)} ∩
      (fun τ ↦ |u (cayleyDisc τ)|) ⁻¹' {t} = {τ | |u (cayleyDisc τ)| = t} := by
    ext τ
    refine ⟨fun hτ ↦ hτ.2, fun hτ ↦ ⟨⟨abs_pos.1 (ht0.trans_eq (Eq.symm hτ)), ?_⟩, hτ⟩⟩
    have h3 : 0 < 1 - ‖cayleyDisc τ‖ ^ 2 :=
      one_sub_sq_norm_pos (UpperHalfPlane.norm_discCoordinate_lt_one _ _)
    exact mul_pos (half_pos h3) (norm_pos_iff.2 (ht _ hτ))
  rw [hset]
  refine (le_hypersurfaceMeasure_level hu hcs hsub ht0 hs ht (hmass t htI.2 ht0.le)).trans_eq ?_
  rw [← setLIntegral_one]
  refine setLIntegral_congr_fun
    (isClosed_eq hcont.abs continuous_const).measurableSet fun τ hτ ↦ ?_
  have : τ ∈ cayleyDisc ⁻¹' {w | t₂ < |u w| ∧ |u w| < t₁} := by
    change t₂ < |u (cayleyDisc τ)| ∧ |u (cayleyDisc τ)| < t₁
    rwa [show |u (cayleyDisc τ)| = t from hτ]
  rw [indicator_of_mem this, Pi.one_apply]

/-- The band inequality on the disc: coarea and the isoperimetric inequality. -/
private lemma le_lintegral_band (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsub : tsupport u ⊆ ball 0 1) {t₁ t₂ s : ℝ} (ht₂ : 0 ≤ t₂) (hs : 0 < s)
    (hF : Continuous (hypGradNorm u))
    (hmass : ∀ t < t₁, 0 ≤ t → ENNReal.ofReal s < moebiusMeasure {w | t < |u w|}) :
    ENNReal.ofReal (√(s * (1 + s)) * (t₁ - t₂)) ≤
      ∫⁻ w in {w | t₂ < |u w| ∧ |u w| < t₁}, ENNReal.ofReal (hypGradNorm u w)
        ∂moebiusMeasure := by
  set h : ℍ → ℝ := fun τ ↦ |u (cayleyDisc τ)|
  set S : Set ℂ := {w | t₂ < |u w| ∧ |u w| < t₁}
  have hSm : MeasurableSet S :=
    (measurableSet_lt measurable_const hu.continuous.abs.measurable).inter
      (measurableSet_lt hu.continuous.abs.measurable measurable_const)
  have hcont : Continuous fun τ ↦ u (cayleyDisc τ) := hu.continuous.comp continuous_cayleyDisc
  have hgrad : ∀ τ, u (cayleyDisc τ) ≠ 0 →
      ‖mgradient 𝓘(ℝ, ℂ) h τ‖ = hypGradNorm u (cayleyDisc τ) :=
    fun τ hτ ↦ norm_mgradient_abs_cayleyDisc hu hτ
  set U : Set ℍ := {τ | u (cayleyDisc τ) ≠ 0 ∧ 0 < hypGradNorm u (cayleyDisc τ)}
  have hUo : IsOpen U := (isOpen_ne_fun hcont continuous_const).inter
    (isOpen_lt continuous_const (hF.comp continuous_cayleyDisc))
  have hsm : ContMDiffOn 𝓘(ℝ, ℂ) 𝓘(ℝ) 1 h U := fun τ hτ ↦
    (contMDiffAt_abs_cayleyDisc (hu.of_le (by exact_mod_cast le_top)) hτ.1).contMDiffWithinAt
  have hcrit : ∀ τ ∈ U, mgradient 𝓘(ℝ, ℂ) h τ ≠ 0 := by
    intro τ hτ h0
    have h1 := hgrad τ hτ.1
    rw [h0, norm_zero] at h1
    exact hτ.2.ne h1
  set f : ℍ → ℝ≥0∞ := (cayleyDisc ⁻¹' S).indicator 1 with hf
  have hfm : Measurable f :=
    measurable_one.indicator (continuous_cayleyDisc.measurable hSm)
  have hco := Monotonicity.lintegral_mul_enorm_mgradient_eq hUo hsm hcrit hfm
  have hlow : ENNReal.ofReal (4 * Real.pi * √(s * (1 + s))) * ENNReal.ofReal (t₁ - t₂) ≤
      ∫⁻ t : ℝ, ∫⁻ x in U ∩ h ⁻¹' {t}, f x
        ∂Monotonicity.hypersurfaceMeasure 𝓘(ℝ, ℂ) ℍ :=
    le_lintegral_level hu hcs hsub ht₂ hs hmass
  have hup : ∫⁻ x in U, f x * ‖mgradient 𝓘(ℝ, ℂ) h x‖ₑ ∂riemannianVolume 𝓘(ℝ, ℂ) ℍ ≤
      ENNReal.ofReal (4 * Real.pi) *
        ∫⁻ w in S, ENNReal.ofReal (hypGradNorm u w) ∂moebiusMeasure := by
    rw [← setLIntegral_preimage_cayleyDisc hSm hF.measurable.ennreal_ofReal,
      ← lintegral_indicator (continuous_cayleyDisc.measurable hSm)]
    refine (setLIntegral_le_lintegral _ _).trans (lintegral_mono fun τ ↦ ?_)
    by_cases hτ : τ ∈ cayleyDisc ⁻¹' S
    · rw [hf, indicator_of_mem hτ, indicator_of_mem hτ, Pi.one_apply, one_mul, ← ofReal_norm,
        hgrad τ (abs_pos.1 (ht₂.trans_lt hτ.1))]
    · rw [hf, indicator_of_notMem hτ, zero_mul]
      exact zero_le
  have key := hlow.trans (hco.symm.le.trans hup)
  have e : ENNReal.ofReal (4 * Real.pi * √(s * (1 + s))) * ENNReal.ofReal (t₁ - t₂) =
      ENNReal.ofReal (4 * Real.pi) * ENNReal.ofReal (√(s * (1 + s)) * (t₁ - t₂)) := by
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity), mul_assoc]
  rw [e] at key
  exact (ENNReal.mul_le_mul_iff_right (by simp [Real.pi_pos]) ENNReal.ofReal_ne_top).1 key

end Band

private lemma sq_lintegral_le {X : Type*} [MeasurableSpace X] (μ : Measure X) {g : X → ℝ≥0∞}
    (hg : AEMeasurable g μ) : (∫⁻ x, g x ∂μ) ^ 2 ≤ (∫⁻ x, g x ^ 2 ∂μ) * μ univ := by
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
    (f := g) (g := fun _ ↦ 1) hg aemeasurable_const
  simp only [Pi.mul_apply, mul_one, ENNReal.rpow_two, one_pow, lintegral_const, one_mul] at h
  refine (pow_le_pow_left h 2).trans_eq ?_
  have e : ∀ a : ℝ≥0∞, (a ^ (1 / 2 : ℝ)) ^ 2 = a := fun a ↦ by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  rw [mul_pow, e, e]

/-! ### The rearrangement of `|u|` -/

private lemma exists_hypGradNorm_le {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsub : tsupport u ⊆ ball 0 1) :
    ∃ Λ, 0 ≤ Λ ∧ (∀ w, 0 ≤ hypGradNorm u w) ∧ ∀ w, hypGradNorm u w ≤ Λ := by
  obtain ⟨Λ, hΛ⟩ := (hcs.fderiv ℝ).exists_bound_of_continuous (hu.continuous_fderiv (by simp))
  have hΛ0 : 0 ≤ Λ := (norm_nonneg _).trans (hΛ 0)
  have key : ∀ w, 0 ≤ hypGradNorm u w ∧ hypGradNorm u w ≤ Λ := by
    intro w
    by_cases hw : fderiv ℝ u w = 0
    · simp [hypGradNorm, hw, hΛ0]
    have hw1 : ‖w‖ < 1 := mem_ball_zero_iff.1 (hsub (support_fderiv_subset ℝ hw))
    have h1 : 0 ≤ 1 - ‖w‖ ^ 2 := (sub_pos.2 (pow_lt_one₀ (norm_nonneg _) hw1 two_ne_zero)).le
    have h2 : (1 - ‖w‖ ^ 2) / 2 ≤ 1 := by nlinarith [sq_nonneg ‖w‖]
    refine ⟨mul_nonneg (div_nonneg h1 zero_le_two) (norm_nonneg _), ?_⟩
    exact (mul_le_of_le_one_left (norm_nonneg _) h2).trans (hΛ w)
  exact ⟨Λ, hΛ0, fun w ↦ (key w).1, fun w ↦ (key w).2⟩

/-- The decreasing rearrangement of `|u|` in the hyperbolic plane. -/
private def hypRearr (u : ℂ → ℝ) : ℝ → ℝ := decRearr moebiusMeasure fun w ↦ |u w|

/-- The Dirichlet integral of `u` over the superlevel set `{|u| > v σ}`. -/
private def levelEnergy (u : ℂ → ℝ) (σ : ℝ) : ℝ≥0∞ :=
  ∫⁻ w in {w | hypRearr u σ < |u w|}, ENNReal.ofReal (hypGradNorm u w ^ 2) ∂moebiusMeasure

section Level

variable {u : ℂ → ℝ}

private lemma continuous_hypGradNorm (hu : ContDiff ℝ ∞ u) : Continuous (hypGradNorm u) := by
  have hfd : Continuous (fderiv ℝ u) := hu.continuous_fderiv (by simp)
  unfold hypGradNorm
  fun_prop

private lemma exists_abs_le (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) :
    ∃ C, ∀ w, |u w| ≤ C :=
  hcs.exists_bound_of_continuous hu.continuous

private lemma moebiusMeasure_pos_abs_ne_top (hcs : HasCompactSupport u)
    (hsub : tsupport u ⊆ ball 0 1) : moebiusMeasure {w | 0 < |u w|} ≠ ⊤ :=
  ne_top_of_le_ne_top (moebiusMeasure_lt_top_of_isCompact hcs hsub).ne
    (measure_mono fun _ hw ↦ subset_tsupport u (abs_pos.1 hw))

private lemma antitone_hypRearr (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u) :
    Antitone (hypRearr u) := by
  obtain ⟨C, hC⟩ := exists_abs_le hu hcs
  exact antitone_decRearr hC

private lemma lintegral_hypGradNorm_sq_ne_top (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsub : tsupport u ⊆ ball 0 1) :
    ∫⁻ w, ENNReal.ofReal (hypGradNorm u w ^ 2) ∂moebiusMeasure ≠ ⊤ := by
  obtain ⟨Λ, _, hF0, hFΛ⟩ := exists_hypGradNorm_le hu hcs hsub
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.ofReal_ne_top (r := Λ ^ 2))
    (moebiusMeasure_lt_top_of_isCompact hcs hsub).ne) ?_
  rw [← lintegral_indicator_const (isClosed_tsupport u).measurableSet]
  refine lintegral_mono fun w ↦ ?_
  by_cases hw : w ∈ tsupport u
  · rw [indicator_of_mem hw]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hF0 w) (hFΛ w) 2)
  · have : fderiv ℝ u w = 0 :=
      image_eq_zero_of_notMem_tsupport fun h ↦ hw (tsupport_fderiv_subset ℝ h)
    simp [hypGradNorm, this]

/-- The band inequality for the rearrangement, with the Dirichlet integral over the band. -/
private lemma ofReal_mul_sq_sub_le (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsub : tsupport u ⊆ ball 0 1) {x y : ℝ} (hx : 0 < x) (h : hypRearr u y < hypRearr u x) :
    ENNReal.ofReal (x * (1 + x) * (hypRearr u x - hypRearr u y) ^ 2) ≤
      (∫⁻ w in {w | hypRearr u y < |u w| ∧ |u w| < hypRearr u x},
        ENNReal.ofReal (hypGradNorm u w ^ 2) ∂moebiusMeasure) * ENNReal.ofReal (y - x) := by
  set v := hypRearr u
  set F := hypGradNorm u
  set S := {w | v y < |u w| ∧ |u w| < v x}
  obtain ⟨C, hC⟩ := exists_abs_le hu hcs
  obtain ⟨_, _, hF0, _⟩ := exists_hypGradNorm_le hu hcs hsub
  have hF : Continuous F := continuous_hypGradNorm hu
  have h1 := le_lintegral_band hu hcs hsub (t₁ := v x) (t₂ := v y) (decRearr_nonneg y) hx hF
    fun t ht ht0 ↦ (lt_decRearr_iff hC ht0).1 ht
  have hvol : moebiusMeasure S ≤ ENNReal.ofReal (y - x) :=
    measure_band_decRearr_le hC hu.continuous.abs.measurable
      (moebiusMeasure_pos_abs_ne_top hcs hsub) hx h
  have h5 := sq_lintegral_le (moebiusMeasure.restrict S)
    (g := fun w ↦ ENNReal.ofReal (F w)) hF.measurable.ennreal_ofReal.aemeasurable
  rw [Measure.restrict_apply_univ] at h5
  have h6 : ∫⁻ w in S, ENNReal.ofReal (F w) ^ 2 ∂moebiusMeasure =
      ∫⁻ w in S, ENNReal.ofReal (F w ^ 2) ∂moebiusMeasure :=
    lintegral_congr fun w ↦ (ENNReal.ofReal_pow (hF0 w) 2).symm
  rw [h6] at h5
  refine le_trans (le_of_eq ?_) ((pow_le_pow_left h1 2).trans
    (h5.trans (mul_le_mul_right hvol _)))
  rw [← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.2 h.le)), mul_pow,
    Real.sq_sqrt (by positivity)]

/-- The band inequality with the increment of `levelEnergy`. -/
private lemma mul_sq_sub_le_levelEnergy (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsub : tsupport u ⊆ ball 0 1) {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    x * (1 + x) * (hypRearr u x - hypRearr u y) ^ 2 ≤
      ((levelEnergy u y).toReal - (levelEnergy u x).toReal) * (y - x) := by
  set v := hypRearr u with hv
  set D := levelEnergy u with hD
  have hanti : Antitone v := antitone_hypRearr hu hcs
  have hDfin : ∀ σ, D σ ≠ ⊤ := fun σ ↦
    ne_top_of_le_ne_top (lintegral_hypGradNorm_sq_ne_top hu hcs hsub)
      (setLIntegral_le_lintegral _ _)
  have hDmono : Monotone D := fun a b hab ↦
    lintegral_mono_set fun w hw ↦ (hanti hab).trans_lt hw
  rcases (hanti hxy.le).eq_or_lt with h | h
  · rw [h, sub_self, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg
      (sub_nonneg.2 (ENNReal.toReal_mono (hDfin y) (hDmono hxy.le))) (sub_nonneg.2 hxy.le)
  have h1 := ofReal_mul_sq_sub_le hu hcs hsub hx h
  rw [← hv] at h1
  set S := {w | v y < |u w| ∧ |u w| < v x}
  have h2 : (∫⁻ w in S, ENNReal.ofReal (hypGradNorm u w ^ 2) ∂moebiusMeasure) + D x ≤ D y := by
    simp only [hD, levelEnergy, ← hv]
    rw [← lintegral_union (measurableSet_lt measurable_const hu.continuous.abs.measurable)]
    · exact lintegral_mono_set (union_subset (fun w hw ↦ hw.1) fun w hw ↦ h.trans hw)
    · exact Set.disjoint_left.2 fun w hw hw' ↦ (hw.2.trans hw').false
  have h3 := ENNReal.le_sub_of_add_le_right (hDfin x) h2
  have h4 := h1.trans (mul_le_mul_left h3 _)
  have h5 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.sub_ne_top (hDfin y)) ENNReal.ofReal_ne_top) h4
  rwa [ENNReal.toReal_mul, ENNReal.toReal_sub_of_le (hDmono hxy.le) (hDfin y),
    ENNReal.toReal_ofReal (sub_pos.2 hxy).le,
    ENNReal.toReal_ofReal (mul_nonneg (by positivity) (sq_nonneg _))] at h5

/-- The band inequality when `|∇_H u| ≤ Λ`. -/
private lemma sqrt_mul_sub_le (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsub : tsupport u ⊆ ball 0 1) {Λ : ℝ} (hΛ0 : 0 ≤ Λ) (hFΛ : ∀ w, hypGradNorm u w ≤ Λ)
    {x y : ℝ} (hx : 0 < x) (hxy : x < y) :
    √(x * (1 + x)) * (hypRearr u x - hypRearr u y) ≤ Λ * (y - x) := by
  set v := hypRearr u with hv
  have hanti : Antitone v := antitone_hypRearr hu hcs
  obtain ⟨_, _, hF0, _⟩ := exists_hypGradNorm_le hu hcs hsub
  have hyx : 0 ≤ y - x := (sub_pos.2 hxy).le
  rcases (hanti hxy.le).eq_or_lt with h | h
  · rw [h, sub_self, mul_zero]
    exact mul_nonneg hΛ0 hyx
  have h1 := ofReal_mul_sq_sub_le hu hcs hsub hx h
  rw [← hv] at h1
  set S := {w | v y < |u w| ∧ |u w| < v x}
  have hvol : moebiusMeasure S ≤ ENNReal.ofReal (y - x) := by
    obtain ⟨C, hC⟩ := exists_abs_le hu hcs
    exact measure_band_decRearr_le hC hu.continuous.abs.measurable
      (moebiusMeasure_pos_abs_ne_top hcs hsub) hx h
  have h2 : ∫⁻ w in S, ENNReal.ofReal (hypGradNorm u w ^ 2) ∂moebiusMeasure ≤
      ENNReal.ofReal (Λ ^ 2) * ENNReal.ofReal (y - x) := by
    refine le_trans ?_ (mul_le_mul_right hvol _)
    rw [← setLIntegral_const]
    exact lintegral_mono fun w ↦
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hF0 w) (hFΛ w) 2)
  have h3 := h1.trans (mul_le_mul_left h2 _)
  rw [← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (mul_nonneg (sq_nonneg _) hyx),
    ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg (sq_nonneg _) hyx) hyx)] at h3
  refine (pow_le_pow_iff_left₀ (mul_nonneg (Real.sqrt_nonneg _) (sub_nonneg.2 h.le))
    (mul_nonneg hΛ0 hyx) two_ne_zero).1 ?_
  rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)]
  exact h3.trans_eq (by ring)

/-- The rearrangement is Lipschitz away from `0`. -/
private lemma exists_lipschitzOnWith_hypRearr (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsub : tsupport u ⊆ ball 0 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ K : ℝ≥0, LipschitzOnWith K (hypRearr u) (Ici ε) := by
  set v := hypRearr u with hv
  obtain ⟨Λ, hΛ0, _, hFΛ⟩ := exists_hypGradNorm_le hu hcs hsub
  have hsε : 0 < √ε := Real.sqrt_pos.2 hε
  refine ⟨(Λ / √ε).toNNReal, LipschitzOnWith.of_dist_le_mul fun x hx y hy ↦ ?_⟩
  rw [Real.coe_toNNReal _ (div_nonneg hΛ0 hsε.le), Real.dist_eq, Real.dist_eq]
  wlog hxy : x ≤ y generalizing x y
  · rw [abs_sub_comm (v x), abs_sub_comm x]
    exact this y hy x hx (le_of_not_ge hxy)
  rcases hxy.eq_or_lt with rfl | hlt
  · simp
  have hx0 : 0 < x := hε.trans_le hx
  have h1 : √ε ≤ √(x * (1 + x)) := by
    refine Real.sqrt_le_sqrt ((mem_Ici.1 hx).trans ?_)
    nlinarith
  have h2 := sqrt_mul_sub_le hu hcs hsub hΛ0 hFΛ hx0 hlt
  rw [← hv] at h2
  have h3 : 0 ≤ v x - v y := sub_nonneg.2 (antitone_hypRearr hu hcs hlt.le)
  rw [abs_of_nonneg h3, abs_sub_comm, abs_of_nonneg (sub_pos.2 hlt).le, div_mul_eq_mul_div,
    le_div_iff₀ hsε, mul_comm]
  exact (mul_le_mul_of_nonneg_right h1 h3).trans h2

/-- The inequality for the weighted Dirichlet integral of the rearrangement. -/
private lemma lintegral_deriv_hypRearr_sq_le (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsub : tsupport u ⊆ ball 0 1) :
    ∫⁻ σ in Ioi 0, ENNReal.ofReal (σ * (1 + σ) * deriv (hypRearr u) σ ^ 2) ≤
      ∫⁻ w, ENNReal.ofReal (hypGradNorm u w ^ 2) ∂moebiusMeasure := by
  set D := levelEnergy u
  have hDfin : ∀ σ, D σ ≠ ⊤ := fun σ ↦
    ne_top_of_le_ne_top (lintegral_hypGradNorm_sq_ne_top hu hcs hsub)
      (setLIntegral_le_lintegral _ _)
  have hDr : Monotone fun σ ↦ (D σ).toReal := fun a b hab ↦
    ENNReal.toReal_mono (hDfin b)
      (lintegral_mono_set fun w hw ↦ (antitone_hypRearr hu hcs hab).trans_lt hw)
  set I : ℕ → Set ℝ := fun n ↦ Icc (1 / ((n : ℝ) + 1)) ((n : ℝ) + 1)
  have hImono : Monotone I := by
    intro m n hmn
    refine Icc_subset_Icc ?_ (by gcongr)
    gcongr
  have hU : Ioi (0 : ℝ) = ⋃ n, I n := by
    ext σ
    simp only [mem_Ioi, mem_iUnion]
    constructor
    · intro hσ
      obtain ⟨n, hn⟩ := exists_nat_ge (max σ σ⁻¹)
      refine ⟨n, ?_, ?_⟩
      · rw [one_div]
        exact inv_le_of_inv_le₀ hσ (((le_max_right _ _).trans hn).trans (by linarith))
      · exact ((le_max_left _ _).trans hn).trans (by linarith)
    · rintro ⟨n, hn⟩
      exact lt_of_lt_of_le (by positivity) hn.1
  rw [hU, setLIntegral_iUnion_of_directed _ hImono.directed_le]
  refine iSup_le fun n ↦ ?_
  have hpos : ∀ x ∈ I n, 0 < x := fun x hx ↦ lt_of_lt_of_le (by positivity) hx.1
  have hle : 1 / ((n : ℝ) + 1) ≤ (n : ℝ) + 1 := by
    have : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [n.cast_nonneg (α := ℝ)]
    exact ((div_le_one (by positivity)).2 this).trans this
  refine (lintegral_mul_deriv_sq_le hle (p := fun σ ↦ σ * (1 + σ))
    (D := fun σ ↦ (D σ).toReal) (fun x hx ↦ ?_) ((antitone_hypRearr hu hcs).antitoneOn _)
    (hDr.monotoneOn _)
    fun x hx y _ hxy ↦ mul_sq_sub_le_levelEnergy hu hcs hsub (hpos x hx) hxy).trans ?_
  · have := hpos x hx
    positivity
  · refine (ENNReal.ofReal_le_ofReal (sub_le_self _ ENNReal.toReal_nonneg)).trans ?_
    rw [ENNReal.ofReal_toReal (hDfin _)]
    exact setLIntegral_le_lintegral _ _

end Level

/-- **The decreasing rearrangement in the hyperbolic plane**: a smooth function `u` with compact
support in the disc has a nonincreasing `v` on `(0, ∞)`, bounded, with bounded support and Lipschitz
away from `0`, such that `∫ σ(1+σ) v'² dσ ≤ ∫ |∇_H u|² dμ` and `∫ v^k dσ = ∫ |u|^k dμ` for every
`k > 0`. -/
theorem exists_hypRearrangement {u : ℂ → ℝ} (hu : ContDiff ℝ ∞ u) (hcs : HasCompactSupport u)
    (hsub : tsupport u ⊆ ball 0 1) :
    ∃ (v : ℝ → ℝ) (M C : ℝ), AntitoneOn v (Ioi 0) ∧ (∀ σ > 0, 0 ≤ v σ) ∧ (∀ σ > 0, v σ ≤ C) ∧
      (∀ σ ≥ M, v σ = 0) ∧ (∀ ε > 0, ∃ K : ℝ≥0, LipschitzOnWith K v (Ici ε)) ∧
      (∫⁻ σ in Ioi 0, ENNReal.ofReal (σ * (1 + σ) * deriv v σ ^ 2)) ≤
        ∫⁻ w, ENNReal.ofReal (hypGradNorm u w ^ 2) ∂moebiusMeasure ∧
      ∀ k : ℝ, 0 < k → ∫⁻ σ in Ioi 0, ENNReal.ofReal (v σ ^ k) =
        ∫⁻ w, ENNReal.ofReal (|u w| ^ k) ∂moebiusMeasure := by
  obtain ⟨C, hC⟩ := exists_abs_le hu hcs
  have hfin := moebiusMeasure_pos_abs_ne_top hcs hsub
  refine ⟨hypRearr u, (moebiusMeasure {w | 0 < |u w|}).toReal, max C 0,
    (antitone_hypRearr hu hcs).antitoneOn _, fun σ _ ↦ decRearr_nonneg σ,
    fun σ _ ↦ decRearr_le hC σ, fun σ hσ ↦ ?_,
    fun ε hε ↦ exists_lipschitzOnWith_hypRearr hu hcs hsub hε,
    lintegral_deriv_hypRearr_sq_le hu hcs hsub,
    fun k hk ↦ lintegral_decRearr_rpow hC hu.continuous.abs.measurable (fun w ↦ abs_nonneg _)
      hfin hk⟩
  exact decRearr_eq_zero ((ENNReal.le_ofReal_iff_toReal_le hfin
    (ENNReal.toReal_nonneg.trans hσ)).2 hσ)

end ContractiveBergman
