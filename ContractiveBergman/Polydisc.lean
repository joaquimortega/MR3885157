/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Inclusion
public import ContractiveBergman.MultiCoeff
public import ContractiveBergman.Sphere
public import ContractiveBergman.Tensor
public import ContractiveBergman.Polydisc.Basic
public import ContractiveBergman.Polydisc.Lp

/-!
# Bergman spaces of the infinite polydisc

The polynomial estimates are in `ContractiveBergman.Polydisc.Basic`; this file has the functions of
`A^p_α(𝔻^ι)` and their power series, and Lemmas 8 and 9.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {ι : Type*} {α β p q : ℝ} {F G : (ι → ℂ) → ℂ} {a b : (ι →₀ ℕ) → ℂ}

/-- Dilations of polynomials. -/
theorem exists_dilate_polyFun (r : ι → ℝ) (P : MvPolynomial ι ℂ) :
    ∃ Q : MvPolynomial ι ℂ, dilate r (polyFun P) = polyFun Q ∧
      ∀ κ, Q.coeff κ = P.coeff κ * κ.prod fun i k ↦ (r i : ℂ) ^ k := 
  ⟨dilateLin r P, (polyFun_dilateLin r P).symm, coeff_dilateLin r P⟩

/-- The norm (17) of a polynomial. -/
theorem polyNorm_two_sq_polyFun (hα : 1 ≤ α) (P : MvPolynomial ι ℂ) :
    polyNorm α 2 (polyFun P) ^ 2 =
      ∑ κ ∈ P.support, ‖P.coeff κ‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff α κ) :=
  polyNorm_two_sq_eq_sum hα P

/-- The coefficients of a polynomial are bounded by its norm. -/
theorem exists_enorm_coeff_le (hα : 1 ≤ α) (hp : 0 < p) (κ : ι →₀ ℕ) :
    ∃ C : ℝ≥0, ∀ P : MvPolynomial ι ℂ, ‖P.coeff κ‖ₑ ≤ C * polyNorm α p (polyFun P) := 
  ⟨(√(multiCoeff (twoExp α p) κ)).toNNReal, fun P ↦ enorm_coeff_le_sqrt hα hp κ P⟩

/-- The norm of a polynomial is finite. -/
theorem polyNorm_polyFun_lt_top (α p : ℝ) (P : MvPolynomial ι ℂ) :
    polyNorm α p (polyFun P) < ∞ := (polyNorm_polyFun_ne_top α p P).lt_top

/-- Dilations with factors in `[0, 1]` are contractions of `A^p_α(𝔻^ι)`. -/
theorem polyNorm_dilate_le (hα : 1 ≤ α) (hp : 0 < p) {r : ι → ℝ} (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1)
    (P : MvPolynomial ι ℂ) : polyNorm α p (dilate r (polyFun P)) ≤ polyNorm α p (polyFun P) :=
  polyNorm_dilate_polyFun_le hα hp hr P

/-- The inclusions of Section 2 on the polydisc. -/
theorem polyNorm_le_polyNorm (hp : 0 < p) (hpq : p ≤ q) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (h : q / β ≤ p / α) (P : MvPolynomial ι ℂ) :
    polyNorm β q (polyFun P) ≤ polyNorm α p (polyFun P) := polyNorm_polyFun_mono hp hpq hα hβ h P

/-- `H^p` is the limit of `A^p_α` when `α → 1⁺`, on the polynomials. -/
theorem tendsto_polyNorm_one (hp : 0 < p) (P : MvPolynomial ι ℂ) :
    Tendsto (fun α ↦ polyNorm α p (polyFun P)) (𝓝[>] 1) (𝓝 (polyNorm 1 p (polyFun P))) := by
  have hcirc : IsProbabilityMeasure circleMeasure := by
    have e : bergmanMeasure 1 = circleMeasure := ite_eq_left le_rfl
    exact e ▸ isProbabilityMeasure_bergmanMeasure 1
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  set ν : Measure (ℝ × ℂ) := (volume.restrict (Icc (0 : ℝ) 1)).prod circleMeasure with hν
  set Ω : Measure (ι → ℝ × ℂ) := Measure.infinitePi fun _ ↦ ν with hΩ
  set φ : ℝ → (ι → ℝ × ℂ) → ι → ℂ :=
    fun α y i ↦ (√(1 - (y i).1 ^ (1 / (α - 1))) : ℂ) * (y i).2 with hφ
  have hφm : ∀ α, Measurable (φ α) := fun α ↦ by
    refine Measurable.of_eval fun i ↦ ?_
    simp only [hφ]
    fun_prop
  have hψm : Measurable fun (y : ι → ℝ × ℂ) i ↦ (y i).2 := by fun_prop
  have hmapα : ∀ α : ℝ, 1 < α → polyMeasure ι α = Ω.map (φ α) := by
    intro α hα
    have hm : Measurable fun y : ℝ × ℂ ↦ (√(1 - y.1 ^ (1 / (α - 1))) : ℂ) * y.2 := by fun_prop
    rw [polyMeasure, bergmanMeasure_eq_map hα, hΩ, hφ,
      Measure.infinitePi_map_pi (μ := fun _ : ι ↦ ν) fun _ ↦ hm]
  have hmap1 : polyMeasure ι 1 = Ω.map fun y i ↦ (y i).2 := by
    have e : bergmanMeasure 1 = ν.map Prod.snd := by
      have e1 : bergmanMeasure 1 = circleMeasure := ite_eq_left le_rfl
      rw [e1, hν, Measure.map_snd_prod]
      simp
    rw [polyMeasure, e, hΩ,
      Measure.infinitePi_map_pi (μ := fun _ : ι ↦ ν) fun _ ↦ measurable_snd]
  have hp' : ENNReal.ofReal p ≠ 0 := by simpa using hp
  have hF : Measurable fun z : ι → ℂ ↦ ‖polyFun P z‖ₑ ^ p :=
    (measurable_polyFun P).eNorm.pow_const p
  have hnorm : ∀ (α : ℝ) (f : (ι → ℝ × ℂ) → ι → ℂ), Measurable f → polyMeasure ι α = Ω.map f →
      polyNorm α p (polyFun P) = (∫⁻ y, ‖polyFun P (f y)‖ₑ ^ p ∂Ω) ^ (1 / p) := by
    intro α f hf e
    rw [polyNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp' ENNReal.ofReal_ne_top
      (measurable_polyFun P).aestronglyMeasurable, ENNReal.toReal_ofReal hp.le, e,
      lintegral_map hF hf]
  rw [hnorm 1 _ hψm hmap1]
  have key : Tendsto (fun α ↦ ∫⁻ y, ‖polyFun P (φ α y)‖ₑ ^ p ∂Ω) (𝓝[>] 1)
      (𝓝 (∫⁻ y, ‖polyFun P (fun i ↦ (y i).2)‖ₑ ^ p ∂Ω)) := by
    have hae : ∀ᵐ y ∂Ω, ∀ i ∈ P.vars, (y i).1 ∈ Ioo (0 : ℝ) 1 ∧ ‖(y i).2‖ ≤ 1 := by
      rw [eventually_all_finset]
      intro i _
      have h := measurePreserving_eval_infinitePi (fun _ : ι ↦ ν) i
      refine h.quasiMeasurePreserving.ae (p := fun y ↦ y.1 ∈ Ioo (0 : ℝ) 1 ∧ ‖y.2‖ ≤ 1) ?_
      have h1 : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), x ∈ Ioo (0 : ℝ) 1 := by
        rw [← Measure.restrict_congr_set Ioo_ae_eq_Icc]
        exact ae_restrict_mem measurableSet_Ioo
      have h2 : ∀ᵐ w ∂circleMeasure, ‖w‖ ≤ 1 := by
        have e : bergmanMeasure 1 = circleMeasure := ite_eq_left le_rfl
        exact e ▸ ae_norm_le_one_bergmanMeasure 1
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
        Measure.quasiMeasurePreserving_snd.ae h2] with y hy1 hy2
      exact ⟨hy1, hy2⟩
    refine tendsto_lintegral_filter_of_dominated_convergence
      (fun _ ↦ (∑ κ ∈ P.support, ‖P.coeff κ‖ₑ) ^ p)
      (Eventually.of_forall fun α ↦ hF.comp (hφm α)) (Eventually.of_forall fun α ↦ ?_) ?_ ?_
    · filter_upwards [hae] with y hy
      refine ENNReal.rpow_le_rpow ?_ hp.le
      refine enorm_polyFun_le_sum P fun i hi ↦ ?_
      have h3 : √(1 - (y i).1 ^ (1 / (α - 1))) ≤ 1 := by
        refine Real.sqrt_le_one.2 ?_
        have := Real.rpow_nonneg (hy i hi).1.1.le (1 / (α - 1))
        linarith
      simp only [hφ]
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
      nlinarith [(hy i hi).2, norm_nonneg (y i).2,
        Real.sqrt_nonneg (1 - (y i).1 ^ (1 / (α - 1)))]
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.rpow_ne_top_of_nonneg hp.le
        (ENNReal.sum_ne_top.2 fun _ _ ↦ eNorm_ne_top)
    · filter_upwards [hae] with y hy
      refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
      classical
      set g : ℝ → ι → ℂ := fun α i ↦ if i ∈ P.vars then φ α y i else (y i).2 with hg
      have heq : ∀ α, polyFun P (φ α y) = polyFun P (g α) := fun α ↦
        polyFun_congr P fun i hi ↦ by simp [hg, hi]
      simp_rw [heq]
      have hc : Continuous (polyFun P) := by
        unfold polyFun
        exact MvPolynomial.continuous_eval P
      refine ((hc.tendsto _).comp (tendsto_pi_nhds.2 fun i ↦ ?_)).eNorm
      by_cases hi : i ∈ P.vars
      · simp only [hg, hi, ite_true, hφ]
        have h1 : Tendsto (fun α : ℝ ↦ 1 / (α - 1)) (𝓝[>] 1) atTop := by
          simp only [one_div]
          refine tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩)
          · have : Tendsto (fun α : ℝ ↦ α - 1) (𝓝 1) (𝓝 (1 - 1)) :=
              tendsto_id.sub tendsto_const_nhds
            rw [sub_self] at this
            exact this.mono_left nhdsWithin_le_nhds
          · exact eventually_nhdsWithin_of_forall fun α hα ↦ sub_pos.2 (mem_Ioi.1 hα)
        have h2 : Tendsto (fun α : ℝ ↦ (y i).1 ^ (1 / (α - 1))) (𝓝[>] 1) (𝓝 0) :=
          (tendsto_rpow_atTop_of_base_lt_one _ (by linarith [(hy i hi).1.1])
            (hy i hi).1.2).comp h1
        have h3 : Tendsto (fun α : ℝ ↦ √(1 - (y i).1 ^ (1 / (α - 1)))) (𝓝[>] 1) (𝓝 1) := by
          have := (tendsto_const_nhds (x := (1 : ℝ)).sub h2).sqrt
          rwa [sub_zero, Real.sqrt_one] at this
        have h4 := (Complex.continuous_ofReal.tendsto 1).comp h3
        rw [Complex.ofReal_one] at h4
        have h5 := h4.mul_const (y i).2
        rwa [one_mul] at h5
      · simp only [hg, hi, ite_false]
        exact tendsto_const_nhds
  refine Tendsto.congr' ?_ ((ENNReal.continuous_rpow_const.tendsto _).comp key)
  refine eventually_nhdsWithin_of_forall fun α hα ↦ ?_
  exact (hnorm α _ (hφm α) (hmapα α hα)).symm

/-- A function at finite distance of a polynomial is a.e. strongly measurable. -/
private theorem aesm_of_sub_lt_top {P : MvPolynomial ι ℂ}
    (h : polyNorm α p (F - polyFun P) < ∞) : AEStronglyMeasurable F (polyMeasure ι α) := by
  have h1 : AEStronglyMeasurable (F - polyFun P) (polyMeasure ι α) := by
    by_contra h0
    rw [polyNorm, eLpNorm_of_not_aestronglyMeasurable h0] at h
    exact lt_irrefl _ h
  have := h1.add (measurable_polyFun P).aestronglyMeasurable
  rwa [sub_add_cancel] at this

private theorem aesm_of_tendsto {P : ℕ → MvPolynomial ι ℂ}
    (h : Tendsto (fun k ↦ polyNorm α p (F - polyFun (P k))) atTop (𝓝 0)) :
    AEStronglyMeasurable F (polyMeasure ι α) :=
  have ⟨_, hk⟩ := (h.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
  aesm_of_sub_lt_top hk

/-- Coefficients of polynomials which tend to `0` in norm tend to `0`. -/
private theorem tendsto_coeff_zero (hα : 1 ≤ α) (hp : 0 < p) {X : Type*} {l : Filter X}
    {R : X → MvPolynomial ι ℂ} (h : Tendsto (fun x ↦ polyNorm α p (polyFun (R x))) l (𝓝 0))
    (κ : ι →₀ ℕ) : Tendsto (fun x ↦ (R x).coeff κ) l (𝓝 0) := by
  rw [tendsto_zero_iff_eNorm_tendsto_zero]
  have h1 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal (√(multiCoeff (twoExp α p) κ))) h
    (Or.inr ENNReal.ofReal_ne_top)
  rw [mul_zero] at h1
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h1 (fun _ ↦ zero_le)
    fun x ↦ enorm_coeff_le_sqrt hα hp κ (R x)

/-- The triangle inequality for `‖·‖ ^ min p 1`, for a difference written through a third
function. -/
private theorem polyNorm_rpow_sub_le (hp : 0 < p) {f g h : (ι → ℂ) → ℂ}
    (hf : AEStronglyMeasurable f (polyMeasure ι α))
    (hg : AEStronglyMeasurable g (polyMeasure ι α))
    (hh : AEStronglyMeasurable h (polyMeasure ι α)) :
    polyNorm α p (f - h) ^ min p 1 ≤
      polyNorm α p (f - g) ^ min p 1 + polyNorm α p (g - h) ^ min p 1 := by
  have := eLpNorm_rpow_min_add_le hp (hf.sub hg) (hg.sub hh)
  rwa [sub_add_sub_cancel] at this

private theorem polyNorm_sub_comm (f g : (ι → ℂ) → ℂ) :
    polyNorm α p (f - g) = polyNorm α p (g - f) :=
  eLpNorm_sub_comm _ _ _ _

private theorem polyNorm_polyFun_sub_comm (P Q : MvPolynomial ι ℂ) :
    polyNorm α p (polyFun (P - Q)) = polyNorm α p (polyFun (Q - P)) := by
  rw [polyFun_sub, polyFun_sub, polyNorm_sub_comm]

/-- Polynomials which converge in norm form a Cauchy sequence. -/
private theorem tendsto_polyNorm_sub_zero (hp : 0 < p) {P : ℕ → MvPolynomial ι ℂ}
    (h : Tendsto (fun k ↦ polyNorm α p (F - polyFun (P k))) atTop (𝓝 0)) :
    Tendsto (fun x : ℕ × ℕ ↦ polyNorm α p (polyFun (P x.1 - P x.2))) atTop (𝓝 0) := by
  have hq : 0 < min p 1 := lt_min hp one_pos
  have hF := aesm_of_tendsto h
  have hm : ∀ Q : MvPolynomial ι ℂ, AEStronglyMeasurable (polyFun Q) (polyMeasure ι α) :=
    fun Q ↦ (measurable_polyFun Q).aestronglyMeasurable
  have h1 := tendsto_rpow_zero hq h
  rw [← prod_atTop_atTop_eq]
  have h2 := (h1.comp (tendsto_fst (f := atTop) (g := (atTop : Filter ℕ)))).add
    (h1.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := atTop)))
  rw [add_zero] at h2
  refine tendsto_zero_of_rpow_le hq (Eventually.of_forall fun x ↦ ?_) h2
  rw [polyFun_sub]
  refine (polyNorm_rpow_sub_le hp (hm _) hF (hm _)).trans_eq ?_
  rw [polyNorm_sub_comm _ F]
  rfl

/-- A function with a power series belongs to the Bergman space. -/
theorem IsPowerSeries.memBergmanPoly (h : IsPowerSeries α p F a) : MemBergmanPoly α p F := by
  obtain ⟨P, hP, -⟩ := h
  intro ε hε
  obtain ⟨k, hk⟩ := (hP.eventually (gt_mem_nhds hε)).exists
  exact ⟨P k, hk⟩

/-- Every function of `A^p_α(𝔻^ι)` has a power series. -/
theorem exists_isPowerSeries (hα : 1 ≤ α) (hp : 0 < p) (hF : MemBergmanPoly α p F) :
    ∃ a, IsPowerSeries α p F a := by
  have h0 : ∀ k : ℕ, (0 : ℝ≥0∞) < ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ :=
    fun k ↦ ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  choose P hP using fun k : ℕ ↦ hF _ (h0 k)
  have herr : Tendsto (fun k ↦ polyNorm α p (F - polyFun (P k))) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)) (fun _ ↦ zero_le)
      fun k ↦ (hP k).le
  have hc : ∀ κ, ∃ c : ℂ, Tendsto (fun k ↦ (P k).coeff κ) atTop (𝓝 c) := by
    intro κ
    refine cauchySeq_tendsto_of_complete (cauchySeq_iff_tendsto_dist_atTop_0.2 ?_)
    have h := (tendsto_coeff_zero hα hp (tendsto_polyNorm_sub_zero hp herr) κ).norm
    rw [norm_zero] at h
    refine h.congr fun x ↦ ?_
    rw [dist_eq_norm]
    exact congrArg _ (coeff_sub_apply κ _ _)
  choose a ha using hc
  exact ⟨a, P, herr, ha⟩

/-- The function determines the coefficients. -/
theorem IsPowerSeries.unique (hα : 1 ≤ α) (hp : 0 < p) (h : IsPowerSeries α p F a)
    (h' : IsPowerSeries α p G b) (hFG : F =ᵐ[polyMeasure ι α] G) : a = b := by
  obtain ⟨P, hP, hPa⟩ := h
  obtain ⟨Q, hQ, hQb⟩ := h'
  have hq : 0 < min p 1 := lt_min hp one_pos
  have hF := aesm_of_tendsto hP
  have hG := aesm_of_tendsto hQ
  have hm : ∀ Q : MvPolynomial ι ℂ, AEStronglyMeasurable (polyFun Q) (polyMeasure ι α) :=
    fun Q ↦ (measurable_polyFun Q).aestronglyMeasurable
  have h0 : polyNorm α p (F - G) = 0 := by
    have e : F - G =ᵐ[polyMeasure ι α] 0 := by
      filter_upwards [hFG] with z hz
      simp [hz]
    rw [polyNorm, eLpNorm_congr_ae e, eLpNorm_zero]
  have hR : Tendsto (fun k ↦ polyNorm α p (polyFun (P k - Q k))) atTop (𝓝 0) := by
    have h2 := (tendsto_rpow_zero hq hP).add (tendsto_rpow_zero hq hQ)
    rw [add_zero] at h2
    refine tendsto_zero_of_rpow_le hq (Eventually.of_forall fun k ↦ ?_) h2
    rw [polyFun_sub]
    refine (polyNorm_rpow_sub_le hp (hm _) hF (hm _)).trans (add_le_add ?_ ?_)
    · rw [polyNorm_sub_comm]
    · refine (polyNorm_rpow_sub_le hp hF hG (hm _)).trans_eq ?_
      rw [h0, ENNReal.zero_rpow_of_pos hq, zero_add]
  funext κ
  have h1 := (hPa κ).sub (hQb κ)
  have h2 := tendsto_coeff_zero hα hp hR κ
  simp only [coeff_sub_apply] at h2
  exact sub_eq_zero.1 (tendsto_nhds_unique h1 h2)

/-- The power series of a polynomial. -/
theorem isPowerSeries_polyFun (α p : ℝ) (P : MvPolynomial ι ℂ) :
    IsPowerSeries α p (polyFun P) fun κ ↦ P.coeff κ := by
  refine ⟨fun _ ↦ P, ?_, fun κ ↦ tendsto_const_nhds⟩
  simp [polyNorm]

/-- The norm is the limit of the norms of the polynomials. -/
theorem tendsto_polyNorm (hp : 0 < p) {P : ℕ → MvPolynomial ι ℂ}
    (h : Tendsto (fun k ↦ polyNorm α p (F - polyFun (P k))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ polyNorm α p (polyFun (P k))) atTop (𝓝 (polyNorm α p F)) := by
  have hq : 0 < min p 1 := lt_min hp one_pos
  have hF := aesm_of_tendsto h
  have hm : ∀ k, AEStronglyMeasurable (polyFun (P k)) (polyMeasure ι α) :=
    fun k ↦ (measurable_polyFun (P k)).aestronglyMeasurable
  have he := tendsto_rpow_zero hq h
  have h1 : ∀ k, polyNorm α p F ^ min p 1 ≤
      polyNorm α p (F - polyFun (P k)) ^ min p 1 + polyNorm α p (polyFun (P k)) ^ min p 1 := by
    intro k
    have := polyNorm_rpow_sub_le hp hF (hm k) (aestronglyMeasurable_const (b := (0 : ℂ)))
    simpa [← Pi.zero_def] using this
  have h2 : ∀ k, polyNorm α p (polyFun (P k)) ^ min p 1 ≤
      polyNorm α p (F - polyFun (P k)) ^ min p 1 + polyNorm α p F ^ min p 1 := by
    intro k
    have := polyNorm_rpow_sub_le hp (hm k) hF (aestronglyMeasurable_const (b := (0 : ℂ)))
    rw [polyNorm_sub_comm _ F] at this
    simpa [← Pi.zero_def] using this
  have key : Tendsto (fun k ↦ polyNorm α p (polyFun (P k)) ^ min p 1) atTop
      (𝓝 (polyNorm α p F ^ min p 1)) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le
      (g := fun k ↦ polyNorm α p F ^ min p 1 - polyNorm α p (F - polyFun (P k)) ^ min p 1)
      (h := fun k ↦ polyNorm α p (F - polyFun (P k)) ^ min p 1 + polyNorm α p F ^ min p 1)
      ?_ ?_ (fun k ↦ tsub_le_iff_left.2 (h1 k)) h2
    · have := ENNReal.Tendsto.sub (tendsto_const_nhds (x := polyNorm α p F ^ min p 1)) he
        (Or.inr ENNReal.zero_ne_top)
      rwa [tsub_zero] at this
    · have := he.add (tendsto_const_nhds (x := polyNorm α p F ^ min p 1))
      rwa [zero_add] at this
  have := key.ennrpow_const (min p 1)⁻¹
  simpa only [ENNReal.rpow_rpow_inv hq.ne'] using this

/-- Bounded linear maps on the polynomials extend to the spaces `A^p_α`. -/
theorem IsPowerSeries.exists_map {κ' : Type*} (hq : 0 < q)
    (T : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial κ' ℂ) (C : ℝ≥0)
    (hT : ∀ P, polyNorm β q (polyFun (T P)) ≤ C * polyNorm α p (polyFun P))
    {b : (κ' →₀ ℕ) → ℂ} (hb : ∀ P : ℕ → MvPolynomial ι ℂ,
      (∀ κ, Tendsto (fun k ↦ (P k).coeff κ) atTop (𝓝 (a κ))) →
        ∀ l, Tendsto (fun k ↦ (T (P k)).coeff l) atTop (𝓝 (b l)))
    (hp : 0 < p) (hF : IsPowerSeries α p F a) :
    ∃ G, IsPowerSeries β q G b ∧ polyNorm β q G ≤ C * polyNorm α p F := by
  obtain ⟨P, hP, hPa⟩ := hF
  have hm : ∀ k, AEStronglyMeasurable (polyFun (T (P k))) (polyMeasure κ' β) :=
    fun k ↦ (measurable_polyFun _).aestronglyMeasurable
  have hC : ∀ {X : Type} {l : Filter X} {u : X → ℝ≥0∞} {c : ℝ≥0∞}, Tendsto u l (𝓝 c) →
      Tendsto (fun x ↦ (C : ℝ≥0∞) * u x) l (𝓝 (C * c)) :=
    fun h ↦ ENNReal.Tendsto.const_mul h (Or.inr ENNReal.coe_ne_top)
  have hcau : Tendsto (fun x : ℕ × ℕ ↦
      eLpNorm (polyFun (T (P x.1)) - polyFun (T (P x.2))) (ENNReal.ofReal q) (polyMeasure κ' β))
      atTop (𝓝 0) := by
    have h := hC (tendsto_polyNorm_sub_zero hp hP)
    rw [mul_zero] at h
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ ↦ zero_le)
      fun x ↦ ?_
    rw [← polyFun_sub, ← map_sub]
    exact hT _
  obtain ⟨G, hG⟩ := exists_tendsto_eLpNorm_of_cauchy hq hm hcau
  have hG' : Tendsto (fun k ↦ polyNorm β q (G - polyFun (T (P k)))) atTop (𝓝 0) :=
    hG.congr fun k ↦ polyNorm_sub_comm _ _
  refine ⟨G, ⟨fun k ↦ T (P k), hG', hb P hPa⟩, ?_⟩
  exact le_of_tendsto_of_tendsto' (tendsto_polyNorm hq hG') (hC (tendsto_polyNorm hp hP))
    fun k ↦ hT (P k)

/-- The dilation in the variables of a finite set tends to the identity. -/
private theorem tendsto_polyNorm_sub_dilate (α p : ℝ) (Q : MvPolynomial ι ℂ) [DecidableEq ι] :
    Tendsto (fun r : ℝ ↦ polyNorm α p
      (polyFun (Q - dilateLin (fun i ↦ if i ∈ Q.vars then r else 0) Q))) (𝓝 1) (𝓝 0) := by
  set ρ : ℝ → ι → ℝ := fun r i ↦ if i ∈ Q.vars then r else 0 with hρ
  have hle : ∀ r, polyNorm α p (polyFun (Q - dilateLin (ρ r) Q)) ≤
      ∑ κ ∈ Q.support, ‖Q.coeff κ - Q.coeff κ * κ.prod fun i k ↦ (ρ r i : ℂ) ^ k‖ₑ := by
    intro r
    have hc : ∀ κ, (Q - dilateLin (ρ r) Q).coeff κ =
        Q.coeff κ - Q.coeff κ * κ.prod fun i k ↦ (ρ r i : ℂ) ^ k := fun κ ↦ by
      rw [← coeff_dilateLin]
      exact coeff_sub_apply κ _ _
    have hs : (Q - dilateLin (ρ r) Q).support ⊆ Q.support := by
      intro κ hκ
      rw [MvPolynomial.mem_support_iff, hc] at hκ
      rw [MvPolynomial.mem_support_iff]
      intro h0
      simp [h0] at hκ
    refine (polyNorm_polyFun_le_sum α p _).trans
      ((Finset.sum_le_sum_of_subset hs).trans_eq (Finset.sum_congr rfl fun κ _ ↦ ?_))
    rw [hc]
  have h0 : Tendsto (fun r : ℝ ↦ ∑ κ ∈ Q.support,
      ‖Q.coeff κ - Q.coeff κ * κ.prod fun i k ↦ (ρ r i : ℂ) ^ k‖ₑ) (𝓝 1)
      (𝓝 (∑ _ ∈ Q.support, (0 : ℝ≥0∞))) := by
    refine tendsto_finsetSum _ fun κ hκ ↦ ?_
    have h1 : Tendsto (fun r : ℝ ↦ κ.prod fun i k ↦ (ρ r i : ℂ) ^ k) (𝓝 1) (𝓝 1) := by
      have h2 : ∀ r : ℝ, (κ.prod fun i k ↦ (ρ r i : ℂ) ^ k) = ∏ i ∈ κ.support, (r : ℂ) ^ κ i := by
        intro r
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have : i ∈ Q.vars := (MvPolynomial.mem_vars_iff_mem_support i).2 ⟨κ, hκ, hi⟩
        simp [hρ, this]
      simp_rw [h2]
      have h3 : Continuous fun r : ℝ ↦ ∏ i ∈ κ.support, (r : ℂ) ^ κ i := by fun_prop
      simpa using h3.tendsto 1
    have h4 := ((tendsto_const_nhds (x := Q.coeff κ)).sub
      (h1.const_mul (Q.coeff κ))).eNorm
    simpa using h4
  rw [Finset.sum_const_zero] at h0
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ ↦ zero_le) hle

/-- Dilations by a factor `r < 1` in finitely many variables, and `0` in the others, of
polynomials of bounded norm whose coefficients tend to `0`, tend to `0` in norm. -/
private theorem tendsto_polyNorm_dilate_zero (hα : 1 ≤ α) (hp : 0 < p) [DecidableEq ι]
    (S : Finset ι) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) {R : ℕ → MvPolynomial ι ℂ} {B : ℝ≥0}
    (hB : ∀ᶠ k in atTop, polyNorm α p (polyFun (R k)) ≤ B)
    (hc : ∀ κ, Tendsto (fun k ↦ (R k).coeff κ) atTop (𝓝 0)) :
    Tendsto (fun k ↦ polyNorm α p
      (polyFun (dilateLin (fun i ↦ if i ∈ S then r else 0) (R k)))) atTop (𝓝 0) := by
  set ρ : ι → ℝ := fun i ↦ if i ∈ S then r else 0 with hρ
  have hρ0 : ∀ i, 0 ≤ ρ i := fun i ↦ by
    simp only [hρ]
    split_ifs
    exacts [hr0, le_rfl]
  set β := twoExp α p with hβ
  have hβ1 : 1 ≤ β := one_le_twoExp hα
  set w : (ι →₀ ℕ) → ℝ := fun κ ↦ κ.prod fun i k ↦ ρ i ^ k with hw
  have hw0 : ∀ κ, 0 ≤ w κ := fun κ ↦ Finset.prod_nonneg fun i _ ↦ pow_nonneg (hρ0 i) _
  have hwS : ∀ κ : ι →₀ ℕ, ¬ κ.support ⊆ S → w κ = 0 := by
    intro κ hκ
    obtain ⟨i, hi, hiS⟩ := Finset.not_subset.1 hκ
    refine Finset.prod_eq_zero hi ?_
    simp only [hρ, ite_eq_right hiS]
    exact zero_pow (Finsupp.mem_support_iff.1 hi)
  have hcoeff : ∀ k κ, ‖(dilateLin ρ (R k)).coeff κ‖ = ‖(R k).coeff κ‖ * w κ := by
    intro k κ
    rw [coeff_dilateLin, norm_mul]
    congr 1
    simp only [hw, Finsupp.prod, norm_prod]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_pow, Complex.norm_real, Real.norm_of_nonneg (hρ0 i)]
  have hsum : Summable fun κ ↦ (B : ℝ) * (multiCoeff β κ * w κ) := by
    refine Summable.mul_left _ ?_
    refine summable_of_sum_le (c := ∏ i ∈ S, (1 - ρ i) ^ (-β))
      (fun κ ↦ mul_nonneg (multiCoeff_pos (one_pos.trans_le hβ1) κ).le (hw0 κ)) fun A ↦ ?_
    rw [← Finset.sum_filter_of_ne (p := fun κ : ι →₀ ℕ ↦ κ.support ⊆ S)]
    · refine sum_multiCoeff_mul_le (one_pos.trans_le hβ1) hρ0 (fun i ↦ ?_) S _
        fun κ hκ ↦ (Finset.mem_filter.1 hκ).2
      simp only [hρ]
      split_ifs
      exacts [hr1, one_pos]
    · intro κ _ h
      by_contra h'
      exact h (by rw [hwS κ h', mul_zero])
  have hlim : Tendsto (fun k ↦ ∑' κ, ‖(dilateLin ρ (R k)).coeff κ‖) atTop
      (𝓝 (∑' _ : ι →₀ ℕ, (0 : ℝ))) := by
    refine tendsto_tsum_of_dominated_convergence hsum (fun κ ↦ ?_) ?_
    · simp_rw [hcoeff]
      simpa using (hc κ).norm.mul_const (w κ)
    · filter_upwards [hB] with k hk
      intro κ
      rw [norm_norm, hcoeff, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hw0 κ)
      have h1 := (enorm_coeff_le_sqrt hα hp κ (R k)).trans (mul_le_mul_right hk _)
      rw [← ofReal_norm, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        ENNReal.ofReal_le_ofReal_iff (mul_nonneg (Real.sqrt_nonneg _) B.coe_nonneg)] at h1
      refine h1.trans ?_
      rw [mul_comm]
      refine mul_le_mul_of_nonneg_left ?_ B.coe_nonneg
      have h2 := one_le_multiCoeff hβ1 κ
      rw [← hβ, Real.sqrt_le_left (zero_le_one.trans h2)]
      exact le_self_pow₀ h2 two_ne_zero
  rw [tsum_zero] at hlim
  have h3 := ENNReal.tendsto_ofReal hlim
  rw [ENNReal.ofReal_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h3 (fun _ ↦ zero_le)
    fun k ↦ (polyNorm_polyFun_le_sum α p _).trans_eq ?_
  rw [tsum_eq_sum (s := (dilateLin ρ (R k)).support),
    ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ norm_nonneg _]
  · simp_rw [ofReal_norm]
  · intro κ hκ
    rw [MvPolynomial.notMem_support_iff.1 hκ, norm_zero]

/-- The coefficients determine the function. -/
theorem IsPowerSeries.ae_eq (hα : 1 ≤ α) (hp : 0 < p) (h : IsPowerSeries α p F a)
    (h' : IsPowerSeries α p G a) : F =ᵐ[polyMeasure ι α] G := by
  classical
  obtain ⟨P, hP, hPa⟩ := h
  obtain ⟨Q, hQ, hQa⟩ := h'
  have hq : 0 < min p 1 := lt_min hp one_pos
  have hF := aesm_of_tendsto hP
  have hG := aesm_of_tendsto hQ
  have hm : ∀ Q : MvPolynomial ι ℂ, AEStronglyMeasurable (polyFun Q) (polyMeasure ι α) :=
    fun Q ↦ (measurable_polyFun Q).aestronglyMeasurable
  set R : ℕ → MvPolynomial ι ℂ := fun k ↦ P k - Q k with hR
  have hRc : ∀ κ, Tendsto (fun k ↦ (R k).coeff κ) atTop (𝓝 0) := by
    intro κ
    have h := (hPa κ).sub (hQa κ)
    rw [sub_self] at h
    exact h.congr fun k ↦ (coeff_sub_apply κ _ _).symm
  -- `R k` tends to `F - G`
  have hRFG : Tendsto (fun k ↦ polyNorm α p (polyFun (R k) - (F - G))) atTop (𝓝 0) := by
    have h2 := (tendsto_rpow_zero hq hP).add (tendsto_rpow_zero hq hQ)
    rw [add_zero] at h2
    refine tendsto_zero_of_rpow_le hq (Eventually.of_forall fun k ↦ ?_) h2
    have e : polyFun (R k) - (F - G) = (polyFun (P k) - F) + (G - polyFun (Q k)) := by
      simp only [hR, polyFun_sub]
      abel
    rw [e]
    refine (eLpNorm_rpow_min_add_le hp ((hm _).sub hF) (hG.sub (hm _))).trans_eq ?_
    rw [eLpNorm_sub_comm (polyFun (P k))]
    rfl
  -- it suffices that `R k` tends to `0`
  suffices hR0 : Tendsto (fun k ↦ polyNorm α p (polyFun (R k))) atTop (𝓝 0) by
    have h0 : polyNorm α p (F - G) ^ min p 1 ≤ 0 := by
      have h2 := (tendsto_rpow_zero hq hRFG).add (tendsto_rpow_zero hq hR0)
      rw [add_zero] at h2
      refine ge_of_tendsto' h2 fun k ↦ ?_
      have := polyNorm_rpow_sub_le hp (hF.sub hG) (hm (R k))
        (aestronglyMeasurable_const (b := (0 : ℂ)))
      rw [polyNorm_sub_comm (F - G) (polyFun (R k))] at this
      simpa [← Pi.zero_def] using this
    have h1 : polyNorm α p (F - G) = 0 :=
      (ENNReal.rpow_eq_zero_iff_of_pos hq).1 (nonpos_iff_eq_zero.1 h0)
    have h2 := (eLpNorm_eq_zero_iff (by simpa using hp)).1 h1
    filter_upwards [h2] with z hz
    exact sub_eq_zero.1 hz
  suffices h : Tendsto (fun k ↦ polyNorm α p (polyFun (R k)) ^ min p 1) atTop (𝓝 0) from
    tendsto_zero_of_rpow_le hq (Eventually.of_forall fun _ ↦ le_rfl) h
  -- `R k` is a Cauchy sequence
  have hcau : Tendsto (fun x : ℕ × ℕ ↦ polyNorm α p (polyFun (R x.1 - R x.2))) atTop (𝓝 0) := by
    have h2 := (tendsto_rpow_zero hq (tendsto_polyNorm_sub_zero hp hP)).add
      (tendsto_rpow_zero hq (tendsto_polyNorm_sub_zero hp hQ))
    rw [add_zero] at h2
    refine tendsto_zero_of_rpow_le hq (Eventually.of_forall fun x ↦ ?_) h2
    have e : polyFun (R x.1 - R x.2) =
        polyFun (P x.1 - P x.2) + -polyFun (Q x.1 - Q x.2) := by
      simp only [hR, polyFun_sub]
      abel
    rw [e]
    refine (eLpNorm_rpow_min_add_le hp (hm _) (hm _).neg).trans_eq ?_
    rw [eLpNorm_neg]
    rfl
  rw [ENNReal.tendsto_nhds_zero]
  intro ε hε
  have hε4 : (0 : ℝ≥0∞) < ε / 4 := ENNReal.div_pos hε.ne' ENNReal.ofNat_ne_top
  obtain ⟨⟨K, K'⟩, hK⟩ := eventually_atTop.1
    ((tendsto_rpow_zero hq hcau).eventually (ge_mem_nhds hε4))
  set N := max K K'
  have hKN : ∀ k ≥ N, polyNorm α p (polyFun (R k - R N)) ^ min p 1 ≤ ε / 4 := fun k hk ↦
    hK (k, N) ⟨(le_max_left _ _).trans hk, le_max_right _ _⟩
  -- the dilation
  have hr : Tendsto (fun n : ℕ ↦ (n : ℝ) / (n + 1)) atTop (𝓝 1) :=
    tendsto_natCast_div_add_atTop 1
  have hclose := (tendsto_rpow_zero hq ((tendsto_polyNorm_sub_dilate α p (R N)).comp hr))
  obtain ⟨n, hn⟩ := (hclose.eventually (ge_mem_nhds hε4)).exists
  set r : ℝ := (n : ℝ) / (n + 1) with hr'
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r < 1 := by
    rw [hr', div_lt_one (by positivity)]
    linarith
  set ρ : ι → ℝ := fun i ↦ if i ∈ (R N).vars then r else 0 with hρ
  have hρI : ∀ i, ρ i ∈ Icc (0 : ℝ) 1 := fun i ↦ by
    simp only [hρ]
    split_ifs
    exacts [⟨hr0, hr1.le⟩, ⟨le_rfl, zero_le_one⟩]
  -- bound of the norms
  have hfin : polyNorm α p (F - G) ≠ ∞ := by
    obtain ⟨k, hk⟩ := (hRFG.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have h1 := polyNorm_rpow_sub_le hp (hF.sub hG) (hm (R k))
      (aestronglyMeasurable_const (b := (0 : ℂ)))
    rw [polyNorm_sub_comm (F - G) (polyFun (R k))] at h1
    simp only [← Pi.zero_def, sub_zero] at h1
    intro htop
    rw [htop, ENNReal.top_rpow_of_pos hq, top_le_iff, ENNReal.add_eq_top] at h1
    rcases h1 with h1 | h1
    · exact ENNReal.rpow_ne_top_of_nonneg hq.le hk.ne h1
    · exact ENNReal.rpow_ne_top_of_nonneg hq.le (polyNorm_polyFun_ne_top α p (R k)) h1
  have hB : ∃ B : ℝ≥0, ∀ᶠ k in atTop, polyNorm α p (polyFun (R k)) ≤ B := by
    set C := (1 + polyNorm α p (F - G) ^ min p 1) ^ (min p 1)⁻¹ with hC
    have hCtop : C ≠ ∞ := ENNReal.rpow_ne_top_of_nonneg (inv_nonneg.2 hq.le)
      (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top,
        ENNReal.rpow_ne_top_of_nonneg hq.le hfin⟩)
    refine ⟨C.toNNReal, ?_⟩
    filter_upwards [(tendsto_rpow_zero hq hRFG).eventually (ge_mem_nhds one_pos)] with k hk
    rw [ENNReal.coe_toNNReal hCtop, hC, ENNReal.le_rpow_inv_iff hq]
    have h1 := polyNorm_rpow_sub_le hp (hm (R k)) (hF.sub hG)
      (aestronglyMeasurable_const (b := (0 : ℂ)))
    simp only [← Pi.zero_def, sub_zero] at h1
    exact h1.trans (add_le_add hk le_rfl)
  obtain ⟨B, hB⟩ := hB
  have h5 := tendsto_rpow_zero hq
    (tendsto_polyNorm_dilate_zero hα hp (R N).vars hr0 hr1 hB hRc)
  filter_upwards [h5.eventually (ge_mem_nhds hε4), eventually_ge_atTop N] with k hk hkN
  have htri : ∀ u v : MvPolynomial ι ℂ, polyNorm α p (polyFun u) ^ min p 1 ≤
      polyNorm α p (polyFun (u - v)) ^ min p 1 + polyNorm α p (polyFun v) ^ min p 1 := by
    intro u v
    have := eLpNorm_rpow_min_add_le hp (hm (u - v)) (hm v)
    rwa [polyFun_sub, sub_add_cancel, ← polyFun_sub] at this
  have hcontr : polyNorm α p (polyFun (dilateLin ρ (R N - R k))) ^ min p 1 ≤ ε / 4 := by
    refine le_trans (ENNReal.rpow_le_rpow ?_ hq.le) (hKN k hkN)
    rw [polyFun_dilateLin]
    exact (polyNorm_dilate_polyFun_le hα hp hρI _).trans_eq (polyNorm_polyFun_sub_comm _ _)
  have h4 : (ε / 4 + ε / 4) + (ε / 4 + ε / 4) = ε := by
    have e : ε / 4 = ε / 2 / 2 := by
      rw [div_eq_mul_inv, div_eq_mul_inv, div_eq_mul_inv, mul_assoc,
        ← ENNReal.mul_inv (by simp) (by simp)]
      norm_num
    rw [e, ENNReal.add_halves, ENNReal.add_halves]
  calc polyNorm α p (polyFun (R k)) ^ min p 1
      ≤ polyNorm α p (polyFun (R k - R N)) ^ min p 1 + polyNorm α p (polyFun (R N)) ^ min p 1 :=
        htri _ _
    _ ≤ ε / 4 + (ε / 4 + (ε / 4 + ε / 4)) := by
        refine add_le_add (hKN k hkN) ((htri (R N) (dilateLin ρ (R N))).trans
          (add_le_add hn ?_))
        refine (htri (dilateLin ρ (R N)) (dilateLin ρ (R k))).trans (add_le_add ?_ hk)
        rwa [← map_sub]
    _ = ε := by
        conv_rhs => rw [← h4]
        rw [add_assoc (ε / 4)]

/-- In `𝔻^ι ∩ ℓ²` the finite products `∏ (1 - |z_i|²)⁻¹` are bounded by the infinite one. -/
private theorem prod_le_tprod_inv {z : ι → ℂ} (hz : ∀ i, ‖z i‖ < 1)
    (hz2 : Summable fun i ↦ ‖z i‖ ^ 2) (S : Finset ι) :
    ∏ i ∈ S, (1 - ‖z i‖ ^ 2)⁻¹ ≤ ∏' i, (1 - ‖z i‖ ^ 2)⁻¹ := by
  have hpos : ∀ i, 0 < 1 - ‖z i‖ ^ 2 := fun i ↦ by
    have := pow_lt_one₀ (norm_nonneg _) (hz i) two_ne_zero
    linarith
  have h1 : ∀ i, 1 ≤ (1 - ‖z i‖ ^ 2)⁻¹ := fun i ↦
    (one_le_inv₀ (hpos i)).2 (by linarith [sq_nonneg ‖z i‖])
  have hm : Multipliable fun i ↦ (1 - ‖z i‖ ^ 2)⁻¹ := by
    have hs : Summable fun i ↦ (1 - ‖z i‖ ^ 2)⁻¹ - 1 := by
      refine Summable.of_norm_bounded_eventually (hz2.mul_left 2) ?_
      filter_upwards [hz2.tendsto_cofinite_zero.eventually (ge_mem_nhds (half_pos one_pos))]
        with i hi
      rw [Real.norm_of_nonneg (sub_nonneg.2 (h1 i))]
      have e : (1 - ‖z i‖ ^ 2)⁻¹ - 1 = ‖z i‖ ^ 2 / (1 - ‖z i‖ ^ 2) := by
        have := (hpos i).ne'
        field_simp
        ring
      rw [e, div_le_iff₀ (hpos i)]
      nlinarith [sq_nonneg ‖z i‖]
    have := Real.multipliable_one_add_of_summable hs
    simpa using this
  refine ge_of_tendsto hm.hasProd ?_
  filter_upwards [eventually_ge_atTop S] with T hT
  exact Finset.prod_le_prod_of_subset_of_one_le₀ hT
    (fun i _ ↦ zero_le_one.trans (h1 i)) fun i _ _ ↦ h1 i

/-- The pointwise estimate (15) for polynomials. -/
theorem enorm_polyFun_le (hα : 1 ≤ α) (hp : 0 < p) (P : MvPolynomial ι ℂ) {z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (hz2 : Summable fun i ↦ ‖z i‖ ^ 2) :
    ‖polyFun P z‖ₑ ≤ ENNReal.ofReal ((∏' i, (1 - ‖z i‖ ^ 2)⁻¹) ^ (α / p)) *
      polyNorm α p (polyFun P) := by
  classical
  -- evaluation at `z` in the variables of `P`, as the tensorization of one-variable inequalities
  set w : ι → ℂ := fun i ↦ if i ∈ P.vars then z i else 0 with hw
  set K : ι → ℝ≥0∞ := fun i ↦
    if i ∈ P.vars then ENNReal.ofReal (((1 - ‖z i‖ ^ 2)⁻¹) ^ (α / p)) else 1 with hK
  have hpos : ∀ i, 0 < 1 - ‖z i‖ ^ 2 := fun i ↦ by
    have := pow_lt_one₀ (norm_nonneg _) (hz i) two_ne_zero
    linarith
  have h := eLpNorm_dilate_le (ι := ι) (q := p) hp le_rfl (fun i ↦ Measure.dirac (w i))
    (fun _ ↦ bergmanMeasure α) (fun _ ↦ 1) K P.vars (fun i hi ↦ by
      simp only [hK, ite_eq_right hi]) (fun i Q ↦ by
      have hwi : ‖w i‖ < 1 := by
        simp only [hw]
        split_ifs
        exacts [hz i, by simp]
      have hKw : K i = ENNReal.ofReal ((1 - ‖w i‖ ^ 2) ^ (-(α / p))) := by
        simp only [hK, hw]
        split_ifs with hi
        · rw [Real.inv_rpow (hpos i).le, Real.rpow_neg (hpos i).le]
        · simp
      simp only [Complex.ofReal_one, one_mul]
      have e : (fun x ↦ Q.eval x) =ᵐ[Measure.dirac (w i)] fun _ ↦ Q.eval (w i) := by
        rw [Filter.EventuallyEq, ae_dirac_eq]
        rfl
      rw [eLpNorm_congr_ae e, eLpNorm_const _ (by simpa using hp) (NeZero.ne _), measure_univ,
        ENNReal.one_rpow, mul_one, hKw, ← bergmanNorm_eval hα hp]
      exact enorm_apply_le_bergmanNorm hα hp (differentiableOn_eval Q) hwi) P
  have e1 : dilate (fun _ ↦ (1 : ℝ)) (polyFun P) = polyFun P := by
    funext x
    simp [dilate]
  have e2 : polyFun P w = polyFun P z := polyFun_congr P fun i hi ↦ by simp [hw, hi]
  have e3 : polyFun P =ᵐ[Measure.dirac w] fun _ ↦ polyFun P w :=
    (ae_dirac_iff (measurableSet_eq_fun (measurable_polyFun P) measurable_const)).2 rfl
  rw [e1, Measure.infinitePi_dirac, eLpNorm_congr_ae e3,
    eLpNorm_const _ (by simpa using hp) (NeZero.ne _), measure_univ,
    ENNReal.one_rpow, mul_one, e2] at h
  refine h.trans (mul_le_mul_left ?_ _)
  have hnn : ∀ i, 0 ≤ (1 - ‖z i‖ ^ 2)⁻¹ := fun i ↦ inv_nonneg.2 (hpos i).le
  rw [Finset.prod_congr rfl (g := fun i ↦ ENNReal.ofReal (((1 - ‖z i‖ ^ 2)⁻¹) ^ (α / p)))
      (fun i hi ↦ by simp only [hK, ite_eq_left hi]),
    ← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ Real.rpow_nonneg (hnn i) _,
    Real.finsetProd_rpow _ _ fun i _ ↦ hnn i]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ hnn i)
    (prod_le_tprod_inv hz hz2 P.vars) (div_nonneg (zero_le_one.trans hα) hp.le))

/-- The sum (17) of the coefficients over a finite set of indices is bounded by the norm. -/
private theorem sum_div_le_of_isPowerSeries (hα : 1 ≤ α) (hp : 0 < p) (h : IsPowerSeries α p F a)
    (A : Finset (ι →₀ ℕ)) :
    ∑ κ ∈ A, ‖a κ‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff (twoExp α p) κ) ≤ polyNorm α p F ^ 2 := by
  obtain ⟨P, hP, hPa⟩ := h
  have h1 := ENNReal.Tendsto.pow (n := 2) (tendsto_polyNorm hp hP)
  refine le_of_tendsto_of_tendsto' (tendsto_finsetSum _ fun κ _ ↦ ?_) h1
    fun k ↦ sum_coeff_div_le hα hp A (P k)
  refine ENNReal.Tendsto.div_const (ENNReal.Tendsto.pow (hPa κ).eNorm) (Or.inr ?_)
  exact (ENNReal.ofReal_pos.2
    (multiCoeff_pos (one_pos.trans_le (one_le_twoExp hα)) κ)).ne'

/-- The series converges absolutely, with a bound which depends only on the point. -/
private theorem exists_bound_tsum (hα : 1 ≤ α) (hp : 0 < p) {z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (hz2 : Summable fun i ↦ ‖z i‖ ^ 2) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (F : (ι → ℂ) → ℂ) (a : (ι →₀ ℕ) → ℂ), IsPowerSeries α p F a →
      Summable (fun κ ↦ a κ * monomialFun κ z) ∧
        ‖∑' κ, a κ * monomialFun κ z‖ₑ ≤ ENNReal.ofReal K * polyNorm α p F := by
  set β := twoExp α p with hβ
  have hβ0 : 0 < β := one_pos.trans_le (one_le_twoExp hα)
  set M := ∏' i, (1 - ‖z i‖ ^ 2)⁻¹
  have hpos : ∀ i, 0 < 1 - ‖z i‖ ^ 2 := fun i ↦ by
    have := pow_lt_one₀ (norm_nonneg _) (hz i) two_ne_zero
    linarith
  refine ⟨√(M ^ β), Real.sqrt_nonneg _, fun F a h ↦ ?_⟩
  have hfin : polyNorm α p F ≠ ∞ := by
    have h' := h
    obtain ⟨P, hP, -⟩ := h'
    have hF := aesm_of_tendsto hP
    obtain ⟨k, hk⟩ := (hP.eventually (gt_mem_nhds ENNReal.zero_lt_top)).exists
    have h1 := eLpNorm_rpow_min_add_le (μ := polyMeasure ι α) hp
      (hF.sub (measurable_polyFun (P k)).aestronglyMeasurable)
      (measurable_polyFun (P k)).aestronglyMeasurable
    rw [sub_add_cancel] at h1
    have hq : 0 < min p 1 := lt_min hp one_pos
    intro htop
    unfold polyNorm at htop hk
    rw [htop, ENNReal.top_rpow_of_pos hq, top_le_iff, ENNReal.add_eq_top] at h1
    rcases h1 with h1 | h1
    · exact ENNReal.rpow_ne_top_of_nonneg hq.le hk.ne h1
    · exact ENNReal.rpow_ne_top_of_nonneg hq.le (polyNorm_polyFun_ne_top α p (P k)) h1
  set T := (polyNorm α p F).toReal
  have hTF : ENNReal.ofReal T = polyNorm α p F := ENNReal.ofReal_toReal hfin
  have hsum : ∀ A : Finset (ι →₀ ℕ),
      ∑ κ ∈ A, ‖a κ * monomialFun κ z‖ ≤ T * √(M ^ β) := by
    intro A
    have hc : ∀ κ : ι →₀ ℕ, 0 < multiCoeff β κ := multiCoeff_pos hβ0
    have h1 : ∑ κ ∈ A, ‖a κ‖ ^ 2 / multiCoeff β κ ≤ T ^ 2 := by
      have h2 := sum_div_le_of_isPowerSeries hα hp h A
      rw [← hβ, ← hTF, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg] at h2
      rw [← ENNReal.ofReal_le_ofReal_iff (sq_nonneg _),
        ENNReal.ofReal_sum_of_nonneg fun κ _ ↦ div_nonneg (sq_nonneg _) (hc κ).le]
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun κ _ ↦ ?_)) h2
      rw [ENNReal.ofReal_div_of_pos (hc κ), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    have h3 : ∑ κ ∈ A, multiCoeff β κ * ‖monomialFun κ z‖ ^ 2 ≤ M ^ β := by
      classical
      set S := A.sup Finsupp.support
      have h4 : ∀ κ : ι →₀ ℕ, ‖monomialFun κ z‖ ^ 2 = κ.prod fun i k ↦ (‖z i‖ ^ 2) ^ k := by
        intro κ
        rw [monomialFun, Finsupp.prod, Finsupp.prod, norm_prod, ← Finset.prod_pow]
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        rw [norm_pow, ← pow_mul, ← pow_mul, mul_comm]
      simp_rw [h4]
      refine (sum_multiCoeff_mul_le hβ0 (fun i ↦ sq_nonneg ‖z i‖)
        (fun i ↦ by linarith [hpos i]) S A fun κ hκ ↦ Finset.le_sup (f := Finsupp.support) hκ).trans
        ?_
      have h5 : ∀ i ∈ S, (1 - ‖z i‖ ^ 2) ^ (-β) = ((1 - ‖z i‖ ^ 2)⁻¹) ^ β := fun i _ ↦ by
        rw [Real.inv_rpow (hpos i).le, Real.rpow_neg (hpos i).le]
      rw [Finset.prod_congr rfl h5,
        Real.finsetProd_rpow _ _ fun i _ ↦ inv_nonneg.2 (hpos i).le]
      exact Real.rpow_le_rpow (Finset.prod_nonneg fun i _ ↦ inv_nonneg.2 (hpos i).le)
        (prod_le_tprod_inv hz hz2 S) hβ0.le
    have h6 : ∀ κ, ‖a κ * monomialFun κ z‖ =
        ‖a κ‖ / √(multiCoeff β κ) * (√(multiCoeff β κ) * ‖monomialFun κ z‖) := by
      intro κ
      have := (Real.sqrt_pos.2 (hc κ)).ne'
      rw [norm_mul]
      field_simp
    simp_rw [h6]
    refine (Real.sum_mul_le_sqrt_mul_sqrt _ _ _).trans (mul_le_mul ?_ ?_ (Real.sqrt_nonneg _)
      ENNReal.toReal_nonneg)
    · refine (Real.sqrt_le_left ENNReal.toReal_nonneg).2 (le_trans (le_of_eq ?_) h1)
      exact Finset.sum_congr rfl fun κ _ ↦ by rw [div_pow, Real.sq_sqrt (hc κ).le]
    · refine Real.sqrt_le_sqrt (le_trans (le_of_eq ?_) h3)
      exact Finset.sum_congr rfl fun κ _ ↦ by rw [mul_pow, Real.sq_sqrt (hc κ).le]
  have hs : Summable fun κ ↦ ‖a κ * monomialFun κ z‖ :=
    summable_of_sum_le (fun _ ↦ norm_nonneg _) hsum
  refine ⟨hs.of_norm, ?_⟩
  rw [← ofReal_norm, ← hTF, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), mul_comm √(M ^ β)]
  exact ENNReal.ofReal_le_ofReal
    ((norm_tsum_le_tsum_norm hs).trans (Real.tsum_le_of_sum_le (fun _ ↦ norm_nonneg _) hsum))

/-- The power series (16) converges absolutely in `𝔻^ι ∩ ℓ²`, and its sum satisfies (15). -/
theorem IsPowerSeries.summable (hα : 1 ≤ α) (hp : 0 < p) (h : IsPowerSeries α p F a) {z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (hz2 : Summable fun i ↦ ‖z i‖ ^ 2) :
    Summable (fun κ ↦ a κ * monomialFun κ z) ∧
      ‖∑' κ, a κ * monomialFun κ z‖ₑ ≤
        ENNReal.ofReal ((∏' i, (1 - ‖z i‖ ^ 2)⁻¹) ^ (α / p)) * polyNorm α p F := by
  obtain ⟨K, -, hb⟩ := exists_bound_tsum hα hp hz hz2
  refine ⟨(hb F a h).1, ?_⟩
  obtain ⟨P, hP, hPa⟩ := h
  -- the values of the polynomials converge to the sum of the series
  have hlim : Tendsto (fun k ↦ polyFun (P k) z) atTop (𝓝 (∑' κ, a κ * monomialFun κ z)) := by
    have hsub : ∀ k, IsPowerSeries α p (F - polyFun (P k)) fun κ ↦ a κ - (P k).coeff κ := by
      intro k
      refine ⟨fun l ↦ P l - P k, ?_, fun κ ↦ ?_⟩
      · refine hP.congr fun l ↦ ?_
        rw [polyFun_sub, sub_sub_sub_cancel_right]
      · simp only [coeff_sub_apply]
        exact (hPa κ).sub_const _
    have h1 : ∀ k, ‖(∑' κ, a κ * monomialFun κ z) - polyFun (P k) z‖ₑ ≤
        ENNReal.ofReal K * polyNorm α p (F - polyFun (P k)) := by
      intro k
      have h2 := (hb _ _ (hsub k)).2
      have h3 : HasSum (fun κ ↦ (P k).coeff κ * monomialFun κ z) (polyFun (P k) z) := by
        rw [polyFun_eq_sum]
        refine hasSum_sum_of_ne_finset_zero fun κ hκ ↦ ?_
        rw [MvPolynomial.notMem_support_iff.1 hκ, zero_mul]
      have h4 : (∑' κ, (a κ - (P k).coeff κ) * monomialFun κ z) =
          (∑' κ, a κ * monomialFun κ z) - polyFun (P k) z := by
        simp_rw [sub_mul]
        rw [(hb F a ⟨P, hP, hPa⟩).1.tsum_sub h3.summable, h3.tsum_eq]
      rwa [h4] at h2
    rw [tendsto_iff_eNorm_sub_tendsto_zero]
    have h5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) hP
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ ↦ zero_le)
      fun k ↦ ?_
    rw [← eNorm_neg, neg_sub]
    exact h1 k
  have h6 := ENNReal.Tendsto.const_mul
    (a := ENNReal.ofReal ((∏' i, (1 - ‖z i‖ ^ 2)⁻¹) ^ (α / p)))
    (tendsto_polyNorm hp hP) (Or.inr ENNReal.ofReal_ne_top)
  exact le_of_tendsto_of_tendsto' hlim.eNorm h6 fun k ↦ enorm_polyFun_le hα hp (P k) hz hz2

/-- For `α > 1` and finitely many variables the function is the sum of its power series. -/
theorem IsPowerSeries.ae_eq_tsum [Finite ι] (hα : 1 < α) (hp : 0 < p) (h : IsPowerSeries α p F a) :
    F =ᵐ[polyMeasure ι α] fun z ↦ ∑' κ, a κ * monomialFun κ z := by
  have h' := h
  obtain ⟨P, hP, -⟩ := h'
  have hmeas : TendstoInMeasure (polyMeasure ι α) (fun k ↦ polyFun (P k)) atTop F := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := ENNReal.ofReal p) (by simpa using hp) ?_
    exact hP.congr fun k ↦ polyNorm_sub_comm _ _
  obtain ⟨ns, hns, hae⟩ := hmeas.exists_seq_tendsto_ae
  have hball : ∀ᵐ z ∂polyMeasure ι α, ∀ i, ‖z i‖ < 1 := by
    rw [ae_all_iff]
    intro i
    have h1 : ∀ᵐ w ∂bergmanMeasure α, ‖w‖ < 1 := by
      rw [bergmanMeasure, ite_eq_right (not_le.2 hα), discMeasure]
      refine (withDensity_absolutelyContinuous _ _).ae_le ?_
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      exact mem_ball_zero_iff.1 hw
    exact (measurePreserving_eval_infinitePi
      (fun _ : ι ↦ bergmanMeasure α) i).quasiMeasurePreserving.ae h1
  filter_upwards [hae, hball] with z hz hz1
  have hz2 : Summable fun i ↦ ‖z i‖ ^ 2 := Summable.of_finite
  obtain ⟨K, -, hb⟩ := exists_bound_tsum hα.le hp hz1 hz2
  have hsub : ∀ k, IsPowerSeries α p (F - polyFun (P k)) fun κ ↦ a κ - (P k).coeff κ := by
    intro k
    obtain ⟨Q, hQ, hQa⟩ := h
    refine ⟨fun l ↦ Q l - P k, ?_, fun κ ↦ ?_⟩
    · refine hQ.congr fun l ↦ ?_
      rw [polyFun_sub, sub_sub_sub_cancel_right]
    · simp only [coeff_sub_apply]
      exact (hQa κ).sub_const _
  have hlim : Tendsto (fun k ↦ polyFun (P k) z) atTop (𝓝 (∑' κ, a κ * monomialFun κ z)) := by
    rw [tendsto_iff_eNorm_sub_tendsto_zero]
    have h5 := ENNReal.Tendsto.const_mul (a := ENNReal.ofReal K) hP
      (Or.inr ENNReal.ofReal_ne_top)
    rw [mul_zero] at h5
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h5 (fun _ ↦ zero_le)
      fun k ↦ ?_
    have h2 := (hb _ _ (hsub k)).2
    have h3 : HasSum (fun κ ↦ (P k).coeff κ * monomialFun κ z) (polyFun (P k) z) := by
      rw [polyFun_eq_sum]
      refine hasSum_sum_of_ne_finset_zero fun κ hκ ↦ ?_
      rw [MvPolynomial.notMem_support_iff.1 hκ, zero_mul]
    have h4 : (∑' κ, (a κ - (P k).coeff κ) * monomialFun κ z) =
        (∑' κ, a κ * monomialFun κ z) - polyFun (P k) z := by
      simp_rw [sub_mul]
      rw [(hb F a h).1.tsum_sub h3.summable, h3.tsum_eq]
    rw [h4] at h2
    rwa [← eNorm_neg, neg_sub]
  exact tendsto_nhds_unique hz (hlim.comp hns.tendsto_atTop)

/-- The norm of `A²_α(𝔻^ι)`, (17). -/
theorem IsPowerSeries.polyNorm_two_sq (hα : 1 ≤ α) (h : IsPowerSeries α 2 F a) :
    polyNorm α 2 F ^ 2 = ∑' κ, ‖a κ‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff α κ) := by
  have e : twoExp α 2 = α := by
    rw [twoExp, mul_div_cancel_left₀ α two_ne_zero, max_self]
  have hlow : ∀ (F : (ι → ℂ) → ℂ) (a : (ι →₀ ℕ) → ℂ), IsPowerSeries α 2 F a →
      ∀ A : Finset (ι →₀ ℕ),
        ∑ κ ∈ A, ‖a κ‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff α κ) ≤ polyNorm α 2 F ^ 2 := by
    intro F a h A
    have := sum_div_le_of_isPowerSeries hα two_pos h A
    rwa [e] at this
  refine le_antisymm ?_ (CompleteLattice.summable.tsum_le_of_sum_le (hlow F a h))
  obtain ⟨P, hP, hPa⟩ := h
  set c : (ι →₀ ℕ) → ℝ≥0∞ := fun κ ↦ ENNReal.ofReal (multiCoeff α κ)
  have hsq : ∀ x y : ℝ≥0∞, (x / y ^ (1 / 2 : ℝ)) ^ (2 : ℝ) = x ^ 2 / y := by
    intro x y
    rw [ENNReal.div_rpow_of_nonneg _ _ zero_le_two, ← ENNReal.rpow_mul,
      ENNReal.rpow_two]
    norm_num
  set S := ∑' κ, ‖a κ‖ₑ ^ 2 / c κ
  have hsub : ∀ k, IsPowerSeries α 2 (F - polyFun (P k)) fun κ ↦ a κ - (P k).coeff κ := by
    intro k
    refine ⟨fun l ↦ P l - P k, ?_, fun κ ↦ ?_⟩
    · refine hP.congr fun l ↦ ?_
      rw [polyFun_sub, sub_sub_sub_cancel_right]
    · simp only [coeff_sub_apply]
      exact (hPa κ).sub_const _
  have hbound : ∀ k, polyNorm α 2 (polyFun (P k)) ≤
      S ^ (1 / 2 : ℝ) + polyNorm α 2 (F - polyFun (P k)) := by
    intro k
    set A := (P k).support
    have h1 := ENNReal.Lp_add_le A (fun κ ↦ ‖a κ‖ₑ / c κ ^ (1 / 2 : ℝ))
      (fun κ ↦ ‖a κ - (P k).coeff κ‖ₑ / c κ ^ (1 / 2 : ℝ)) one_le_two
    have h2 : polyNorm α 2 (polyFun (P k)) ≤
        (∑ κ ∈ A, (‖a κ‖ₑ / c κ ^ (1 / 2 : ℝ) +
          ‖a κ - (P k).coeff κ‖ₑ / c κ ^ (1 / 2 : ℝ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
      rw [one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two,
        polyNorm_two_sq_polyFun hα]
      refine Finset.sum_le_sum fun κ _ ↦ ?_
      rw [← hsq, ← one_div, ← ENNReal.add_div]
      refine ENNReal.rpow_le_rpow (ENNReal.div_le_div_right ?_ _) zero_le_two
      have h3 : ‖a κ - (a κ - (P k).coeff κ)‖ₑ ≤ ‖a κ‖ₑ + ‖a κ - (P k).coeff κ‖ₑ :=
        eNorm_sub_le
      rwa [sub_sub_cancel] at h3
    refine h2.trans (h1.trans (add_le_add ?_ ?_))
    · refine ENNReal.rpow_le_rpow ?_ (by norm_num)
      simp_rw [hsq]
      exact sum_le_tsum A
    · rw [one_div (2 : ℝ), ENNReal.rpow_inv_le_iff two_pos, ENNReal.rpow_two]
      simp_rw [← one_div, hsq]
      exact hlow _ _ (hsub k) A
  have h4 : polyNorm α 2 F ≤ S ^ (1 / 2 : ℝ) := by
    have h5 := (tendsto_const_nhds (x := S ^ (1 / 2 : ℝ))).add hP
    rw [add_zero] at h5
    exact le_of_tendsto_of_tendsto' (tendsto_polyNorm two_pos hP) h5 hbound
  rw [one_div, ENNReal.le_rpow_inv_iff two_pos, ENNReal.rpow_two] at h4
  exact h4

/-- Every sequence with finite norm (17) is the sequence of coefficients of a function of
`A²_α(𝔻^ι)`. -/
theorem exists_isPowerSeries_two (hα : 1 ≤ α)
    (h : ∑' κ, ‖a κ‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff α κ) < ∞) :
    ∃ F, IsPowerSeries α 2 F a := by
  classical
  set f : (ι →₀ ℕ) → ℝ≥0∞ := fun κ ↦ ‖a κ‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff α κ) with hf
  -- finite sets of indices with small tails
  have htail : ∀ k : ℕ, ∃ s : Finset (ι →₀ ℕ),
      ∑' κ : { κ // κ ∉ s }, f κ ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := fun k ↦
    ((ENNReal.tendsto_tsum_compl_atTop_zero h.ne).eventually
      (ge_mem_nhds (ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)))).exists
  choose s hs using htail
  set P : ℕ → MvPolynomial ι ℂ := fun k ↦ ∑ κ ∈ s k, MvPolynomial.monomial κ (a κ) with hP
  have hcoeff : ∀ k κ, (P k).coeff κ = if κ ∈ s k then a κ else 0 := by
    intro k κ
    simp only [hP, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
    exact Finset.sum_ite_eq' (s k) κ a
  have hε : Tendsto (fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  -- the tail as a sum over all indices
  have hind : ∀ k, ∑' κ, (if κ ∈ s k then 0 else f κ) ≤ ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k
    refine le_trans (le_of_eq ?_) (hs k)
    refine Eq.trans (tsum_congr fun κ ↦ ?_) (tsum_subtype {κ | κ ∉ s k} f).symm
    by_cases hκ : κ ∈ s k <;> simp [hκ]
  have hdiff : ∀ k l, polyNorm α 2 (polyFun (P k - P l)) ^ 2 ≤
      ((k + 1 : ℕ) : ℝ≥0∞)⁻¹ + ((l + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
    intro k l
    rw [polyNorm_two_sq_polyFun hα]
    refine le_trans ?_ (add_le_add (hind k) (hind l))
    rw [← tsum_add]
    refine (Finset.sum_le_sum fun κ _ ↦ ?_).trans (sum_le_tsum _)
    rw [coeff_sub_apply, hcoeff, hcoeff]
    by_cases hk : κ ∈ s k <;> by_cases hl : κ ∈ s l <;> simp [hk, hl, hf]
  have hcau : Tendsto (fun x : ℕ × ℕ ↦
      eLpNorm (polyFun (P x.1) - polyFun (P x.2)) (ENNReal.ofReal 2) (polyMeasure ι α))
      atTop (𝓝 0) := by
    rw [← prod_atTop_atTop_eq]
    have h1 := (hε.comp (tendsto_fst (f := atTop) (g := (atTop : Filter ℕ)))).add
      (hε.comp (tendsto_snd (f := (atTop : Filter ℕ)) (g := atTop)))
    rw [add_zero] at h1
    refine tendsto_zero_of_rpow_le two_pos (Eventually.of_forall fun x ↦ ?_) h1
    rw [ENNReal.rpow_two, ← polyFun_sub]
    exact hdiff x.1 x.2
  obtain ⟨G, hG⟩ := exists_tendsto_eLpNorm_of_cauchy two_pos
    (fun k ↦ (measurable_polyFun (P k)).aestronglyMeasurable) hcau
  refine ⟨G, P, hG.congr fun k ↦ polyNorm_sub_comm _ _, fun κ ↦ ?_⟩
  simp_rw [hcoeff]
  by_cases ha : a κ = 0
  · simp [ha]
  refine tendsto_const_nhds.congr' ?_
  have hfκ : (0 : ℝ≥0∞) < f κ := by
    refine ENNReal.div_pos (pow_ne_zero _ ?_) ENNReal.ofReal_ne_top
    simpa using ha
  filter_upwards [hε.eventually (gt_mem_nhds hfκ)] with k hk
  rw [ite_eq_left]
  by_contra hκ
  refine (not_le.2 hk) (le_trans ?_ (hs k))
  exact le_tsum (f := fun x : { κ // κ ∉ s k } ↦ f x) ⟨κ, hκ⟩

/-- The inclusion of `A^p_α(𝔻^ι)` in `A^q_β(𝔻^ι)`. The two functions with the same power series are
different in general, because the measures are mutually singular when `ι` is infinite. -/
theorem IsPowerSeries.exists_inclusion (hp : 0 < p) (hpq : p ≤ q) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (h : q / β ≤ p / α) (hF : IsPowerSeries α p F a) :
    ∃ G, IsPowerSeries β q G a ∧ polyNorm β q G ≤ polyNorm α p F := by
  obtain ⟨G, hG, hn⟩ := IsPowerSeries.exists_map (β := β) (q := q) (b := a) (hp.trans_le hpq)
    (LinearMap.id : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ) 1
    (fun P ↦ by simpa using polyNorm_le_polyNorm hp hpq hα hβ h P) (fun _ hP ↦ hP) hp hF
  exact ⟨G, hG, by simpa using hn⟩

/-- **Lemma 8**. -/
theorem lemma8 (hF : IsPowerSeries 2 1 F a) :
    ∃ G, IsPowerSeries 4 2 G a ∧ polyNorm 4 2 G ≤ polyNorm 2 1 F := 
  IsPowerSeries.exists_inclusion (β := 4) (q := 2) one_pos one_le_two one_le_two (by norm_num)
    (by norm_num) hF

/-- `‖w^n‖_{A^s_2} = (2 / (ns + 2)) ^ (1 / s)`. -/
private theorem eLpNorm_pow_bergmanMeasure_two {s : ℝ} (hs : 0 < s) (n : ℕ) :
    eLpNorm (fun w : ℂ ↦ w ^ n) (ENNReal.ofReal s) (bergmanMeasure 2) =
      ENNReal.ofReal ((2 / (n * s + 2)) ^ (1 / s)) := by
  have hcirc : IsProbabilityMeasure circleMeasure := by
    have e : bergmanMeasure 1 = circleMeasure := ite_eq_left le_rfl
    exact e ▸ isProbabilityMeasure_bergmanMeasure 1
  have hf : Continuous fun w : ℂ ↦ w ^ n := by fun_prop
  have hF : Measurable fun w : ℂ ↦ ‖w ^ n‖ₑ ^ s := by fun_prop
  have hm : Measurable fun y : ℝ × ℂ ↦ (√(1 - y.1 ^ (1 / ((2 : ℝ) - 1))) : ℂ) * y.2 := by
    fun_prop
  have h1 : ∫⁻ w, ‖w ^ n‖ₑ ^ s ∂bergmanMeasure 2 = ENNReal.ofReal (2 / (n * s + 2)) := by
    have ha : (0 : ℝ) ≤ n * s / 2 := by positivity
    have h2 : ∀ᵐ y ∂(volume.restrict (Icc (0 : ℝ) 1)).prod circleMeasure,
        ‖((√(1 - y.1 ^ (1 / ((2 : ℝ) - 1))) : ℂ) * y.2) ^ n‖ₑ ^ s =
          ENNReal.ofReal ((1 - y.1) ^ (n * s / 2)) := by
      have h3 : ∀ᵐ w ∂circleMeasure, ‖w‖ = 1 := by
        unfold circleMeasure
        refine (ae_map_iff (by
          exact (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable.aemeasurable)
          (measurableSet_eq_fun measurable_norm measurable_const)).2 (ae_of_all _ fun θ ↦ ?_)
        exact Circle.norm_coe _
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (ae_restrict_mem (μ := volume) (measurableSet_Icc (a := (0 : ℝ)) (b := 1))),
        Measure.quasiMeasurePreserving_snd.ae h3] with y hy hy2
      have h4 : 0 ≤ 1 - y.1 := sub_nonneg.2 hy.2
      norm_num only [Real.rpow_one]
      rw [← ofReal_norm, norm_pow, norm_mul, Complex.norm_real, hy2, mul_one,
        Real.norm_of_nonneg (Real.sqrt_nonneg _),
        ENNReal.ofReal_rpow_of_nonneg (by positivity) hs.le, Real.sqrt_eq_rpow,
        ← Real.rpow_mul_natCast h4, ← Real.rpow_mul h4]
      congr 2
      ring
    have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
    rw [bergmanMeasure_eq_map one_lt_two, lintegral_map hF hm, lintegral_congr_ae h2,
      lintegral_prod _ (by fun_prop)]
    simp only [lintegral_const, measure_univ, mul_one]
    have hint : Continuous fun x : ℝ ↦ (1 - x) ^ (n * s / 2) :=
      (continuous_const.sub continuous_id).rpow_const fun _ ↦ Or.inr ha
    rw [← ofReal_integral_eq_lintegral_ofReal hint.integrableOn_Icc
      (ae_restrict_of_forall_mem measurableSet_Icc fun x hx ↦
        Real.rpow_nonneg (sub_nonneg.2 hx.2) _),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
      intervalIntegral.integral_comp_sub_left (fun x : ℝ ↦ x ^ (n * s / 2)), sub_self, sub_zero,
      integral_rpow (Or.inl (by linarith)), Real.one_rpow,
      Real.zero_rpow (by positivity), sub_zero]
    congr 1
    field_simp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hs) ENNReal.ofReal_ne_top
    hf.aestronglyMeasurable, ENNReal.toReal_ofReal hs.le, h1,
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity)]

/-- **Lemma 9**, first part. -/
theorem dilate_contractive_iff (hp : 0 < p) (hpq : p ≤ q) {r : ι → ℝ}
    (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) :
    (∀ P : MvPolynomial ι ℂ, polyNorm 2 q (dilate r (polyFun P)) ≤ polyNorm 2 p (polyFun P)) ↔
      ∀ i, r i ≤ √(p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have e2 : (((3 : ℕ) : ℝ) + 1) / 2 = 2 := by norm_num
  constructor
  · intro h i
    refine le_sqrt_of_contractive (α := 2) one_le_two hp hpq (hr i) fun Q ↦ ?_
    have hX : ∀ Q : Polynomial ℂ, ∀ z : ι → ℂ,
        polyFun (Polynomial.aeval (MvPolynomial.X i) Q) z = Q.eval (z i) := by
      intro Q z
      induction Q using Polynomial.induction_on' with
      | add u v hu hv =>
        simp only [polyFun, map_add, Polynomial.eval_add] at hu hv ⊢
        rw [hu, hv]
      | monomial n c => simp [polyFun]
    have hmp := measurePreserving_eval_infinitePi (fun _ : ι ↦ bergmanMeasure 2) i
    have key : ∀ (s : ℝ) (f : ℂ → ℂ), Continuous f →
        eLpNorm (fun z : ι → ℂ ↦ f (z i)) (ENNReal.ofReal s) (polyMeasure ι 2) =
          eLpNorm f (ENNReal.ofReal s) (bergmanMeasure 2) := fun s f hf ↦
      eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp
    have h1 := h (Polynomial.aeval (MvPolynomial.X i) Q)
    have e3 : dilate r (polyFun (Polynomial.aeval (MvPolynomial.X i) Q)) =
        fun z ↦ Q.eval ((r i : ℂ) * z i) := by
      funext z
      exact hX Q _
    have e4 : polyFun (Polynomial.aeval (MvPolynomial.X i) Q) = fun z ↦ Q.eval (z i) :=
      funext (hX Q)
    rw [e3, e4] at h1
    unfold polyNorm at h1
    rw [key q (fun w ↦ Q.eval ((r i : ℂ) * w)) (by fun_prop),
      key p (fun w ↦ Q.eval w) Q.continuous] at h1
    rwa [bergmanNorm_eval_mul one_le_two hq, bergmanNorm_eval one_le_two hp]
  · intro h P
    have h' := eLpNorm_dilate_le (ι := ι) (q := q) hp hpq (fun _ ↦ bergmanMeasure 2)
      (fun _ ↦ bergmanMeasure 2) r (fun _ ↦ 1) ∅ (fun _ _ ↦ rfl) (fun i Q ↦ by
        have h1 := (weissler_iff (n := 3) (by norm_num) hp hpq (hr i)).2 (h i)
          (fun w ↦ Q.eval w) (differentiableOn_eval Q)
        rw [e2] at h1
        rwa [one_mul, ← bergmanNorm_eval_mul one_le_two hq, ← bergmanNorm_eval one_le_two hp]) P
    simpa [polyNorm, polyMeasure] using h'

/-- **Lemma 9**, second part, with the condition `r_j < 1` for the exceptional indices, which is
missing in the paper. -/
theorem dilate_bounded (hp : 0 < p) (hpq : p ≤ q) {r : ι → ℝ} (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1)
    (hfin : {i | √(p / q) < r i}.Finite) (h1 : ∀ i, √(p / q) < r i → r i < 1) :
    ∃ C : ℝ≥0, ∀ P : MvPolynomial ι ℂ,
      polyNorm 2 q (dilate r (polyFun P)) ≤ C * polyNorm 2 p (polyFun P) := by
  classical
  have hq : 0 < q := hp.trans_le hpq
  set K : ι → ℝ≥0∞ := fun i ↦
    if √(p / q) < r i then ENNReal.ofReal ((1 - r i ^ 2) ^ (-(2 / p))) else 1 with hK
  have h' := fun P ↦ eLpNorm_dilate_le (ι := ι) (q := q) hp hpq (fun _ ↦ bergmanMeasure 2)
    (fun _ ↦ bergmanMeasure 2) r K hfin.toFinset (fun i hi ↦ by
      simp only [hK]
      exact ite_eq_right (by simpa using hi)) (fun i Q ↦ by
      by_cases hi : √(p / q) < r i
      · simp only [hK, ite_eq_left hi]
        have hri := h1 i hi
        have hri0 := (hr i).1
        have hb : ∀ᵐ w ∂bergmanMeasure 2, ‖Q.eval ((r i : ℂ) * w)‖ₑ ≤
            ENNReal.ofReal ((1 - r i ^ 2) ^ (-(2 / p))) *
              eLpNorm (fun w ↦ Q.eval w) (ENNReal.ofReal p) (bergmanMeasure 2) := by
          filter_upwards [ae_norm_le_one_bergmanMeasure 2] with w hw
          have hrw : ‖(r i : ℂ) * w‖ ≤ r i := by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hri0]
            exact mul_le_of_le_one_right hri0 hw
          have h2 := enorm_apply_le_bergmanNorm (α := 2) one_le_two hp (differentiableOn_eval Q)
            (hrw.trans_lt hri)
          rw [bergmanNorm_eval one_le_two hp] at h2
          refine h2.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
          have h3 : 0 < 1 - r i ^ 2 := by nlinarith
          refine Real.rpow_le_rpow_of_nonpos h3 ?_ (neg_nonpos.2 (div_nonneg zero_le_two hp.le))
          nlinarith [norm_nonneg ((r i : ℂ) * w)]
        refine (eLpNorm_le_of_ae_eNorm_bound (by fun_prop) hb).trans_eq ?_
        simp
      · simp only [hK, ite_eq_right hi, one_mul]
        have h2 := (weissler_iff (n := 3) (by norm_num) hp hpq (hr i)).2 (not_lt.1 hi)
          (fun w ↦ Q.eval w) (differentiableOn_eval Q)
        have e2 : (((3 : ℕ) : ℝ) + 1) / 2 = 2 := by norm_num
        rw [e2] at h2
        rwa [← bergmanNorm_eval_mul one_le_two hq, ← bergmanNorm_eval one_le_two hp]) P
  have hfinK : ∏ i ∈ hfin.toFinset, K i ≠ ∞ := ENNReal.prod_ne_top fun i _ ↦ by
    simp only [hK]
    split_ifs
    exacts [ENNReal.ofReal_ne_top, ENNReal.one_ne_top]
  refine ⟨(∏ i ∈ hfin.toFinset, K i).toNNReal, fun P ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hfinK]
  exact h' P

/-- The condition `r_j < 1` in the second part of Lemma 9 is necessary when `p < q`. -/
theorem not_dilate_bounded (hp : 0 < p) (hpq : p < q) {r : ι → ℝ} {i : ι} (hi : r i = 1) :
    ¬ ∃ C : ℝ≥0, ∀ P : MvPolynomial ι ℂ,
      polyNorm 2 q (dilate r (polyFun P)) ≤ C * polyNorm 2 p (polyFun P) := by
  rintro ⟨C, hC⟩
  have hq : 0 < q := hp.trans hpq
  have hmp := measurePreserving_eval_infinitePi (fun _ : ι ↦ bergmanMeasure 2) i
  have hnorm : ∀ (s : ℝ), 0 < s → ∀ n : ℕ,
      polyNorm 2 s (polyFun (MvPolynomial.X i ^ n : MvPolynomial ι ℂ)) =
        ENNReal.ofReal ((2 / (n * s + 2)) ^ (1 / s)) := by
    intro s hs n
    have e : polyFun (MvPolynomial.X i ^ n : MvPolynomial ι ℂ) = fun z ↦ z i ^ n := by
      funext z
      simp [polyFun]
    have hf : Continuous fun w : ℂ ↦ w ^ n := by fun_prop
    rw [e, polyNorm]
    refine (eLpNorm_comp_measurePreserving hf.aestronglyMeasurable hmp).trans ?_
    exact eLpNorm_pow_bergmanMeasure_two hs n
  have key : ∀ n : ℕ, (2 / (n * q + 2) : ℝ) ^ (1 / q) ≤ C * (2 / (n * p + 2)) ^ (1 / p) := by
    intro n
    have h := hC (MvPolynomial.X i ^ n)
    have e : dilate r (polyFun (MvPolynomial.X i ^ n : MvPolynomial ι ℂ)) =
        polyFun (MvPolynomial.X i ^ n) := by
      funext z
      simp [dilate, polyFun, hi]
    rw [e, hnorm q hq, hnorm p hp, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul C.coe_nonneg, ENNReal.ofReal_le_ofReal_iff] at h
    · exact h
    · positivity
  set c : ℝ := (2 / (q + 2)) ^ (1 / q) with hc
  have hc0 : 0 < c := by positivity
  have h1 : ∀ n : ℕ, 1 ≤ n → (n : ℝ) ^ (1 / p - 1 / q) ≤ C * (2 / p) ^ (1 / p) / c := by
    intro n hn
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
    have hn0 : (0 : ℝ) < n := one_pos.trans_le hn1
    have h2 : c * (n : ℝ) ^ (-(1 / q)) ≤ (2 / (n * q + 2)) ^ (1 / q) := by
      rw [Real.rpow_neg hn0.le, ← Real.inv_rpow hn0.le, hc,
        ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by nlinarith)
    have h3 : (2 / (n * p + 2) : ℝ) ^ (1 / p) ≤ (2 / p) ^ (1 / p) * (n : ℝ) ^ (-(1 / p)) := by
      rw [Real.rpow_neg hn0.le, ← Real.inv_rpow hn0.le,
        ← Real.mul_rpow (by positivity) (by positivity)]
      refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
      rw [← div_eq_mul_inv, div_div]
      exact div_le_div_of_nonneg_left zero_le_two (by positivity) (by nlinarith)
    have h4 := h2.trans ((key n).trans (mul_le_mul_of_nonneg_left h3 C.coe_nonneg))
    rw [le_div_iff₀ hc0, Real.rpow_sub hn0]
    rw [Real.rpow_neg hn0.le, Real.rpow_neg hn0.le] at h4
    have hA : 0 < (n : ℝ) ^ (1 / p) := by positivity
    have hB : 0 < (n : ℝ) ^ (1 / q) := by positivity
    rw [div_mul_eq_mul_div, div_le_iff₀ hB]
    have h5 := mul_le_mul_of_nonneg_right h4 (mul_pos hA hB).le
    field_simp at h5
    linarith
  have h6 : 0 < 1 / p - 1 / q := sub_pos.2 (one_div_lt_one_div_of_lt hp hpq)
  have h7 := (tendsto_rpow_atTop h6).comp (tendsto_natCast_atTop_atTop (R := ℝ))
  obtain ⟨n, hn, hn1⟩ := ((h7.eventually_gt_atTop (C * (2 / p) ^ (1 / p) / c)).and
    (eventually_ge_atTop 1)).exists
  exact absurd (h1 n hn1) (not_le.2 hn)

/-- Lemma 9 for all the functions of the space. -/
theorem IsPowerSeries.exists_dilate (hp : 0 < p) (hpq : p ≤ q) {r : ι → ℝ} {C : ℝ≥0}
    (hC : ∀ P : MvPolynomial ι ℂ,
      polyNorm 2 q (dilate r (polyFun P)) ≤ C * polyNorm 2 p (polyFun P))
    (hF : IsPowerSeries 2 p F a) :
    ∃ G, IsPowerSeries 2 q G (fun κ ↦ a κ * κ.prod fun i k ↦ (r i : ℂ) ^ k) ∧
      polyNorm 2 q G ≤ C * polyNorm 2 p F := by
  refine IsPowerSeries.exists_map (β := 2) (q := q) (hp.trans_le hpq) (dilateLin r) C
    (fun P ↦ by rw [polyFun_dilateLin]; exact hC P) (fun P hP κ ↦ ?_) hp hF
  simp_rw [coeff_dilateLin]
  exact (hP κ).mul_const _

end ContractiveBergman
