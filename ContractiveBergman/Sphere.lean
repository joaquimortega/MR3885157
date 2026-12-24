/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Carlen
public import ContractiveBergman.Sphere.Projection
public import ContractiveBergman.Sphere.Subharmonic

/-!
# Hypercontractivity of the dilations: Theorem 6 and Lemma 7

For `α = (n + 1) / 2`, `n = 1, 2, …`, the dilation `f ↦ f(r ·)` is a contraction from `A^p_α(𝔻)`
to `A^q_α(𝔻)`, `p ≤ q`, if and only if `r ≤ √(p/q)` (`weissler_iff`; Theorem 6 of Bayart, Brevig,
Haimi, Ortega-Cerdà and Perfekt, Trans. Amer. Math. Soc. 371 (2019)). Sufficiency: Lemma 7
transfers the inequality to the sphere `𝕊^n`, where it is the hypercontractivity of
`SphereAux.exp_hypercontractive` for `½ log (|f|² + ε)`. Necessity (`le_sqrt_of_contractive`, all
`α ≥ 1`): compare the first order terms of the norms of the dilations of `1 + z w`.
See `blueprint/M04_Sphere.md`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

/-- **Lemma 7**: the image of the surface measure of `𝕊^n`, `n = m + 1 ≥ 1`, under the map
`x ↦ x₁ + i x₂` is `m_{(n+1)/2}`. -/
theorem map_sphereMeasure (m : ℕ) :
    (sphereMeasure (m + 1)).map (fun x ↦ ((x.val 0 : ℝ) + (x.val 1 : ℝ) * Complex.I : ℂ)) =
      bergmanMeasure ((m + 2) / 2) :=
  Projection.map_sphereMeasure m

namespace Weissler

/-- The regularization `½ log (|f|² + ε)` in the variables of `ℝ^N`. -/
theorem laplacian_comp_coisometry {m : ℕ} {φ : ℂ → ℝ}
    (L : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] ℂ)
    (hL0 : L (EuclideanSpace.single 0 1) = 1) (hL1 : L (EuclideanSpace.single 1 1) = Complex.I)
    (hL : ∀ i : Fin m, L (EuclideanSpace.single i.succ.succ 1) = 0)
    {x : EuclideanSpace ℝ (Fin (m + 2))} (hφ : ContDiffAt ℝ 2 φ (L x)) :
    Laplacian.laplacian (fun y ↦ φ (L y)) x = Laplacian.laplacian φ (L x) := by
  have hev : fderiv ℝ (fun y ↦ φ (L y)) =ᶠ[𝓝 x]
      fun y ↦ (fderiv ℝ φ (L y)).comp L := by
    have : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ φ (L y) :=
      L.continuous.continuousAt.eventually
        ((hφ.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt two_ne_zero)
    filter_upwards [this] with y hy
    exact (hy.hasFDerivAt.comp y L.hasFDerivAt).fderiv
  have hd : HasFDerivAt (fderiv ℝ φ) (fderiv ℝ (fderiv ℝ φ) (L x)) (L x) :=
    ((hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hDD := (((ContinuousLinearMap.compL ℝ (EuclideanSpace ℝ (Fin (m + 2))) ℂ ℝ).flip
    L).hasFDerivAt.comp x (hd.comp x L.hasFDerivAt)).congr_of_eventuallyEq hev
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_orthonormalBasis (EuclideanSpace.basisFun (Fin (m + 2))
      ℝ),
    TauCeti.laplacian_eq_sum_fderiv_fderiv_orthonormalBasis Complex.orthonormalBasisOneI,
        hDD.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, EuclideanSpace.basisFun_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two, ← add_assoc]
  simp [hL0, hL1, hL]

/-- The projection `x ↦ x₀ + i x₁` as a linear map. -/
noncomputable def projL (m : ℕ) : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin (m + 2) ↦ ℝ) 0) +
    Complex.I • Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin (m + 2) ↦ ℝ) 1)

/-- The formula for `projL`. -/
theorem projL_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 2))) :
    projL m x = (x 0 : ℝ) + (x 1 : ℝ) * Complex.I := by
  simp [projL, mul_comm]

/-- The projection does not increase the norm. -/
theorem norm_projL_le (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 2))) : ‖projL m x‖ ≤ ‖x‖ := by
  have h := Projection.norm_sq_split x
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  rw [h, projL_apply, Projection.proj]
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Theorem 6 on the sphere, for the regularized function. -/
theorem sphere_regularized {m : ℕ} {p q r ε : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hr : r ∈ Icc (0 : ℝ) 1) (hr2 : r ^ 2 ≤ p / q) (hε : 0 < ε) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
        (‖f (r * projL m ξ.val)‖ ^ 2 + ε) ^ (q / 2) ∂sphereMeasure (m + 1)) ^ (1 / q) ≤
      (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
        (‖f (projL m ξ.val)‖ ^ 2 + ε) ^ (p / 2) ∂sphereMeasure (m + 1)) ^ (1 / p) := by
  set h : EuclideanSpace ℝ (Fin (m + 2)) → ℝ :=
    fun x ↦ 1 / 2 * Real.log (Carlen.regNormSq f ε (projL m x)) with hh
  have hF := Carlen.regNormSq_pos f hε
  have hmem : ∀ x : EuclideanSpace ℝ (Fin (m + 2)), ‖x‖ ≤ 1 → projL m x ∈ closedBall (0 : ℂ) 1 :=
    fun x hx ↦ mem_closedBall_zero_iff.2 ((norm_projL_le m x).trans hx)
  have hc : ContinuousOn h (closedBall 0 1) := by
    refine continuousOn_const.mul (ContinuousOn.log ?_ fun x _ ↦ (hF _).ne')
    exact (Carlen.continuousOn_regNormSq hf ε).comp (projL m).continuous.continuousOn fun x hx ↦
      hmem x (mem_closedBall_zero_iff.1 hx)
  have hlog : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      ContDiffAt ℝ 2 (fun w ↦ Real.log (Carlen.regNormSq f ε w)) (projL m x) := fun x hx ↦ by
    have han := hf _ (hmem x (mem_ball_zero_iff.1 hx).le)
    exact (((han.contDiffAt.restrict_scalars ℝ).norm_sq ℝ).add contDiffAt_const).log (hF _).ne'
  have hφ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      ContDiffAt ℝ 2 (fun w ↦ 1 / 2 * Real.log (Carlen.regNormSq f ε w)) (projL m x) := fun x hx ↦
    contDiffAt_const.mul (hlog x hx)
  have h2 : ContDiffOn ℝ 2 h (ball 0 1) := fun x hx ↦
    ((hφ x hx).comp x (projL m).contDiff.contDiffAt).contDiffWithinAt
  have hΔ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      0 ≤ Laplacian.laplacian h x := fun x hx ↦ by
    have h1 := laplacian_comp_coisometry (φ := fun w ↦ 1 / 2 * Real.log (Carlen.regNormSq f ε w))
      (projL m) (by simp [projL_apply]) (by simp [projL_apply])
      (fun i ↦ by simp [projL_apply, (Fin.succ_succ_ne_one i).symm]) (hφ x hx)
    have h3 := InnerProductSpace.laplacian_smul (1 / 2 : ℝ) (hlog x hx)
    have han := hf _ (hmem x (mem_ball_zero_iff.1 hx).le)
    rw [Carlen.laplacian_log_regNormSq han hε] at h3
    rw [hh, h1]
    refine le_of_le_of_eq ?_ h3.symm
    exact mul_nonneg (by norm_num) (div_nonneg (by positivity) (sq_nonneg _))
  have key := SphereAux.exp_hypercontractive hp hpq hr hr2 hc h2 hΔ
  have hexp : ∀ (s : ℝ) (w : ℂ), Real.exp (s * (1 / 2 * Real.log (Carlen.regNormSq f ε w))) =
      (‖f w‖ ^ 2 + ε) ^ (s / 2) := fun s w ↦ by
    rw [show ‖f w‖ ^ 2 + ε = Carlen.regNormSq f ε w from rfl, Real.rpow_def_of_pos (hF w)]
    congr 1
    ring
  have hr' : ∀ x : EuclideanSpace ℝ (Fin (m + 2)), projL m (r • x) = r * projL m x := fun x ↦ by
    rw [map_smul, Complex.real_smul]
  simp only [hh, hexp, hr'] at key
  have hpos : ∀ (s : ℝ) (g : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 → ℂ),
      (∀ ξ, ‖g ξ‖ ≤ 1) → Continuous g →
      0 < ∫ ξ, (‖f (g ξ)‖ ^ 2 + ε) ^ (s / 2) ∂sphereMeasure (m + 1) := fun s g hg hgc ↦ by
    refine SphereAux.integral_sphereMeasure_pos ?_ fun ξ ↦ Real.rpow_pos_of_pos (hF (g ξ)) _
    refine Continuous.rpow_const ?_ fun ξ ↦ Or.inl (hF (g ξ)).ne'
    exact (Carlen.continuousOn_regNormSq hf ε).comp_continuous hgc fun ξ ↦
      mem_closedBall_zero_iff.2 (hg ξ)
  have hn : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, ‖projL m ξ.val‖ ≤ 1 := fun ξ ↦
    (norm_projL_le m _).trans (norm_eq_of_mem_sphere ξ).le
  have h1 := hpos p (fun ξ ↦ projL m ξ.val) hn
    ((projL m).continuous.comp continuous_subtypeVal)
  have h2' := hpos q (fun ξ ↦ r * projL m ξ.val) (fun ξ ↦ by
      rw [norm_mul, Complex.norm_of_nonneg hr.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans (hn ξ))
    (continuous_const.mul ((projL m).continuous.comp continuous_subtypeVal))
  rw [Real.rpow_def_of_pos h1, Real.rpow_def_of_pos h2', Real.exp_le_exp, mul_comm,
    mul_comm (Real.log _)]
  exact key

/-- The integral of `(|g|² + ε)^{s/2}` is continuous in `ε ≥ 0`. -/
theorem tendsto_integral_regularized {X : Type*} [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [BorelSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] {g : X → ℂ} (hg : Continuous g) {s : ℝ} (hs : 0 < s) :
    Tendsto (fun n : ℕ ↦ ∫ x, (‖g x‖ ^ 2 + 1 / (n + 1)) ^ (s / 2) ∂μ) atTop
      (𝓝 (∫ x, ‖g x‖ ^ s ∂μ)) := by
  set F : ℝ → X → ℝ := fun e x ↦ (‖g x‖ ^ 2 + max e 0) ^ (s / 2) with hF
  have hFc : Continuous (Function.uncurry F) := by
    refine Continuous.rpow_const ?_ fun _ ↦ Or.inr (by positivity)
    exact ((hg.comp continuous_snd).norm.pow 2).add (continuous_fst.max continuous_const)
  have h := continuous_parametric_integral_of_continuous (μ := μ) hFc isCompact_univ
  simp only [Measure.restrict_univ] at h
  have h0 := (h.tendsto 0).comp (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
  have e0 : ∫ x, F 0 x ∂μ = ∫ x, ‖g x‖ ^ s ∂μ := by
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    simp only [hF, max_self, add_zero]
    rw [← Real.rpow_natCast_mul (norm_nonneg _)]
    congr 1
    push_cast
    ring
  rw [e0] at h0
  refine h0.congr fun n ↦ ?_
  simp only [Function.comp_apply, hF]
  rw [max_eq_left (by positivity)]

/-- Theorem 6 for functions analytic in a neighbourhood of the closed disc. -/
theorem eLpNorm_dilate_le_of_analytic {m : ℕ} {p q r : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hr : r ∈ Icc (0 : ℝ) 1) (hr2 : r ^ 2 ≤ p / q) {f : ℂ → ℂ}
    (hf : AnalyticOnNhd ℂ f (closedBall 0 1)) :
    eLpNorm (fun w ↦ f (r * w)) (ENNReal.ofReal q) (bergmanMeasure ((m + 2) / 2)) ≤
      eLpNorm f (ENNReal.ofReal p) (bergmanMeasure ((m + 2) / 2)) := by
  have hq : 0 < q := hp.trans_le hpq
  set α : ℝ := (m + 2) / 2
  have hmap : (sphereMeasure (m + 1)).map
      (fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦ projL m ξ.val) =
        bergmanMeasure α := by
    simp only [projL_apply]
    exact map_sphereMeasure m
  have hπ : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦ projL m ξ.val :=
    (projL m).continuous.comp continuous_subtypeVal
  have hn : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1, ‖projL m ξ.val‖ ≤ 1 := fun ξ ↦
    (norm_projL_le m _).trans (norm_eq_of_mem_sphere ξ).le
  have key : ∀ {g : ℂ → ℂ}, ContinuousOn g (closedBall 0 1) → ∀ {s : ℝ}, 0 < s →
      eLpNorm g (ENNReal.ofReal s) (bergmanMeasure α) =
        ENNReal.ofReal ((∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
          ‖g (projL m ξ.val)‖ ^ s ∂sphereMeasure (m + 1)) ^ (1 / s)) := by
    intro g hg s hs
    have hgm : AEStronglyMeasurable g (bergmanMeasure α) :=
      aestronglyMeasurable_bergmanMeasure hg
    have hgc : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
        g (projL m ξ.val) :=
      hg.comp_continuous hπ fun ξ ↦ mem_closedBall_zero_iff.2 (hn ξ)
    rw [← hmap] at hgm ⊢
    rw [eLpNorm_map_measure hgm hπ.aemeasurable]
    have hmem : MemLp (g ∘ fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
        projL m ξ.val) (ENNReal.ofReal s) (sphereMeasure (m + 1)) :=
      hgc.memLp_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [hmem.eLpNorm_eq_integral_rpow_norm (ENNReal.ofReal_pos.2 hs).ne' ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hs.le, one_div]
    rfl
  have hfr : ContinuousOn (fun w ↦ f (r * w)) (closedBall 0 1) := by
    refine hf.continuousOn.comp (continuous_const.mul continuous_id).continuousOn fun w hw ↦ ?_
    rw [mem_closedBall_zero_iff] at hw ⊢
    rw [norm_mul, Complex.norm_of_nonneg hr.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans hw
  rw [key hfr hq, key hf.continuousOn hp]
  refine ENNReal.ofReal_le_ofReal ?_
  have hgr : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
      f (r * projL m ξ.val) :=
    hfr.comp_continuous hπ fun ξ ↦ mem_closedBall_zero_iff.2 (hn ξ)
  have hg1 : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 ↦
      f (projL m ξ.val) :=
    hf.continuousOn.comp_continuous hπ fun ξ ↦ mem_closedBall_zero_iff.2 (hn ξ)
  have h1 := (tendsto_integral_regularized (sphereMeasure (m + 1)) hgr hq).rpow_const
    (p := 1 / q) (Or.inr (by positivity))
  have h2 := (tendsto_integral_regularized (sphereMeasure (m + 1)) hg1 hp).rpow_const
    (p := 1 / p) (Or.inr (by positivity))
  exact le_of_tendsto_of_tendsto' h1 h2 fun n ↦
    sphere_regularized hp hpq hr hr2 (by positivity) hf

/-! ### Necessity of the condition -/

/-- The coefficients of `‖(1 + z w)^{s/2}‖²` in `A²_α`, as a power series in `t = |z|²`. -/
noncomputable def phiSeriesCoeff (α s : ℝ) (j : ℕ) : ℝ :=
    binomCoeff (-(s / 2)) j ^ 2 / binomCoeff α j

/-- The power series `Φ_s(t) = ∑ⱼ b_j(s)² t^j / c_α(j)`, `b_j` the coefficients of
`(1 - w)^{s/2}`. -/
noncomputable def phiSeries (α s t : ℝ) : ℝ := ∑' j, phiSeriesCoeff α s j * t ^ j

/-- The coefficients of `Φ_s` are nonnegative. -/
theorem phiSeriesCoeff_nonneg {α : ℝ} (hα : 1 ≤ α) (s : ℝ) (j : ℕ) : 0 ≤ phiSeriesCoeff α s j :=
  div_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_binomCoeff hα j))

/-- The series `Φ_s` converges for `0 ≤ t < 1`. -/
theorem summable_phiSeries {α : ℝ} (hα : 1 ≤ α) (s : ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Summable fun j ↦ phiSeriesCoeff α s j * t ^ j := by
  set x := √t with hx
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hx1 : x < 1 := (Real.sqrt_lt' one_pos).2 (by simpa using ht.2)
  have hsum : Summable fun j ↦ ‖(binomCoeff (-(s / 2)) j : ℂ) * (x : ℂ) ^ j‖ :=
    (hasSum_binomCoeff (-(s / 2)) (w := (x : ℂ))
      (by rwa [Complex.norm_of_nonneg hx0])).summable.norm
  refine hsum.of_norm_bounded_eventually_nat ?_
  filter_upwards [hsum.tendsto_atTop_zero.eventually (eventually_le_nhds one_pos)] with j hj
  have h1 := one_le_binomCoeff hα j
  have e : ‖(binomCoeff (-(s / 2)) j : ℂ) * (x : ℂ) ^ j‖ ^ 2 =
      binomCoeff (-(s / 2)) j ^ 2 * t ^ j := by
    rw [norm_mul, norm_pow, Complex.norm_real, Complex.norm_of_nonneg hx0, mul_pow,
      Real.norm_eq_abs, sq_abs, ← pow_mul, mul_comm j 2, pow_mul, hx, Real.sq_sqrt ht.1]
  rw [Real.norm_of_nonneg (mul_nonneg (phiSeriesCoeff_nonneg hα s j) (pow_nonneg ht.1 _))]
  calc phiSeriesCoeff α s j * t ^ j
      ≤ binomCoeff (-(s / 2)) j ^ 2 * t ^ j := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht.1 _)
        exact div_le_self (sq_nonneg _) h1
    _ = ‖(binomCoeff (-(s / 2)) j : ℂ) * (x : ℂ) ^ j‖ ^ 2 := e.symm
    _ ≤ ‖(binomCoeff (-(s / 2)) j : ℂ) * (x : ℂ) ^ j‖ := by
        rw [sq]
        exact mul_le_of_le_one_left (norm_nonneg _) hj

/-- `‖1 + z w‖_{α,s}^s = Φ_s(|z|²)`. -/
theorem bergmanNorm_one_add_rpow {α s : ℝ} (hα : 1 ≤ α) (hs : 0 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    bergmanNorm α s (fun w ↦ 1 + z * w) ^ s = ENNReal.ofReal (phiSeries α s (‖z‖ ^ 2)) := by
  have hslit : ∀ w ∈ closedBall (0 : ℂ) 1, 1 + z * w ∈ Complex.slitPlane := fun w hw ↦ by
    refine Complex.mem_slitPlane_of_norm_lt_one ?_
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.1 hw)).trans_lt hz
  set G : ℂ → ℂ := fun w ↦ (1 + z * w) ^ ((s / 2 : ℝ) : ℂ) with hG
  have hGd : ∀ w ∈ closedBall (0 : ℂ) 1, DifferentiableAt ℂ G w := fun w hw ↦
    ((differentiableAt_fun_id.const_mul z).const_add 1).cpow (differentiableAt_const _)
      (hslit w hw)
  have hg : DifferentiableOn ℂ (fun w ↦ 1 + z * w) (ball 0 1) :=
    ((differentiable_id.const_mul z).const_add 1).differentiableOn
  have hgc : ContinuousOn (fun w : ℂ ↦ 1 + z * w) (closedBall 0 1) := by fun_prop
  have hN : bergmanNorm α 2 G = bergmanNorm α s (fun w ↦ 1 + z * w) ^ (s / 2) := by
    rw [bergmanNorm_eq_of_continuousOn hα two_pos
        (fun w hw ↦ (hGd w (ball_subset_closedBall hw)).differentiableWithinAt)
        (fun w hw ↦ (hGd w hw).continuousAt.continuousWithinAt),
      bergmanNorm_eq_of_continuousOn hα hs hg hgc]
    have hGm : AEStronglyMeasurable G (bergmanMeasure α) :=
      aestronglyMeasurable_bergmanMeasure fun w hw ↦ (hGd w hw).continuousAt.continuousWithinAt
    have h1 : eLpNorm G (ENNReal.ofReal 2) (bergmanMeasure α) =
        eLpNorm (fun w ↦ ‖1 + z * w‖ ^ (s / 2)) (ENNReal.ofReal 2) (bergmanMeasure α) := by
      rw [← eLpNorm_norm G hGm]
      congr 1
      funext w
      exact Complex.norm_cpow_real _ _
    rw [h1, eLpNorm_norm_rpow _ (aestronglyMeasurable_bergmanMeasure hgc) (by positivity),
        ← ENNReal.ofReal_mul two_pos.le,
      mul_div_cancel₀ s two_ne_zero]
  have hsum : ∀ w ∈ ball (0 : ℂ) 1, HasSum
      (fun j ↦ ((binomCoeff (-(s / 2)) j : ℂ) * (-z) ^ j) * w ^ j) (G w) := fun w hw ↦ by
    have h := hasSum_binomCoeff (-(s / 2)) (w := -z * w) (by
      rw [norm_mul, norm_neg]
      exact (mul_le_of_le_one_right (norm_nonneg _) (mem_ball_zero_iff.1 hw).le).trans_lt hz)
    have e : (1 - -z * w) ^ (-((-(s / 2) : ℝ) : ℂ)) = G w := by
      rw [hG]
      push_cast
      rw [neg_neg, neg_mul, sub_neg_eq_add]
    rw [e] at h
    simpa only [mul_pow, mul_assoc] using h
  have h2 := bergmanNorm_two_sq hα hsum
  rw [hN, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show s / 2 * ((2 : ℕ) : ℝ) = s by push_cast; ring] at h2
  have ht : ‖z‖ ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg _, sub_pos.1 (one_sub_sq_norm_pos hz)⟩
  rw [h2, phiSeries, ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ mul_nonneg (phiSeriesCoeff_nonneg hα s j) (pow_nonneg ht.1 _))
        (summable_phiSeries hα s ht)]
  refine tsum_congr fun j ↦ ?_
  have h1 := zero_lt_one.trans_le (one_le_binomCoeff hα j)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_div_of_pos h1]
  congr 1
  rw [phiSeriesCoeff, norm_mul, norm_pow, norm_neg, Complex.norm_real, mul_pow, Real.norm_eq_abs,
    sq_abs, ← pow_mul, mul_comm j 2, pow_mul]
  ring

/-- The constant coefficient of `Φ_s`. -/
theorem phiSeriesCoeff_zero (α s : ℝ) : phiSeriesCoeff α s 0 = 1 := by simp [phiSeriesCoeff,
    binomCoeff]

/-- The linear coefficient of `Φ_s`. -/
theorem phiSeriesCoeff_one (α s : ℝ) : phiSeriesCoeff α s 1 = s ^ 2 / (4 * α) := by
  simp only [phiSeriesCoeff, binomCoeff, Finset.prod_range_one, Nat.cast_zero, add_zero, zero_add,
    div_one]
  ring

/-- `Φ_s(0) = 1` and `Φ_s'(0) = s² / (4α)`. -/
theorem hasDerivWithinAt_phiSeries {α : ℝ} (hα : 1 ≤ α) (s : ℝ) :
    phiSeries α s 0 = 1 ∧ HasDerivWithinAt (phiSeries α s) (s ^ 2 / (4 * α)) (Ici 0) 0 := by
  have h0 : phiSeries α s 0 = 1 := by
    rw [phiSeries, tsum_eq_single 0 fun j hj ↦ by rw [zero_pow hj, mul_zero], phiSeriesCoeff_zero,
        pow_zero,
      mul_one]
  refine ⟨h0, ?_⟩
  set T : ℝ → ℝ := fun t ↦ ∑' j, phiSeriesCoeff α s (j + 2) * t ^ j with hT
  have hsplit : ∀ t ∈ Ico (0 : ℝ) 1, phiSeries α s t = 1 + s ^ 2 / (4 * α) * t + t ^ 2 * T t := by
    intro t ht
    rw [phiSeries, ← (summable_phiSeries hα s ht).sum_add_tsum_nat_add 2, Finset.sum_range_succ,
      Finset.sum_range_one, phiSeriesCoeff_zero, phiSeriesCoeff_one, pow_zero, mul_one, pow_one, hT,
      ← tsum_mul_left]
    congr 1
    exact tsum_congr fun j ↦ by ring
  have hsumT : Summable fun j ↦ phiSeriesCoeff α s (j + 2) * (1 / 2 : ℝ) ^ j := by
    have h := (summable_nat_add_iff 2).2 (summable_phiSeries hα s (t := 1 / 2) (by norm_num))
    refine (h.mul_left 4).congr fun j ↦ ?_
    rw [pow_add]
    ring
  have hTb : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ‖T t‖ ≤ T (1 / 2) := fun t ht ↦ by
    have hle : ∀ j, phiSeriesCoeff α s (j + 2) * t ^ j ≤ phiSeriesCoeff α s (j + 2) * (1 / 2) ^ j :=
      fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 j)
        (phiSeriesCoeff_nonneg hα s _)
    have h0' : ∀ j, 0 ≤ phiSeriesCoeff α s (j + 2) * t ^ j := fun j ↦
      mul_nonneg (phiSeriesCoeff_nonneg hα s _) (pow_nonneg ht.1 _)
    rw [Real.norm_of_nonneg (tsum_nonneg h0')]
    exact (hsumT.of_nonneg_of_le h0' hle).tsum_le_tsum hle hsumT
  rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left]
  have hev : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) (1 / 2) := Ioo_mem_nhdsGT (by norm_num)
  have hrem : Tendsto (fun t ↦ t * T t) (𝓝[>] 0) (𝓝 0) := by
    refine squeeze_zero_norm' (a := fun t ↦ t * T (1 / 2)) (hev.mono fun t ht ↦ ?_) ?_
    · rw [norm_mul, Real.norm_of_nonneg ht.1.le]
      exact mul_le_mul_of_nonneg_left (hTb t ⟨ht.1.le, ht.2.le⟩) ht.1.le
    · have h : Tendsto (fun t : ℝ ↦ t * T (1 / 2)) (𝓝 0) (𝓝 (0 * T (1 / 2))) :=
        tendsto_id.mul_const _
      rw [zero_mul] at h
      exact h.mono_left nhdsWithin_le_nhds
  have h := hrem.const_add (s ^ 2 / (4 * α))
  rw [add_zero] at h
  refine h.congr' (hev.mono fun t ht ↦ ?_)
  have ht0 : t ≠ 0 := ht.1.ne'
  rw [slope_def_field, hsplit t ⟨ht.1.le, ht.2.trans (by norm_num)⟩, h0, sub_zero]
  field_simp
  ring

/-- `Φ_s(t) ≥ 1` for `0 ≤ t < 1`. -/
private lemma one_le_phiSeries {α : ℝ} (hα : 1 ≤ α) (s : ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    1 ≤ phiSeries α s t := by
  have := (summable_phiSeries hα s ht).le_tsum 0 fun j _ ↦
    mul_nonneg (phiSeriesCoeff_nonneg hα s j) (pow_nonneg ht.1 _)
  rwa [phiSeriesCoeff_zero, pow_zero, mul_one] at this

/-- The norm of `1 + z w` as the `s`-th root of `Φ_s(|z|²)`. -/
private lemma bergmanNorm_one_add {α s : ℝ} (hα : 1 ≤ α) (hs : 0 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    bergmanNorm α s (fun w ↦ 1 + z * w) = ENNReal.ofReal (phiSeries α s (‖z‖ ^ 2) ^ (1 / s)) := by
  have ht : ‖z‖ ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg _, sub_pos.1 (one_sub_sq_norm_pos hz)⟩
  rw [← ENNReal.ofReal_rpow_of_nonneg (zero_le_one.trans (one_le_phiSeries hα s ht))
      (by positivity),
    ← bergmanNorm_one_add_rpow hα hs hz, ← ENNReal.rpow_mul, mul_one_div_cancel hs.ne',
    ENNReal.rpow_one]

/-- The contraction property for the polynomials `1 + z w` in terms of the series `Φ`. -/
private lemma log_phiSeries_le_of_contractive {α p q r : ℝ} (hα : 1 ≤ α) (hp : 0 < p) (hq : 0 < q)
    (hr : r ∈ Icc (0 : ℝ) 1)
    (h : ∀ P : Polynomial ℂ, bergmanNorm α q (fun w ↦ P.eval (r * w)) ≤ bergmanNorm α p P.eval)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    1 / q * Real.log (phiSeries α q (r ^ 2 * t)) ≤ 1 / p * Real.log (phiSeries α p t) := by
  set z : ℂ := (√t : ℂ)
  have hzn : ‖z‖ = √t := Complex.norm_of_nonneg (Real.sqrt_nonneg _)
  have hz1 : ‖z‖ < 1 := by
    rw [hzn]
    exact (Real.sqrt_lt' one_pos).2 (by simpa using ht.2)
  have hrz : ‖(r : ℂ) * z‖ = r * √t := by
    rw [norm_mul, hzn, Complex.norm_of_nonneg hr.1]
  have hrz1 : ‖(r : ℂ) * z‖ < 1 := by
    rw [hrz, ← hzn]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr.2).trans_lt hz1
  have hP := h (Polynomial.C z * Polynomial.X + 1)
  have e1 : (fun w : ℂ ↦ (Polynomial.C z * Polynomial.X + 1).eval ((r : ℂ) * w)) =
      fun w ↦ 1 + (r : ℂ) * z * w := by
    funext w
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    ring
  have e2 : (Polynomial.C z * Polynomial.X + 1).eval = fun w ↦ 1 + z * w := by
    funext w
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
      Polynomial.eval_one]
    ring
  have hr2t : r ^ 2 * t ∈ Ico (0 : ℝ) 1 :=
    ⟨mul_nonneg (sq_nonneg _) ht.1.le,
      (mul_le_of_le_one_left ht.1.le (pow_le_one₀ hr.1 hr.2)).trans_lt ht.2⟩
  have hA := zero_lt_one.trans_le (one_le_phiSeries hα q hr2t)
  have hB := zero_lt_one.trans_le (one_le_phiSeries hα p ⟨ht.1.le, ht.2⟩)
  rw [e1, e2, bergmanNorm_one_add hα hq hrz1, bergmanNorm_one_add hα hp hz1, hrz, hzn, mul_pow,
    Real.sq_sqrt ht.1.le, ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg hB.le _)] at hP
  have := Real.log_le_log (Real.rpow_pos_of_pos hA _) hP
  rwa [Real.log_rpow hA, Real.log_rpow hB] at this

/-- The derivative of `t ↦ log Φ_s(ct) / s` at `0`, for `c ≥ 0`. -/
private lemma hasDerivWithinAt_log_phiSeries {α : ℝ} (hα : 1 ≤ α) (s : ℝ) {c : ℝ} (hc : 0 ≤ c) :
    HasDerivWithinAt (fun t ↦ 1 / s * Real.log (phiSeries α s (c * t)))
      (1 / s * (s ^ 2 / (4 * α) * c)) (Ici 0) 0 := by
  obtain ⟨h0, hd⟩ := hasDerivWithinAt_phiSeries hα s
  have hin : HasDerivWithinAt (fun t : ℝ ↦ c * t) c (Ici 0) 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).const_mul c).hasDerivWithinAt
  have h1 := hd.comp_of_eq (0 : ℝ) hin (fun t ht ↦ mul_nonneg hc ht) (mul_zero _).symm
  have h2 := (h1.log (by simp [h0])).const_mul (1 / s)
  simpa [h0] using h2

end Weissler

/-- The condition of Theorem 6 is necessary for every `α ≥ 1`. -/
theorem le_sqrt_of_contractive {α p q r : ℝ} (hα : 1 ≤ α) (hp : 0 < p) (hpq : p ≤ q)
    (hr : r ∈ Icc (0 : ℝ) 1)
    (h : ∀ P : Polynomial ℂ, bergmanNorm α q (fun w ↦ P.eval (r * w)) ≤ bergmanNorm α p P.eval) :
    r ≤ √(p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  -- compare the derivatives at `0` of the two sides of the inequality for `1 + z w`
  have hL := Weissler.hasDerivWithinAt_log_phiSeries hα q (sq_nonneg r)
  have hR := Weissler.hasDerivWithinAt_log_phiSeries hα p zero_le_one
  simp only [one_mul, mul_one] at hR
  have hle : 1 / q * (q ^ 2 / (4 * α) * r ^ 2) ≤ 1 / p * (p ^ 2 / (4 * α)) := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hL hR
    refine le_of_tendsto_of_tendsto hL hR ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [slope_def_field, slope_def_field, mul_zero, (Weissler.hasDerivWithinAt_phiSeries hα q).1,
      (Weissler.hasDerivWithinAt_phiSeries hα p).1]
    simp only [Real.log_one, mul_zero, sub_zero]
    exact div_le_div_of_nonneg_right
      (Weissler.log_phiSeries_le_of_contractive hα hp hq hr h ht) ht.1.le
  refine (Real.le_sqrt hr.1 (div_nonneg hp.le hq.le)).2 ?_
  rw [le_div_iff₀ hq]
  have e1 : 1 / q * (q ^ 2 / (4 * α) * r ^ 2) = r ^ 2 * q / (4 * α) := by
    field_simp
  have e2 : 1 / p * (p ^ 2 / (4 * α)) = p / (4 * α) := by
    field_simp
  rw [e1, e2] at hle
  exact (div_le_div_iff_of_pos_right (by positivity)).1 hle

/-- **Theorem 6**: for `α = (n + 1)/2`, `n = 1, 2, …`, the operator `P_r` is a contraction from
`A^p_α(𝔻)` to `A^q_α(𝔻)` if and only if `r ≤ √(p/q)`. -/
theorem weissler_iff {n : ℕ} (hn : 1 ≤ n) {p q r : ℝ} (hp : 0 < p) (hpq : p ≤ q)
    (hr : r ∈ Icc (0 : ℝ) 1) :
    (∀ f : ℂ → ℂ, DifferentiableOn ℂ f (ball 0 1) →
      bergmanNorm ((n + 1) / 2) q (fun w ↦ f (r * w)) ≤ bergmanNorm ((n + 1) / 2) p f) ↔
      r ≤ √(p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hn
  constructor
  · intro h
    exact le_sqrt_of_contractive (by linarith) hp hpq hr
      fun P ↦ h _ P.differentiable.differentiableOn
  · intro hrpq f hf
    have hr2 : r ^ 2 ≤ p / q := (Real.le_sqrt hr.1 (div_nonneg hp.le hq.le)).1 hrpq
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have hα : (((m + 1 : ℕ) : ℝ) + 1) / 2 = ((m : ℝ) + 2) / 2 := by
      push_cast
      ring
    rw [hα]
    refine iSup₂_le fun s hs ↦ ?_
    have hfs : AnalyticOnNhd ℂ (fun w ↦ f (s * w)) (closedBall 0 1) := fun w hw ↦
      (hf.analyticAt (isOpen_ball.mem_nhds
        (mapsTo_mul_closedBall (Ioo_subset_Ico_self hs) hw))).comp_of_eq
        (analyticAt_const.mul analyticAt_id) rfl
    have h1 := Weissler.eLpNorm_dilate_le_of_analytic (m := m) hp hpq hr hr2 hfs
    have e : (fun w ↦ f (r * (s * w))) = fun w ↦ f (s * (r * w)) := by
      funext w
      rw [mul_left_comm]
    rw [e]
    refine h1.trans ?_
    exact le_iSup₂ (f := fun s (_ : s ∈ Ioo (0 : ℝ) 1) ↦
      eLpNorm (fun w ↦ f (s * w)) (ENNReal.ofReal p) (bergmanMeasure ((m + 2) / 2))) s hs

end ContractiveBergman
