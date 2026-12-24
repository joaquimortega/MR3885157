/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.OneVar
public import ContractiveBergman.Carlen
public import ContractiveBergman.Sphere.Projection
public import ContractiveBergman.Sphere.Subharmonic

/-!
# Hypercontractivity of the dilations: Theorem 6 and Lemma 7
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
  rw [laplacian_eq_sum_fderiv_fderiv (EuclideanSpace.basisFun (Fin (m + 2)) ℝ),
    laplacian_eq_sum_fderiv_fderiv Complex.orthonormalBasisOneI, hDD.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, EuclideanSpace.basisFun_apply]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_two, ← add_assoc]
  simp [hL0, hL1, hL]

/-- The projection `x ↦ x₀ + i x₁` as a linear map. -/
noncomputable def projL (m : ℕ) : EuclideanSpace ℝ (Fin (m + 2)) →L[ℝ] ℂ :=
  Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin (m + 2) ↦ ℝ) 0) +
    Complex.I • Complex.ofRealCLM.comp (PiLp.proj 2 (fun _ : Fin (m + 2) ↦ ℝ) 1)

theorem projL_apply (m : ℕ) (x : EuclideanSpace ℝ (Fin (m + 2))) :
    projL m x = (x 0 : ℝ) + (x 1 : ℝ) * Complex.I := by
  simp [projL, mul_comm]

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
    fun x ↦ 1 / 2 * Real.log (Carlen.Fe f ε (projL m x)) with hh
  have hF := Carlen.Fe_pos f hε
  have hmem : ∀ x : EuclideanSpace ℝ (Fin (m + 2)), ‖x‖ ≤ 1 → projL m x ∈ closedBall (0 : ℂ) 1 :=
    fun x hx ↦ mem_closedBall_zero_iff.2 ((norm_projL_le m x).trans hx)
  have hc : ContinuousOn h (closedBall 0 1) := by
    refine continuousOn_const.mul (ContinuousOn.log ?_ fun x _ ↦ (hF _).ne')
    exact (Carlen.continuousOn_Fe hf ε).comp (projL m).continuous.continuousOn fun x hx ↦
      hmem x (mem_closedBall_zero_iff.1 hx)
  have hlog : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      ContDiffAt ℝ 2 (fun w ↦ Real.log (Carlen.Fe f ε w)) (projL m x) := fun x hx ↦ by
    have han := hf _ (hmem x (mem_ball_zero_iff.1 hx).le)
    exact (((han.contDiffAt.restrict_scalars ℝ).norm_sq ℝ).add contDiffAt_const).log (hF _).ne'
  have hφ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      ContDiffAt ℝ 2 (fun w ↦ 1 / 2 * Real.log (Carlen.Fe f ε w)) (projL m x) := fun x hx ↦
    contDiffAt_const.mul (hlog x hx)
  have h2 : ContDiffOn ℝ 2 h (ball 0 1) := fun x hx ↦
    ((hφ x hx).comp x (projL m).contDiff.contDiffAt).contDiffWithinAt
  have hΔ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (m + 2))) 1,
      0 ≤ Laplacian.laplacian h x := fun x hx ↦ by
    have h1 := laplacian_comp_coisometry (φ := fun w ↦ 1 / 2 * Real.log (Carlen.Fe f ε w))
      (projL m) (by simp [projL_apply]) (by simp [projL_apply])
      (fun i ↦ by simp [projL_apply, (Fin.succ_succ_ne_one i).symm]) (hφ x hx)
    have h3 := InnerProductSpace.laplacian_smul (1 / 2 : ℝ) (hlog x hx)
    have han := hf _ (hmem x (mem_ball_zero_iff.1 hx).le)
    rw [Carlen.laplacian_log_Fe han hε] at h3
    rw [hh, h1]
    refine le_of_le_of_eq ?_ h3.symm
    exact mul_nonneg (by norm_num) (div_nonneg (by positivity) (sq_nonneg _))
  have key := SphereAux.exp_hypercontractive hp hpq hr hr2 hc h2 hΔ
  have hexp : ∀ (s : ℝ) (w : ℂ), Real.exp (s * (1 / 2 * Real.log (Carlen.Fe f ε w))) =
      (‖f w‖ ^ 2 + ε) ^ (s / 2) := fun s w ↦ by
    rw [show ‖f w‖ ^ 2 + ε = Carlen.Fe f ε w from rfl, Real.rpow_def_of_pos (hF w)]
    congr 1
    ring
  have hr' : ∀ x : EuclideanSpace ℝ (Fin (m + 2)), projL m (r • x) = r * projL m x := fun x ↦ by
    rw [map_smul, Complex.real_smul]
  simp only [hh, hexp, hr'] at key
  have hpos : ∀ (s : ℝ) (g : sphere (0 : EuclideanSpace ℝ (Fin (m + 2))) 1 → ℂ),
      (∀ ξ, ‖g ξ‖ ≤ 1) → Continuous g →
      0 < ∫ ξ, (‖f (g ξ)‖ ^ 2 + ε) ^ (s / 2) ∂sphereMeasure (m + 1) := fun s g hg hgc ↦ by
    have hcont : Continuous fun ξ ↦ (‖f (g ξ)‖ ^ 2 + ε) ^ (s / 2) := by
      refine Continuous.rpow_const ?_ fun ξ ↦ Or.inl (hF (g ξ)).ne'
      exact (Carlen.continuousOn_Fe hf ε).comp_continuous hgc fun ξ ↦
        mem_closedBall_zero_iff.2 (hg ξ)
    have h0 : ∀ ξ, 0 < (‖f (g ξ)‖ ^ 2 + ε) ^ (s / 2) := fun ξ ↦
      Real.rpow_pos_of_pos (hF (g ξ)) _
    refine (integral_pos_iff_support_of_nonneg (fun ξ ↦ (h0 ξ).le)
      (SphereAux.integrable_of_continuous hcont)).2 ?_
    rw [show Function.support (fun ξ ↦ (‖f (g ξ)‖ ^ 2 + ε) ^ (s / 2)) = univ from
      eq_univ_of_forall fun ξ ↦ (h0 ξ).ne', measure_univ]
    exact one_pos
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
    [MeasurableSpace X] [BorelSpace X] [SecondCountableTopology X] (μ : Measure X)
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
    have hgm : AEStronglyMeasurable g (bergmanMeasure α) := by
      have hae : ∀ᵐ z ∂bergmanMeasure α, z ∈ closedBall (0 : ℂ) 1 :=
        (ae_norm_le_one_bergmanMeasure α).mono fun z hz ↦ mem_closedBall_zero_iff.2 hz
      rw [← Measure.restrict_eq_self_of_ae_mem hae]
      exact hg.aestronglyMeasurable measurableSet_closedBall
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
noncomputable def coeffPhi (α s : ℝ) (j : ℕ) : ℝ := binomCoeff (-(s / 2)) j ^ 2 / binomCoeff α j

/-- The power series `Φ_s` of the blueprint. -/
noncomputable def Phi (α s t : ℝ) : ℝ := ∑' j, coeffPhi α s j * t ^ j

theorem one_le_binomCoeff {α : ℝ} (hα : 1 ≤ α) (j : ℕ) : 1 ≤ binomCoeff α j := by
  induction j with
  | zero => simp [binomCoeff]
  | succ j ih =>
    rw [binomCoeff, Finset.prod_range_succ]
    refine one_le_mul_of_one_le_of_one_le ih ?_
    rw [one_le_div (by positivity)]
    linarith

theorem coeffPhi_nonneg {α : ℝ} (hα : 1 ≤ α) (s : ℝ) (j : ℕ) : 0 ≤ coeffPhi α s j :=
  div_nonneg (sq_nonneg _) (zero_le_one.trans (one_le_binomCoeff hα j))

theorem summable_Phi {α : ℝ} (hα : 1 ≤ α) (s : ℝ) {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    Summable fun j ↦ coeffPhi α s j * t ^ j := by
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
  rw [Real.norm_of_nonneg (mul_nonneg (coeffPhi_nonneg hα s j) (pow_nonneg ht.1 _))]
  calc coeffPhi α s j * t ^ j
      ≤ binomCoeff (-(s / 2)) j ^ 2 * t ^ j := by
        refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg ht.1 _)
        exact div_le_self (sq_nonneg _) h1
    _ = ‖(binomCoeff (-(s / 2)) j : ℂ) * (x : ℂ) ^ j‖ ^ 2 := e.symm
    _ ≤ ‖(binomCoeff (-(s / 2)) j : ℂ) * (x : ℂ) ^ j‖ := by
        rw [sq]
        exact mul_le_of_le_one_left (norm_nonneg _) hj

/-- `‖1 + z w‖_{α,s}^s = Φ_s(|z|²)`. -/
theorem bergmanNorm_one_add_rpow {α s : ℝ} (hα : 1 ≤ α) (hs : 0 < s) {z : ℂ} (hz : ‖z‖ < 1) :
    bergmanNorm α s (fun w ↦ 1 + z * w) ^ s = ENNReal.ofReal (Phi α s (‖z‖ ^ 2)) := by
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
    have hae : ∀ᵐ w ∂bergmanMeasure α, w ∈ closedBall (0 : ℂ) 1 :=
      (ae_norm_le_one_bergmanMeasure α).mono fun w hw ↦ mem_closedBall_zero_iff.2 hw
    have hm : ∀ {g : ℂ → ℂ}, ContinuousOn g (closedBall 0 1) →
        AEStronglyMeasurable g (bergmanMeasure α) := fun hgc ↦ by
      rw [← Measure.restrict_eq_self_of_ae_mem hae]
      exact hgc.aestronglyMeasurable measurableSet_closedBall
    have hGm : AEStronglyMeasurable G (bergmanMeasure α) :=
      hm fun w hw ↦ (hGd w hw).continuousAt.continuousWithinAt
    have h1 : eLpNorm G (ENNReal.ofReal 2) (bergmanMeasure α) =
        eLpNorm (fun w ↦ ‖1 + z * w‖ ^ (s / 2)) (ENNReal.ofReal 2) (bergmanMeasure α) := by
      rw [← eLpNorm_norm G hGm]
      congr 1
      funext w
      exact Complex.norm_cpow_real _ _
    rw [h1, eLpNorm_norm_rpow _ (hm hgc) (by positivity), ← ENNReal.ofReal_mul two_pos.le,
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
  have ht : ‖z‖ ^ 2 ∈ Ico (0 : ℝ) 1 := ⟨sq_nonneg _, by
    exact pow_lt_one₀ (norm_nonneg _) hz two_ne_zero⟩
  rw [h2, Phi, ENNReal.ofReal_tsum_of_nonneg
    (fun j ↦ mul_nonneg (coeffPhi_nonneg hα s j) (pow_nonneg ht.1 _)) (summable_Phi hα s ht)]
  refine tsum_congr fun j ↦ ?_
  have h1 := zero_lt_one.trans_le (one_le_binomCoeff hα j)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_div_of_pos h1]
  congr 1
  rw [coeffPhi, norm_mul, norm_pow, norm_neg, Complex.norm_real, mul_pow, Real.norm_eq_abs,
    sq_abs, ← pow_mul, mul_comm j 2, pow_mul]
  ring

theorem coeffPhi_zero (α s : ℝ) : coeffPhi α s 0 = 1 := by simp [coeffPhi, binomCoeff]

theorem coeffPhi_one (α s : ℝ) : coeffPhi α s 1 = s ^ 2 / (4 * α) := by
  simp only [coeffPhi, binomCoeff, Finset.prod_range_one, Nat.cast_zero, add_zero, zero_add,
    div_one]
  ring

/-- `Φ_s(0) = 1` and `Φ_s'(0) = s² / (4α)`. -/
theorem hasDerivWithinAt_Phi {α : ℝ} (hα : 1 ≤ α) (s : ℝ) :
    Phi α s 0 = 1 ∧ HasDerivWithinAt (Phi α s) (s ^ 2 / (4 * α)) (Ici 0) 0 := by
  have h0 : Phi α s 0 = 1 := by
    rw [Phi, tsum_eq_single 0 fun j hj ↦ by rw [zero_pow hj, mul_zero], coeffPhi_zero, pow_zero,
      mul_one]
  refine ⟨h0, ?_⟩
  set T : ℝ → ℝ := fun t ↦ ∑' j, coeffPhi α s (j + 2) * t ^ j with hT
  have hsplit : ∀ t ∈ Ico (0 : ℝ) 1, Phi α s t = 1 + s ^ 2 / (4 * α) * t + t ^ 2 * T t := by
    intro t ht
    rw [Phi, ← (summable_Phi hα s ht).sum_add_tsum_nat_add 2, Finset.sum_range_succ,
      Finset.sum_range_one, coeffPhi_zero, coeffPhi_one, pow_zero, mul_one, pow_one, hT,
      ← tsum_mul_left]
    congr 1
    exact tsum_congr fun j ↦ by ring
  have hsumT : Summable fun j ↦ coeffPhi α s (j + 2) * (1 / 2 : ℝ) ^ j := by
    have h := (summable_nat_add_iff 2).2 (summable_Phi hα s (t := 1 / 2) (by norm_num))
    refine (h.mul_left 4).congr fun j ↦ ?_
    rw [pow_add]
    ring
  have hTb : ∀ t ∈ Icc (0 : ℝ) (1 / 2), ‖T t‖ ≤ T (1 / 2) := fun t ht ↦ by
    have hle : ∀ j, coeffPhi α s (j + 2) * t ^ j ≤ coeffPhi α s (j + 2) * (1 / 2) ^ j :=
      fun j ↦ mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht.1 ht.2 j)
        (coeffPhi_nonneg hα s _)
    have h0' : ∀ j, 0 ≤ coeffPhi α s (j + 2) * t ^ j := fun j ↦
      mul_nonneg (coeffPhi_nonneg hα s _) (pow_nonneg ht.1 _)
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

end Weissler

/-- The condition of Theorem 6 is necessary for every `α ≥ 1`. -/
theorem le_sqrt_of_contractive {α p q r : ℝ} (hα : 1 ≤ α) (hp : 0 < p) (hpq : p ≤ q)
    (hr : r ∈ Icc (0 : ℝ) 1)
    (h : ∀ P : Polynomial ℂ, bergmanNorm α q (fun w ↦ P.eval (r * w)) ≤ bergmanNorm α p P.eval) :
    r ≤ √(p / q) := by
  have hq : 0 < q := hp.trans_le hpq
  obtain ⟨hq0, hqd⟩ := Weissler.hasDerivWithinAt_Phi hα q
  obtain ⟨hp0, hpd⟩ := Weissler.hasDerivWithinAt_Phi hα p
  -- the inequality for the power series
  have hineq : ∀ t ∈ Ioo (0 : ℝ) 1, 1 / q * Real.log (Weissler.Phi α q (r ^ 2 * t)) ≤
      1 / p * Real.log (Weissler.Phi α p t) := by
    intro t ht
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
    rw [e1, e2] at hP
    have hQ := Weissler.bergmanNorm_one_add_rpow hα hq hrz1
    have hR := Weissler.bergmanNorm_one_add_rpow hα hp hz1
    rw [hrz, mul_pow, Real.sq_sqrt ht.1.le] at hQ
    rw [hzn, Real.sq_sqrt ht.1.le] at hR
    -- positivity of the series
    have hpos : ∀ s x : ℝ, x ∈ Ico (0 : ℝ) 1 → 1 ≤ Weissler.Phi α s x := fun s x hx ↦ by
      have := (Weissler.summable_Phi hα s hx).le_tsum 0 fun j _ ↦
        mul_nonneg (Weissler.coeffPhi_nonneg hα s j) (pow_nonneg hx.1 _)
      rwa [Weissler.coeffPhi_zero, pow_zero, mul_one] at this
    have hr2t : r ^ 2 * t ∈ Ico (0 : ℝ) 1 :=
      ⟨mul_nonneg (sq_nonneg _) ht.1.le,
        (mul_le_of_le_one_left ht.1.le (pow_le_one₀ hr.1 hr.2)).trans_lt ht.2⟩
    have hA := hpos q _ hr2t
    have hB := hpos p t ⟨ht.1.le, ht.2⟩
    have hroot : ∀ {N : ℝ≥0∞} {s x : ℝ}, 0 < s → 0 ≤ x → N ^ s = ENNReal.ofReal x →
        N = ENNReal.ofReal (x ^ (1 / s)) := by
      intro N s x hs hx hN
      rw [← ENNReal.ofReal_rpow_of_nonneg hx (by positivity), ← hN, ← ENNReal.rpow_mul,
        mul_one_div_cancel hs.ne', ENNReal.rpow_one]
    rw [hroot hq (zero_le_one.trans hA) hQ, hroot hp (zero_le_one.trans hB) hR,
      ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (zero_le_one.trans hB) _)] at hP
    have := Real.log_le_log (Real.rpow_pos_of_pos (zero_lt_one.trans_le hA) _) hP
    rwa [Real.log_rpow (zero_lt_one.trans_le hA),
      Real.log_rpow (zero_lt_one.trans_le hB)] at this
  -- compare the derivatives at `0`
  have hL : HasDerivWithinAt (fun t ↦ 1 / q * Real.log (Weissler.Phi α q (r ^ 2 * t)))
      (1 / q * (q ^ 2 / (4 * α) * r ^ 2)) (Ici 0) 0 := by
    have hin : HasDerivWithinAt (fun t : ℝ ↦ r ^ 2 * t) (r ^ 2) (Ici 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (r ^ 2)).hasDerivWithinAt
    have h1 := hqd.comp_of_eq (0 : ℝ) hin (fun t ht ↦ mul_nonneg (sq_nonneg r) ht)
      (mul_zero _).symm
    have h2 := (h1.log (by simp [hq0])).const_mul (1 / q)
    simpa [hq0] using h2
  have hR : HasDerivWithinAt (fun t ↦ 1 / p * Real.log (Weissler.Phi α p t))
      (1 / p * (p ^ 2 / (4 * α))) (Ici 0) 0 := by
    have h2 := (hpd.log (by simp [hp0])).const_mul (1 / p)
    simpa [hp0] using h2
  have hle : 1 / q * (q ^ 2 / (4 * α) * r ^ 2) ≤ 1 / p * (p ^ 2 / (4 * α)) := by
    rw [hasDerivWithinAt_iff_tendsto_slope, Ici_sdiff_left] at hL hR
    refine le_of_tendsto_of_tendsto hL hR ?_
    filter_upwards [Ioo_mem_nhdsGT zero_lt_one] with t ht
    rw [slope_def_field, slope_def_field, mul_zero, hq0, hp0]
    simp only [Real.log_one, mul_zero, sub_zero]
    exact div_le_div_of_nonneg_right (hineq t ht) ht.1.le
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
    have hfs : AnalyticOnNhd ℂ (fun w ↦ f (s * w)) (closedBall 0 1) := by
      intro w hw
      have hsw : (s : ℂ) * w ∈ ball (0 : ℂ) 1 := by
        rw [mem_ball_zero_iff, norm_mul, Complex.norm_of_nonneg hs.1.le]
        exact (mul_le_of_le_one_right hs.1.le (mem_closedBall_zero_iff.1 hw)).trans_lt hs.2
      exact (hf.analyticAt (isOpen_ball.mem_nhds hsw)).comp_of_eq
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
