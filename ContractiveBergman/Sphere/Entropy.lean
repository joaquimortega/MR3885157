/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Sphere.Projection
public import ContractiveBergman.TraceGradient
public import TauCeti.MeasureTheory.Integral.DivergenceTheorem.Ball
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Trace
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.MeasureTheory.Constructions.HaarToSphere
public import TauCeti.Analysis.PDE.PoissonIntegral.Ball
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Analytic

/-!
# An entropy inequality for Poisson extensions

`Ent(P_r G) ≤ r² Ent(G)` for positive continuous data `G` on the unit sphere of `ℝ^(k+1)`, in the
form `sphereMean_mul_log_le`; it replaces Beckner's theorem in the proof of Theorem 6 of Bayart,
Brevig, Haimi, Ortega-Cerdà and Perfekt, Trans. Amer. Math. Soc. 371 (2019). The proof
differentiates the spherical mean (`hasDerivAt_sphereMean`) and uses that `|∇U|² / U` is
subharmonic for positive harmonic `U` (`laplacian_sq_fderiv_div_nonneg`).
See `blueprint/M04_Sphere.md`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate Topology Gradient RealInnerProductSpace

namespace ContractiveBergman

namespace SphereAux

variable {k : ℕ}

/-- The integral for the normalized surface measure. -/
theorem integral_sphereMeasure (g : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ) :
    ∫ ξ, g ξ ∂sphereMeasure k =
      ((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere.real univ)⁻¹ *
        ∫ ξ, g ξ ∂(volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere := by
  rw [sphereMeasure, integral_smul_measure, ENNReal.toReal_inv, smul_eq_mul, measureReal_def]

/-- Continuous functions on the sphere are integrable. -/
theorem integrable_of_continuous {μ : Measure (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)}
    [IsFiniteMeasure μ] {g : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ}
    (hg : Continuous g) : Integrable g μ :=
  hg.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace g)

/-- A positive continuous function on the sphere has positive integral. -/
theorem integral_sphereMeasure_pos {g : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ}
    (hg : Continuous g) (h0 : ∀ ξ, 0 < g ξ) : 0 < ∫ ξ, g ξ ∂sphereMeasure k := by
  refine (integral_pos_iff_support_of_nonneg (fun ξ ↦ (h0 ξ).le)
    (integrable_of_continuous hg)).2 ?_
  rw [show Function.support g = univ from eq_univ_of_forall fun ξ ↦ (h0 ξ).ne', measure_univ]
  exact one_pos

/-- The spherical mean `M[v](ρ) = ∫ v(ρξ) dσ(ξ)`. -/
noncomputable def sphereMean (v : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) (ρ : ℝ) : ℝ :=
  ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, v (ρ • ξ.val) ∂sphereMeasure k

/-- The point `ρξ` of the sphere of radius `ρ` lies in the closed ball. -/
theorem smul_mem_closedBall {ρ : ℝ} (hρ : 0 ≤ ρ) (ξ : sphere (0 : EuclideanSpace ℝ
    (Fin (k + 1))) 1) : ρ • ξ.val ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) ρ := by
  rw [mem_closedBall_zero_iff, norm_smul, norm_eq_of_mem_sphere ξ, mul_one,
    Real.norm_of_nonneg hρ]

/-- The spherical mean of a continuous function is continuous in the radius. -/
theorem continuousOn_sphereMean {v : EuclideanSpace ℝ (Fin (k + 1)) → ℝ} {R : ℝ}
    (hv : ContinuousOn v (closedBall 0 R)) : ContinuousOn (sphereMean v) (Icc 0 R) := by
  have h := hv.integral_toSphere_smul (μ := (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))))
  refine (h.const_smul
    ((volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere.real univ)⁻¹).congr
    fun r _ ↦ ?_
  rw [sphereMean, integral_sphereMeasure, Pi.smul_apply, smul_eq_mul]

/-- The spherical mean of radius `0` is the value at the centre. -/
theorem sphereMean_zero (v : EuclideanSpace ℝ (Fin (k + 1)) → ℝ) : sphereMean v 0 = v 0 := by
  simp [sphereMean]

/-- Differentiation of the spherical mean under the integral sign. -/
private lemma hasDerivAt_sphereMean_integral_fderiv {v : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hv : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, ContDiffAt ℝ 2 v x)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (sphereMean v) (∫ ξ, fderiv ℝ v (ρ • ξ.val) ξ.val ∂sphereMeasure k) ρ := by
  obtain ⟨b, hρb, hb1⟩ := exists_between hρ.2
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) b ⊆ ball 0 1 :=
    closedBall_subset_ball hb1
  have hdv : ContinuousOn (fderiv ℝ v) (closedBall 0 b) := fun x hx ↦
    ((hv x (hsub hx)).fderiv_right (m := 1) (by norm_num)).continuousAt.continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin (k + 1)))
    b).exists_bound_of_continuousOn hdv
  have hcont : ∀ r ∈ Ioo (0 : ℝ) b, Continuous fun ξ : sphere (0 : EuclideanSpace ℝ
      (Fin (k + 1))) 1 ↦ v (r • ξ.val) := fun r hr ↦ by
    refine continuous_iff_continuousAt.2 fun ξ ↦ ?_
    have h := (hv _ (hsub (closedBall_subset_closedBall hr.2.le
      (smul_mem_closedBall hr.1.le ξ)))).continuousAt
    exact h.comp (f := fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦ r • ξ.val)
      (continuous_subtypeVal.const_smul r).continuousAt
  have hcd : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      fderiv ℝ v (ρ • ξ.val) ξ.val := by
    refine Continuous.clm_apply ?_ continuous_subtypeVal
    exact hdv.comp_continuous (continuous_subtypeVal.const_smul ρ) fun ξ ↦
      closedBall_subset_closedBall hρb.le (smul_mem_closedBall hρ.1.le ξ)
  -- differentiation under the integral sign
  have hmem : Ioo (0 : ℝ) b ∈ 𝓝 ρ := Ioo_mem_nhds hρ.1 hρb
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun r (ξ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) ↦ v (r • ξ.val))
    (F' := fun r ξ ↦ fderiv ℝ v (r • ξ.val) ξ.val) (bound := fun _ ↦ C) hmem ?_
    (integrable_of_continuous (hcont ρ ⟨hρ.1, hρb⟩)) hcd.aestronglyMeasurable ?_
    (integrable_const C) ?_).2
  · filter_upwards [hmem] with r hr using (hcont r hr).aestronglyMeasurable
  · refine ae_of_all _ fun ξ r hr ↦ ?_
    refine (ContinuousLinearMap.le_opNorm _ _).trans ?_
    rw [norm_eq_of_mem_sphere ξ, mul_one]
    exact hC _ (closedBall_subset_closedBall hr.2.le (smul_mem_closedBall hr.1.le ξ))
  · refine ae_of_all _ fun ξ r hr ↦ ?_
    have h1 := (hv _ (hsub (closedBall_subset_closedBall hr.2.le
      (smul_mem_closedBall hr.1.le ξ)))).differentiableAt two_ne_zero
    have h2 : HasDerivAt (fun s : ℝ ↦ s • ξ.val) ξ.val r := by
      simpa using (hasDerivAt_id r).smul_const ξ.val
    exact h1.hasFDerivAt.comp_hasDerivAt r h2

/-- The divergence theorem for the gradient: the flux of `∇v` through the sphere of radius `ρ` is
the integral of `Δv` in the ball. -/
private lemma integral_fderiv_toSphere_eq {v : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hv : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, ContDiffAt ℝ 2 v x)
    {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ < 1) :
    ρ ^ k * ∫ θ, fderiv ℝ v (ρ • θ.val) θ.val
        ∂(volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere =
      ∫ x in ball (0 : EuclideanSpace ℝ (Fin (k + 1))) ρ, Laplacian.laplacian v x := by
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) ρ ⊆ ball 0 1 :=
    closedBall_subset_ball hρ1
  have hdiv := TauCeti.setIntegral_ball_trace_fderiv
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))) 0 hρ0 (V := ∇ v)
    fun x hx ↦ (hv x (hsub hx)).gradient_right (m := 1) (by norm_num)
  simp only [← TauCeti.laplacian_eq_trace_fderiv_gradient, zero_add, inner_gradient_left,
    finrank_euclideanSpace_fin, add_tsub_cancel_right] at hdiv
  exact hdiv.symm

/-- The integral of the Laplacian in a ball in polar coordinates. -/
private lemma setIntegral_ball_laplacian_eq {v : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hv : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, ContDiffAt ℝ 2 v x)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    ∫ x in ball (0 : EuclideanSpace ℝ (Fin (k + 1))) ρ, Laplacian.laplacian v x =
      ρ ^ (k + 1) * (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere.real univ *
        ∫ t in (0 : ℝ)..1, t ^ k * sphereMean (Laplacian.laplacian v) (ρ * t) := by
  set ν := (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere with hν
  set S := ν.real univ with hS
  have hS0 : S ≠ 0 := (Measure.toSphere_real_univ_pos _).ne'
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) ρ ⊆ ball 0 1 :=
    closedBall_subset_ball hρ.2
  have hlc : ContinuousOn (Laplacian.laplacian v) (closedBall 0 ρ) := by
    have : Laplacian.laplacian v = fun x ↦ ∑ i, fderiv ℝ (fderiv ℝ v) x
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (k + 1))) i)
        (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (k + 1))) i) :=
      funext (TauCeti.laplacian_eq_sum_fderiv_fderiv_orthonormalBasis _ v)
    rw [this]
    refine continuousOn_finsetSum _ fun i _ x hx ↦ ContinuousAt.continuousWithinAt ?_
    have h := (((hv x (hsub hx)).fderiv_right (m := 1) (by norm_num)).fderiv_right (m := 0)
      (by norm_num)).continuousAt
    exact (h.clm_apply continuousAt_const).clm_apply continuousAt_const
  have hint : IntegrableOn (Laplacian.laplacian v) (ball 0 ρ) :=
    (hlc.integrableOn_compact (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  rw [TauCeti.setIntegral_ball_zero_eq_integral_Ioo
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))) hint]
  -- substitute `s = ρ t`
  set g : ℝ → ℝ := fun s ↦ s ^ k * sphereMean (Laplacian.laplacian v) s with hg
  have h1 : ∀ s, s ^ k * ∫ θ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      Laplacian.laplacian v (s • θ.val) ∂ν = S * g s := fun s ↦ by
    simp only [hg, sphereMean, integral_sphereMeasure, ← hν, ← hS]
    field_simp
  have h2 : ∫ t in (0 : ℝ)..1, t ^ k * sphereMean (Laplacian.laplacian v) (ρ * t) =
      (ρ ^ k)⁻¹ * ∫ t in (0 : ℝ)..1, g (ρ * t) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    simp only [hg, mul_pow]
    rw [mul_assoc, inv_mul_cancel_left₀ (pow_ne_zero _ hρ.1.ne')]
  simp only [finrank_euclideanSpace_fin, add_tsub_cancel_right, smul_eq_mul, ← hν]
  rw [h2, intervalIntegral.integral_comp_mul_left _ hρ.1.ne', mul_zero, mul_one,
    setIntegral_congr_fun measurableSet_Ioo fun s _ ↦ h1 s, integral_const_mul,
    ← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hρ.1.le, smul_eq_mul,
    pow_succ]
  have := pow_ne_zero k hρ.1.ne'
  have := hρ.1.ne'
  field_simp

/-- The derivative of the spherical mean of a `C²` function. -/
theorem hasDerivAt_sphereMean {v : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hv : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, ContDiffAt ℝ 2 v x)
    {ρ : ℝ} (hρ : ρ ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (sphereMean v)
      (ρ * ∫ t in (0 : ℝ)..1, t ^ k * sphereMean (Laplacian.laplacian v) (ρ * t)) ρ := by
  refine (hasDerivAt_sphereMean_integral_fderiv hv hρ).congr_deriv ?_
  have hS0 := (Measure.toSphere_real_univ_pos
    (volume : Measure (EuclideanSpace ℝ (Fin (k + 1))))).ne'
  have h := integral_fderiv_toSphere_eq hv hρ.1.le hρ.2
  rw [setIntegral_ball_laplacian_eq hv hρ] at h
  rw [integral_sphereMeasure]
  refine mul_left_cancel₀ (mul_ne_zero hS0 (pow_ne_zero k hρ.1.ne')) ?_
  rw [mul_comm _ (ρ ^ k), mul_assoc, mul_inv_cancel_left₀ hS0, h]
  ring

/-- The spherical mean of a subharmonic `C²` function increases. -/
theorem monotoneOn_sphereMean {v : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hv : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, ContDiffAt ℝ 2 v x)
    (hΔ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, 0 ≤ Laplacian.laplacian v x) :
    MonotoneOn (sphereMean v) (Ico 0 1) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ico 0 1)
    (f' := fun ρ ↦ ρ * ∫ t in (0 : ℝ)..1, t ^ k * sphereMean (Laplacian.laplacian v) (ρ * t))
    (fun ρ hρ ↦ ?_) (fun ρ hρ ↦ ?_) (fun ρ hρ ↦ ?_)
  · have hc : ContinuousOn v (closedBall 0 ((ρ + 1) / 2)) := fun x hx ↦
      (hv x (closedBall_subset_ball (by linarith [hρ.2]) hx)).continuousAt.continuousWithinAt
    refine ((continuousOn_sphereMean hc) ρ ⟨hρ.1, by linarith [hρ.2]⟩).mono_of_mem_nhdsWithin ?_
    have : Iio ((ρ + 1) / 2) ∈ 𝓝 ρ := Iio_mem_nhds (by linarith [hρ.2])
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds this] with x hx hx'
    exact ⟨hx.1, le_of_lt hx'⟩
  · rw [interior_Ico] at hρ ⊢
    exact (hasDerivAt_sphereMean hv hρ).hasDerivWithinAt
  · rw [interior_Ico] at hρ
    refine mul_nonneg hρ.1.le (intervalIntegral.integral_nonneg zero_le_one fun t ht ↦ ?_)
    refine mul_nonneg (pow_nonneg ht.1 _) (integral_nonneg fun ξ ↦ hΔ _ ?_)
    refine closedBall_subset_ball ?_ (smul_mem_closedBall (mul_nonneg hρ.1.le ht.1) ξ)
    exact (mul_le_of_le_one_right hρ.1.le ht.2).trans_lt hρ.2

/-! ### `Δ (|∇u|² / u) ≥ 0` for positive harmonic `u` -/

section Bochner

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {u : E → ℝ} {x : E}

/-- The derivatives of a harmonic function are harmonic. -/
theorem laplacian_fderiv_apply_eq_zero (hu : AnalyticAt ℝ u x)
    (hΔ : Laplacian.laplacian u =ᶠ[𝓝 x] 0) (e : E) :
    Laplacian.laplacian (fun y ↦ fderiv ℝ u y e) x = 0 := by
  set b := stdOrthonormalBasis ℝ E
  have hd1 : AnalyticAt ℝ (fderiv ℝ u) x := hu.fderiv
  have hd2 : AnalyticAt ℝ (fderiv ℝ (fderiv ℝ u)) x := hd1.fderiv
  set T := fderiv ℝ (fderiv ℝ (fderiv ℝ u)) x
  have hd3 : HasFDerivAt (fderiv ℝ (fderiv ℝ u)) T x := hd2.differentiableAt.hasFDerivAt
  have hap : ∀ c d : E, HasFDerivAt (fun y ↦ fderiv ℝ (fderiv ℝ u) y c d)
      (((ContinuousLinearMap.apply ℝ ℝ d).comp
        (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) c)).comp T) x := fun c d ↦ by
    have h := ((ContinuousLinearMap.apply ℝ ℝ d).comp
      (ContinuousLinearMap.apply ℝ (E →L[ℝ] ℝ) c)).hasFDerivAt.comp x hd3
    exact h.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp)
  -- symmetry of the third derivative
  have h12 : ∀ a c : E, T a c = T c a := fun a c ↦
    (hd1.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) a c
  have h23 : ∀ a c d : E, T a c d = T a d c := fun a c d ↦ by
    have hev : (fun y ↦ fderiv ℝ (fderiv ℝ u) y c d) =ᶠ[𝓝 x]
        fun y ↦ fderiv ℝ (fderiv ℝ u) y d c := by
      filter_upwards [hu.eventually_analyticAt] with y hy
      exact (hy.contDiffAt (n := 2)).isSymmSndFDerivAt (by simp) c d
    have h := hev.fderiv_eq (𝕜 := ℝ)
    rw [(hap c d).fderiv, (hap d c).fderiv] at h
    exact DFunLike.congr_fun h a
  have hD : fderiv ℝ (fun y ↦ fderiv ℝ u y e) =ᶠ[𝓝 x]
      fun y ↦ (ContinuousLinearMap.apply ℝ ℝ e).comp (fderiv ℝ (fderiv ℝ u) y) := by
    filter_upwards [hu.eventually_analyticAt] with y hy
    exact ((ContinuousLinearMap.apply ℝ ℝ e).hasFDerivAt.comp y
      hy.fderiv.differentiableAt.hasFDerivAt).fderiv.trans (by
        refine ContinuousLinearMap.ext fun a ↦ ?_
        simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply])
  have hDD : HasFDerivAt (fderiv ℝ (fun y ↦ fderiv ℝ u y e))
      (((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ) (ContinuousLinearMap.apply ℝ ℝ e)).comp
        T) x :=
    (((ContinuousLinearMap.compL ℝ E (E →L[ℝ] ℝ) ℝ)
      (ContinuousLinearMap.apply ℝ ℝ e)).hasFDerivAt.comp x hd3).congr_of_eventuallyEq hD
  have hΔ' : fderiv ℝ (fun y ↦ ∑ i, fderiv ℝ (fderiv ℝ u) y (b i) (b i)) x = 0 := by
    have : (fun y ↦ ∑ i, fderiv ℝ (fderiv ℝ u) y (b i) (b i)) =ᶠ[𝓝 x] fun _ ↦ (0 : ℝ) := by
      filter_upwards [hΔ] with y hy
      rw [← TauCeti.laplacian_eq_sum_fderiv_fderiv_orthonormalBasis b]
      exact hy
    rw [this.fderiv_eq]
    simp
  have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
    hap (b i) (b i)
  rw [hsum.fderiv] at hΔ'
  have h := DFunLike.congr_fun hΔ' e
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_orthonormalBasis b]
  simp only [_root_.sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.apply_apply,
    _root_.zero_apply] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hDD.fderiv]
  change T (b i) (b i) e = T e (b i) (b i)
  rw [h23 (b i) (b i) e, h12 (b i) e]

/-- For harmonic `u`, `Δ (∑ᵢ (∂ᵢu)²) = 2 ∑ᵢⱼ (∂ⱼ∂ᵢu)²`. -/
private lemma laplacian_sum_sq_fderiv (hu : AnalyticAt ℝ u x)
    (hΔ : Laplacian.laplacian u =ᶠ[𝓝 x] 0) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    Laplacian.laplacian (fun y ↦ ∑ i, fderiv ℝ u y (b i) ^ 2) x =
      ∑ i, ∑ j, 2 * fderiv ℝ (fun y ↦ fderiv ℝ u y (b i)) x (b j) ^ 2 := by
  have hD2 : ∀ i, ContDiffAt ℝ 2 (fun y ↦ fderiv ℝ u y (b i)) x := fun i ↦
    (((ContinuousLinearMap.apply ℝ ℝ (b i)).analyticAt _).comp hu.fderiv).contDiffAt
  rw [TauCeti.laplacian_fun_sum (s := Finset.univ)
    (f := fun i y ↦ fderiv ℝ u y (b i) ^ 2) fun i _ ↦ (hD2 i).pow 2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h := laplacian_comp_real (g := fun t : ℝ ↦ t ^ 2) (v := fun y ↦ fderiv ℝ u y (b i))
    (x := x) (contDiffAt_id.pow 2) (hD2 i)
  have hg : deriv (fun t : ℝ ↦ t ^ 2) = fun t ↦ 2 * t := by
    funext t
    simp
  rw [hg, deriv_const_mul_field, deriv_id'', mul_one] at h
  rw [h, laplacian_fderiv_apply_eq_zero hu hΔ (b i), mul_zero, add_zero, b.norm_dual,
    Finset.mul_sum]

/-- For positive harmonic `u`, `Δ (1 / u) = 2 |∇u|² / u³`. -/
private lemma laplacian_inv_of_harmonic (hu : AnalyticAt ℝ u x) (hpos : 0 < u x)
    (hΔ : Laplacian.laplacian u =ᶠ[𝓝 x] 0) {ι : Type*} [Fintype ι]
    (b : OrthonormalBasis ι ℝ E) :
    Laplacian.laplacian (fun y ↦ (u y)⁻¹) x =
      2 * (u x ^ 3)⁻¹ * ∑ i, fderiv ℝ u x (b i) ^ 2 := by
  have h := laplacian_comp_real (g := fun t : ℝ ↦ t⁻¹) (v := u) (x := x)
    (contDiffAt_inv ℝ hpos.ne') hu.contDiffAt
  have hg : deriv (deriv fun t : ℝ ↦ t⁻¹) (u x) = 2 * (u x ^ 3)⁻¹ := by
    have := iter_deriv_inv 2 (u x)
    simp only [Function.iterate_succ, Function.iterate_zero, Function.comp_apply, id_eq] at this
    rw [this]
    norm_num [zpow_neg]
  rw [hg, hΔ.eq_of_nhds, Pi.zero_apply, mul_zero, add_zero, b.norm_dual] at h
  exact h

/-- The algebraic identity behind `Δ (|∇u|² / u) ≥ 0`: with `a = ∇u`, `M = D²u`, `c = u`, the
expansion of the Laplacian is a sum of squares. -/
private lemma bochner_sum_eq {ι : Type*} [Fintype ι] (a : ι → ℝ) (M : ι → ι → ℝ) {c : ℝ}
    (hc : c ≠ 0) :
    (∑ i, a i ^ 2) * (2 * (c ^ 3)⁻¹ * ∑ i, a i ^ 2) + c⁻¹ * (∑ i, ∑ j, 2 * M i j ^ 2) +
        2 * ∑ j, (∑ i, 2 * a i * M i j) * (-(c ^ 2)⁻¹ * a j) =
      2 * c⁻¹ * ∑ i, ∑ j, (M i j - a i * a j / c) ^ 2 := by
  have h1 : ∀ i j, (M i j - a i * a j / c) ^ 2 =
      M i j ^ 2 - 2 * c⁻¹ * (a i * M i j * a j) + (c ^ 2)⁻¹ * (a i ^ 2 * a j ^ 2) := fun i j ↦ by
    field_simp
    ring
  have h2 : ∑ j, (∑ i, 2 * a i * M i j) * (-(c ^ 2)⁻¹ * a j) =
      -(2 * (c ^ 2)⁻¹) * ∑ i, ∑ j, a i * M i j * a j := by
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have h3 : ∑ i, ∑ j, 2 * M i j ^ 2 = 2 * ∑ i, ∑ j, M i j ^ 2 := by
    simp only [Finset.mul_sum]
  rw [h2, h3]
  simp only [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [← Finset.sum_mul]
  ring

/-- `Δ (|∇u|² / u) ≥ 0` if `u` is positive and harmonic. -/
theorem laplacian_sq_fderiv_div_nonneg (hu : AnalyticAt ℝ u x) (hpos : 0 < u x)
    (hΔ : Laplacian.laplacian u =ᶠ[𝓝 x] 0) :
    0 ≤ Laplacian.laplacian (fun y ↦ ‖fderiv ℝ u y‖ ^ 2 * (u y)⁻¹) x := by
  set b := stdOrthonormalBasis ℝ E
  set D : Fin (Module.finrank ℝ E) → E → ℝ := fun i y ↦ fderiv ℝ u y (b i)
  have hDa : ∀ i, AnalyticAt ℝ (D i) x := fun i ↦
    ((ContinuousLinearMap.apply ℝ ℝ (b i)).analyticAt _).comp hu.fderiv
  have hA : (fun y ↦ ‖fderiv ℝ u y‖ ^ 2 * (u y)⁻¹) = fun y ↦ (∑ i, D i y ^ 2) * (u y)⁻¹ := by
    funext y
    rw [b.norm_dual]
  have hAc : ContDiffAt ℝ 2 (fun y ↦ ∑ i, D i y ^ 2) x :=
    ContDiffAt.sum fun i _ ↦ (hDa i).contDiffAt.pow 2
  have hinv : ContDiffAt ℝ 2 (fun y ↦ (u y)⁻¹) x := hu.contDiffAt.inv hpos.ne'
  -- the derivatives of `∑ Dᵢ²` and of `1 / u`
  have hdA : ∀ j, fderiv ℝ (fun y ↦ ∑ i, D i y ^ 2) x (b j) =
      ∑ i, 2 * D i x * fderiv ℝ (D i) x (b j) := fun j ↦ by
    have h := HasFDerivAt.fun_sum (u := Finset.univ) fun i (_ : i ∈ Finset.univ) ↦
      ((hDa i).differentiableAt.hasFDerivAt).pow 2
    rw [h.fderiv, _root_.sum_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp
  have hdi : ∀ j, fderiv ℝ (fun y ↦ (u y)⁻¹) x (b j) = -(u x ^ 2)⁻¹ * D j x := fun j ↦ by
    have h := (hasDerivAt_inv hpos.ne').comp_hasFDerivAt x hu.differentiableAt.hasFDerivAt
    have h' : fderiv ℝ (fun y ↦ (u y)⁻¹) x = -(u x ^ 2)⁻¹ • fderiv ℝ u x := h.fderiv
    rw [h']
    rfl
  rw [hA, laplacian_mul_real b hAc hinv, laplacian_sum_sq_fderiv hu hΔ b,
    laplacian_inv_of_harmonic hu hpos hΔ b]
  simp only [hdA, hdi]
  rw [bochner_sum_eq (fun i ↦ D i x) (fun i j ↦ fderiv ℝ (D i) x (b j)) hpos.ne']
  exact mul_nonneg (by positivity)
    (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ sq_nonneg _)

end Bochner

/-! ### The entropy inequality -/

/-- `Δ (U log U) = |∇U|² / U` for a positive harmonic function `U`. -/
private lemma laplacian_mul_log_of_harmonic {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {U : E → ℝ} {x : E} (hU : HarmonicAt U x)
    (hp : 0 < U x) :
    Laplacian.laplacian (fun y ↦ U y * Real.log (U y)) x = ‖fderiv ℝ U x‖ ^ 2 * (U x)⁻¹ := by
  have hg : ContDiffAt ℝ 2 (fun t : ℝ ↦ t * Real.log t) (U x) :=
    contDiffAt_id.mul (contDiffAt_id.log hp.ne')
  have h := laplacian_comp_real (g := fun t : ℝ ↦ t * Real.log t) (v := U) (x := x) hg
    hU.analyticAt.contDiffAt
  have h1 : deriv (fun t : ℝ ↦ t * Real.log t) =ᶠ[𝓝 (U x)] fun t ↦ Real.log t + 1 := by
    filter_upwards [isOpen_ne.mem_nhds hp.ne'] with t ht
    exact Real.deriv_mul_log ht
  have h2 : deriv (deriv fun t : ℝ ↦ t * Real.log t) (U x) = (U x)⁻¹ := by
    rw [h1.deriv_eq, deriv_add_const, Real.deriv_log]
  rw [h2, hU.2.eq_of_nhds, Pi.zero_apply, mul_zero, add_zero] at h
  rw [h, mul_comm]

/-- The derivative of the spherical mean of `U log U` is `ρ K(ρ)` with `K` nondecreasing, for a
positive harmonic function `U`. -/
private lemma exists_monotone_hasDerivAt_sphereMean_mul_log
    {U : EuclideanSpace ℝ (Fin (k + 1)) → ℝ} (hU : HarmonicOnNhd U (ball 0 1))
    (hp : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, 0 < U x) :
    ∃ K : ℝ → ℝ, MonotoneOn K (Ico 0 1) ∧ ∀ ρ ∈ Ioo (0 : ℝ) 1,
      HasDerivAt (sphereMean fun x ↦ U x * Real.log (U x)) (ρ * K ρ) ρ := by
  set w : EuclideanSpace ℝ (Fin (k + 1)) → ℝ := fun x ↦ ‖fderiv ℝ U x‖ ^ 2 * (U x)⁻¹
  have han : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, AnalyticAt ℝ U x := fun x hx ↦
    (hU x hx).analyticAt
  have hvC : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
      ContDiffAt ℝ 2 (fun x ↦ U x * Real.log (U x)) x := fun x hx ↦
    (han x hx).contDiffAt.mul ((han x hx).contDiffAt.log (hp x hx).ne')
  have hwC : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, ContDiffAt ℝ 2 w x := by
    intro x hx
    set b := stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin (k + 1)))
    have h1 : ContDiffAt ℝ 2 (fun y ↦ ∑ i, fderiv ℝ U y (b i) ^ 2) x :=
      ContDiffAt.sum fun i _ ↦
        ((((ContinuousLinearMap.apply ℝ ℝ (b i)).analyticAt _).comp
          (han x hx).fderiv).contDiffAt).pow 2
    simp only [← b.norm_dual] at h1
    exact h1.mul ((han x hx).contDiffAt.inv (hp x hx).ne')
  have hMw : MonotoneOn (sphereMean w) (Ico 0 1) :=
    monotoneOn_sphereMean hwC fun x hx ↦
      laplacian_sq_fderiv_div_nonneg (han x hx) (hp x hx) (hU x hx).2
  have hmem : ∀ ρ ∈ Ico (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, ρ * t ∈ Ico (0 : ℝ) 1 := fun ρ hρ t ht ↦
    ⟨mul_nonneg hρ.1 ht.1, (mul_le_of_le_one_right hρ.1 ht.2).trans_lt hρ.2⟩
  have hint : ∀ ρ ∈ Ico (0 : ℝ) 1,
      IntervalIntegrable (fun t ↦ t ^ k * sphereMean w (ρ * t)) volume 0 1 := fun ρ hρ ↦ by
    have hmono : MonotoneOn (fun t ↦ sphereMean w (ρ * t)) (uIcc 0 1) := by
      rw [uIcc_of_le zero_le_one]
      exact fun a ha b hb hab ↦ hMw (hmem ρ hρ a ha) (hmem ρ hρ b hb)
        (mul_le_mul_of_nonneg_left hab hρ.1)
    exact hmono.intervalIntegrable.continuousOn_mul (by fun_prop)
  refine ⟨fun ρ ↦ ∫ t in (0 : ℝ)..1, t ^ k * sphereMean w (ρ * t), ?_, fun ρ hρ ↦ ?_⟩
  · intro a ha b hb hab
    refine intervalIntegral.integral_mono_on zero_le_one (hint a ha) (hint b hb) fun t ht ↦ ?_
    exact mul_le_mul_of_nonneg_left (hMw (hmem a ha t ht) (hmem b hb t ht)
      (mul_le_mul_of_nonneg_right hab ht.1)) (pow_nonneg ht.1 _)
  refine (hasDerivAt_sphereMean hvC hρ).congr_deriv ?_
  congr 1
  refine intervalIntegral.integral_congr fun t ht ↦ ?_
  rw [uIcc_of_le zero_le_one] at ht
  have h := hmem ρ (Ioo_subset_Ico_self hρ) t ht
  change t ^ k * sphereMean (Laplacian.laplacian _) (ρ * t) = t ^ k * sphereMean w (ρ * t)
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  have hξ := closedBall_subset_ball h.2 (smul_mem_closedBall h.1 ξ)
  exact laplacian_mul_log_of_harmonic (hU _ hξ) (hp _ hξ)

/-- If `M` is continuous on `[0, 1]` and `M'(ρ) = ρ K(ρ)` with `K` nondecreasing on `[0, 1)`, then
`M(r) - M(0) ≤ r² (M(1) - M(0))`: the function `x ↦ M(√x)` is convex. -/
private lemma sub_le_sq_mul_sub_of_hasDerivAt {M K : ℝ → ℝ} (hM : ContinuousOn M (Icc 0 1))
    (hK : MonotoneOn K (Ico 0 1)) (hD : ∀ ρ ∈ Ioo (0 : ℝ) 1, HasDerivAt M (ρ * K ρ) ρ) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) : M r - M 0 ≤ r ^ 2 * (M 1 - M 0) := by
  set Ψ : ℝ → ℝ := fun x ↦ M √x with hΨ
  have hsq : ∀ x ∈ Ioo (0 : ℝ) 1, √x ∈ Ioo (0 : ℝ) 1 := fun x hx ↦
    ⟨Real.sqrt_pos.2 hx.1, (Real.sqrt_lt' one_pos).2 (by simpa using hx.2)⟩
  have hΨD : ∀ x ∈ Ioo (0 : ℝ) 1, HasDerivAt Ψ (K √x / 2) x := fun x hx ↦ by
    have h := (hD _ (hsq x hx)).comp x (Real.hasDerivAt_sqrt hx.1.ne')
    refine h.congr_deriv ?_
    have := (hsq x hx).1.ne'
    field_simp
  have hΨc : ContinuousOn Ψ (Ico 0 1) := by
    refine hM.comp Real.continuous_sqrt.continuousOn fun x hx ↦ ⟨Real.sqrt_nonneg _, ?_⟩
    exact Real.sqrt_le_one.2 hx.2.le
  have hconv : ConvexOn ℝ (Ico 0 1) Ψ := by
    refine MonotoneOn.convexOn_of_deriv (convex_Ico 0 1) hΨc ?_ ?_
    · rw [interior_Ico]
      exact fun x hx ↦ (hΨD x hx).differentiableAt.differentiableWithinAt
    · rw [interior_Ico]
      intro a ha b hb hab
      rw [(hΨD a ha).deriv, (hΨD b hb).deriv]
      have := hK (Ioo_subset_Ico_self (hsq a ha)) (Ioo_subset_Ico_self (hsq b hb))
        (Real.sqrt_le_sqrt hab)
      linarith
  have hchord : ∀ s ∈ Ioo r 1, 0 < s → M r - M 0 ≤ r ^ 2 / s ^ 2 * (M s - M 0) := by
    intro s hs hs0
    have hs2 : s ^ 2 < 1 := by nlinarith [hs.2]
    have hb : r ^ 2 / s ^ 2 ≤ 1 := by
      rw [div_le_one (by positivity)]
      exact pow_le_pow_left₀ hr.1 hs.1.le 2
    have h := hconv.2 (show (0 : ℝ) ∈ Ico 0 1 by simp) (show s ^ 2 ∈ Ico (0 : ℝ) 1 from
      ⟨sq_nonneg _, hs2⟩) (show 0 ≤ 1 - r ^ 2 / s ^ 2 by linarith)
      (show 0 ≤ r ^ 2 / s ^ 2 by positivity) (by ring)
    have e1 : (1 - r ^ 2 / s ^ 2) • (0 : ℝ) + (r ^ 2 / s ^ 2) • s ^ 2 = r ^ 2 := by
      simp only [smul_eq_mul, mul_zero, zero_add]
      exact div_mul_cancel₀ _ (pow_ne_zero 2 hs0.ne')
    rw [e1] at h
    simp only [hΨ, Real.sqrt_sq hr.1, Real.sqrt_sq hs0.le, Real.sqrt_zero, smul_eq_mul] at h
    linear_combination h
  have hlim : Tendsto (fun s ↦ r ^ 2 / s ^ 2 * (M s - M 0)) (𝓝[<] 1)
      (𝓝 (r ^ 2 * (M 1 - M 0))) := by
    have h1 : Tendsto M (𝓝[<] 1) (𝓝 (M 1)) := by
      refine (hM 1 (by simp)).mono_left ?_
      rw [← nhdsWithin_Ioo_eq_nhdsLT one_pos]
      exact nhdsWithin_mono _ Ioo_subset_Icc_self
    have h2 : Tendsto (fun s : ℝ ↦ r ^ 2 / s ^ 2) (𝓝[<] 1) (𝓝 (r ^ 2 / 1 ^ 2)) :=
      (tendsto_const_nhds.div (tendsto_id.pow 2) (by norm_num)).mono_left nhdsWithin_le_nhds
    rw [one_pow, div_one] at h2
    exact h2.mul (h1.sub_const _)
  refine ge_of_tendsto hlim ?_
  filter_upwards [Ioo_mem_nhdsLT hr.2, Ioo_mem_nhdsLT zero_lt_one] with s hs hs'
  exact hchord s hs hs'.1

/-- The entropy inequality `M[U log U](r) - M[U log U](0) ≤ r² (M[U log U](1) - M[U log U](0))`
for a positive function `U`, harmonic in the ball and continuous in its closure. -/
theorem sphereMean_mul_log_le {U : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hU : HarmonicOnNhd U (ball 0 1)) (hc : ContinuousOn U (closedBall 0 1))
    (hpos : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, 0 < U x)
    {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    sphereMean (fun x ↦ U x * Real.log (U x)) r - U 0 * Real.log (U 0) ≤
      r ^ 2 * (sphereMean (fun x ↦ U x * Real.log (U x)) 1 - U 0 * Real.log (U 0)) := by
  obtain ⟨K, hK, hD⟩ := exists_monotone_hasDerivAt_sphereMean_mul_log hU fun x hx ↦
    hpos x (ball_subset_closedBall hx)
  have h0 : sphereMean (fun x ↦ U x * Real.log (U x)) 0 = U 0 * Real.log (U 0) := sphereMean_zero _
  rw [← h0]
  exact sub_le_sq_mul_sub_of_hasDerivAt
    (continuousOn_sphereMean (hc.mul (hc.log fun x hx ↦ (hpos x hx).ne'))) hK hD hr

end SphereAux

end ContractiveBergman
