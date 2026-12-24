/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# The Laplacian in coordinates

The trace of `D(∇v)` is `Δv` (used with the divergence theorem in Lemmas 4 and 7 and Theorem 6),
and the chain and product rules for the Laplacian.
-/

@[expose] public section

open InnerProductSpace Filter
open scoped Topology Gradient RealInnerProductSpace

namespace ContractiveBergman

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] {v w : E → ℝ} {x : E}

/-- The squared norm of a linear form in an orthonormal basis. -/
theorem sum_sq_apply_orthonormalBasis (b : OrthonormalBasis ι ℝ E) (L : E →L[ℝ] ℝ) :
    ∑ i, L (b i) ^ 2 = ‖L‖ ^ 2 := by
  have h := b.sum_sq_inner_right ((toDual ℝ E).symm L)
  rw [LinearIsometryEquiv.norm_map] at h
  rw [← h]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm, toDual_symm_apply]

/-- The Laplacian as a sum of second derivatives. -/
theorem laplacian_eq_sum_fderiv_fderiv (b : OrthonormalBasis ι ℝ E) (v : E → ℝ) (x : E) :
    Laplacian.laplacian v x = ∑ i, fderiv ℝ (fderiv ℝ v) x (b i) (b i) := by
  rw [laplacian_eq_iteratedFDeriv_orthonormalBasis v b]
  simp [iteratedFDeriv_two_apply]

/-- The Riesz isomorphism of a real inner product space as a real continuous linear map. -/
noncomputable def dualToVec (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] :
    StrongDual ℝ E →L[ℝ] E :=
  LinearMap.mkContinuous
    { toFun := (toDual ℝ E).symm
      map_add' := fun a b ↦ map_add _ a b
      map_smul' := fun c a ↦ by simp } 1 fun a ↦ by simp

omit [FiniteDimensional ℝ E] in
theorem gradient_eq_dualToVec_comp [CompleteSpace E] (v : E → ℝ) :
    ∇ v = dualToVec E ∘ fderiv ℝ v := rfl

/-- The trace of `D(∇v)` is `Δv`. -/
theorem trace_fderiv_gradient (hv : ContDiffAt ℝ 2 v x) :
    LinearMap.trace ℝ E (fderiv ℝ (∇ v) x : E →ₗ[ℝ] E) = Laplacian.laplacian v x := by
  have h2 : DifferentiableAt ℝ (fderiv ℝ v) x :=
    (hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hgr : fderiv ℝ (∇ v) x = (dualToVec E).comp (fderiv ℝ (fderiv ℝ v) x) := by
    rw [gradient_eq_dualToVec_comp, fderiv_comp x (dualToVec E).differentiableAt h2,
      (dualToVec E).fderiv]
  rw [laplacian_eq_sum_fderiv_fderiv (stdOrthonormalBasis ℝ E),
    LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℝ E)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hgr, real_inner_comm]
  exact toDual_symm_apply

/-- The inner product with the gradient is the derivative. -/
theorem inner_gradient_eq_fderiv (v : E → ℝ) (x y : E) : ⟪∇ v x, y⟫ = fderiv ℝ v x y := by
  rw [gradient, toDual_symm_apply]

/-- The gradient of a `C²` function is `C¹`. -/
theorem contDiffAt_gradient (hv : ContDiffAt ℝ 2 v x) : ContDiffAt ℝ 1 (∇ v) x := by
  rw [gradient_eq_dualToVec_comp]
  exact (dualToVec E).contDiff.contDiffAt.comp x (hv.fderiv_right (by norm_num))

/-- Chain rule for the Laplacian. -/
theorem laplacian_comp_real {g : ℝ → ℝ} (hg : ContDiffAt ℝ 2 g (v x)) (hv : ContDiffAt ℝ 2 v x) :
    Laplacian.laplacian (fun y ↦ g (v y)) x =
      deriv (deriv g) (v x) * ‖fderiv ℝ v x‖ ^ 2 + deriv g (v x) * Laplacian.laplacian v x := by
  set b := stdOrthonormalBasis ℝ E
  have hev : fderiv ℝ (fun y ↦ g (v y)) =ᶠ[𝓝 x] fun y ↦ deriv g (v y) • fderiv ℝ v y := by
    have h1 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ v y :=
      (hv.eventually (by simp)).mono fun y hy ↦ hy.differentiableAt two_ne_zero
    have h2 : ∀ᶠ y in 𝓝 x, DifferentiableAt ℝ g (v y) :=
      hv.continuousAt.eventually
        ((hg.eventually (by simp)).mono fun t ht ↦ ht.differentiableAt two_ne_zero)
    filter_upwards [h1, h2] with y hy1 hy2
    exact (hy2.hasDerivAt.comp_hasFDerivAt y hy1.hasFDerivAt).fderiv
  have hg' : DifferentiableAt ℝ (deriv g) (v x) :=
    ((hg.fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hd1 : HasFDerivAt (fun y ↦ deriv g (v y)) (deriv (deriv g) (v x) • fderiv ℝ v x) x :=
    hg'.hasDerivAt.comp_hasFDerivAt x (hv.differentiableAt two_ne_zero).hasFDerivAt
  have hd2 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x :=
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hd : HasFDerivAt (fun y ↦ deriv g (v y) • fderiv ℝ v y) _ x := hd1.smul hd2
  rw [laplacian_eq_sum_fderiv_fderiv b, laplacian_eq_sum_fderiv_fderiv b,
    ← sum_sq_apply_orthonormalBasis b, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hev.fderiv_eq, hd.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

/-- Product rule for the Laplacian. -/
theorem laplacian_mul_real (b : OrthonormalBasis ι ℝ E) (hv : ContDiffAt ℝ 2 v x)
    (hw : ContDiffAt ℝ 2 w x) :
    Laplacian.laplacian (fun y ↦ v y * w y) x =
      v x * Laplacian.laplacian w x + w x * Laplacian.laplacian v x +
        2 * ∑ i, fderiv ℝ v x (b i) * fderiv ℝ w x (b i) := by
  have hev : fderiv ℝ (fun y ↦ v y * w y) =ᶠ[𝓝 x]
      fun y ↦ v y • fderiv ℝ w y + w y • fderiv ℝ v y := by
    filter_upwards [hv.eventually (by simp), hw.eventually (by simp)] with y hy1 hy2
    exact fderiv_fun_mul (hy1.differentiableAt two_ne_zero) (hy2.differentiableAt two_ne_zero)
  have hdv : HasFDerivAt v (fderiv ℝ v x) x := (hv.differentiableAt two_ne_zero).hasFDerivAt
  have hdw : HasFDerivAt w (fderiv ℝ w x) x := (hw.differentiableAt two_ne_zero).hasFDerivAt
  have hdv2 : HasFDerivAt (fderiv ℝ v) (fderiv ℝ (fderiv ℝ v) x) x :=
    ((hv.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hdw2 : HasFDerivAt (fderiv ℝ w) (fderiv ℝ (fderiv ℝ w) x) x :=
    ((hw.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hd : HasFDerivAt (fun y ↦ v y • fderiv ℝ w y + w y • fderiv ℝ v y) _ x :=
    (hdv.smul hdw2).add (hdw.smul hdv2)
  rw [laplacian_eq_sum_fderiv_fderiv b, laplacian_eq_sum_fderiv_fderiv b,
    laplacian_eq_sum_fderiv_fderiv b, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [hev.fderiv_eq, hd.fderiv]
  simp only [add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.smulRight_apply, smul_eq_mul]
  ring

end ContractiveBergman
