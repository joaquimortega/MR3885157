/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Variational.Bliss
public import ContractiveBergman.Variational.Compare

/-!
# A sharp one-dimensional Sobolev inequality

`radial_sobolev` follows from the sharp radial Sobolev inequality `bliss_sobolev` in dimension
`N = 2α + 2` by one change of variables `σ = y(1/(1 + r²))^{-1/α} - 1`, where `y` is the
distribution function of the Beta law `(α + 1, α + 1)`, and the substitution
`f(r) = v(σ) (1 + r²)^{-α} (1 + σ)^{α/2}`.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal NNReal Topology

namespace ContractiveBergman

variable {α : ℝ}

/-- The variable `x = 1 / (1 + r²)`. -/
private def vx (r : ℝ) : ℝ := (1 + r ^ 2)⁻¹

/-- The variable `τ = 1 / (1 + σ)` as a function of `r`. -/
private def vt (α r : ℝ) : ℝ := betaRoot α (vx r)

/-- The variable `σ` as a function of `r`. -/
private def vs (α r : ℝ) : ℝ := (vt α r)⁻¹ - 1

/-- The quantity `-τ' / (2 τ) · α`, which appears in all derivatives. -/
private def vm (α r : ℝ) : ℝ :=
  betaConst α * (vx r ^ α) ^ 2 * r ^ (2 * α + 1) * vx r ^ 2 / betaCDF α (vx r)

/-- The derivative of `vs`. -/
private def vs' (α r : ℝ) : ℝ := 2 * vm α r / (α * vt α r)

/-- The factor `E` in `f = (v ∘ σ) E`. -/
private def vE (α r : ℝ) : ℝ := vx r ^ α * vt α r ^ (-(α / 2))

/-- The coefficient of `u²` in the total derivative. -/
private def vQ (α r : ℝ) : ℝ := α / 2 * vs α r -
  α * betaConst α / (4 * (α + 1)) *
    ((vx r ^ α) ^ 2 * vx r * r * r ^ (2 * α + 1) / betaCDF α (vx r))

/-- The derivative of `vQ`. -/
private def vQ' (α r : ℝ) : ℝ := vm α r / vt α r -
  α * betaConst α / (4 * (α + 1)) *
    ((vx r ^ α) ^ 2 * vx r * r ^ (2 * α + 1) / betaCDF α (vx r)) *
      (-4 * α * r ^ 2 * vx r - 2 * r ^ 2 * vx r + 2 * α + 2 + 2 * vm α r * r)

private lemma vx_mem {r : ℝ} (hr : 0 < r) : vx r ∈ Ioo 0 1 :=
  ⟨inv_pos.2 (by positivity), inv_lt_one_of_one_lt₀ (by nlinarith)⟩

private lemma vt_mem (hα : 0 < α) {r : ℝ} (hr : 0 < r) : vt α r ∈ Ioo 0 1 :=
  betaRoot_mem_Ioo hα (vx_mem hr)

private lemma vm_pos (hα : 0 < α) {r : ℝ} (hr : 0 < r) : 0 < vm α r := by
  have := betaConst_pos hα.le
  have := Real.rpow_pos_of_pos (vx_mem hr).1 α
  have := Real.rpow_pos_of_pos hr (2 * α + 1)
  have := pow_pos (vx_mem hr).1 2
  have := (betaCDF_mem_Ioo hα.le (vx_mem hr)).1
  unfold vm
  positivity

private lemma vs'_pos (hα : 0 < α) {r : ℝ} (hr : 0 < r) : 0 < vs' α r := by
  have := vm_pos hα hr
  have := (vt_mem hα hr).1
  unfold vs'
  positivity

private lemma vs_pos (hα : 0 < α) {r : ℝ} (hr : 0 < r) : 0 < vs α r := by
  have h := vt_mem hα hr
  have := (one_lt_inv₀ h.1).2 h.2
  unfold vs
  linarith

private lemma hasDerivAt_vx (r : ℝ) : HasDerivAt vx (-2 * r * vx r ^ 2) r := by
  have h : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
  refine (((hasDerivAt_pow 2 r).const_add 1).inv h).congr_deriv ?_
  simp only [vx]
  field_simp
  push_cast
  ring

private lemma betaDensity_vx {r : ℝ} (hr : 0 < r) :
    betaDensity α (vx r) = betaConst α * (vx r ^ α) ^ 2 * r ^ (2 * α + 1) / r := by
  have hx := vx_mem hr
  have h1 : 1 - vx r = r ^ 2 * vx r := by
    have : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
    simp only [vx]; field_simp; ring
  have h2 : (r ^ 2) ^ α = r ^ (2 * α + 1) / r := by
    rw [← Real.rpow_natCast_mul hr.le, Real.rpow_add_one hr.ne', mul_div_cancel_right₀ _ hr.ne']
    norm_num
  rw [betaDensity, h1, Real.mul_rpow (sq_nonneg r) hx.1.le, h2]
  ring

private lemma hasDerivAt_vt (hα : 0 < α) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (vt α) (-(2 * vm α r * vt α r / α)) r := by
  have hx := vx_mem hr
  refine ((hasDerivAt_betaRoot hα hx).comp r (hasDerivAt_vx r)).congr_deriv ?_
  have := (betaCDF_mem_Ioo hα.le hx).1.ne'
  rw [betaDensity_vx hr, vm, vt]
  field_simp

private lemma hasDerivAt_vs (hα : 0 < α) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (vs α) (vs' α r) r := by
  have h := (vt_mem hα hr).1.ne'
  refine (((hasDerivAt_vt hα hr).inv h).sub_const 1).congr_deriv ?_
  rw [vs']
  field_simp

private lemma hasDerivAt_vE (hα : 0 < α) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (vE α) (vE α r * (-2 * α * r * vx r + vm α r)) r := by
  have hx := (vx_mem hr).1
  have ht := (vt_mem hα hr).1
  have d1 := (hasDerivAt_vx r).rpow_const (p := α) (Or.inl hx.ne')
  have d2 := (hasDerivAt_vt hα hr).rpow_const (p := -(α / 2)) (Or.inl ht.ne')
  refine (d1.mul d2).congr_deriv ?_
  rw [vE, Real.rpow_sub_one hx.ne', Real.rpow_sub_one ht.ne']
  field_simp

private lemma hasDerivAt_vQ (hα : 0 < α) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (vQ α) (vQ' α r) r := by
  have hx := (vx_mem hr).1
  have hy := (betaCDF_mem_Ioo hα.le (vx_mem hr)).1
  have dY : HasDerivAt (fun r ↦ betaCDF α (vx r))
      (-(2 * vm α r * betaCDF α (vx r))) r := by
    refine ((hasDerivAt_betaCDF hα.le (vx r)).comp r (hasDerivAt_vx r)).congr_deriv ?_
    rw [betaDensity_vx hr, vm]
    field_simp
  have dX := ((hasDerivAt_vx r).rpow_const (p := α) (Or.inl hx.ne')).pow 2
  have dR := Real.hasDerivAt_rpow_const (p := 2 * α + 1) (Or.inl hr.ne')
  have dN := (((dX.mul (hasDerivAt_vx r)).mul (hasDerivAt_id r)).mul dR).div dY hy.ne'
  refine (((hasDerivAt_vs hα hr).const_mul (α / 2)).sub
    (dN.const_mul (α * betaConst α / (4 * (α + 1))))).congr_deriv ?_
  have e : α / 2 * vs' α r = vm α r / vt α r := by
    rw [vs']; field_simp
  rw [vQ', e]
  congr 1
  simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
  rw [Real.rpow_sub_one hx.ne', Real.rpow_sub_one hr.ne']
  field_simp
  push_cast
  ring

private lemma strictMonoOn_vs (hα : 0 < α) : StrictMonoOn (vs α) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun r hr ↦ (hasDerivAt_vs hα hr).continuousAt.continuousWithinAt) fun r hr ↦ ?_
  rw [interior_Ioi] at hr
  rw [(hasDerivAt_vs hα hr).deriv]
  exact vs'_pos hα hr

private lemma continuous_vt (hα : 0 < α) : Continuous (vt α) :=
  ((continuous_betaCDF hα.le).rpow_const fun _ ↦ Or.inr (one_div_nonneg.2 hα.le)).comp
    ((continuous_const.add (continuous_pow 2)).inv₀
      fun r ↦ (show (0 : ℝ) < 1 + r ^ 2 by positivity).ne')

private lemma exists_vs_eq (hα : 0 < α) {σ : ℝ} (hσ : 0 < σ) : ∃ r > 0, vs α r = σ := by
  have h0 : Tendsto (vt α) (𝓝[>] 0) (𝓝 1) := by
    refine ((continuous_vt hα).tendsto' 0 1 ?_).mono_left nhdsWithin_le_nhds
    simp [vt, vx, betaRoot, betaCDF_one hα.le]
  have h1 : Tendsto (vt α) atTop (𝓝 0) := by
    have hx : Tendsto vx atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp
        (tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop two_ne_zero))
    have hc : Continuous (betaRoot α) :=
      (continuous_betaCDF hα.le).rpow_const fun _ ↦ Or.inr (one_div_nonneg.2 hα.le)
    refine (hc.tendsto' 0 0 ?_).comp hx
    rw [betaRoot, betaCDF_zero, Real.zero_rpow (one_div_ne_zero hα.ne')]
  have hσ1 : (σ + 1)⁻¹ ∈ Ioo (0 : ℝ) 1 :=
    ⟨inv_pos.2 (by linarith), inv_lt_one_of_one_lt₀ (by linarith)⟩
  obtain ⟨a, ha, ha0⟩ := ((h0.eventually_const_lt hσ1.2).and self_mem_nhdsWithin).exists
  obtain ⟨b, hb, hab⟩ := ((h1.eventually_lt_const hσ1.1).and (eventually_gt_atTop a)).exists
  obtain ⟨r, hr, h⟩ := intermediate_value_Ioo' hab.le (continuous_vt hα).continuousOn
    (show (σ + 1)⁻¹ ∈ Ioo (vt α b) (vt α a) from ⟨hb, ha⟩)
  refine ⟨r, lt_trans ha0 hr.1, ?_⟩
  rw [vs, h, inv_inv, add_sub_cancel_right]

private lemma image_vs (hα : 0 < α) : vs α '' Ioi 0 = Ioi 0 := by
  refine Subset.antisymm ?_ fun σ hσ ↦ ?_
  · rintro _ ⟨r, hr, rfl⟩; exact vs_pos hα hr
  · obtain ⟨r, hr, h⟩ := exists_vs_eq hα hσ
    exact ⟨r, hr, h⟩

/-- Preimages under `vs` of null sets are null. -/
private lemma ae_comp_vs (hα : 0 < α) {p : ℝ → Prop} (h : ∀ᵐ σ, σ ∈ Ioi 0 → p σ) :
    ∀ᵐ r, r ∈ Ioi 0 → p (vs α r) := by
  have hex : ∀ σ ∈ Ioi (0 : ℝ), ∃ r, 0 < r ∧ vs α r = σ := fun σ hσ ↦ exists_vs_eq hα hσ
  choose! T hT0 hT using hex
  have hTd : ∀ σ ∈ Ioi (0 : ℝ), HasDerivAt T (1 / vs' α (T σ)) σ := by
    intro σ hσ
    have hev : ∀ᶠ y in 𝓝 σ, 0 < T y ∧ vs α (T y) = id y := by
      filter_upwards [Ioi_mem_nhds hσ] with y hy using ⟨hT0 y hy, hT y hy⟩
    have hc := continuousAt_of_strictMonoOn_comp (strictMonoOn_vs hα) continuousAt_id hev
    exact hasDerivAt_of_comp_eventuallyEq hc (hasDerivAt_vs hα (hT0 σ hσ))
      (vs'_pos hα (hT0 σ hσ)).ne' (hasDerivAt_id σ) (hev.mono fun y hy ↦ hy.2)
  set Z := {σ : ℝ | σ ∈ Ioi 0 ∧ ¬p σ}
  have hZ : volume Z = 0 := by
    refine measure_mono_null (fun σ hσ ↦ ?_) (ae_iff.1 h)
    exact fun h' ↦ hσ.2 (h' hσ.1)
  have hTZ : volume (T '' Z) = 0 :=
    addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      (fun σ hσ ↦ (hTd σ hσ.1).differentiableAt.differentiableWithinAt) hZ
  rw [ae_iff]
  refine measure_mono_null (fun r hr ↦ ?_) hTZ
  obtain ⟨hr0, hp⟩ := Classical.not_imp.1 hr
  have h0 : vs α r ∈ Ioi 0 := vs_pos hα hr0
  refine ⟨vs α r, ⟨h0, hp⟩, ?_⟩
  exact (strictMonoOn_vs hα).injOn (hT0 _ h0) hr0 (hT _ h0)

/-- The normalisation: `2 c Z = 1`. -/
private lemma two_betaConst_mul_blissMass (hα : 0 < α) :
    2 * betaConst α * blissMass (2 * α + 2) = 1 := by
  have himg : vx '' Ioi 0 = Ioo 0 1 := by
    refine Subset.antisymm ?_ fun x hx ↦ ?_
    · rintro _ ⟨r, hr, rfl⟩; exact vx_mem hr
    · have h : 0 < x⁻¹ - 1 := by
        have := (one_lt_inv₀ hx.1).2 hx.2
        linarith
      refine ⟨√(x⁻¹ - 1), Real.sqrt_pos.2 h, ?_⟩
      rw [vx, Real.sq_sqrt h.le, add_sub_cancel, inv_inv]
  have hinj : InjOn vx (Ioi 0) := by
    intro a ha b hb hab
    have : a ^ 2 = b ^ 2 := add_left_cancel (inv_injective hab)
    exact (sq_eq_sq₀ (le_of_lt ha) (le_of_lt hb)).1 this
  have h1 : ∫ x in Ioo (0 : ℝ) 1, betaDensity α x = 1 := by
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one]
    exact betaCDF_one hα.le
  rw [← himg, integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun r _ ↦ (hasDerivAt_vx r).hasDerivWithinAt) hinj] at h1
  refine Eq.trans ?_ h1
  rw [blissMass, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi fun r (hr : 0 < r) ↦ ?_
  have hx := (vx_mem hr).1
  have e : (1 + r ^ 2) ^ (-(2 * α + 2)) = (vx r ^ α) ^ 2 * vx r ^ 2 := by
    rw [Real.rpow_neg (by positivity), ← Real.inv_rpow (by positivity), ← vx,
      Real.rpow_add hx, two_mul, Real.rpow_add hx, Real.rpow_two]
    ring
  have h2 : |-2 * r * vx r ^ 2| = 2 * r * vx r ^ 2 := by
    rw [show -2 * r * vx r ^ 2 = -(2 * r * vx r ^ 2) by ring, abs_neg,
      abs_of_nonneg (by positivity)]
  rw [smul_eq_mul, h2, betaDensity_vx hr, e, show 2 * α + 2 - 1 = 2 * α + 1 by ring]
  field_simp

/-- The algebraic identity behind the change of variables. -/
private lemma key_identity {c x r X R Y τ u p m S : ℝ} (hα : 0 < α) (hx : x = (1 + r ^ 2)⁻¹)
    (hc : c ≠ 0) (hr : r ≠ 0) (hX : X ≠ 0) (hR : R ≠ 0) (hY : Y ≠ 0) (hτ : τ ≠ 0)
    (hm : m = c * X ^ 2 * R * x ^ 2 / Y) (hS : S = τ⁻¹ - 1) :
    S * (1 + S) * p ^ 2 / (2 * m / (α * τ)) +
      α * (α - 2) / 4 * (u ^ 2 * (2 * m / (α * τ))) +
      (2 * u * p * (α / 2 * S - α * c / (4 * (α + 1)) * (X ^ 2 * x * r * R / Y)) +
        u ^ 2 * (m / τ - α * c / (4 * (α + 1)) * (X ^ 2 * x * R / Y) *
          (-4 * α * r ^ 2 * x - 2 * r ^ 2 * x + 2 * α + 2 + 2 * m * r))) -
      c / (8 * (α + 1)) * ((p + (-2 * α * r * x + m) * u) ^ 2 * (X ^ 2 / Y)) * R =
    (p + m * u) ^ 2 *
      (S * (1 + S) / (2 * m / (α * τ)) - c / (8 * (α + 1)) * (X ^ 2 / Y) * R) := by
  have h1 : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
  have h2 : α + 1 ≠ 0 := by positivity
  have h3 := hα.ne'
  subst hm hS hx
  field_simp
  ring

/-- The pointwise inequality: here the comparison of Step 5 is used. -/
private lemma pointwise (hα : 1 < α) {r u p : ℝ} (hr : 0 < r) :
    betaConst α / (8 * (α + 1)) * ((p * vE α r +
        u * (vE α r * (-2 * α * r * vx r + vm α r))) ^ 2 * r ^ (2 * α + 1)) ≤
      vs α r * (1 + vs α r) * p ^ 2 / vs' α r + α * (α - 2) / 4 * (u ^ 2 * vs' α r) +
        (2 * u * p * vQ α r + u ^ 2 * vQ' α r) := by
  have hα0 : 0 < α := by linarith
  have hx := vx_mem hr
  have ht := vt_mem hα0 hr
  have hy := (betaCDF_mem_Ioo hα0.le hx).1
  have hc := betaConst_pos hα0.le
  have hX := Real.rpow_pos_of_pos hx.1 α
  have hR := Real.rpow_pos_of_pos hr (2 * α + 1)
  have hE : vE α r ^ 2 = (vx r ^ α) ^ 2 / betaCDF α (vx r) := by
    have h : (vt α r ^ (-(α / 2))) ^ 2 = (betaCDF α (vx r))⁻¹ := by
      change (betaRoot α (vx r) ^ (-(α / 2))) ^ 2 = (betaCDF α (vx r))⁻¹
      have h1 : 0 ≤ betaRoot α (vx r) := ht.1.le
      rw [← betaRoot_rpow hα0 hx, ← Real.rpow_neg h1, ← Real.rpow_mul_natCast h1]
      push_cast
      ring_nf
    rw [vE, mul_pow, h, div_eq_mul_inv]
  have hid := key_identity (α := α) (c := betaConst α) (x := vx r) (r := r) (X := vx r ^ α)
    (R := r ^ (2 * α + 1)) (Y := betaCDF α (vx r)) (τ := vt α r) (u := u) (p := p)
    (m := vm α r) (S := vs α r) hα0 rfl hc.ne' hr.ne' hX.ne' hR.ne' hy.ne' ht.1.ne' rfl rfl
  -- the sign of the right side
  have hsign : 0 ≤ vs α r * (1 + vs α r) / vs' α r -
      betaConst α / (8 * (α + 1)) * ((vx r ^ α) ^ 2 / betaCDF α (vx r)) *
        r ^ (2 * α + 1) := by
    have hS := betaDensity_sq_le hα hx
    have e1 : vx r * (1 - vx r) * betaDensity α (vx r) ^ 2 =
        betaConst α ^ 2 * vx r ^ 2 * ((vx r ^ α) ^ 2) ^ 2 * (r ^ (2 * α + 1)) ^ 2 := by
      have h1 : 1 - vx r = r ^ 2 * vx r := by
        have : (1 : ℝ) + r ^ 2 ≠ 0 := by positivity
        simp only [vx]; field_simp; ring
      rw [betaDensity_vx hr, h1]
      field_simp
    have e2 : betaCDF α (vx r) ^ (-(1 / α)) = (vt α r)⁻¹ := by
      rw [Real.rpow_neg hy.le, vt, betaRoot]
    rw [e1, e2] at hS
    have e3 : vs α r * (1 + vs α r) / vs' α r -
        betaConst α / (8 * (α + 1)) * ((vx r ^ α) ^ 2 / betaCDF α (vx r)) *
          r ^ (2 * α + 1) =
        (4 * α * (α + 1) * (betaCDF α (vx r) ^ 2 * ((vt α r)⁻¹ - 1)) -
          betaConst α ^ 2 * vx r ^ 2 * ((vx r ^ α) ^ 2) ^ 2 * (r ^ (2 * α + 1)) ^ 2) /
          (8 * (α + 1) * betaConst α * (vx r ^ α) ^ 2 * r ^ (2 * α + 1) * vx r ^ 2 *
            betaCDF α (vx r)) := by
      have := ht.1.ne'
      have := hy.ne'
      have := hx.1.ne'
      have := hc.ne'
      have := hX.ne'
      have := hR.ne'
      have : α + 1 ≠ 0 := by positivity
      rw [vs, vs', vm]
      field_simp
      ring
    rw [e3]
    refine div_nonneg (sub_nonneg.2 hS) ?_
    have := hx.1
    positivity
  have hf : (p * vE α r + u * (vE α r * (-2 * α * r * vx r + vm α r))) ^ 2 =
      (p + (-2 * α * r * vx r + vm α r) * u) ^ 2 * ((vx r ^ α) ^ 2 / betaCDF α (vx r)) := by
    rw [← hE]; ring
  have h := mul_nonneg (sq_nonneg (p + vm α r * u)) hsign
  rw [vs', vQ, vQ']
  rw [vs'] at h
  rw [hf]
  linarith

private lemma continuous_vx : Continuous vx :=
  (continuous_const.add (continuous_pow 2)).inv₀
    fun r ↦ (show (0 : ℝ) < 1 + r ^ 2 by positivity).ne'

private lemma contDiffOn_vs (hα : 0 < α) {ε R : ℝ} (hsub : Icc ε R ⊆ Ioi 0) :
    ContDiffOn ℝ 1 (vs α) (Icc ε R) := by
  rcases lt_or_ge ε R with hεR | hεR
  swap
  · exact fun r hr ↦ by
      have h : Icc ε R ⊆ {r} := fun y hy ↦
        le_antisymm (hy.2.trans (hεR.trans hr.1)) (hr.2.trans (hεR.trans hy.1))
      exact (contDiffWithinAt_singleton (f := vs α)).mono h
  rw [contDiffOn_one_iff_derivWithin (uniqueDiffOn_Icc hεR)]
  refine ⟨fun r hr ↦ (hasDerivAt_vs hα (hsub hr)).differentiableAt.differentiableWithinAt,
    ContinuousOn.congr (f := vs' α) (fun r hr ↦ ?_) fun r hr ↦
      (hasDerivAt_vs hα (hsub hr)).hasDerivWithinAt.derivWithin (uniqueDiffOn_Icc hεR r hr)⟩
  have hr0 : 0 < r := hsub hr
  have cx : ContinuousAt vx r := continuous_vx.continuousAt
  have c1 : ContinuousAt (fun r ↦ vx r ^ α) r := cx.rpow_const (Or.inr hα.le)
  have c2 : ContinuousAt (fun r : ℝ ↦ r ^ (2 * α + 1)) r :=
    Real.continuousAt_rpow_const _ _ (Or.inl hr0.ne')
  have c3 : ContinuousAt (fun r ↦ betaCDF α (vx r)) r :=
    (continuous_betaCDF hα.le).continuousAt.comp cx
  have c4 : ContinuousAt (vm α) r :=
    (((continuousAt_const.mul (c1.pow 2)).mul c2).mul (cx.pow 2)).div c3
      (betaCDF_mem_Ioo hα.le (vx_mem hr0)).1.ne'
  exact ((continuousAt_const.mul c4).div
    (continuousAt_const.mul (continuous_vt hα).continuousAt)
    (mul_ne_zero hα.ne' (vt_mem hα hr0).1.ne')).continuousWithinAt

private lemma contDiffOn_vQ (hα : 1 < α) {ε R : ℝ} (hsub : Icc ε R ⊆ Ioi 0) :
    ContDiffOn ℝ 1 (vQ α) (Icc ε R) := by
  have hα0 : 0 < α := by linarith
  have cx : ContDiffOn ℝ 1 vx (Icc ε R) :=
    ((contDiff_const.add (contDiff_id.pow 2)).inv
      fun r ↦ (show (0 : ℝ) < 1 + r ^ 2 by positivity).ne').contDiffOn
  have cX : ContDiffOn ℝ 1 (fun r ↦ vx r ^ α) (Icc ε R) :=
    cx.rpow_const_of_le (by exact_mod_cast hα.le)
  have cR : ContDiffOn ℝ 1 (fun r : ℝ ↦ r ^ (2 * α + 1)) (Icc ε R) :=
    contDiffOn_id.rpow_const_of_ne fun r hr ↦ (show (0 : ℝ) < r from hsub hr).ne'
  have cY : ContDiffOn ℝ 1 (fun r ↦ betaCDF α (vx r)) (Icc ε R) := by
    have : ContDiff ℝ 1 (betaCDF α) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun x ↦ (hasDerivAt_betaCDF hα0.le x).differentiableAt, ?_⟩
      rw [show deriv (betaCDF α) = betaDensity α from
        funext fun x ↦ (hasDerivAt_betaCDF hα0.le x).deriv]
      exact continuous_betaDensity hα0.le
    exact this.comp_contDiffOn cx
  exact (contDiffOn_const.mul (contDiffOn_vs hα0 hsub)).sub (contDiffOn_const.mul
    (((((cX.pow 2).mul cx).mul contDiffOn_id).mul cR).div cY
      fun r hr ↦ (betaCDF_mem_Ioo hα0.le (vx_mem (hsub hr))).1.ne'))

private lemma tendsto_vQ_zero (hα : 0 < α) : Tendsto (vQ α) (𝓝 0) (𝓝 0) := by
  have cY : ContinuousAt (fun r ↦ betaCDF α (vx r)) 0 :=
    ((continuous_betaCDF hα.le).comp continuous_vx).continuousAt
  have hx0 : vx 0 = 1 := by simp [vx]
  have c : ContinuousAt (vQ α) 0 := by
    have cs : ContinuousAt (vs α) 0 := by
      refine ((continuous_vt hα).continuousAt.inv₀ ?_).sub continuousAt_const
      simp [vt, betaRoot, hx0, betaCDF_one hα.le]
    have cX : ContinuousAt (fun r ↦ vx r ^ α) 0 :=
      continuous_vx.continuousAt.rpow_const (Or.inr hα.le)
    have cR : ContinuousAt (fun r : ℝ ↦ r ^ (2 * α + 1)) 0 :=
      Real.continuousAt_rpow_const _ _ (Or.inr (by positivity))
    refine (continuousAt_const.mul cs).sub (continuousAt_const.mul
      (((((cX.pow 2).mul continuous_vx.continuousAt).mul continuousAt_id).mul cR).div cY ?_))
    simp [hx0, betaCDF_one hα.le]
  have h0 : vQ α 0 = 0 := by
    simp [vQ, vs, vt, betaRoot, hx0, betaCDF_one hα.le]
  have h := c.tendsto
  rwa [h0] at h

/-- The main estimate: the Dirichlet integral of `f = (v ∘ σ) E` is bounded by the left side of
the radial inequality. -/
private lemma transport_bound (hα : 1 < α) {v : ℝ → ℝ} {M₀ R C : ℝ} (hR : 0 < R)
    (hRM : vs α R = M₀) (h0 : ∀ σ > 0, 0 ≤ v σ) (hC : ∀ σ > 0, v σ ≤ C)
    (hzero : ∀ σ ≥ M₀, v σ = 0) (hL : ∀ ε > 0, ∃ K : ℝ≥0, LipschitzOnWith K v (Ici ε))
    (hF : IntegrableOn (fun r ↦ vs' α r *
      (vs α r * (1 + vs α r) * deriv v (vs α r) ^ 2)) (Ioi 0))
    (hG : IntegrableOn (fun r ↦ vs' α r * v (vs α r) ^ 2) (Ioi 0)) :
    let I := (∫ r in Ioi 0, vs' α r * (vs α r * (1 + vs α r) * deriv v (vs α r) ^ 2)) +
      α * (α - 2) / 4 * ∫ r in Ioi 0, vs' α r * v (vs α r) ^ 2
    0 ≤ I ∧ ∫⁻ r in Ioi 0, ENNReal.ofReal (betaConst α / (8 * (α + 1)) *
      (deriv (fun r ↦ v (vs α r) * vE α r) r ^ 2 * r ^ (2 * α + 1))) ≤ ENNReal.ofReal I := by
  intro I
  have hα0 : 0 < α := by linarith
  set F := fun r ↦ vs' α r * (vs α r * (1 + vs α r) * deriv v (vs α r) ^ 2) with hFd
  set G := fun r ↦ vs' α r * v (vs α r) ^ 2 with hGd
  set H := fun r ↦ F r + α * (α - 2) / 4 * G r with hH
  set u := fun r ↦ v (vs α r) with hu
  set P := fun r ↦ u r ^ 2 * vQ α r with hP
  set k := fun r ↦ ENNReal.ofReal (betaConst α / (8 * (α + 1)) *
    (deriv (fun r ↦ v (vs α r) * vE α r) r ^ 2 * r ^ (2 * α + 1))) with hk
  have hHi : IntegrableOn H (Ioi 0) := hF.add (hG.const_mul _)
  have hmono := (strictMonoOn_vs hα0).monotoneOn
  -- beyond `R` everything vanishes
  have hbig : ∀ r > R, u r = 0 ∧ deriv v (vs α r) = 0 ∧
      deriv (fun r ↦ v (vs α r) * vE α r) r = 0 := by
    intro r hr
    have hr0 := hR.trans hr
    have hlt : M₀ < vs α r := hRM ▸ strictMonoOn_vs hα0 hR hr0 hr
    refine ⟨hzero _ hlt.le, ?_, ?_⟩
    · have : v =ᶠ[𝓝 (vs α r)] fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds hlt] with σ hσ using hzero σ (le_of_lt hσ)
      rw [this.deriv_eq, deriv_const]
    · have : (fun r ↦ v (vs α r) * vE α r) =ᶠ[𝓝 r] fun _ ↦ 0 := by
        filter_upwards [Ioi_mem_nhds hr] with y hy
        have : M₀ < vs α y := hRM ▸ strictMonoOn_vs hα0 hR (hR.trans hy) hy
        simp only [hzero _ this.le, zero_mul]
      rw [this.deriv_eq, deriv_const]
  have huR : u R = 0 := by
    simp only [hu, hRM]
    exact hzero _ le_rfl
  have hHI : ∫ r in (0 : ℝ)..R, H r = I := by
    have h : ∫ r in Ioi 0, H r = I := by
      rw [integral_add hF (hG.const_mul _), integral_const_mul]
    rw [← h, intervalIntegral.integral_of_le hR.le]
    refine (setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
      Ioc_subset_Ioi_self fun r hr ↦ ?_).symm
    have hrR : R < r := lt_of_not_ge fun h ↦ hr.2 ⟨hr.1, h⟩
    have h1 := (hbig r hrR).1
    simp only [hu] at h1
    simp only [hH, hFd, hGd, h1, (hbig r hrR).2.1]
    ring
  -- differentiability of `u`
  have hdiff : ∀ᵐ σ, σ ∈ Ioi (0 : ℝ) → DifferentiableAt ℝ v σ := by
    have key : ∀ n : ℕ, ∀ᵐ σ, σ ∈ Ioi (1 / (n + 1) : ℝ) → DifferentiableAt ℝ v σ := by
      intro n
      obtain ⟨K, hK⟩ := hL (1 / (n + 1)) (by positivity)
      filter_upwards [hK.ae_differentiableWithinAt_of_mem (μ := volume)] with σ hσ hσI
      exact (hσ (mem_Ici.2 (le_of_lt hσI))).differentiableAt (Ici_mem_nhds hσI)
    filter_upwards [ae_all_iff.2 key] with σ hσ hσ0
    obtain ⟨n, hn⟩ := exists_nat_one_div_lt (show (0 : ℝ) < σ from hσ0)
    exact hσ n hn
  have hdiff' := ae_comp_vs hα0 hdiff
  -- the estimate on `(ε, R)`
  have hstep : ∀ ε ∈ Ioo 0 R,
      ∫⁻ r in Ioo ε R, k r ≤ ENNReal.ofReal ((∫ r in ε..R, H r) - P ε) ∧
        0 ≤ (∫ r in ε..R, H r) - P ε := by
    intro ε hε
    have huI : uIcc ε R = Icc ε R := uIcc_of_le hε.2.le
    have hsub : Icc ε R ⊆ Ioi 0 := fun r hr ↦ hε.1.trans_le hr.1
    have hQc : ContDiffOn ℝ 1 (vs α) (Icc ε R) := contDiffOn_vs hα0 hsub
    have huac : AbsolutelyContinuousOnInterval u ε R := by
      obtain ⟨K, hK⟩ := hL (vs α ε) (vs_pos hα0 hε.1)
      obtain ⟨K', hK'⟩ := hQc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
      have h : LipschitzOnWith (K * K') u (Icc ε R) := hK.comp hK' fun r hr ↦
        hmono hε.1 (hsub hr) hr.1
      rw [← huI] at h
      exact h.absolutelyContinuousOnInterval
    have hQac : AbsolutelyContinuousOnInterval (vQ α) ε R := by
      have h : ContDiffOn ℝ 1 (vQ α) (Icc ε R) := contDiffOn_vQ hα hsub
      obtain ⟨K, hK⟩ := h.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
      rw [← huI] at hK
      exact hK.absolutelyContinuousOnInterval
    have hPac : AbsolutelyContinuousOnInterval P ε R := by
      have : P = fun r ↦ u r * u r * vQ α r := by
        funext r; simp only [hP, sq]
      rw [this]
      exact (huac.fun_mul huac).fun_mul hQac
    have hP' := hPac.intervalIntegrable_deriv
    have hHε : IntervalIntegrable H volume ε R :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hε.2.le).2
        (hHi.mono_set fun r hr ↦ hε.1.trans hr.1)
    have hFTC : ∫ r in ε..R, H r + deriv P r = (∫ r in ε..R, H r) - P ε := by
      have hPR : P R = 0 := by simp only [hP, huR]; ring
      rw [intervalIntegral.integral_add hHε hP', hPac.integral_deriv_eq_sub, hPR]
      ring
    have hae : ∀ᵐ r ∂volume.restrict (Ioo ε R),
        k r ≤ ENNReal.ofReal (H r + deriv P r) ∧ 0 ≤ H r + deriv P r := by
      refine (ae_restrict_iff' measurableSet_Ioo).2 ?_
      filter_upwards [hdiff'] with r hr hrI
      have hr0 : 0 < r := hε.1.trans hrI.1
      have dv := (hr hr0).hasDerivAt
      set p := deriv v (vs α r) * vs' α r with hp
      have du : HasDerivAt u p r := dv.comp r (hasDerivAt_vs hα0 hr0)
      have df := du.mul (hasDerivAt_vE hα0 hr0)
      have dP := (du.pow 2).mul (hasDerivAt_vQ hα0 hr0)
      have e1 : deriv (fun r ↦ v (vs α r) * vE α r) r =
          p * vE α r + u r * (vE α r * (-2 * α * r * vx r + vm α r)) := df.deriv
      have e2 : deriv P r = 2 * u r * p * vQ α r + u r ^ 2 * vQ' α r := by
        refine dP.deriv.trans ?_
        simp only [Pi.pow_apply]
        push_cast
        ring
      have e3 : H r = vs α r * (1 + vs α r) * p ^ 2 / vs' α r +
          α * (α - 2) / 4 * (u r ^ 2 * vs' α r) := by
        have := (vs'_pos hα0 hr0).ne'
        simp only [hH, hFd, hGd, hp, hu]
        field_simp
      have h := pointwise hα (u := u r) (p := p) hr0
      rw [← e1, ← e2, ← e3] at h
      refine ⟨ENNReal.ofReal_le_ofReal h, le_trans ?_ h⟩
      have := betaConst_pos hα0.le
      have := Real.rpow_nonneg hr0.le (2 * α + 1)
      positivity
    have hint : IntegrableOn (fun r ↦ H r + deriv P r) (Ioo ε R) :=
      (intervalIntegrable_iff_integrableOn_Ioo_of_le hε.2.le).1 (hHε.add hP')
    have hnn : 0 ≤ ∫ r in Ioo ε R, H r + deriv P r :=
      integral_nonneg_of_ae (hae.mono fun r h ↦ h.2)
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hε.2.le, hFTC] at hnn
    refine ⟨?_, hnn⟩
    refine (lintegral_mono_ae (hae.mono fun r h ↦ h.1)).trans_eq ?_
    rw [← ofReal_integral_eq_lintegral_ofReal hint (hae.mono fun r h ↦ h.2), ← hFTC,
      intervalIntegral.integral_of_le hε.2.le, integral_Ioc_eq_integral_Ioo]
  -- let `ε → 0`
  set e : ℕ → ℝ := fun n ↦ R / (n + 2) with he
  have heI : ∀ n, e n ∈ Ioo 0 R := by
    intro n
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    refine ⟨div_pos hR (by positivity), ?_⟩
    simp only [he]
    rw [div_lt_iff₀ (by positivity)]
    nlinarith
  have he0 : Tendsto e atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)
  have heW : Tendsto e atTop (𝓝[Icc 0 R] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨he0, Eventually.of_forall fun n ↦
      Ioo_subset_Icc_self (heI n)⟩
  have hHR : IntervalIntegrable H volume 0 R :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hR.le).2 (hHi.mono_set Ioc_subset_Ioi_self)
  have hlim1 : Tendsto (fun n ↦ ∫ r in e n..R, H r) atTop (𝓝 I) := by
    have h := intervalIntegral.continuousOn_primitive_interval_left (f := H) (a := 0) (b := R)
      (μ := volume) (by
        rw [uIcc_of_le hR.le]
        exact (intervalIntegrable_iff_integrableOn_Icc_of_le hR.le).1 hHR)
    have := (h 0 left_mem_uIcc).tendsto
    rw [uIcc_of_le hR.le, hHI] at this
    exact this.comp heW
  have hlim2 : Tendsto (fun n ↦ P (e n)) atTop (𝓝 0) := by
    have hQ0 : Tendsto (fun n ↦ vQ α (e n)) atTop (𝓝 0) := (tendsto_vQ_zero hα0).comp he0
    refine squeeze_zero_norm (a := fun n ↦ C ^ 2 * ‖vQ α (e n)‖) (fun n ↦ ?_) ?_
    · have hs := vs_pos hα0 (heI n).1
      rw [hP, norm_mul, norm_pow, Real.norm_of_nonneg (h0 _ hs)]
      exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (h0 _ hs) (hC _ hs) 2) (norm_nonneg _)
    · simpa using hQ0.norm.const_mul (C ^ 2)
  have hlim := hlim1.sub hlim2
  rw [sub_zero] at hlim
  have hanti : Antitone e := by
    intro a b hab
    simp only [he]
    gcongr
  have hmonoI : Monotone fun n ↦ Ioo (e n) R := fun a b hab ↦ Ioo_subset_Ioo_left (hanti hab)
  have hbound : ∀ n, ∫⁻ r in Ioo (e n) R, k r ≤ ENNReal.ofReal I := fun n ↦
    ge_of_tendsto (ENNReal.tendsto_ofReal hlim) (by
      filter_upwards [eventually_ge_atTop n] with m hm
      exact (lintegral_mono_set (hmonoI hm)).trans (hstep _ (heI m)).1)
  have hU : Ioo 0 R = ⋃ n, Ioo (e n) R := by
    refine Subset.antisymm (fun r hr ↦ ?_) (iUnion_subset fun n ↦ Ioo_subset_Ioo_left (heI n).1.le)
    obtain ⟨n, hn⟩ := (he0.eventually_lt_const hr.1).exists
    exact mem_iUnion.2 ⟨n, hn, hr.2⟩
  refine ⟨?_, ?_⟩
  · exact ge_of_tendsto hlim (Eventually.of_forall fun n ↦ (hstep _ (heI n)).2)
  · have hsplit : ∫⁻ r in Ioi 0, k r = ∫⁻ r in Ioo 0 R, k r := by
      rw [← Ioo_union_Ici_eq_Ioi hR, lintegral_union measurableSet_Ici
        (disjoint_left.2 fun r h h' ↦ (h.2.trans_le h').false)]
      have : ∫⁻ r in Ici R, k r = 0 := by
        rw [setLIntegral_congr Ioi_ae_eq_Ici.symm]
        refine setLIntegral_eq_zero measurableSet_Ioi fun r hr ↦ ?_
        simp only [hk, (hbig r hr).2.2]
        simp
      rw [this, add_zero]
    change ∫⁻ r in Ioi 0, k r ≤ _
    rw [hsplit, hU, setLIntegral_iUnion_of_directed _ hmonoI.directed_le]
    exact iSup_le hbound

/-- A nonzero antitone function vanishing far away has a last point of positivity. -/
private lemma exists_support_end {v : ℝ → ℝ} {M : ℝ} (hv : AntitoneOn v (Ioi 0))
    (h0 : ∀ σ > 0, 0 ≤ v σ) (hM : ∀ σ ≥ M, v σ = 0) (hvc : ContinuousOn v (Ioi 0))
    (hz : ∃ σ > 0, v σ ≠ 0) :
    ∃ M₀ > 0, (∀ σ > 0, σ < M₀ → 0 < v σ) ∧ (∀ σ > M₀, v σ = 0) ∧ ∀ σ ≥ M₀, v σ = 0 := by
  set S := {σ : ℝ | 0 < σ ∧ v σ ≠ 0}
  have hSne : S.Nonempty := hz
  have hSb : BddAbove S := ⟨M, fun σ hσ ↦ le_of_lt (lt_of_not_ge fun h ↦ hσ.2 (hM σ h))⟩
  set M₀ := sSup S
  have hM₀ : 0 < M₀ := by
    obtain ⟨σ, hσ⟩ := hSne
    exact hσ.1.trans_le (le_csSup hSb hσ)
  have hzero' : ∀ σ > M₀, v σ = 0 := fun σ hσ ↦ by
    by_contra h
    exact (le_csSup hSb ⟨hM₀.trans hσ, h⟩).not_gt hσ
  refine ⟨M₀, hM₀, fun σ hσ hlt ↦ ?_, hzero', fun σ hσ ↦ ?_⟩
  · obtain ⟨b, hb, hσb⟩ := exists_lt_of_lt_csSup hSne hlt
    exact ((h0 b hb.1).lt_of_ne' hb.2).trans_le (hv hσ hb.1 hσb.le)
  rcases hσ.lt_or_eq with h | rfl
  · exact hzero' σ h
  have h1 : Tendsto v (𝓝[>] M₀) (𝓝 (v M₀)) :=
    (hvc.continuousAt (Ioi_mem_nhds hM₀)).continuousWithinAt
  have h2 : Tendsto v (𝓝[>] M₀) (𝓝 0) :=
    tendsto_const_nhds.congr' (by
      filter_upwards [self_mem_nhdsWithin] with σ hσ using (hzero' σ hσ).symm)
  exact tendsto_nhds_unique h1 h2

private lemma vE_pos (hα : 0 < α) {r : ℝ} (hr : 0 < r) : 0 < vE α r :=
  mul_pos (Real.rpow_pos_of_pos (vx_mem hr).1 _) (Real.rpow_pos_of_pos (vt_mem hα hr).1 _)

private lemma vE_le (hα : 0 < α) {b r : ℝ} (hb : 0 < b) (hr : r ∈ Ioc 0 b) :
    vE α r ≤ vt α b ^ (-(α / 2)) := by
  have htb := (vt_mem hα hb).1
  have htr := vt_mem hα hr.1
  have h : vt α b ≤ vt α r := by
    have h := (strictMonoOn_vs hα).monotoneOn hr.1 hb hr.2
    simp only [vs, sub_le_sub_iff_right] at h
    exact (inv_le_inv₀ htr.1 htb).1 h
  have h1 : vx r ^ α ≤ 1 := Real.rpow_le_one (vx_mem hr.1).1.le (vx_mem hr.1).2.le hα.le
  refine (mul_le_of_le_one_left (Real.rpow_nonneg htr.1.le _) h1).trans ?_
  exact Real.rpow_le_rpow_of_nonpos htb h (by linarith)

/-- `f = (v ∘ σ) E` is locally Lipschitz. -/
private lemma lipschitz_comp_vs (hα : 1 < α) {v : ℝ → ℝ} {C : ℝ} (h0 : ∀ σ > 0, 0 ≤ v σ)
    (hC : ∀ σ > 0, v σ ≤ C) (hL : ∀ ε > 0, ∃ K : ℝ≥0, LipschitzOnWith K v (Ici ε))
    (a b : ℝ) (ha : 0 < a) :
    ∃ K, LipschitzOnWith K (fun r ↦ v (vs α r) * vE α r) (Icc a b) := by
  have hα0 : 0 < α := by linarith
  rcases lt_or_ge b a with hab | hab
  · exact ⟨0, by simp [Icc_eq_empty hab.not_ge]⟩
  have hsub : Icc a b ⊆ Ioi 0 := fun r hr ↦ ha.trans_le hr.1
  have hb : 0 < b := ha.trans_le hab
  obtain ⟨K, hK⟩ := hL (vs α a) (vs_pos hα0 ha)
  obtain ⟨K₁, hK₁⟩ := (contDiffOn_vs hα0 hsub).exists_lipschitzOnWith one_ne_zero
    (convex_Icc _ _) isCompact_Icc
  have hu : LipschitzOnWith (K * K₁) (fun r ↦ v (vs α r)) (Icc a b) := hK.comp hK₁
    fun r hr ↦ (strictMonoOn_vs hα0).monotoneOn ha (hsub hr) hr.1
  have hEc : ContDiffOn ℝ 1 (vE α) (Icc a b) := by
    have cx : ContDiffOn ℝ 1 vx (Icc a b) :=
      ((contDiff_const.add (contDiff_id.pow 2)).inv
        fun r ↦ (show (0 : ℝ) < 1 + r ^ 2 by positivity).ne').contDiffOn
    have ct : ContDiffOn ℝ 1 (vt α) (Icc a b) := by
      have h : ContDiffOn ℝ 1 (fun r ↦ (vs α r + 1)⁻¹) (Icc a b) :=
        ((contDiffOn_vs hα0 hsub).add contDiffOn_const).inv fun r hr ↦
          (add_pos (vs_pos hα0 (hsub hr)) one_pos).ne'
      exact h.congr fun r _ ↦ by simp [vs]
    exact (cx.rpow_const_of_le (by exact_mod_cast hα.le)).mul
      (ct.rpow_const_of_ne fun r hr ↦ (vt_mem hα0 (hsub hr)).1.ne')
  obtain ⟨K₂, hK₂⟩ := hEc.exists_lipschitzOnWith one_ne_zero (convex_Icc _ _) isCompact_Icc
  set B := vt α b ^ (-(α / 2))
  obtain ⟨K₃, hK₃⟩ := (contDiff_mul (𝕜 := ℝ) (𝔸 := ℝ) (n := 1)).contDiffOn
    |>.exists_lipschitzOnWith (s := Icc 0 C ×ˢ Icc 0 B) one_ne_zero
      ((convex_Icc _ _).prod (convex_Icc _ _)) (isCompact_Icc.prod isCompact_Icc)
  refine ⟨_, hK₃.comp (hu.prodMk hK₂) fun r hr ↦ ?_⟩
  have hr0 : 0 < r := hsub hr
  exact ⟨⟨h0 _ (vs_pos hα0 hr0), hC _ (vs_pos hα0 hr0)⟩,
    (vE_pos hα0 hr0).le, vE_le hα0 hb ⟨hr0, hr.2⟩⟩

/-- `α ∫ v^s dσ` in the variable `r`. -/
private lemma integral_rpow_comp_vs (hα : 0 < α) {v : ℝ → ℝ} {R : ℝ}
    (h0 : ∀ σ > 0, 0 ≤ v σ) (hR : 0 ≤ R) (hfzero : ∀ r ≥ R, v (vs α r) * vE α r = 0) :
    α * ∫ r in Ioi 0, vs' α r * v (vs α r) ^ (2 * (α + 1) / α) =
      2 * betaConst α *
        ∫ r in (0 : ℝ)..R, (v (vs α r) * vE α r) ^ (2 * (α + 1) / α) * r ^ (2 * α + 1) := by
  set s := 2 * (α + 1) / α with hsd
  have hs : 0 < s := div_pos (by linarith) hα
  set f := fun r ↦ v (vs α r) * vE α r with hfd
  change _ = 2 * betaConst α * ∫ r in (0 : ℝ)..R, f r ^ s * r ^ (2 * α + 1)
  have hpt : ∀ r ∈ Ioi (0 : ℝ), α * (vs' α r * v (vs α r) ^ s) =
      2 * betaConst α * (f r ^ s * r ^ (2 * α + 1)) := by
    intro r (hr : 0 < r)
    have hx := (vx_mem hr).1
    have ht := (vt_mem hα hr).1
    have hy : betaCDF α (vx r) = vt α r ^ α := (betaRoot_rpow hα (vx_mem hr)).symm
    have hfs : f r ^ s = v (vs α r) ^ s *
        ((vx r ^ α) ^ 2 * vx r ^ 2 * (vt α r ^ α * vt α r)⁻¹) := by
      have e1 : (vx r ^ α) ^ s = (vx r ^ α) ^ 2 * vx r ^ 2 := by
        rw [← Real.rpow_mul hx.le, show α * s = α + α + 2 by rw [hsd]; field_simp; ring,
          Real.rpow_add hx, Real.rpow_add hx, Real.rpow_two]
        ring
      have e2 : (vt α r ^ (-(α / 2))) ^ s = (vt α r ^ α * vt α r)⁻¹ := by
        rw [← Real.rpow_mul ht.le, show -(α / 2) * s = -(α + 1) by rw [hsd]; field_simp,
          Real.rpow_neg ht.le, Real.rpow_add_one ht.ne']
      simp only [hfd, vE]
      rw [Real.mul_rpow (h0 _ (vs_pos hα hr)) (by positivity),
        Real.mul_rpow (Real.rpow_nonneg hx.le _) (Real.rpow_nonneg ht.le _), e1, e2]
    have := (Real.rpow_pos_of_pos ht α).ne'
    rw [hfs, vs', vm, hy]
    field_simp
  rw [← integral_const_mul, setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul,
    intervalIntegral.integral_of_le hR]
  congr 1
  refine setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
    Ioc_subset_Ioi_self fun r hr ↦ ?_
  have hrR : R < r := lt_of_not_ge fun h ↦ hr.2 ⟨hr.1, h⟩
  have : f r = 0 := hfzero r hrR.le
  rw [this, Real.zero_rpow hs.ne', zero_mul]

/-- `radial_sobolev` for a function which is not zero. -/
private lemma radial_of_ne_zero (hα : 1 < α) {v : ℝ → ℝ} {M C : ℝ} (hv : AntitoneOn v (Ioi 0))
    (h0 : ∀ σ > 0, 0 ≤ v σ) (hC : ∀ σ > 0, v σ ≤ C) (hM : ∀ σ ≥ M, v σ = 0)
    (hL : ∀ ε > 0, ∃ K : ℝ≥0, LipschitzOnWith K v (Ici ε))
    (hD : ∫⁻ σ in Ioi 0, ENNReal.ofReal (σ * (1 + σ) * deriv v σ ^ 2) ≠ ∞)
    (hz : ∃ σ > 0, v σ ≠ 0) :
    α / 4 * (α * ∫ σ in Ioi 0, v σ ^ (2 * (α + 1) / α)) ^ (α / (α + 1)) ≤
      (∫⁻ σ in Ioi 0, ENNReal.ofReal (σ * (1 + σ) * deriv v σ ^ 2)).toReal +
        α * (α - 2) / 4 * ∫ σ in Ioi 0, v σ ^ 2 := by
  have hα0 : 0 < α := by linarith
  set s := 2 * (α + 1) / α with hsd
  have : 0 < s := div_pos (by linarith) hα0
  have hc := betaConst_pos hα0.le
  have hvc : ContinuousOn v (Ioi 0) := fun σ (hσ : 0 < σ) ↦ by
    obtain ⟨K, hK⟩ := hL (σ / 2) (half_pos hσ)
    exact (hK.continuousOn.continuousAt (Ici_mem_nhds (by linarith))).continuousWithinAt
  obtain ⟨M₀, hM₀, hpos, hzero', hzero⟩ := exists_support_end hv h0 hM hvc hz
  obtain ⟨R, hR, hRM⟩ := exists_vs_eq hα0 hM₀
  -- change of variables
  have hder : ∀ r ∈ Ioi (0 : ℝ), HasDerivWithinAt (vs α) (vs' α r) (Ioi 0) r := fun r hr ↦
    (hasDerivAt_vs hα0 hr).hasDerivWithinAt
  have hinj := (strictMonoOn_vs hα0).injOn
  have habs : ∀ r ∈ Ioi (0 : ℝ), |vs' α r| = vs' α r := fun r hr ↦
    abs_of_pos (vs'_pos hα0 hr)
  have hcv : ∀ g : ℝ → ℝ, ∫ σ in Ioi 0, g σ = ∫ r in Ioi 0, vs' α r * g (vs α r) := by
    intro g
    have h := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi hder hinj g
    rw [image_vs hα0] at h
    exact h.trans (setIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      simp only [habs r hr, smul_eq_mul])
  have hvsm : Measurable (vs α) :=
    ((continuous_vt hα0).measurable.inv).sub measurable_const
  have hvs'm : Measurable (vs' α) := by
    have cx : Measurable vx := continuous_vx.measurable
    have cY : Measurable fun r ↦ betaCDF α (vx r) :=
      (continuous_betaCDF hα0.le).measurable.comp cx
    have cm : Measurable (vm α) :=
      (((measurable_const.mul ((cx.pow_const α).pow_const 2)).mul
        (measurable_id.pow_const _)).mul (cx.pow_const 2)).div cY
    exact (cm.const_mul 2).div ((continuous_vt hα0).measurable.const_mul α)
  -- the Dirichlet integral
  set F := fun r ↦ vs' α r * (vs α r * (1 + vs α r) * deriv v (vs α r) ^ 2) with hFd
  have hF0 : ∀ r ∈ Ioi (0 : ℝ), 0 ≤ F r := fun r hr ↦ by
    have := vs'_pos hα0 hr
    have := vs_pos hα0 hr
    simp only [hFd]
    positivity
  have hDF : ∫⁻ σ in Ioi 0, ENNReal.ofReal (σ * (1 + σ) * deriv v σ ^ 2) =
      ∫⁻ r in Ioi 0, ENNReal.ofReal (F r) := by
    have h := lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Ioi hder hinj
      fun σ ↦ ENNReal.ofReal (σ * (1 + σ) * deriv v σ ^ 2)
    rw [image_vs hα0] at h
    exact h.trans (setLIntegral_congr_fun measurableSet_Ioi fun r hr ↦ by
      simp only [habs r hr, hFd, ← ENNReal.ofReal_mul (vs'_pos hα0 hr).le])
  have hFm : Measurable F :=
    hvs'm.mul ((hvsm.mul (measurable_const.add hvsm)).mul
      (((measurable_deriv v).comp hvsm).pow_const 2))
  have hF0ae : 0 ≤ᵐ[volume.restrict (Ioi 0)] F :=
    (ae_restrict_iff' measurableSet_Ioi).2 (ae_of_all _ hF0)
  have hFi : IntegrableOn F (Ioi 0) :=
    (lintegral_ofReal_ne_top_iff_integrable hFm.aestronglyMeasurable hF0ae).1 (hDF ▸ hD)
  have hDval : (∫⁻ σ in Ioi 0, ENNReal.ofReal (σ * (1 + σ) * deriv v σ ^ 2)).toReal =
      ∫ r in Ioi 0, F r := by
    rw [hDF, integral_eq_lintegral_of_nonneg_ae hF0ae hFm.aestronglyMeasurable]
  -- the integral of `v²`
  have hv2 : IntegrableOn (fun σ ↦ v σ ^ 2) (Ioi 0) := by
    rw [← Ioc_union_Ioi_eq_Ioi hM₀.le]
    refine IntegrableOn.union ?_ ?_
    · refine IntegrableOn.of_bound (by simp)
        (((hvc.mono Ioc_subset_Ioi_self).pow 2).aestronglyMeasurable measurableSet_Ioc)
        (C ^ 2) ((ae_restrict_iff' measurableSet_Ioc).2 (ae_of_all _ fun σ hσ ↦ ?_))
      rw [norm_pow, Real.norm_of_nonneg (h0 σ hσ.1)]
      exact pow_le_pow_left₀ (h0 σ hσ.1) (hC σ hσ.1) 2
    · refine integrableOn_zero.congr_fun (fun σ hσ ↦ ?_) measurableSet_Ioi
      simp only [hzero' σ hσ, zero_pow two_ne_zero]
  have hGi : IntegrableOn (fun r ↦ vs' α r * v (vs α r) ^ 2) (Ioi 0) := by
    have h := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi hder hinj
      fun σ ↦ v σ ^ 2
    rw [image_vs hα0] at h
    exact (h.1 hv2).congr_fun (fun r hr ↦ by simp only [habs r hr, smul_eq_mul])
      measurableSet_Ioi
  -- the function `f`
  set f := fun r ↦ v (vs α r) * vE α r with hfd
  have hlt : ∀ r ∈ Ioo 0 R, vs α r < M₀ := fun r hr ↦ hRM ▸ strictMonoOn_vs hα0 hr.1 hR hr.2
  have hge : ∀ r ≥ R, M₀ ≤ vs α r := fun r hr ↦
    hRM ▸ (strictMonoOn_vs hα0).monotoneOn hR (hR.trans_le hr) hr
  have hfpos : ∀ r ∈ Ioo 0 R, 0 < f r := fun r hr ↦
    mul_pos (hpos _ (vs_pos hα0 hr.1) (hlt r hr)) (vE_pos hα0 hr.1)
  have hfzero : ∀ r ≥ R, f r = 0 := fun r hr ↦ by
    simp only [hfd, hzero _ (hge r hr), zero_mul]
  have hC0 : 0 ≤ C := (h0 1 one_pos).trans (hC 1 one_pos)
  have hfB : ∀ r > 0, f r ≤ C * vt α R ^ (-(α / 2)) := by
    intro r hr
    rcases lt_or_ge r R with h | h
    · exact mul_le_mul (hC _ (vs_pos hα0 hr)) (vE_le hα0 hR ⟨hr, h.le⟩) (vE_pos hα0 hr).le hC0
    · rw [hfzero r h]
      exact mul_nonneg hC0 (Real.rpow_nonneg (vt_mem hα0 hR).1.le _)
  have hfL : ∀ a b, 0 < a → ∃ K, LipschitzOnWith K f (Icc a b) :=
    lipschitz_comp_vs hα h0 hC hL
  -- the two inequalities
  have hN : (2 : ℝ) < 2 * α + 2 := by linarith
  have hbliss := bliss_sobolev hN hR hfpos hfzero hfB hfL
  obtain ⟨hI, htr⟩ := transport_bound hα hR hRM h0 hC hzero hL hFi hGi
  rw [← hcv fun σ ↦ v σ ^ 2, ← hFd] at hI htr
  set I := (∫ r in Ioi 0, F r) + α * (α - 2) / 4 * ∫ σ in Ioi 0, v σ ^ 2 with hId
  rw [hDval, ← hId]
  set Z := blissMass (2 * α + 2)
  have hZ0 : 0 < Z := blissMass_pos (by linarith)
  set A := ∫ r in (0 : ℝ)..R, f r ^ (2 * (2 * α + 2) / (2 * α + 2 - 2)) *
    r ^ (2 * α + 2 - 1) with hA
  have hsN : 2 * (2 * α + 2) / (2 * α + 2 - 2) = s := by
    rw [hsd, show 2 * α + 2 - 2 = 2 * α by ring]
    field_simp
  have hN1 : 2 * α + 2 - 1 = 2 * α + 1 := by ring
  have hA0 : 0 ≤ A := by
    refine intervalIntegral.integral_nonneg_of_ae_restrict hR.le ?_
    rw [← restrict_Ioo_eq_restrict_Icc]
    refine (ae_restrict_iff' measurableSet_Ioo).2 (ae_of_all _ fun r hr ↦ ?_)
    exact mul_nonneg (Real.rpow_nonneg (hfpos r hr).le _) (Real.rpow_nonneg hr.1.le _)
  have hvs : α * ∫ σ in Ioi 0, v σ ^ s = 2 * betaConst α * A := by
    rw [hcv fun σ ↦ v σ ^ s, hA, hsN, hN1]
    exact integral_rpow_comp_vs hα0 h0 hR.le hfzero
  -- conclusion
  set K := betaConst α / (8 * (α + 1)) with hK
  have hK0 : 0 < K := div_pos hc (by linarith)
  have h1 : ENNReal.ofReal (K * ((2 * α + 2) * (2 * α + 2 - 2) * Z ^ (2 / (2 * α + 2)) *
      A ^ ((2 * α + 2 - 2) / (2 * α + 2)))) ≤ ENNReal.ofReal I := by
    rw [ENNReal.ofReal_mul hK0.le]
    refine (mul_le_mul_right hbliss _).trans ?_
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine le_trans (le_of_eq (lintegral_congr fun r ↦ ?_)) htr
    rw [← ENNReal.ofReal_mul hK0.le, hN1]
  rw [ENNReal.ofReal_le_ofReal_iff hI] at h1
  refine le_trans (le_of_eq ?_) h1
  have hZc : 2 * betaConst α = Z⁻¹ :=
    eq_inv_of_mul_eq_one_left (two_betaConst_mul_blissMass hα0)
  have hexp : (2 * α + 2 - 2) / (2 * α + 2) = α / (α + 1) := by
    rw [show 2 * α + 2 - 2 = 2 * α by ring, show 2 * α + 2 = 2 * (α + 1) by ring]
    exact mul_div_mul_left _ _ two_ne_zero
  have hZe : Z ^ (2 / (2 * α + 2)) = Z * (Z ^ (α / (α + 1)))⁻¹ := by
    have h : 2 / (2 * α + 2) = 1 - α / (α + 1) := by
      have : α + 1 ≠ 0 := by positivity
      field_simp
      ring
    rw [h, Real.rpow_sub hZ0, Real.rpow_one, div_eq_mul_inv]
  have hKc : K = Z⁻¹ / (16 * (α + 1)) := by
    rw [hK, ← hZc, show 16 * (α + 1) = 2 * (8 * (α + 1)) by ring,
      mul_div_mul_left _ _ two_ne_zero]
  rw [hvs, hZc, hexp, hZe, hKc, Real.mul_rpow (inv_nonneg.2 hZ0.le) hA0, Real.inv_rpow hZ0.le]
  have := (Real.rpow_pos_of_pos hZ0 (α / (α + 1))).ne'
  have : α + 1 ≠ 0 := by positivity
  have := hZ0.ne'
  field_simp
  ring

/-- The sharp inequality (S) of the hyperbolic plane for radial decreasing functions, in the
variable `σ = |w|² / (1 - |w|²)`. There is equality for `v = (1 + σ)^{-α/2}`. -/
theorem radial_sobolev (hα : 1 < α) {v : ℝ → ℝ} {M C : ℝ} (hv : AntitoneOn v (Ioi 0))
    (h0 : ∀ σ > 0, 0 ≤ v σ) (hC : ∀ σ > 0, v σ ≤ C) (hM : ∀ σ ≥ M, v σ = 0)
    (hL : ∀ ε > 0, ∃ K : ℝ≥0, LipschitzOnWith K v (Ici ε))
    (hD : ∫⁻ σ in Ioi 0, ENNReal.ofReal (σ * (1 + σ) * deriv v σ ^ 2) ≠ ∞) :
    α / 4 * (α * ∫ σ in Ioi 0, v σ ^ (2 * (α + 1) / α)) ^ (α / (α + 1)) ≤
      (∫⁻ σ in Ioi 0, ENNReal.ofReal (σ * (1 + σ) * deriv v σ ^ 2)).toReal +
        α * (α - 2) / 4 * ∫ σ in Ioi 0, v σ ^ 2 := by
  have hα0 : 0 < α := by linarith
  have hs : 0 < 2 * (α + 1) / α := div_pos (by linarith) hα0
  by_cases hz : ∀ σ > 0, v σ = 0
  · have h1 : ∫ σ in Ioi 0, v σ ^ (2 * (α + 1) / α) = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun σ hσ ↦ by
        rw [hz σ hσ, Real.zero_rpow hs.ne']
    have h2 : ∫ σ in Ioi 0, v σ ^ 2 = 0 :=
      setIntegral_eq_zero_of_forall_eq_zero fun σ hσ ↦ by
        rw [hz σ hσ, zero_pow two_ne_zero]
    rw [h1, h2, mul_zero, Real.zero_rpow (div_pos hα0 (by linarith)).ne', mul_zero, mul_zero,
      add_zero]
    exact ENNReal.toReal_nonneg
  push Not at hz
  exact radial_of_ne_zero hα hv h0 hC hM hL hD hz

end ContractiveBergman
