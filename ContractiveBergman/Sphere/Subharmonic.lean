/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Sphere.Entropy
public import TauCeti.Analysis.InnerProductSpace.Harmonic.Subharmonic

/-!
# Hypercontractivity for the exponentials of subharmonic functions

For `h` subharmonic in the ball and `r² ≤ p/q`, `‖e^{h(r·)}‖_{L^q(σ)} ≤ ‖e^h‖_{L^p(σ)}`
(`exp_hypercontractive`), by duality: Gibbs' inequality, the symmetry of the Poisson kernel and the
entropy inequality `entropy_le`. This is the part of Beckner's theorem on the sphere which the
proof of Theorem 6 of Bayart, Brevig, Haimi, Ortega-Cerdà and Perfekt, Trans. Amer. Math. Soc.
371 (2019), needs. See `blueprint/M04_Sphere.md`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter InnerProductSpace
open scoped ENNReal NNReal ComplexConjugate Topology RealInnerProductSpace

namespace ContractiveBergman

namespace SphereAux

variable {k : ℕ}

/-- The Poisson kernel with respect to the normalized surface measure. -/
noncomputable def poisson (x y : EuclideanSpace ℝ (Fin (k + 1))) : ℝ :=
  (1 - ‖x‖ ^ 2) / ‖x - y‖ ^ (k + 1)

/-- Tau Ceti's Poisson integral as an integral against `poisson` for the normalized measure. -/
theorem ballPoissonIntegral_eq (g : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ)
    (x : EuclideanSpace ℝ (Fin (k + 1))) :
    TauCeti.ballPoissonIntegral g x = ∫ η, poisson x η.val * g η ∂sphereMeasure k := by
  have h : (volume : Measure (EuclideanSpace ℝ (Fin (k + 1)))).toSphere.real univ =
      ((k + 1 : ℕ) : ℝ) * volume.real (ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) := by
    rw [Measure.toSphere_real_apply_univ, finrank_euclideanSpace_fin]
  rw [integral_sphereMeasure, h, TauCeti.ballPoissonIntegral_def, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  simp only [TauCeti.ballPoissonKernel_def, poisson]
  field_simp

/-- A point of the open ball is at positive distance from the points of the sphere. -/
theorem norm_sub_pos {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : ‖x‖ < 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) : 0 < ‖x - η.val‖ := by
  refine norm_pos_iff.2 (sub_ne_zero.2 fun h ↦ ?_)
  rw [h, norm_eq_of_mem_sphere] at hx
  exact lt_irrefl _ hx

/-- The Poisson kernel is positive. -/
theorem poisson_pos {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : ‖x‖ < 1)
    (η : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) : 0 < poisson x η.val := by
  exact div_pos (one_sub_sq_norm_pos hx) (pow_pos (norm_sub_pos hx η) _)

/-- The Poisson kernel is continuous in the point of the sphere. -/
theorem continuous_poisson {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : ‖x‖ < 1) :
    Continuous fun η : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦ poisson x η.val :=
  continuous_const.div ((continuous_const.sub continuous_subtypeVal).norm.pow _)
    fun η ↦ (pow_pos (norm_sub_pos hx η) _).ne'

/-- The Poisson kernel has mass one. -/
theorem integral_poisson {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : ‖x‖ < 1) :
    ∫ η : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, poisson x η.val ∂sphereMeasure k = 1 := by
  have h := ballPoissonIntegral_eq (fun _ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦ 1) x
  simp only [mul_one] at h
  rw [← h, TauCeti.ballPoissonIntegral_def]
  simp only [mul_one]
  exact TauCeti.integral_ballPoissonKernel (Nat.succ_ne_zero k) hx

/-- The symmetry `P(rξ, η) = P(rη, ξ)` for points of the sphere. -/
theorem poisson_symm {r : ℝ} (hr : 0 ≤ r)
    (ξ η : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1) :
    poisson (r • ξ.val) η.val = poisson (r • η.val) ξ.val := by
  have h1 : ∀ θ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, ‖r • θ.val‖ = r := fun θ ↦ by
    rw [norm_smul, norm_eq_of_mem_sphere θ, mul_one, Real.norm_of_nonneg hr]
  have h2 : ‖r • ξ.val - η.val‖ = ‖r • η.val - ξ.val‖ := by
    refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
    rw [norm_sub_sq_real, norm_sub_sq_real, h1, h1, norm_eq_of_mem_sphere ξ,
      norm_eq_of_mem_sphere η, real_inner_smul_left, real_inner_smul_left,
      real_inner_comm ξ.val η.val]
  rw [poisson, poisson, h1, h1, h2]

/-- A `C²` function with nonnegative Laplacian lies below its Poisson integral. -/
theorem le_integral_poisson {h : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hc : ContinuousOn h (closedBall 0 1)) (h2 : ContDiffOn ℝ 2 h (ball 0 1))
    (hΔ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, 0 ≤ Laplacian.laplacian h x)
    {x : EuclideanSpace ℝ (Fin (k + 1))} (hx : ‖x‖ < 1) :
    h x ≤ ∫ η, poisson x η.val * h η.val ∂sphereMeasure k := by
  have hg : Continuous fun η : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦ h η.val :=
    hc.comp_continuous continuous_subtypeVal fun η ↦ sphere_subset_closedBall η.property
  obtain ⟨H, hH, hHc, hHg, hHP⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eq hg
  have hle := (h2.subharmonicOn_of_laplacian_nonneg isOpen_ball hΔ).le_of_le_sphere hc hH hHc
    fun y hy ↦ (hHg ⟨y, hy⟩).symm.le
  have hxb : x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 := mem_ball_zero_iff.2 hx
  refine (hle x (ball_subset_closedBall hxb)).trans_eq ?_
  rw [hHP hxb, ballPoissonIntegral_eq]

/-- The entropy inequality for the Poisson extension `u` of positive data `G` of integral one:
`∫ g log g ≤ r² ∫ G log G` for `g = u(r·)`. -/
theorem entropy_le {G : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ} (hG : Continuous G)
    (hpos : ∀ ξ, 0 < G ξ) (hG1 : ∫ ξ, G ξ ∂sphereMeasure k = 1) {r : ℝ}
    (hr : r ∈ Ico (0 : ℝ) 1) :
    ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        (∫ η, poisson (r • ξ.val) η.val * G η ∂sphereMeasure k) *
          Real.log (∫ η, poisson (r • ξ.val) η.val * G η ∂sphereMeasure k) ∂sphereMeasure k ≤
      r ^ 2 * ∫ ξ, G ξ * Real.log (G ξ) ∂sphereMeasure k := by
  obtain ⟨U, hU, hUc, hUG, hUP⟩ :=
    TauCeti.exists_harmonicOnNhd_ball_continuousOn_closedBall_eq hG
  obtain ⟨ξ₀, -, hmin⟩ := isCompact_univ.exists_isMinOn
    (s := (univ : Set (sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1)))
    ⟨⟨EuclideanSpace.single 0 1, by simp⟩, mem_univ _⟩ hG.continuousOn
  have hδ : ∀ ξ, G ξ₀ ≤ G ξ := fun ξ ↦ hmin (mem_univ ξ)
  have hUeq : ∀ x : EuclideanSpace ℝ (Fin (k + 1)), ‖x‖ < 1 →
      U x = ∫ η, poisson x η.val * G η ∂sphereMeasure k := fun x hx ↦ by
    rw [hUP (mem_ball_zero_iff.2 hx), ballPoissonIntegral_eq]
  have hUpos : ∀ x ∈ closedBall (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, 0 < U x := by
    intro x hx
    rcases (mem_closedBall_zero_iff.1 hx).lt_or_eq with h | h
    · refine (hpos ξ₀).trans_le ?_
      rw [hUeq x h]
      have h1 : ∫ η, poisson x η.val * G ξ₀ ∂sphereMeasure k = G ξ₀ := by
        rw [integral_mul_const, integral_poisson h, one_mul]
      rw [← h1]
      exact integral_mono (integrable_of_continuous ((continuous_poisson h).mul continuous_const))
        (integrable_of_continuous ((continuous_poisson h).mul hG))
        fun η ↦ mul_le_mul_of_nonneg_left (hδ η) (poisson_pos h η).le
    · have := hUG ⟨x, mem_sphere_zero_iff_norm.2 h⟩
      rw [this]
      exact hpos _
  have key := sphereMean_mul_log_le hU hUc hUpos hr
  have h0 : U 0 = 1 := by
    rw [hUeq 0 (by simp)]
    refine (integral_congr_ae (ae_of_all _ fun η ↦ ?_)).trans hG1
    simp [poisson, norm_eq_of_mem_sphere η]
  have h1 : sphereMean (fun x ↦ U x * Real.log (U x)) 1 =
      ∫ ξ, G ξ * Real.log (G ξ) ∂sphereMeasure k := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    simp only [one_smul, hUG]
  have h2 : sphereMean (fun x ↦ U x * Real.log (U x)) r =
      ∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        (∫ η, poisson (r • ξ.val) η.val * G η ∂sphereMeasure k) *
          Real.log (∫ η, poisson (r • ξ.val) η.val * G η ∂sphereMeasure k) ∂sphereMeasure k := by
    refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
    have : ‖r • ξ.val‖ < 1 :=
      (mem_closedBall_zero_iff.1 (smul_mem_closedBall hr.1 ξ)).trans_lt hr.2
    simp only [hUeq _ this]
  rw [h0, h1, h2, Real.log_one, mul_zero, sub_zero, sub_zero] at key
  exact key

/-- The Poisson kernel `P(rξ, η)`, `r < 1`, is continuous in both points of the sphere. -/
private lemma continuous_poisson_smul {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1) :
    Continuous (Function.uncurry fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      poisson (r • ξ.val) η.val) := by
  have hrx : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, ‖r • ξ.val‖ < 1 := fun ξ ↦
    (mem_closedBall_zero_iff.1 (smul_mem_closedBall hr.1 ξ)).trans_lt hr.2
  unfold poisson Function.uncurry
  refine Continuous.div ?_ ?_ fun z ↦ (pow_pos (norm_sub_pos (hrx z.1) z.2) _).ne'
  · exact continuous_const.sub (((continuous_subtypeVal.comp continuous_fst).const_smul
      r).norm.pow 2)
  · exact (((continuous_subtypeVal.comp continuous_fst).const_smul r).sub
      (continuous_subtypeVal.comp continuous_snd)).norm.pow _

/-- The Poisson integral of a continuous function, on the sphere of radius `r < 1`, is
continuous. -/
private lemma continuous_integral_poisson_mul {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {a : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ} (ha : Continuous a) :
    Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      ∫ η, poisson (r • ξ.val) η.val * a η ∂sphereMeasure k := by
  have h := continuous_parametric_integral_of_continuous (μ := sphereMeasure k)
    (f := fun ξ η : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      poisson (r • ξ.val) η.val * a η)
    ((continuous_poisson_smul hr).mul (ha.comp continuous_snd)) isCompact_univ
  simpa only [Measure.restrict_univ] using h

/-- The Poisson extension is symmetric: `∫ (P_r a) G = ∫ a (P_r G)`. -/
private lemma integral_integral_poisson_mul_comm {r : ℝ} (hr : r ∈ Ico (0 : ℝ) 1)
    {a G : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ} (ha : Continuous a)
    (hG : Continuous G) :
    ∫ ξ, (∫ η, poisson (r • ξ.val) η.val * a η ∂sphereMeasure k) * G ξ ∂sphereMeasure k =
      ∫ η, a η * ∫ ξ, poisson (r • η.val) ξ.val * G ξ ∂sphereMeasure k ∂sphereMeasure k := by
  have hF : Integrable (Function.uncurry fun ξ η : sphere (0 : EuclideanSpace ℝ
      (Fin (k + 1))) 1 ↦ poisson (r • ξ.val) η.val * a η * G ξ)
      ((sphereMeasure k).prod (sphereMeasure k)) := by
    have : Continuous (Function.uncurry fun ξ η : sphere (0 : EuclideanSpace ℝ
        (Fin (k + 1))) 1 ↦ poisson (r • ξ.val) η.val * a η * G ξ) :=
      ((continuous_poisson_smul hr).mul (ha.comp continuous_snd)).mul (hG.comp continuous_fst)
    exact this.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  simp only [← integral_mul_const]
  rw [integral_integral_swap hF]
  refine integral_congr_ae (ae_of_all _ fun η ↦ ?_)
  simp only
  rw [← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)
  simp only
  rw [poisson_symm hr.1 ξ η]
  ring

/-- The entropy of a positive function of integral one is nonnegative. -/
private lemma integral_mul_log_nonneg {G : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ}
    (hG : Continuous G) (hpos : ∀ ξ, 0 < G ξ) (hG1 : ∫ ξ, G ξ ∂sphereMeasure k = 1) :
    0 ≤ ∫ ξ, G ξ * Real.log (G ξ) ∂sphereMeasure k := by
  have h1 : ∫ ξ, (G ξ - 1) ∂sphereMeasure k ≤ ∫ ξ, G ξ * Real.log (G ξ) ∂sphereMeasure k := by
    refine integral_mono (integrable_of_continuous (hG.sub continuous_const))
      (integrable_of_continuous (hG.mul (hG.log fun ξ ↦ (hpos ξ).ne'))) fun ξ ↦ ?_
    have h := Real.one_sub_inv_le_log_of_pos (hpos ξ)
    have h' := mul_le_mul_of_nonneg_left h (hpos ξ).le
    rwa [mul_sub, mul_one, mul_inv_cancel₀ (hpos ξ).ne'] at h'
  rwa [integral_sub (integrable_of_continuous hG) (integrable_const _), hG1, integral_const,
    probReal_univ, one_smul, sub_self] at h1

/-- **Gibbs' inequality**: `∫ a g - ∫ g log g ≤ log ∫ e^a` for a positive function `g` of
integral one. -/
private lemma integral_mul_sub_integral_mul_log_le
    {a g : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ} (ha : Continuous a)
    (hg : Continuous g) (hpos : ∀ ξ, 0 < g ξ) (hg1 : ∫ ξ, g ξ ∂sphereMeasure k = 1) :
    (∫ ξ, a ξ * g ξ ∂sphereMeasure k) - ∫ ξ, g ξ * Real.log (g ξ) ∂sphereMeasure k ≤
      Real.log (∫ ξ, Real.exp (a ξ) ∂sphereMeasure k) := by
  set W : ℝ := ∫ ξ, Real.exp (a ξ) ∂sphereMeasure k with hW
  have hexp : Continuous fun ξ ↦ Real.exp (a ξ) := Real.continuous_exp.comp ha
  have hW0 : 0 < W := integral_sphereMeasure_pos hexp fun ξ ↦ Real.exp_pos _
  have hglog : Continuous fun ξ ↦ g ξ * Real.log (g ξ) := hg.mul (hg.log fun ξ ↦ (hpos ξ).ne')
  have h2 : Integrable (fun ξ ↦ a ξ * g ξ) (sphereMeasure k) :=
    integrable_of_continuous (ha.mul hg)
  have h3 : Integrable (fun ξ ↦ Real.exp (a ξ) / W) (sphereMeasure k) :=
    integrable_of_continuous (hexp.div_const _)
  have h4 : Integrable (fun ξ ↦ a ξ * g ξ - g ξ * Real.log (g ξ)) (sphereMeasure k) :=
    h2.sub (integrable_of_continuous hglog)
  have h5 : Integrable g (sphereMeasure k) := integrable_of_continuous hg
  have h1 : ∫ ξ, (a ξ * g ξ - g ξ * Real.log (g ξ) - Real.log W * g ξ) ∂sphereMeasure k ≤
      ∫ ξ, (Real.exp (a ξ) / W - g ξ) ∂sphereMeasure k := by
    refine integral_mono (h4.sub (h5.const_mul _)) (h3.sub h5) fun ξ ↦ ?_
    set t := Real.exp (a ξ) / W / g ξ with ht
    have ht0 : 0 < t := div_pos (div_pos (Real.exp_pos _) hW0) (hpos ξ)
    have hlt : Real.log t = a ξ - Real.log W - Real.log (g ξ) := by
      rw [ht, Real.log_div (div_pos (Real.exp_pos _) hW0).ne' (hpos ξ).ne',
        Real.log_div (Real.exp_pos _).ne' hW0.ne', Real.log_exp]
    have h' := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos ht0) (hpos ξ).le
    rw [hlt, mul_sub (g ξ) t, mul_one, ht, mul_div_cancel₀ _ (hpos ξ).ne'] at h'
    linear_combination h'
  rw [integral_sub h4 (h5.const_mul _), integral_sub h2 (integrable_of_continuous hglog),
    integral_const_mul, integral_sub h3 h5, integral_div, ← hW, hg1, div_self hW0.ne'] at h1
  linarith

/-- The logarithm of the normalization `Z = ∫ e^a` in terms of the entropy of `G = e^a / Z`. -/
private lemma integral_mul_log_exp_div
    {a : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ} (ha : Continuous a) {Z : ℝ}
    (hZ0 : 0 < Z) (hZ : ∫ ξ, Real.exp (a ξ) ∂sphereMeasure k = Z) :
    ∫ ξ, Real.exp (a ξ) / Z * Real.log (Real.exp (a ξ) / Z) ∂sphereMeasure k =
      (∫ ξ, a ξ * (Real.exp (a ξ) / Z) ∂sphereMeasure k) - Real.log Z := by
  have hG : Continuous fun ξ ↦ Real.exp (a ξ) / Z :=
    (Real.continuous_exp.comp ha).div_const _
  have h1 : (fun ξ ↦ Real.exp (a ξ) / Z * Real.log (Real.exp (a ξ) / Z)) =
      fun ξ ↦ a ξ * (Real.exp (a ξ) / Z) - Real.log Z * (Real.exp (a ξ) / Z) := by
    funext ξ
    rw [Real.log_div (Real.exp_pos _).ne' hZ0.ne', Real.log_exp]
    ring
  have h2 : Integrable (fun ξ ↦ a ξ * (Real.exp (a ξ) / Z)) (sphereMeasure k) :=
    integrable_of_continuous (ha.mul hG)
  rw [h1, integral_sub h2 ((integrable_of_continuous hG).const_mul _), integral_const_mul,
    integral_div, hZ, div_self hZ0.ne', mul_one]

/-- **Hypercontractivity for subharmonic functions**. -/
theorem exp_hypercontractive {p q r : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hr : r ∈ Icc (0 : ℝ) 1)
    (hr2 : r ^ 2 ≤ p / q) {h : EuclideanSpace ℝ (Fin (k + 1)) → ℝ}
    (hc : ContinuousOn h (closedBall 0 1)) (h2 : ContDiffOn ℝ 2 h (ball 0 1))
    (hΔ : ∀ x ∈ ball (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, 0 ≤ Laplacian.laplacian h x) :
    1 / q * Real.log (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        Real.exp (q * h (r • ξ.val)) ∂sphereMeasure k) ≤
      1 / p * Real.log (∫ ξ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1,
        Real.exp (p * h ξ.val) ∂sphereMeasure k) := by
  have hq : 0 < q := hp.trans_le hpq
  rcases hr.2.lt_or_eq with hr1 | hr1
  swap
  · have : p = q := by
      rw [hr1, one_pow, le_div_iff₀ hq, one_mul] at hr2
      exact le_antisymm hpq hr2
    subst this
    simp [hr1]
  have hr' : r ∈ Ico (0 : ℝ) 1 := ⟨hr.1, hr1⟩
  have hrx : ∀ ξ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1, ‖r • ξ.val‖ < 1 := fun ξ ↦
    (mem_closedBall_zero_iff.1 (smul_mem_closedBall hr.1 ξ)).trans_lt hr1
  have hh : Continuous fun η : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦ h η.val :=
    hc.comp_continuous continuous_subtypeVal fun η ↦ sphere_subset_closedBall η.property
  have hhr : Continuous fun ξ : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 ↦
      h (r • ξ.val) :=
    hc.comp_continuous (continuous_subtypeVal.const_smul r) fun ξ ↦
      mem_closedBall_zero_iff.2 (hrx ξ).le
  set σ := sphereMeasure k
  -- the function `G` and its Poisson extension `g` on the sphere of radius `r`
  set Z : ℝ := ∫ ξ, Real.exp (q * h (r • ξ.val)) ∂σ with hZ
  have hZ0 : 0 < Z := integral_sphereMeasure_pos
    (Real.continuous_exp.comp (continuous_const.mul hhr)) fun _ ↦ Real.exp_pos _
  set G : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ :=
    fun ξ ↦ Real.exp (q * h (r • ξ.val)) / Z with hGdef
  have hGc : Continuous G := (Real.continuous_exp.comp (continuous_const.mul hhr)).div_const _
  have hGpos : ∀ ξ, 0 < G ξ := fun ξ ↦ div_pos (Real.exp_pos _) hZ0
  have hG1 : ∫ ξ, G ξ ∂σ = 1 := by
    rw [hGdef, integral_div, ← hZ, div_self hZ0.ne']
  set g : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ :=
    fun ξ ↦ ∫ η, poisson (r • ξ.val) η.val * G η ∂σ with hgdef
  have hgc : Continuous g := continuous_integral_poisson_mul hr' hGc
  have hgpos : ∀ ξ, 0 < g ξ := fun ξ ↦
    integral_sphereMeasure_pos ((continuous_poisson (hrx ξ)).mul hGc)
      fun η ↦ mul_pos (poisson_pos (hrx ξ) η) (hGpos η)
  have hg1 : ∫ ξ, g ξ ∂σ = 1 := by
    have h := integral_integral_poisson_mul_comm hr' (a := fun _ ↦ 1) continuous_const hGc
    simp only [mul_one, one_mul] at h
    rw [← h]
    refine (integral_congr_ae (ae_of_all _ fun ξ ↦ ?_)).trans hG1
    rw [integral_poisson (hrx ξ), one_mul]
  have hi : ∀ {a : sphere (0 : EuclideanSpace ℝ (Fin (k + 1))) 1 → ℝ}, Continuous a →
      Integrable a σ := fun ha ↦ integrable_of_continuous ha
  set E : ℝ := ∫ ξ, G ξ * Real.log (G ξ) ∂σ
  have hE0 : 0 ≤ E := integral_mul_log_nonneg hGc hGpos hG1
  have hmain : 1 / q * Real.log Z = (∫ ξ, h (r • ξ.val) * G ξ ∂σ) - 1 / q * E := by
    have : E = q * (∫ ξ, h (r • ξ.val) * G ξ ∂σ) - Real.log Z := by
      rw [← integral_const_mul]
      simp only [← mul_assoc]
      exact integral_mul_log_exp_div (continuous_const.mul hhr) hZ0 hZ.symm
    rw [this]
    field_simp
    ring
  -- the maximum principle and the symmetry of the kernel
  have hmax : ∫ ξ, h (r • ξ.val) * G ξ ∂σ ≤ ∫ η, h η.val * g η ∂σ := by
    rw [hgdef, ← integral_integral_poisson_mul_comm hr' hh hGc]
    exact integral_mono (hi (hhr.mul hGc))
      (hi ((continuous_integral_poisson_mul hr' hh).mul hGc)) fun ξ ↦
      mul_le_mul_of_nonneg_right (le_integral_poisson hc h2 hΔ (hrx ξ)) (hGpos ξ).le
  -- Gibbs' inequality and the entropy inequality
  have hgibbs : p * (∫ η, h η.val * g η ∂σ) - ∫ ξ, g ξ * Real.log (g ξ) ∂σ ≤
      Real.log (∫ ξ, Real.exp (p * h ξ.val) ∂σ) := by
    have := integral_mul_sub_integral_mul_log_le (a := fun ξ ↦ p * h ξ.val)
      (continuous_const.mul hh) hgc hgpos hg1
    simpa only [mul_assoc, integral_const_mul] using this
  have hent : ∫ ξ, g ξ * Real.log (g ξ) ∂σ ≤ r ^ 2 * E := entropy_le hGc hGpos hG1 hr'
  set W : ℝ := ∫ ξ, Real.exp (p * h ξ.val) ∂σ
  have h5 : ∫ η, h η.val * g η ∂σ ≤ 1 / p * (Real.log W + r ^ 2 * E) := by
    rw [one_div, le_inv_mul_iff₀ hp]
    linarith
  have h6 : r ^ 2 / p * E ≤ 1 / q * E := by
    refine mul_le_mul_of_nonneg_right ?_ hE0
    rw [div_le_iff₀ hp]
    calc r ^ 2 ≤ p / q := hr2
      _ = 1 / q * p := by ring
  have h7 : 1 / p * (Real.log W + r ^ 2 * E) = 1 / p * Real.log W + r ^ 2 / p * E := by ring
  rw [hmain]
  linarith

end SphereAux

end ContractiveBergman
