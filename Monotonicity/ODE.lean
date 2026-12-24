/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Defs

/-!
# The differential equation (1.3)

The equation `g' = -h(g) / (c g)` is separable: `∫ y / h(y) dy` between two values of a solution is
the time between them, divided by `c`. Since this primitive increases strictly, a solution
decreases, it is determined by one value, and it is obtained by inverting the primitive. A solution
on `(-∞, t₀)` with limit `0` at `t₀` takes all the values of `(0, V)`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

variable {h : ℝ → ℝ} {c : ℝ} {V : ℝ≥0∞}

/-- The interval `(0, V)` of masses is order connected. -/
lemma ordConnected_massInterval (V : ℝ≥0∞) : (massInterval V).OrdConnected := by
  refine ⟨fun x hx y hy z hz ↦ ⟨hx.1.trans_le hz.1, ?_⟩⟩
  exact (ENNReal.ofReal_le_ofReal hz.2).trans_lt hy.2

/-- The interval `(0, V)` of masses is open. -/
lemma isOpen_massInterval (V : ℝ≥0∞) : IsOpen (massInterval V) :=
  (isOpen_lt continuous_const continuous_id).inter
    (isOpen_lt ENNReal.continuous_ofReal continuous_const)

/-- The weight `y / h(y)` is continuous on `(0, V)`. -/
lemma continuousOn_weight (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) :
    ContinuousOn (fun y ↦ y / h y) (massInterval V) :=
  continuousOn_id.div hh fun x hx ↦ (hpos x hx).ne'

/-- The weight `y / h(y)` is integrable between two points of `(0, V)`. -/
lemma intervalIntegrable_weight (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {a b : ℝ} (ha : a ∈ massInterval V)
    (hb : b ∈ massInterval V) : IntervalIntegrable (fun y ↦ y / h y) volume a b :=
  ((continuousOn_weight hh hpos).mono
    ((ordConnected_massInterval _).uIcc_subset ha hb)).intervalIntegrable

/-- The derivative of `z ↦ ∫_a^z y / h(y) dy` is the weight. -/
lemma hasDerivAt_primitive (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {a x : ℝ} (ha : a ∈ massInterval V)
    (hx : x ∈ massInterval V) : HasDerivAt (fun z ↦ ∫ y in a..z, y / h y) (x / h x) x :=
  intervalIntegral.integral_hasDerivAt_right (intervalIntegrable_weight hh hpos ha hx)
    ((continuousOn_weight hh hpos).stronglyMeasurableAtFilter (isOpen_massInterval _) x hx)
    ((continuousOn_weight hh hpos).continuousAt ((isOpen_massInterval _).mem_nhds hx))

/-- The primitive of the weight `y / h(y)` increases strictly on `(0, V)`. -/
private lemma strictMonoOn_primitive (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {a : ℝ} (ha : a ∈ massInterval V) :
    StrictMonoOn (fun z ↦ ∫ y in a..z, y / h y) (massInterval V) := by
  intro x hx z hz hxz
  have hsub : Icc x z ⊆ massInterval V := (ordConnected_massInterval _).out hx hz
  have hint := intervalIntegrable_weight hh hpos hx hz
  have h1 : 0 < ∫ y in x..z, y / h y :=
    intervalIntegral.intervalIntegral_pos_of_pos_on hint
      (fun y hy ↦ by
        have hy' := hsub (Ioo_subset_Icc_self hy)
        exact div_pos hy'.1 (hpos y hy')) hxz
  have h2 := intervalIntegral.integral_add_adjacent_intervals
    (intervalIntegrable_weight hh hpos ha hx) hint
  dsimp only
  linarith

/-- The integral `∫ y / h(y) dy` between two values of a solution of (1.3) is the time between them,
divided by `c`. -/
theorem IsODESolution.integral_eq (hc : 0 < c) (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {g : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hg : IsODESolution h c g S) (hgV : ∀ t ∈ S, g t ∈ massInterval V) {s t : ℝ} (hs : s ∈ S)
    (ht : t ∈ S) : ∫ y in (g t)..(g s), y / h y = (t - s) / c := by
  have hsub : uIcc s t ⊆ S := hS.uIcc_subset hs ht
  have hder : ∀ r ∈ uIcc s t, HasDerivWithinAt
      (fun r ↦ (∫ y in (g t)..(g r), y / h y) + r / c) 0 (uIcc s t) r := by
    intro r hr
    have hgr := hgV r (hsub hr)
    have h1 := (hasDerivAt_primitive hh hpos (hgV t ht) hgr).comp_hasDerivWithinAt r
      ((hg r (hsub hr)).mono hsub)
    refine (h1.add ((hasDerivWithinAt_id r _).div_const c)).congr_deriv ?_
    have := (hpos _ hgr).ne'
    have := hgr.1.ne'
    have := hc.ne'
    field_simp
    ring
  have hconst := (convex_uIcc s t).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hder
    (fun _ _ ↦ by simp) right_mem_uIcc left_mem_uIcc
  rw [zero_mul, norm_le_zero_iff, sub_eq_zero, intervalIntegral.integral_same, zero_add] at hconst
  rw [sub_div]
  linarith

/-- A solution of (1.3) is strictly decreasing. -/
theorem IsODESolution.strictAntiOn (hc : 0 < c) (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {g : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hg : IsODESolution h c g S) (hgV : ∀ t ∈ S, g t ∈ massInterval V) : StrictAntiOn g S := by
  intro s hs t ht hst
  have h1 := hg.integral_eq hc hh hpos hS hgV hs ht
  have h2 : 0 < (t - s) / c := div_pos (sub_pos.2 hst) hc
  by_contra hle
  push Not at hle
  have h3 : 0 ≤ ∫ y in (g s)..(g t), y / h y :=
    intervalIntegral.integral_nonneg hle fun y hy ↦ by
      have hy' := (ordConnected_massInterval _).out (hgV s hs) (hgV t ht) hy
      exact (div_pos hy'.1 (hpos y hy')).le
  rw [intervalIntegral.integral_symm] at h1
  linarith

/-- **Uniqueness** of the solution of (1.3) with a given value at one point. -/
theorem IsODESolution.eqOn (hc : 0 < c) (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {g₁ g₂ : ℝ → ℝ} {S : Set ℝ} (hS : S.OrdConnected)
    (hg₁ : IsODESolution h c g₁ S) (hg₂ : IsODESolution h c g₂ S)
    (hV₁ : ∀ t ∈ S, g₁ t ∈ massInterval V) (hV₂ : ∀ t ∈ S, g₂ t ∈ massInterval V) {t : ℝ}
    (ht : t ∈ S) (h12 : g₁ t = g₂ t) : EqOn g₁ g₂ S := by
  intro r hr
  have h1 := hg₁.integral_eq hc hh hpos hS hV₁ hr ht
  have h2 := hg₂.integral_eq hc hh hpos hS hV₂ hr ht
  rw [← h2, ← h12] at h1
  exact (strictMonoOn_primitive hh hpos (hV₁ t ht)).injOn (hV₁ r hr) (hV₂ r hr) h1

/-- **Existence** of the solution of the backward problem (1.3) on `[s, t]` with `g(t) = a`, if the
values up to some `b < V` are enough for the time `t - s`. -/
theorem exists_isODESolution (hc : 0 < c) (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {a b s t : ℝ} (ha : a ∈ massInterval V)
    (hb : b ∈ massInterval V) (hab : a ≤ b)
    (htime : (t - s) / c ≤ ∫ y in a..b, y / h y) :
    ∃ g : ℝ → ℝ, g t = a ∧ IsODESolution h c g (Icc s t) ∧
      ∀ r ∈ Icc s t, a ≤ g r ∧ g r ≤ b := by
  have hJ : IsOpen (massInterval V) := isOpen_massInterval V
  obtain ⟨a', ha'a, ha'⟩ : ∃ a' < a, a' ∈ massInterval V :=
    Eventually.exists_lt (hJ.mem_nhds ha)
  obtain ⟨b', hbb', hb'⟩ : ∃ b' > b, b' ∈ massInterval V :=
    Eventually.exists_gt (hJ.mem_nhds hb)
  set Φ : ℝ → ℝ := fun z ↦ ∫ y in a..z, y / h y
  have hsub : Icc a' b' ⊆ massInterval V := (ordConnected_massInterval _).out ha' hb'
  have hmono : StrictMonoOn Φ (Icc a' b') := (strictMonoOn_primitive hh hpos ha).mono hsub
  have hcont : ContinuousOn Φ (Icc a' b') := fun x hx ↦
    (hasDerivAt_primitive hh hpos ha (hsub hx)).continuousAt.continuousWithinAt
  have hab' : a' ≤ b' := by linarith
  have haI : a ∈ Icc a' b' := ⟨ha'a.le, by linarith⟩
  have hbI : b ∈ Icc a' b' := ⟨by linarith, hbb'.le⟩
  have hΦa : Φ a = 0 := intervalIntegral.integral_same
  set Ψ : ℝ → ℝ := Function.invFunOn Φ (Icc a' b')
  set W : Set ℝ := Ioo (Φ a') (Φ b')
  have himg : ∀ y ∈ W, y ∈ Φ '' Icc a' b' := fun y hy ↦
    intermediate_value_Icc hab' hcont (Ioo_subset_Icc_self hy)
  have hΨmem : ∀ y ∈ W, Ψ y ∈ Icc a' b' := fun y hy ↦ Function.invFunOn_mem (himg y hy)
  have hΦΨ : ∀ y ∈ W, Φ (Ψ y) = y := fun y hy ↦ Function.invFunOn_eq (himg y hy)
  have hΨΦ : ∀ x ∈ Icc a' b', Ψ (Φ x) = x := fun x hx ↦
    hmono.injOn.leftInvOn_invFunOn hx
  have hΨmono : StrictMonoOn Ψ W := fun y hy z hz hyz ↦ by
    refine (hmono.lt_iff_lt (hΨmem y hy) (hΨmem z hz)).1 ?_
    rwa [hΦΨ y hy, hΦΨ z hz]
  have hΨderiv : ∀ y ∈ W, HasDerivAt Ψ (Ψ y / h (Ψ y))⁻¹ y := by
    intro y hy
    have hy1 : Ψ y ∈ Ioo a' b' := by
      refine ⟨(hmono.lt_iff_lt (left_mem_Icc.2 hab') (hΨmem y hy)).1 ?_,
        (hmono.lt_iff_lt (hΨmem y hy) (right_mem_Icc.2 hab')).1 ?_⟩
      · rw [hΦΨ y hy]; exact hy.1
      · rw [hΦΨ y hy]; exact hy.2
    have hym := hsub (Ioo_subset_Icc_self hy1)
    have hWn : W ∈ 𝓝 y := isOpen_Ioo.mem_nhds hy
    have hΨc : ContinuousAt Ψ y := by
      refine hΨmono.continuousAt_of_image_mem_nhds hWn ?_
      refine mem_of_superset (isOpen_Ioo.mem_nhds hy1) fun x hx ↦ ?_
      have hxI := Ioo_subset_Icc_self hx
      exact ⟨Φ x, ⟨hmono (left_mem_Icc.2 hab') hxI hx.1,
        hmono hxI (right_mem_Icc.2 hab') hx.2⟩, hΨΦ x hxI⟩
    exact (hasDerivAt_primitive hh hpos ha hym).of_local_left_inverse hΨc
      (div_pos hym.1 (hpos _ hym)).ne' (mem_of_superset hWn hΦΨ)
  have hrange : ∀ r ∈ Icc s t, (t - r) / c ∈ Icc 0 (Φ b) := fun r hr ↦
    ⟨div_nonneg (by linarith [hr.2]) hc.le,
      (div_le_div_of_nonneg_right (by linarith [hr.1]) hc.le).trans htime⟩
  have hΦa' : Φ a' < 0 := hΦa ▸ hmono (left_mem_Icc.2 hab') haI ha'a
  have hΦb' : Φ b < Φ b' := hmono hbI (right_mem_Icc.2 hab') hbb'
  have hrW : ∀ r ∈ Icc s t, (t - r) / c ∈ W := fun r hr ↦
    ⟨hΦa'.trans_le (hrange r hr).1, (hrange r hr).2.trans_lt hΦb'⟩
  refine ⟨fun r ↦ Ψ ((t - r) / c), ?_, ?_, ?_⟩
  · simp only [sub_self, zero_div]
    rw [← hΦa]
    exact hΨΦ a haI
  · intro r hr
    have hyW := hrW r hr
    have hinner : HasDerivAt (fun r ↦ (t - r) / c) (-1 / c) r :=
      ((hasDerivAt_id r).const_sub t).div_const c
    refine ((hΨderiv _ hyW).comp r hinner).hasDerivWithinAt.congr_deriv ?_
    have hm := hsub (hΨmem _ hyW)
    have := (hpos _ hm).ne'
    have := hm.1.ne'
    have := hc.ne'
    field_simp
  · intro r hr
    have hyW := hrW r hr
    constructor
    · refine (hmono.le_iff_le haI (hΨmem _ hyW)).1 ?_
      rw [hΦΨ _ hyW, hΦa]
      exact (hrange r hr).1
    · refine (hmono.le_iff_le (hΨmem _ hyW) hbI).1 ?_
      rw [hΦΨ _ hyW]
      exact (hrange r hr).2

/-- A solution of (1.3) on `(-∞, t₀)` with limit `0` at `t₀` takes all the values of `(0, V)`. -/
theorem IsODESolution.surjOn (hc : 0 < c) (hh : ContinuousOn h (massInterval V))
    (hpos : ∀ x ∈ massInterval V, 0 < h x) {g : ℝ → ℝ} {t₀ : ℝ}
    (hg : IsODESolution h c g (Iio t₀)) (hgV : ∀ t < t₀, g t ∈ massInterval V)
    (h0 : Tendsto g (𝓝[<] t₀) (𝓝 0)) : SurjOn g (Iio t₀) (massInterval V) := by
  intro x hx
  have hS : (Iio t₀).OrdConnected := ordConnected_Iio
  have hbig : ∃ s < t₀, x ≤ g s := by
    by_contra hcon
    push Not at hcon
    set t₁ := t₀ - 1
    have ht₁0 : t₁ < t₀ := by linarith
    set C := ∫ y in (g t₁)..x, y / h y
    have hC0 : 0 ≤ C := intervalIntegral.integral_nonneg (hcon t₁ ht₁0).le fun y hy ↦ by
      have hy' := (ordConnected_massInterval _).out (hgV t₁ ht₁0) hx hy
      exact (div_pos hy'.1 (hpos y hy')).le
    set s := t₁ - c * (C + 1) with hs
    have hst : s < t₁ := by
      have : 0 < c * (C + 1) := mul_pos hc (by linarith)
      linarith
    have hs0 : s < t₀ := hst.trans ht₁0
    have h1 := hg.integral_eq hc hh hpos hS hgV (mem_Iio.2 hs0) (mem_Iio.2 ht₁0)
    have h2 : (t₁ - s) / c = C + 1 := by
      rw [hs, sub_sub_cancel, mul_div_cancel_left₀ _ hc.ne']
    have h3 : ∫ y in (g t₁)..(g s), y / h y ≤ C :=
      (strictMonoOn_primitive hh hpos (hgV t₁ ht₁0)).monotoneOn (hgV s hs0) hx (hcon s hs0).le
    linarith
  obtain ⟨s, hs, hxs⟩ := hbig
  have hev : ∀ᶠ t' in 𝓝[<] t₀, g t' < x ∧ t' ∈ Ioo s t₀ :=
    (h0.eventually (gt_mem_nhds hx.1)).and (Ioo_mem_nhdsLT hs)
  obtain ⟨t', ht'x, ht'⟩ := hev.exists
  have hsub : Icc s t' ⊆ Iio t₀ := fun r hr ↦ hr.2.trans_lt ht'.2
  have hcont : ContinuousOn g (Icc s t') := fun r hr ↦
    ((hg r (hsub hr)).continuousWithinAt).mono hsub
  obtain ⟨r, hr, hgr⟩ := intermediate_value_Icc' ht'.1.le hcont ⟨ht'x.le, hxs⟩
  exact ⟨r, hsub hr, hgr⟩

end Monotonicity
