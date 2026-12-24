/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.ODE
public import Monotonicity.Geometry.Morse
public import Monotonicity.Geometry.SmallBalls
public import Monotonicity.Geometry.LaplacianContinuity
public import TauCeti.Geometry.Manifold.Morse.Generic.Basic
public import TauCeti.Geometry.Manifold.ContMDiffMap.Chart.Smoothing

/-!
# Theorems 1.1 and 1.2

Theorem 1.2 and the differential inequality of Theorem 1.1, for functions of class `C²` on an open
set and above a level (which contains Remark 2.1). The absolute continuity of Theorem 1.1, for
Morse functions, is in `Monotonicity.Geometry.Morse`.

Theorem 1.2 is first proved in the form `(t - s) / c ≤ ∫_{μ(t)}^{μ(s)} y / H(y) dy`, by
approximating `u` with smooth Morse functions as in the Appendix of the paper (the Laplacian is
controlled by `Monotonicity.Geometry.LaplacianContinuity`). The solution of (1.3) is then given by
`Monotonicity.ODE`.

Deviations from the paper. The inequality `μ' ≤ -H(μ) / (c μ)` holds almost everywhere for every
function of class `C²`, Morse or not: `μ` is monotone, hence differentiable almost everywhere, and
one differentiates the integral form. On a compact manifold the existence of the solution asks for
dimension at least `2`.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold TauCeti.ManifoldWeakWhitney

namespace Monotonicity

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

variable [Nontrivial E] {u : M → ℝ} {U : Set M} {τ : EReal} {c : ℝ} {h : ℝ → ℝ}

/-! ### The interval of the masses and the integral of `y / H(y)` -/

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] [Nontrivial E] in
/-- The function `y / H(y)` is integrable between two values of `(0, |M|)`. -/
theorem IsoperimetricInequality.intervalIntegrable_div
    (hiso : IsoperimetricInequality I M h) {x y : ℝ}
    (hx : x ∈ massInterval (volumeMeasure I M univ))
    (hy : y ∈ massInterval (volumeMeasure I M univ)) :
    IntervalIntegrable (fun y ↦ y / h y) volume x y :=
  intervalIntegrable_weight hiso.contDiffOn.continuousOn hiso.pos hx hy

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] [Nontrivial E] in
/-- The integral of `y / H(y)` over an interval of `(0, |M|)` is not negative. -/
theorem IsoperimetricInequality.integral_div_nonneg (hiso : IsoperimetricInequality I M h) {x y : ℝ}
    (hx : x ∈ massInterval (volumeMeasure I M univ))
    (hy : y ∈ massInterval (volumeMeasure I M univ)) (hxy : x ≤ y) :
    0 ≤ ∫ z in x..y, z / h z := by
  refine intervalIntegral.integral_nonneg hxy fun z hz ↦ ?_
  have hz' := (ordConnected_massInterval _).out hx hy hz
  exact (div_pos hz'.1 (hiso.pos z hz')).le

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] [Nontrivial E] in
/-- The primitive of `y / H(y)` is strictly increasing on `(0, |M|)`: an inequality between its
values gives one between the points. -/
private theorem le_of_integral_div_h_le (hiso : IsoperimetricInequality I M h) {a x y : ℝ}
    (ha : a ∈ massInterval (volumeMeasure I M univ))
    (hx : x ∈ massInterval (volumeMeasure I M univ))
    (hy : y ∈ massInterval (volumeMeasure I M univ))
    (hle : ∫ z in a..x, z / h z ≤ ∫ z in a..y, z / h z) : x ≤ y := by
  by_contra hlt
  push Not at hlt
  have hpos : 0 < ∫ z in y..x, z / h z := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hiso.intervalIntegrable_div hy hx) (fun z hz ↦ ?_) hlt
    have hz' := (ordConnected_massInterval _).out hy hx (Ioo_subset_Icc_self hz)
    exact div_pos hz'.1 (hiso.pos z hz')
  have := intervalIntegral.integral_interval_sub_left (hiso.intervalIntegrable_div ha hx)
    (hiso.intervalIntegrable_div ha hy)
  linarith

omit [FiniteDimensional ℝ E] [I.Boundaryless] [SecondCountableTopology M] [Nontrivial E] in
/-- A solution of (1.3) reaches no value near `|M|` in finite time: the integral of `y / H(y)`
diverges at `|M|`. -/
private theorem exists_le_integral_div_h_of_le {V a C δ : ℝ}
    (hiso : IsoperimetricInequality I M h) (hV : volumeMeasure I M univ = ENNReal.ofReal V)
    (ha : a ∈ massInterval (volumeMeasure I M univ)) (haV : a < V) (hC : 0 < C) (hδ : 0 < δ)
    (hH : ∀ x ∈ massInterval (volumeMeasure I M univ), V - δ < x → h x ≤ C * (V - x))
    {K : ℝ} (hK : 0 ≤ K) :
    ∃ b ∈ massInterval (volumeMeasure I M univ), a ≤ b ∧ K ≤ ∫ y in a..b, y / h y := by
  have hapos := ha.1
  have hVpos : 0 < V := hapos.trans haV
  have hmass : ∀ y, 0 < y → y < V → y ∈ massInterval (volumeMeasure I M univ) :=
    fun y hy hyV ↦ ⟨hy, hV ▸ (ENNReal.ofReal_lt_ofReal_iff hVpos).2 hyV⟩
  obtain ⟨x₀, hx₀⟩ : ∃ x₀, x₀ = max (max a (V - δ / 2)) (V / 2) := ⟨_, rfl⟩
  have hax : a ≤ x₀ := hx₀ ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hδx : V - δ / 2 ≤ x₀ := hx₀ ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hx₀V : x₀ < V := hx₀ ▸ max_lt (max_lt haV (by linarith)) (by linarith)
  have hx₀pos : 0 < x₀ := hapos.trans_le hax
  obtain ⟨b, hbdef⟩ : ∃ b, b = V - (V - x₀) * Real.exp (-(K * C / x₀)) := ⟨_, rfl⟩
  have hexp : Real.exp (-(K * C / x₀)) ≤ 1 :=
    Real.exp_le_one_iff.2 (neg_nonpos.2 (div_nonneg (mul_nonneg hK hC.le) hx₀pos.le))
  have hbV : b < V := by
    have := mul_pos (sub_pos.2 hx₀V) (Real.exp_pos (-(K * C / x₀)))
    linarith
  have hxb : x₀ ≤ b := by
    have := mul_le_of_le_one_right (sub_pos.2 hx₀V).le hexp
    linarith
  have hx₀m := hmass x₀ hx₀pos hx₀V
  have hbm := hmass b (hx₀pos.trans_le hxb) hbV
  refine ⟨b, hbm, hax.trans hxb, ?_⟩
  have hsplit := intervalIntegral.integral_add_adjacent_intervals
    (hiso.intervalIntegrable_div ha hx₀m) (hiso.intervalIntegrable_div hx₀m hbm)
  have h0 := hiso.integral_div_nonneg ha hx₀m hax
  have hlow : ∫ y in x₀..b, x₀ / C * (V - y)⁻¹ ≤ ∫ y in x₀..b, y / h y := by
    refine intervalIntegral.integral_mono_on hxb ?_ (hiso.intervalIntegrable_div hx₀m hbm) ?_
    · refine ContinuousOn.intervalIntegrable (continuousOn_const.mul
        ((continuousOn_const.sub continuousOn_id).inv₀ fun y hy ↦ ?_))
      rw [uIcc_of_le hxb] at hy
      exact (sub_pos.2 (hy.2.trans_lt hbV)).ne'
    · intro y hy
      have hyV : y < V := hy.2.trans_lt hbV
      have hym := hmass y (hx₀pos.trans_le hy.1) hyV
      have hhy := hH y hym (by linarith [hy.1])
      have hpos := hiso.pos y hym
      have : 0 < V - y := sub_pos.2 hyV
      rw [← div_eq_mul_inv, div_div]
      exact div_le_div₀ (hx₀pos.le.trans hy.1) hy.1 hpos hhy
  have hval : ∫ y in x₀..b, x₀ / C * (V - y)⁻¹ = K := by
    rw [intervalIntegral.integral_const_mul,
      intervalIntegral.integral_comp_sub_left (fun y ↦ y⁻¹),
      integral_inv_of_pos (sub_pos.2 hbV) (sub_pos.2 hx₀V)]
    have : (V - x₀) / (V - b) = Real.exp (K * C / x₀) := by
      rw [hbdef, sub_sub_cancel, Real.exp_neg]
      have := (sub_pos.2 hx₀V).ne'
      field_simp
    rw [this, Real.log_exp]
    field_simp
  linarith

omit [Nontrivial E] in
/-- On a compact manifold of dimension at least `2`, the integral of `y / H(y)` from a value `a`
of `(0, |M|)` takes arbitrarily large values. -/
private theorem exists_le_integral_div_h [CompactSpace M] (hiso : IsoperimetricInequality I M h)
    (hdim : 2 ≤ finrank ℝ E) (hV : volumeMeasure I M univ ≠ ⊤) {a : ℝ}
    (ha : a ∈ massInterval (volumeMeasure I M univ)) (K : ℝ) :
    ∃ b ∈ massInterval (volumeMeasure I M univ), a ≤ b ∧ K ≤ ∫ y in a..b, y / h y := by
  obtain ⟨C, hC, δ, hδ, hH⟩ := hiso.exists_le_mul_sub hdim
  have haV := (ENNReal.ofReal_lt_iff_lt_toReal ha.1.le hV).1 ha.2
  obtain ⟨b, hb, hab, hle⟩ := exists_le_integral_div_h_of_le hiso
    (ENNReal.ofReal_toReal hV).symm ha haV hC hδ hH (le_max_right K 0)
  exact ⟨b, hb, hab, (le_max_left _ _).trans hle⟩

/-! ### The distribution function -/

omit [Nontrivial E] in
/-- The superlevel sets above `τ` have finite volume. -/
private theorem volume_superlevel_lt_top (hu : IsSuperlevelAdmissible I u U τ c) {t : ℝ}
    (ht : τ < t) : volumeMeasure I M {x ∈ U | t ≤ u x} < ⊤ :=
  (hu.isCompact t ht).measure_lt_top

omit [Nontrivial E] in
/-- The distribution function does not increase above `τ`. -/
private theorem superlevelVolume_anti (hu : IsSuperlevelAdmissible I u U τ c) {s t : ℝ}
    (hs : τ < s) (hst : s ≤ t) : superlevelVolume I u U t ≤ superlevelVolume I u U s :=
  ENNReal.toReal_mono (volume_superlevel_lt_top hu hs).ne
    (measure_mono fun _ hx ↦ ⟨hx.1, hst.trans hx.2⟩)

omit [Nontrivial E] in
/-- `μ(t) > 0` if `u` takes values larger than `t`. -/
private theorem superlevelVolume_pos (hu : IsSuperlevelAdmissible I u U τ c) {t : ℝ}
    (ht : τ < t) (hne : ∃ x ∈ U, t < u x) : 0 < superlevelVolume I u U t := by
  refine ENNReal.toReal_pos (ne_of_gt ?_) (volume_superlevel_lt_top hu ht).ne
  have ho : IsOpen (U ∩ u ⁻¹' Ioi t) :=
    hu.contMDiffOn.continuousOn.isOpen_inter_preimage hu.isOpen isOpen_Ioi
  exact (ho.measure_pos _ hne).trans_le
    (measure_mono fun x hx ↦ ⟨hx.1, le_of_lt (show t < u x from hx.2)⟩)

omit [Nontrivial E] in
/-- `μ(t)` is in `(0, |M|)` if it is positive and `{u ≥ t}` does not have full volume. -/
private theorem superlevelVolume_mem_massInterval (hu : IsSuperlevelAdmissible I u U τ c) {t : ℝ}
    (ht : τ < t) (hpos : 0 < superlevelVolume I u U t)
    (hlt : volumeMeasure I M {x ∈ U | t ≤ u x} < volumeMeasure I M univ) :
    superlevelVolume I u U t ∈ massInterval (volumeMeasure I M univ) :=
  ⟨hpos, by rwa [superlevelVolume, ENNReal.ofReal_toReal (volume_superlevel_lt_top hu ht).ne]⟩

omit [MeasurableSpace M] [BorelSpace M] [Nontrivial E] in
/-- Approximation of `u` by a smooth Morse function `w`, near a superlevel set. -/
theorem IsSuperlevelAdmissible.exists_isMorseC2On_near (hu : IsSuperlevelAdmissible I u U τ c)
    {a : ℝ} (ha : τ < a) {δ : ℝ} (hδ : 0 < δ) :
    ∃ (w : M → ℝ) (W : Set M), W ⊆ U ∧ {x ∈ U | a ≤ u x} ⊆ W ∧ ContMDiffOn I 𝓘(ℝ) ∞ w W ∧
      IsMorseC2On I w W ∧ (∀ x ∈ W, |w x - u x| < δ) ∧
      IsSuperlevelAdmissible I w W ((a + δ : ℝ) : EReal) (c + δ) := by
  have : LocallyCompactSpace H := I.locallyCompactSpace
  have : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  have h2 : (2 : ℕ∞ω) ≤ ((⊤ : ℕ∞) : ℕ∞ω) := WithTop.coe_le_coe.2 le_top
  -- the sets `{a ≤ u} ⊆ interior L ⊆ L ⊆ U`
  have hK := hu.isCompact a ha
  obtain ⟨L, hL, hKL, hLU⟩ := exists_compact_between hK hu.isOpen (sep_subset _ _)
  have hWU : interior L ⊆ U := interior_subset.trans hLU
  -- a global function of class `C²` which is equal to `u` near `L`
  obtain ⟨v₀, hv₀, hvu⟩ := exists_contMDiff_eventuallyEq hu.isOpen hu.contMDiffOn hL hLU
  set v : C^2⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨v₀, hv₀⟩
  -- the neighbourhood of `v` given by the Laplacian, and a smooth Morse function in it
  set N : Set C^2⟮I, M; 𝓘(ℝ), ℝ⟯ :=
    {g | ∀ x ∈ L, |(g - v) x| < δ ∧ |laplaceBeltrami I (g - v : C^2⟮I, M; 𝓘(ℝ), ℝ⟯) x| < δ}
  have hN : N ∈ 𝓝 v := by
    have hsub : Tendsto (fun g ↦ g - v) (𝓝 v) (𝓝 0) := by
      have : IsTopologicalAddGroup C^2⟮I, M; 𝓘(ℝ), ℝ⟯ :=
        ContMDiffMap.withSeminorms_manifoldWeakWhitney.isTopologicalAddGroup
      exact tendsto_sub_nhds_zero_iff.2 tendsto_id
    exact hsub.eventually (eventually_nhds_zero_abs_laplaceBeltrami_lt hL hδ)
  obtain ⟨w₁, hw₁N, hw₁⟩ := (ContMDiffMap.dense_setOf_contMDiff (I := I) (M := M) (F := ℝ)
    (N := 2)).inter_open_nonempty (interior N) isOpen_interior ⟨v, mem_interior_iff_mem_nhds.2 hN⟩
  set f : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ := ⟨w₁, hw₁⟩
  set ι : C^∞⟮I, M; 𝓘(ℝ), ℝ⟯ → C^2⟮I, M; 𝓘(ℝ), ℝ⟯ := fun g ↦ ⟨g, g.contMDiff.of_le h2⟩
  have hι : Continuous ι := ContMDiffMap.continuous_mk_of_le_manifoldWeakWhitney h2
  have h𝒰 : ι ⁻¹' interior N ∈ 𝓝 f :=
    hι.continuousAt.preimage_mem_nhds (isOpen_interior.mem_nhds hw₁N)
  have h0 : IsMorseOn I f ∅ := isMorseOn_iff_criticalPoints.2
    ⟨f.contMDiff.contMDiffOn, fun _ hx ↦ hx.elim⟩
  obtain ⟨g, hgN, hg, -⟩ := f.exists_isMorseOn_union_hasCompactSupport_sub hL isOpen_univ
    (subset_univ _) isCompact_empty h0 h𝒰
  rw [empty_union] at hg
  have hgN' : ι g ∈ N := interior_subset (s := N) hgN
  -- the estimates on `L`
  have hest : ∀ x ∈ L, |g x - u x| < δ ∧ laplaceBeltrami I u x - δ < laplaceBeltrami I g x := by
    intro x hx
    obtain ⟨h1, h3⟩ := hgN' x hx
    have hvx : v x = u x := (hvu x hx).self_of_nhds
    refine ⟨by rwa [← hvx], ?_⟩
    have h4 : laplaceBeltrami I (ι g - v : C^2⟮I, M; 𝓘(ℝ), ℝ⟯) x =
        laplaceBeltrami I g x - laplaceBeltrami I u x := by
      rw [← laplaceBeltrami_congr_of_eventuallyEq I (v.contMDiff x) (hvu x hx)]
      exact laplaceBeltrami_sub (I := I) (g.contMDiff.of_le h2) v.contMDiff x
    rw [h4] at h3
    linarith [(abs_lt.1 h3).1]
  have hmem : ∀ x ∈ L, a + δ < g x → a < u x := fun x hx h ↦ by
    linarith [(abs_lt.1 (hest x hx).1).2]
  refine ⟨g, interior L, hWU, hKL, g.contMDiff.contMDiffOn, fun x hx h ↦ ?_,
    fun x hx ↦ (hest x (interior_subset hx)).1,
    ⟨isOpen_interior, (g.contMDiff.of_le h2).contMDiffOn, fun t ht ↦ ?_, fun x hx ht ↦ ?_⟩⟩
  · exact (isMorseOn_iff_criticalPoints.1 hg).2 x (interior_subset hx)
      (mem_criticalPoints_iff_mfderiv_eq_zero.2 h)
  · have ht' : a + δ < t := EReal.coe_lt_coe_iff.1 ht
    have e : {x ∈ interior L | t ≤ g x} = L ∩ {x | t ≤ g x} := by
      refine Subset.antisymm (fun x hx ↦ ⟨interior_subset hx.1, hx.2⟩) fun x hx ↦ ⟨?_, hx.2⟩
      have hax := hmem x hx.1 (ht'.trans_le hx.2)
      exact hKL ⟨hLU hx.1, hax.le⟩
    rw [e]
    exact hL.inter_right (isClosed_le continuous_const g.contMDiff.continuous)
  · have hxL := interior_subset hx
    have hax := hmem x hxL (EReal.coe_lt_coe_iff.1 ht)
    have := hu.le_laplaceBeltrami x (hWU hx)
      (ha.trans (EReal.coe_lt_coe_iff.2 hax))
    rw [laplacian_eq_laplaceBeltrami]
    linarith [(hest x hxL).2]

/-- `le_integral` up to an error `δ`, from the approximation of `u` by a smooth Morse function. -/
private theorem IsSuperlevelAdmissible.sub_div_le_integral
    (hiso : IsoperimetricInequality I M h) (hc : 0 < c) (hu : IsSuperlevelAdmissible I u U τ c)
    {a s t δ : ℝ} (ha : τ < a) (has : a < s) (hs : τ < s) (hst : s < t)
    (ht : 0 < superlevelVolume I u U t)
    (hV : superlevelVolume I u U s ∈ massInterval (volumeMeasure I M univ))
    (hδ : 0 < δ) (h1 : a + δ < s) (h2 : s + δ < t - δ) :
    (t - s - 2 * δ) / (c + δ) ≤
      ∫ y in (superlevelVolume I u U t)..(superlevelVolume I u U s), y / h y := by
  set μ := superlevelVolume I u U
  have hts : μ t ≤ μ s := superlevelVolume_anti hu hs hst.le
  have hμt : μ t ∈ massInterval (volumeMeasure I M univ) :=
    ⟨ht, (ENNReal.ofReal_le_ofReal hts).trans_lt hV.2⟩
  set Φ : ℝ → ℝ := fun x ↦ ∫ y in (μ t)..x, y / h y with hΦ
  have hIcc : Icc (μ t) (μ s) ⊆ massInterval (volumeMeasure I M univ) :=
    (ordConnected_massInterval _).out hμt hV
  have hΦd : ∀ x ∈ Icc (μ t) (μ s), HasDerivAt Φ (x / h x) x := fun x hx ↦
    hasDerivAt_primitive hiso.contDiffOn.continuousOn hiso.pos hμt (hIcc hx)
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    ((continuousOn_weight hiso.contDiffOn.continuousOn hiso.pos).mono hIcc)
  have hΦL : LipschitzOnWith C.toNNReal Φ (Icc (μ t) (μ s)) := by
    refine (convex_Icc _ _).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x hx ↦ (hΦd x hx).hasDerivWithinAt) fun x hx ↦ ?_
    exact NNReal.coe_le_coe.1 (by simpa using (hC x hx).trans (le_max_left C 0))
  obtain ⟨w, W, hWU, hKW, hws, hwm, hwu, hw⟩ := hu.exists_isMorseC2On_near ha hδ
  set ν := superlevelVolume I w W with hν
  have haτ : ∀ r, a < r → τ < (r : EReal) := fun r hr ↦ ha.trans (EReal.coe_lt_coe_iff.2 hr)
  have low : ∀ r, a + δ < r → μ (r + δ) ≤ ν r := by
    intro r hr
    refine ENNReal.toReal_mono
      (volume_superlevel_lt_top hw (EReal.coe_lt_coe_iff.2 hr)).ne (measure_mono ?_)
    intro x hx
    have hxW : x ∈ W := hKW ⟨hx.1, by linarith [hx.2]⟩
    have := abs_lt.1 (hwu x hxW)
    exact ⟨hxW, by linarith [hx.2]⟩
  have upp : ∀ r, a + δ < r → ν r ≤ μ (r - δ) := by
    intro r hr
    refine ENNReal.toReal_mono
      (volume_superlevel_lt_top hu (haτ _ (by linarith))).ne (measure_mono ?_)
    intro x hx
    have := abs_lt.1 (hwu x hx.1)
    exact ⟨hWU hx.1, by linarith [hx.2]⟩
  have hs' : ((a + δ : ℝ) : EReal) < (s + δ : ℝ) := EReal.coe_lt_coe_iff.2 (by linarith)
  have ht' : ((a + δ : ℝ) : EReal) < (t - δ : ℝ) := EReal.coe_lt_coe_iff.2 (by linarith)
  have hrange : MapsTo ν (uIcc (s + δ) (t - δ)) (Icc (μ t) (μ s)) := by
    intro r hr
    rw [uIcc_of_le h2.le] at hr
    have har : a + δ < r := by linarith [hr.1]
    constructor
    · refine le_trans ?_ (low r har)
      exact superlevelVolume_anti hu (haτ _ (by linarith)) (by linarith [hr.2])
    · exact (upp r har).trans
        (superlevelVolume_anti hu (haτ _ has) (by linarith [hr.1]))
  have hac : AbsolutelyContinuousOnInterval (Φ ∘ ν) (s + δ) (t - δ) :=
    hΦL.comp_absolutelyContinuousOnInterval hrange
      (hw.absolutelyContinuousOnInterval hwm hs' ht')
  have hae : ∀ᵐ r : ℝ, r ∈ Ioo (s + δ) (t - δ) → deriv (Φ ∘ ν) r ≤ -(1 / (c + δ)) := by
    filter_upwards [hw.ae_deriv_le_of_contMDiffOn hiso (add_pos hc hδ) hws hwm] with r hr hrI
    have har : a + δ < r := by linarith [hrI.1]
    obtain ⟨x, hxU, hx⟩ := nonempty_of_measure_ne_zero (ENNReal.toReal_pos_iff.1 ht).1.ne'
    have hxW : x ∈ W := hKW ⟨hxU, by linarith⟩
    have := abs_lt.1 (hwu x hxW)
    obtain ⟨d, hd, hdle⟩ := hr (EReal.coe_lt_coe_iff.2 har)
      ⟨x, hxW, by linarith [hrI.2]⟩
    simp only [← hν] at hd hdle
    have hν_mem := hrange (Ioo_subset_Icc_self.trans Icc_subset_uIcc hrI)
    have hmass := hIcc hν_mem
    rw [((hΦd _ hν_mem).comp r hd).deriv]
    refine (mul_le_mul_of_nonneg_left hdle
      (div_pos hmass.1 (hiso.pos _ hmass)).le).trans_eq ?_
    have h1 := (hiso.pos _ hmass).ne'
    have h2 := hmass.1.ne'
    field_simp
  have hint : ∫ r in (s + δ)..(t - δ), deriv (Φ ∘ ν) r ≤
      ∫ _ in (s + δ)..(t - δ), -(1 / (c + δ)) := by
    refine intervalIntegral.integral_mono_ae_restrict h2.le hac.intervalIntegrable_deriv
      intervalIntegrable_const ?_
    rw [Filter.EventuallyLE, ← restrict_Ioo_eq_restrict_Icc,
      ae_restrict_iff' measurableSet_Ioo]
    exact hae
  rw [hac.integral_deriv_eq_sub, intervalIntegral.integral_const, smul_eq_mul] at hint
  have hsI := hrange left_mem_uIcc
  have htI := hrange right_mem_uIcc
  have h3 : Φ (ν (s + δ)) ≤ Φ (μ s) := by
    have hsub := intervalIntegral.integral_interval_sub_left
      (hiso.intervalIntegrable_div hμt hV) (hiso.intervalIntegrable_div hμt (hIcc hsI))
    have := hiso.integral_div_nonneg (hIcc hsI) hV hsI.2
    simp only [hΦ]
    linarith
  have h4 : 0 ≤ Φ (ν (t - δ)) := hiso.integral_div_nonneg hμt (hIcc htI) htI.1
  have h5 : (t - s - 2 * δ) / (c + δ) = (t - δ - (s + δ)) * (1 / (c + δ)) := by ring
  simp only [Function.comp_apply] at hint
  linarith

/-- **Theorem 1.2**, in the form of an integral: `∫ y / H(y) dy` between `μ(t)` and `μ(s)` is at
least `(t - s) / c`. -/
theorem IsSuperlevelAdmissible.le_integral (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U τ c) {s t : ℝ} (hs : τ < s) (hst : s < t)
    (ht : 0 < superlevelVolume I u U t)
    (hV : superlevelVolume I u U s ∈ massInterval (volumeMeasure I M univ)) :
    (t - s) / c ≤ ∫ y in (superlevelVolume I u U t)..(superlevelVolume I u U s), y / h y := by
  obtain ⟨a, ha, has⟩ := EReal.lt_iff_exists_real_btwn.1 hs
  replace has : a < s := EReal.coe_lt_coe_iff.1 has
  have hlim : Tendsto (fun δ : ℝ ↦ (t - s - 2 * δ) / (c + δ)) (𝓝[>] 0) (𝓝 ((t - s) / c)) := by
    have : ContinuousAt (fun δ : ℝ ↦ (t - s - 2 * δ) / (c + δ)) 0 :=
      ContinuousAt.div (by fun_prop) (by fun_prop) (by simpa using hc.ne')
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  refine le_of_tendsto hlim ?_
  have hδ0 : 0 < min (s - a) ((t - s) / 2) := lt_min (by linarith) (by linarith)
  filter_upwards [Ioo_mem_nhdsGT hδ0] with δ hδ
  have h1 := hδ.2.trans_le (min_le_left _ _)
  have h2 := hδ.2.trans_le (min_le_right _ _)
  exact hu.sub_div_le_integral hiso hc ha has hs hst ht hV hδ.1 (by linarith) (by linarith)

/-- **Theorem 1.2**, on an open set and above a level: the solution of (1.3) on `[t₁, t₂]` with
`g(t₂) = μ(t₂)` exists, and `g ≤ μ`. If `M` is compact, its dimension must be at least `2`: on a
circle the solution can reach the value `|M|` in finite time, and stop. -/
theorem IsSuperlevelAdmissible.exists_isODESolution (hiso : IsoperimetricInequality I M h)
    (hc : 0 < c) (hdim : CompactSpace M → 2 ≤ finrank ℝ E)
    (hu : IsSuperlevelAdmissible I u U τ c) {t₁ t₂ : ℝ} (h1 : τ < t₁) (h12 : t₁ < t₂)
    (h2 : ∃ x ∈ U, t₂ < u x) :
    ∃ g : ℝ → ℝ, g t₂ = superlevelVolume I u U t₂ ∧ IsODESolution h c g (Icc t₁ t₂) ∧
      ∀ t ∈ Icc t₁ t₂, 0 < g t ∧ g t ≤ superlevelVolume I u U t := by
  have hh := hiso.contDiffOn.continuousOn
  set V := volumeMeasure I M univ with hVdef
  set μ := superlevelVolume I u U with hμ
  have hτ : ∀ r, t₁ ≤ r → τ < (r : EReal) := fun r hr ↦
    h1.trans_le (EReal.coe_le_coe_iff.2 hr)
  have h2pos : 0 < μ t₂ := superlevelVolume_pos hu (hτ _ h12.le) h2
  have hanti : ∀ r ∈ Icc t₁ t₂, μ t₂ ≤ μ r ∧ μ r ≤ μ t₁ := fun r hr ↦
    ⟨superlevelVolume_anti hu (hτ _ hr.1) hr.2, superlevelVolume_anti hu h1 hr.1⟩
  -- the comparison with the solution, where the value of `μ` is less than `|M|`
  have comp : ∀ g : ℝ → ℝ, g t₂ = μ t₂ → IsODESolution h c g (Icc t₁ t₂) →
      (∀ r ∈ Icc t₁ t₂, g r ∈ massInterval V) → ∀ r ∈ Icc t₁ t₂, μ r ∈ massInterval V →
        g r ≤ μ r := by
    intro g hg2 hg hgV r hr hμr
    rcases hr.2.eq_or_lt with rfl | hr2
    · exact hg2.le
    have ht2 : t₂ ∈ Icc t₁ t₂ := right_mem_Icc.2 h12.le
    have h3 := hg.integral_eq hc hh hiso.pos ordConnected_Icc hgV hr ht2
    have h4 := hu.le_integral hiso hc (hτ _ hr.1) hr2 h2pos hμr
    rw [← h3, hg2] at h4
    exact le_of_integral_div_h_le hiso (hg2 ▸ hgV t₂ ht2) (hgV r hr) hμr h4
  by_cases hlt : volumeMeasure I M {x ∈ U | t₁ ≤ u x} < V
  · have h1mass : μ t₁ ∈ massInterval V := superlevelVolume_mem_massInterval hu h1
      (h2pos.trans_le (hanti t₁ (left_mem_Icc.2 h12.le)).1) hlt
    have h12' := (hanti t₁ (left_mem_Icc.2 h12.le)).1
    have h2mass : μ t₂ ∈ massInterval V :=
      ⟨h2pos, (ENNReal.ofReal_le_ofReal h12').trans_lt h1mass.2⟩
    obtain ⟨g, hg2, hg, hgb⟩ := Monotonicity.exists_isODESolution hc hh hiso.pos h2mass
      h1mass h12' (hu.le_integral hiso hc h1 h12 h2pos h1mass)
    have hgV : ∀ r ∈ Icc t₁ t₂, g r ∈ massInterval V := fun r hr ↦
      ⟨h2pos.trans_le (hgb r hr).1, (ENNReal.ofReal_le_ofReal (hgb r hr).2).trans_lt h1mass.2⟩
    refine ⟨g, hg2, hg, fun r hr ↦ ⟨(hgV r hr).1, comp g hg2 hg hgV r hr ?_⟩⟩
    exact ⟨h2pos.trans_le (hanti r hr).1,
      (ENNReal.ofReal_le_ofReal (hanti r hr).2).trans_lt h1mass.2⟩
  · -- `{u ≥ t₁}` has full measure, so it is `M`, which is compact
    push Not at hlt
    have hK := hu.isCompact t₁ h1
    have hfin := volume_superlevel_lt_top hu h1
    have hKV : volumeMeasure I M {x ∈ U | t₁ ≤ u x} = V :=
      le_antisymm (measure_mono (subset_univ _)) hlt
    have hVtop : V ≠ ⊤ := (hKV ▸ hfin).ne
    have hKuniv : {x ∈ U | t₁ ≤ u x} = univ := by
      have h0 : volumeMeasure I M {x ∈ U | t₁ ≤ u x}ᶜ = 0 := by
        rw [measure_compl hK.measurableSet hfin.ne, ← hVdef, hKV, tsub_self]
      exact compl_empty_iff.1 ((hK.isClosed.isOpen_compl.measure_eq_zero_iff _).1 h0)
    have hcpt : CompactSpace M := ⟨hKuniv ▸ hK⟩
    have hμ1 : μ t₁ = V.toReal := by rw [hμ, superlevelVolume, hKV]
    have h2le : μ t₂ ≤ V.toReal := hμ1 ▸ (hanti t₁ (left_mem_Icc.2 h12.le)).1
    rcases h2le.eq_or_lt with h2eq | h2lt
    · have h0 : h V.toReal = 0 := hiso.eq_zero hVtop
      refine ⟨fun _ ↦ V.toReal, h2eq.symm, fun r _ ↦ ?_,
        fun r hr ↦ ⟨h2eq ▸ h2pos, h2eq ▸ (hanti r hr).1⟩⟩
      simpa [h0] using hasDerivWithinAt_const r (Icc t₁ t₂) V.toReal
    have h2mass : μ t₂ ∈ massInterval V :=
      ⟨h2pos, (ENNReal.ofReal_lt_iff_lt_toReal h2pos.le hVtop).2 h2lt⟩
    obtain ⟨b, hb, hab, htime⟩ := exists_le_integral_div_h hiso (hdim hcpt) hVtop h2mass
      ((t₂ - t₁) / c)
    obtain ⟨g, hg2, hg, hgb⟩ := Monotonicity.exists_isODESolution hc hh hiso.pos h2mass
      hb hab htime
    have hgV : ∀ r ∈ Icc t₁ t₂, g r ∈ massInterval V := fun r hr ↦
      ⟨h2pos.trans_le (hgb r hr).1, (ENNReal.ofReal_le_ofReal (hgb r hr).2).trans_lt hb.2⟩
    refine ⟨g, hg2, hg, fun r hr ↦ ⟨(hgV r hr).1, ?_⟩⟩
    have hμle : μ r ≤ V.toReal := hμ1 ▸ (hanti r hr).2
    rcases hμle.eq_or_lt with heq | hlt'
    · have := (ENNReal.ofReal_lt_iff_lt_toReal (hgV r hr).1.le hVtop).1 (hgV r hr).2
      rw [heq]
      exact this.le
    · have hpos : 0 < μ r := h2pos.trans_le (hanti r hr).1
      exact comp g hg2 hg hgV r hr
        ⟨hpos, (ENNReal.ofReal_lt_iff_lt_toReal hpos.le hVtop).2 hlt'⟩

/-- **Theorem 1.2**, comparison with any solution, in any dimension: if `g` solves (1.3) on
`[t₁, t₂]` and `g(t₂) ≤ μ(t₂)`, then `g(t₁) ≤ μ(t₁)`. -/
theorem IsSuperlevelAdmissible.isODESolution_le (hiso : IsoperimetricInequality I M h)
    (hc : 0 < c) (hu : IsSuperlevelAdmissible I u U τ c) {t₁ t₂ : ℝ} (h1 : τ < t₁) (h12 : t₁ < t₂)
    {g : ℝ → ℝ} (hg : IsODESolution h c g (Icc t₁ t₂))
    (hgV : ∀ t ∈ Icc t₁ t₂, g t ∈ massInterval (volumeMeasure I M univ))
    (h2 : g t₂ ≤ superlevelVolume I u U t₂) : g t₁ ≤ superlevelVolume I u U t₁ := by
  have ht1 : t₁ ∈ Icc t₁ t₂ := left_mem_Icc.2 h12.le
  have ht2 : t₂ ∈ Icc t₁ t₂ := right_mem_Icc.2 h12.le
  have h2pos : 0 < superlevelVolume I u U t₂ := (hgV t₂ ht2).1.trans_le h2
  have h21 := superlevelVolume_anti hu h1 h12.le
  have hfin := volume_superlevel_lt_top hu h1
  by_cases hlt : volumeMeasure I M {x ∈ U | t₁ ≤ u x} < volumeMeasure I M univ
  · have h1mass := superlevelVolume_mem_massInterval hu h1 (h2pos.trans_le h21) hlt
    have h2mass : superlevelVolume I u U t₂ ∈ massInterval (volumeMeasure I M univ) :=
      ⟨h2pos, (ENNReal.ofReal_le_ofReal h21).trans_lt h1mass.2⟩
    have h3 := hg.integral_eq hc hiso.contDiffOn.continuousOn hiso.pos ordConnected_Icc hgV
      ht1 ht2
    have h4 := hu.le_integral hiso hc h1 h12 h2pos h1mass
    have hsplit := intervalIntegral.integral_add_adjacent_intervals
      (hiso.intervalIntegrable_div (hgV t₂ ht2) h2mass)
      (hiso.intervalIntegrable_div h2mass h1mass)
    have h5 := hiso.integral_div_nonneg (hgV t₂ ht2) h2mass h2
    exact le_of_integral_div_h_le hiso (hgV t₂ ht2) (hgV t₁ ht1) h1mass (by linarith)
  · push Not at hlt
    have := ENNReal.toReal_mono hfin.ne hlt
    exact ((ENNReal.ofReal_lt_iff_lt_toReal (hgV t₁ ht1).1.le
      (ne_top_of_le_ne_top hfin.ne hlt)).1 (hgV t₁ ht1).2).le.trans this

/-- **Theorem 1.1 and Remark 2.1**: `μ' ≤ -H(μ) / (c μ)` almost everywhere on `(τ, t₀)`, for every
function of class `C²`, Morse or not. The hypothesis that `u` is a Morse function is needed only for
the absolute continuity, `IsSuperlevelAdmissible.absolutelyContinuousOnInterval`. -/
theorem IsSuperlevelAdmissible.ae_deriv_le (hiso : IsoperimetricInequality I M h) (hc : 0 < c)
    (hu : IsSuperlevelAdmissible I u U τ c) :
    ∀ᵐ t : ℝ, τ < t → (∃ x ∈ U, t < u x) → ∃ d, HasDerivAt (superlevelVolume I u U) d t ∧
      d ≤ -(h (superlevelVolume I u U t) / (c * superlevelVolume I u U t)) := by
  set μ := superlevelVolume I u U with hμ
  set S : Set ℝ := {t | τ < (t : EReal)}
  have hS : IsOpen S := isOpen_Ioi.preimage continuous_coe_real_ereal
  have hanti : AntitoneOn μ S := fun a ha b _ hab ↦ superlevelVolume_anti hu ha hab
  have hmono : MonotoneOn (-μ) S := fun a ha b hb hab ↦ neg_le_neg (hanti ha hb hab)
  filter_upwards [hmono.ae_differentiableWithinAt_of_mem] with t hdiff ht hne
  have hd : DifferentiableAt ℝ μ t := by
    have := ((hdiff ht).differentiableAt (hS.mem_nhds ht)).neg
    rwa [neg_neg] at this
  refine ⟨deriv μ t, hd.hasDerivAt, ?_⟩
  have hpos : 0 < μ t := superlevelVolume_pos hu ht hne
  have hd0 : deriv μ t ≤ 0 := by
    have h1 := hmono.derivWithin_nonneg (x := t)
    rw [derivWithin_of_isOpen hS ht, show deriv (-μ) t = -deriv μ t from deriv.neg] at h1
    linarith
  have hfin := volume_superlevel_lt_top hu ht
  by_cases hlt : volumeMeasure I M {x ∈ U | t ≤ u x} < volumeMeasure I M univ
  swap
  · push Not at hlt
    have hV : volumeMeasure I M {x ∈ U | t ≤ u x} = volumeMeasure I M univ :=
      le_antisymm (measure_mono (subset_univ _)) hlt
    have h0 : h (μ t) = 0 := by
      rw [hμ, superlevelVolume, hV]
      exact hiso.eq_zero (hV ▸ hfin).ne
    simpa [h0] using hd0
  have htmass := superlevelVolume_mem_massInterval hu ht hpos hlt
  set Φ : ℝ → ℝ := fun x ↦ ∫ y in (μ t)..x, y / h y with hΦ
  have hΦd : HasDerivAt (Φ ∘ μ) (μ t / h (μ t) * deriv μ t) t :=
    (hasDerivAt_primitive hiso.contDiffOn.continuousOn hiso.pos htmass htmass).comp t hd.hasDerivAt
  have hslope : μ t / h (μ t) * deriv μ t ≤ -(1 / c) := by
    refine le_of_tendsto (hΦd.tendsto_slope.mono_left (nhdsLT_le_nhdsNE t)) ?_
    have hm : ∀ᶠ s in 𝓝[<] t, μ s ∈ massInterval (volumeMeasure I M univ) :=
      (hd.continuousAt.eventually_mem
        ((isOpen_massInterval _).mem_nhds htmass)).filter_mono nhdsWithin_le_nhds
    have hsS : ∀ᶠ s in 𝓝[<] t, s ∈ S := mem_nhdsWithin_of_mem_nhds (hS.mem_nhds ht)
    filter_upwards [hm, hsS, self_mem_nhdsWithin] with s hsm hs hst
    have hst' : s < t := hst
    have h4 := hu.le_integral hiso hc hs hst' hpos hsm
    have h0 : (Φ ∘ μ) t = 0 := by simp [hΦ]
    have h5 : (t - s) / c ≤ (Φ ∘ μ) s := h4
    have h6 : (t - s) / c = -(1 / c) * (s - t) := by ring
    rw [slope_def_field, h0, sub_zero, div_le_iff_of_neg (sub_neg.2 hst')]
    linarith
  have hH := hiso.pos _ htmass
  have e : -(h (μ t) / (c * μ t)) = -(1 / c) / (μ t / h (μ t)) := by
    have := hH.ne'
    have := hpos.ne'
    have := hc.ne'
    field_simp
  rw [e, le_div_iff₀ (div_pos hpos hH), mul_comm]
  exact hslope

end Monotonicity
