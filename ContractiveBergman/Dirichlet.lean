/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Polydisc
public import ContractiveBergman.DivisorFun
public import ContractiveBergman.Dirichlet.Basic
public import ContractiveBergman.Dirichlet.Cayley
public import ContractiveBergman.Dirichlet.Olsen
public import ContractiveBergman.Dirichlet.Sharp

/-!
# Bergman spaces of Dirichlet series: Theorems 10, 11 and 12
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {p q : ℝ} {a : ℕ → ℂ} {F : (Nat.Primes → ℂ) → ℂ}

/-- The factor of the dilation with `r_p = p^{-ε}`. -/
private theorem prod_rpow_primeProd (ε : ℝ) (κ : Nat.Primes →₀ ℕ) :
    (κ.prod fun i k ↦ ((((i : ℕ) : ℝ) ^ (-ε) : ℝ) : ℂ) ^ k) = (primeProd κ : ℂ) ^ (-ε : ℂ) := by
  rw [← prod_cpow_primeProd]
  refine Finsupp.prod_congr fun i _ ↦ ?_
  rw [Complex.ofReal_cpow (Nat.cast_nonneg _)]
  norm_num

/-- The pointwise estimate (21) in the half-plane `ℂ_{1/2}`. -/
theorem IsBohrLift.enorm_tsum_le (hp : 0 < p) (h : IsBohrLift p a F) {s : ℂ} (hs : 1 / 2 < s.re) :
    Summable (fun n : ℕ ↦ a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)) ∧
      ‖∑' n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖ₑ ≤
        ENNReal.ofReal ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(2 * s.re))) ^ (2 / p)) *
          polyNorm 2 p F := by
  have hσ : 0 < s.re := lt_trans (by norm_num) hs
  have hz : ∀ q : Nat.Primes, ‖bohrPoint s q‖ = (q : ℝ) ^ (-s.re) := fun q ↦ by
    rw [bohrPoint, Complex.norm_natCast_cpow_of_pos q.prop.pos, Complex.neg_re]
  have hlt : ∀ q : Nat.Primes, ‖bohrPoint s q‖ < 1 := fun q ↦ by
    rw [hz]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast q.prop.one_lt) (neg_neg_of_pos hσ)
  have hsq : ∀ q : Nat.Primes, ‖bohrPoint s q‖ ^ 2 = (q : ℝ) ^ (-(2 * s.re)) := fun q ↦ by
    rw [hz, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
    congr 1
    push_cast
    ring
  have hz2 : Summable fun q ↦ ‖bohrPoint s q‖ ^ 2 := by
    simp only [hsq]
    exact Nat.Primes.summable_rpow.2 (by linarith)
  have hprod : ∏' q : Nat.Primes, (1 - ‖bohrPoint s q‖ ^ 2)⁻¹ =
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(2 * s.re)) := by
    simp only [hsq]
    exact (hasProd_primes_rpow (by linarith)).tprod_eq
  obtain ⟨hsum, hle⟩ := IsPowerSeries.summable (by norm_num : (1 : ℝ) ≤ 2) hp h hlt hz2
  simp only [monomialFun_bohrPoint] at hsum hle
  rw [summable_comp_primeProd fun n ↦ a n * (n : ℂ) ^ (-s)] at hsum
  rw [tsum_comp_primeProd fun n ↦ a n * (n : ℂ) ^ (-s), hprod] at hle
  exact ⟨hsum, hle⟩

/-- The constant in the pointwise estimate (21) is the best possible at every point. -/
theorem exists_isBohrLift_lt_enorm_tsum (hp : 0 < p) {s : ℂ} (hs : 1 / 2 < s.re) {c : ℝ}
    (hc : c < (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(2 * s.re))) ^ (2 / p)) :
    ∃ (a : ℕ → ℂ) (F : (Nat.Primes → ℂ) → ℂ), IsBohrLift p a F ∧ polyNorm 2 p F ≤ 1 ∧
      ENNReal.ofReal c < ‖∑' n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖ₑ :=
  exists_isBohrLift_lt_enorm_tsum_aux hp hs hc

/-- The formula for the norm of `A^p_{α,i}(ℂ_{1/2})`: the image of `m_α` under the conformal map
`𝒯`. -/
theorem map_cayley_discMeasure {α : ℝ} (hα : 1 < α) :
    (discMeasure α).map cayley = halfPlaneMeasure α :=
  map_cayley_discMeasure_aux α

/-- **Theorem 10**, inequality (22). -/
theorem theorem10_coeff (h : IsBohrLift 1 a F) :
    (∑' n : ℕ, ‖a (n + 1)‖ₑ ^ 2 / ENNReal.ofReal (divisorFun 4 (n + 1))) ^ (1 / 2 : ℝ) ≤
      polyNorm 2 1 F := by
  obtain ⟨G, hG, hle⟩ := lemma8 h
  have h2 := hG.polyNorm_two_sq (by norm_num : (1 : ℝ) ≤ 4)
  simp only [← divisorFun_primeProd] at h2
  rw [tsum_comp_primeProd fun n ↦ ‖a n‖ₑ ^ 2 / ENNReal.ofReal (divisorFun 4 n)] at h2
  rw [← h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  exact hle

/-- The embedding of Olsen used in Theorem 10, with an elementary proof. -/
theorem lintegral_halfPlane_le :
    ∃ C : ℝ≥0, ∀ a : ℕ → ℂ, ∫⁻ s, ‖∑' n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖ₑ ^ 2
        ∂halfPlaneMeasure 4 ≤
      C * ∑' n : ℕ, ‖a (n + 1)‖ₑ ^ 2 / ENNReal.ofReal (divisorFun 4 (n + 1)) :=
  lintegral_halfPlane_le_aux

/-- **Theorem 10**, the inequality in the half-plane. -/
theorem theorem10_halfPlane :
    ∃ C : ℝ≥0, ∀ (a : ℕ → ℂ) (F : (Nat.Primes → ℂ) → ℂ), IsBohrLift 1 a F →
      (∫⁻ s, ‖∑' n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖ₑ ^ 2
        ∂halfPlaneMeasure 4) ^ (1 / 2 : ℝ) ≤ C * polyNorm 2 1 F := by
  obtain ⟨C, hC⟩ := lintegral_halfPlane_le
  refine ⟨C ^ (1 / 2 : ℝ), fun a F h ↦ ?_⟩
  refine (ENNReal.rpow_le_rpow (hC a) (by norm_num)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num),
    ENNReal.coe_rpow_of_nonneg _ (by norm_num)]
  exact mul_le_mul_right (theorem10_coeff h) _

/-- **Theorem 11**, first part: `T_ε` is bounded from `𝒜^p` to `𝒜^q` for every `ε > 0`. -/
theorem theorem11_bounded (hp : 0 < p) (hpq : p ≤ q) {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ≥0, ∀ (a : ℕ → ℂ) (F : (Nat.Primes → ℂ) → ℂ), IsBohrLift p a F →
      ∃ G, IsBohrLift q (fun n ↦ a n * (n : ℂ) ^ (-ε : ℂ)) G ∧
        polyNorm 2 q G ≤ C * polyNorm 2 p F := by
  set r : Nat.Primes → ℝ := fun l ↦ (l : ℝ) ^ (-ε)
  have hq : 0 < q := hp.trans_le hpq
  have hmem : ∀ l, r l ∈ Icc (0 : ℝ) 1 := fun l ↦ ⟨by positivity,
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast l.prop.one_lt.le) (by linarith)⟩
  have h1 : ∀ l, r l < 1 := fun l ↦
    Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast l.prop.one_lt) (by linarith)
  have hfin : {l | √(p / q) < r l}.Finite := by
    have hd : 0 < √(p / q) := Real.sqrt_pos.2 (div_pos hp hq)
    have : Tendsto (fun l : Nat.Primes ↦ (l : ℕ)) cofinite atTop := by
      rw [← Nat.cofinite_eq_atTop]
      exact Nat.Primes.coe_nat_injective.tendsto_cofinite
    have h0 : Tendsto r cofinite (𝓝 0) :=
      ((tendsto_rpow_neg_atTop hε).comp tendsto_natCast_atTop_atTop).comp this
    have h2 := h0.eventually (gt_mem_nhds hd)
    rw [eventually_cofinite] at h2
    exact h2.subset fun l hl ↦ not_lt.2 (le_of_lt hl)
  obtain ⟨C, hC⟩ := dilate_bounded hp hpq hmem hfin fun l _ ↦ h1 l
  refine ⟨C, fun a F h ↦ ?_⟩
  obtain ⟨G, hG, hle⟩ := IsPowerSeries.exists_dilate hp hpq hC h
  refine ⟨G, ?_, hle⟩
  unfold IsBohrLift
  have e : (fun κ ↦ a (primeProd κ) * (primeProd κ : ℂ) ^ (-ε : ℂ)) =
      fun κ ↦ a (primeProd κ) * κ.prod fun i k ↦ (r i : ℂ) ^ k :=
    funext fun κ ↦ by rw [prod_rpow_primeProd]
  rw [e]
  exact hG

/-- **Theorem 11**, second part: `T_ε` is contractive if and only if `2^{-ε} ≤ √(p/q)`. -/
theorem theorem11_contractive_iff (hp : 0 < p) (hpq : p ≤ q) {ε : ℝ} (hε : 0 < ε) :
    (∀ (a : ℕ → ℂ) (F : (Nat.Primes → ℂ) → ℂ), IsBohrLift p a F →
      ∃ G, IsBohrLift q (fun n ↦ a n * (n : ℂ) ^ (-ε : ℂ)) G ∧ polyNorm 2 q G ≤ polyNorm 2 p F) ↔
      (2 : ℝ) ^ (-ε) ≤ √(p / q) := by
  set r : Nat.Primes → ℝ := fun l ↦ (l : ℝ) ^ (-ε) with hr
  have hq : 0 < q := hp.trans_le hpq
  have hmem : ∀ l, r l ∈ Icc (0 : ℝ) 1 := fun l ↦ ⟨by positivity,
    Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast l.prop.one_lt.le) (by linarith)⟩
  have e : ∀ a : ℕ → ℂ, (fun κ ↦ a (primeProd κ) * (primeProd κ : ℂ) ^ (-ε : ℂ)) =
      fun κ ↦ a (primeProd κ) * κ.prod fun i k ↦ (r i : ℂ) ^ k := fun a ↦
    funext fun κ ↦ by rw [prod_rpow_primeProd]
  constructor
  · intro h
    have hc : ∀ P : MvPolynomial Nat.Primes ℂ,
        polyNorm 2 q (dilate r (polyFun P)) ≤ polyNorm 2 p (polyFun P) := by
      intro P
      obtain ⟨a, ha⟩ := exists_comp_primeProd fun κ ↦ P.coeff κ
      have hP : IsBohrLift p a (polyFun P) := by
        unfold IsBohrLift
        simp only [ha]
        exact isPowerSeries_polyFun 2 p P
      obtain ⟨G, hG, hle⟩ := h a _ hP
      obtain ⟨Q, hQ, hQc⟩ := exists_dilate_polyFun r P
      have hG' : IsPowerSeries 2 q G fun κ ↦ Q.coeff κ := by
        unfold IsBohrLift at hG
        rw [e a] at hG
        simp only [ha, ← hQc] at hG
        exact hG
      have hae := IsPowerSeries.ae_eq (by norm_num : (1 : ℝ) ≤ 2) hq hG'
        (isPowerSeries_polyFun 2 q Q)
      rw [hQ, polyNorm, ← eLpNorm_congr_ae hae]
      exact hle
    have := (dilate_contractive_iff hp hpq hmem).1 hc ⟨2, Nat.prime_two⟩
    simpa [hr] using this
  · intro h a F hF
    have hc : ∀ l, r l ≤ √(p / q) := fun l ↦ by
      refine le_trans ?_ h
      exact Real.rpow_le_rpow_of_nonpos two_pos (by exact_mod_cast l.prop.two_le) (by linarith)
    have hC : ∀ P : MvPolynomial Nat.Primes ℂ,
        polyNorm 2 q (dilate r (polyFun P)) ≤ (1 : ℝ≥0) * polyNorm 2 p (polyFun P) := fun P ↦ by
      rw [ENNReal.coe_one, one_mul]
      exact (dilate_contractive_iff hp hpq hmem).2 hc P
    obtain ⟨G, hG, hle⟩ := IsPowerSeries.exists_dilate hp hpq hC hF
    refine ⟨G, ?_, by simpa using hle⟩
    unfold IsBohrLift
    rw [e a]
    exact hG

/-- **Theorem 12**, second part, for every `0 < p ≤ 2` (in the paper `p = 2/(1 + n/2)`). -/
theorem theorem12 (hp : 0 < p) (hp2 : p ≤ 2) (h : IsBohrLift p a F) :
    (∑' n : ℕ, ‖a (n + 1)‖ₑ ^ 2 / ENNReal.ofReal (divisorFun (4 / p) (n + 1))) ^ (1 / 2 : ℝ) ≤
      polyNorm 2 p F := by
  have h4 : (2 : ℝ) ≤ 4 / p := by
    rw [le_div_iff₀ hp]
    linarith
  obtain ⟨G, hG, hle⟩ := IsPowerSeries.exists_inclusion (β := 4 / p) (q := 2) hp hp2
    (by norm_num : (1 : ℝ) ≤ 2) (one_le_two.trans h4) (le_of_eq (by field_simp; ring)) h
  have h2 := hG.polyNorm_two_sq (one_le_two.trans h4)
  simp only [← divisorFun_primeProd] at h2
  rw [tsum_comp_primeProd fun n ↦ ‖a n‖ₑ ^ 2 / ENNReal.ofReal (divisorFun (4 / p) n)] at h2
  rw [← h2, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  norm_num
  exact hle

/-- **Theorem 12**, first part. -/
theorem theorem12_moebius (hp : 0 < p) (hp2 : p ≤ 2) (h : IsBohrLift p a F) :
    (∑' n : ℕ, ‖a (n + 1)‖ₑ ^ 2 * ‖ArithmeticFunction.moebius (n + 1)‖ₑ /
      ENNReal.ofReal (divisorFun (4 / p) (n + 1))) ^ (1 / 2 : ℝ) ≤ polyNorm 2 p F := by
  refine le_trans (ENNReal.rpow_le_rpow (tsum_le_tsum fun n ↦ ?_) (by norm_num))
    (theorem12 hp hp2 h)
  refine ENNReal.div_le_div_right (mul_le_of_le_one_right zero_le ?_) _
  have h1 : ‖ArithmeticFunction.moebius (n + 1)‖ ≤ 1 := by
    rw [Int.norm_eq_abs]
    exact_mod_cast ArithmeticFunction.abs_moebius_le_one (n := n + 1)
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_one.2 h1

end ContractiveBergman
