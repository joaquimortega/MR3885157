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

/-!
# Bergman spaces of the infinite polydisc
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {ι : Type*} {α β p q : ℝ} {F G : (ι → ℂ) → ℂ} {a b : (ι →₀ ℕ) → ℂ}

/-- Dilations of polynomials. -/
theorem exists_dilate_polyFun (r : ι → ℝ) (P : MvPolynomial ι ℂ) :
    ∃ Q : MvPolynomial ι ℂ, dilate r (polyFun P) = polyFun Q ∧
      ∀ κ, Q.coeff κ = P.coeff κ * κ.prod fun i k ↦ (r i : ℂ) ^ k := by
  sorry

/-- The norm (17) of a polynomial. -/
theorem polyNorm_two_sq_polyFun (hα : 1 ≤ α) (P : MvPolynomial ι ℂ) :
    polyNorm α 2 (polyFun P) ^ 2 =
      ∑ κ ∈ P.support, ‖P.coeff κ‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff α κ) := by
  sorry

/-- The coefficients of a polynomial are bounded by its norm. -/
theorem exists_enorm_coeff_le (hα : 1 ≤ α) (hp : 0 < p) (κ : ι →₀ ℕ) :
    ∃ C : ℝ≥0, ∀ P : MvPolynomial ι ℂ, ‖P.coeff κ‖ₑ ≤ C * polyNorm α p (polyFun P) := by
  sorry

/-- The norm of a polynomial is finite. -/
theorem polyNorm_polyFun_lt_top (α p : ℝ) (P : MvPolynomial ι ℂ) :
    polyNorm α p (polyFun P) < ∞ := by
  sorry

/-- Dilations with factors in `[0, 1]` are contractions of `A^p_α(𝔻^ι)`. -/
theorem polyNorm_dilate_le (hα : 1 ≤ α) (hp : 0 < p) {r : ι → ℝ} (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1)
    (P : MvPolynomial ι ℂ) : polyNorm α p (dilate r (polyFun P)) ≤ polyNorm α p (polyFun P) := by
  sorry

/-- The inclusions of Section 2 on the polydisc. -/
theorem polyNorm_le_polyNorm (hp : 0 < p) (hpq : p ≤ q) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (h : q / β ≤ p / α) (P : MvPolynomial ι ℂ) :
    polyNorm β q (polyFun P) ≤ polyNorm α p (polyFun P) := by
  sorry

/-- `H^p` is the limit of `A^p_α` when `α → 1⁺`, on the polynomials. -/
theorem tendsto_polyNorm_one (hp : 0 < p) (P : MvPolynomial ι ℂ) :
    Tendsto (fun α ↦ polyNorm α p (polyFun P)) (𝓝[>] 1) (𝓝 (polyNorm 1 p (polyFun P))) := by
  sorry

/-- A function with a power series belongs to the Bergman space. -/
theorem IsPowerSeries.memBergmanPoly (h : IsPowerSeries α p F a) : MemBergmanPoly α p F := by
  sorry

/-- Every function of `A^p_α(𝔻^ι)` has a power series. -/
theorem exists_isPowerSeries (hα : 1 ≤ α) (hp : 0 < p) (hF : MemBergmanPoly α p F) :
    ∃ a, IsPowerSeries α p F a := by
  sorry

/-- The function determines the coefficients. -/
theorem IsPowerSeries.unique (hα : 1 ≤ α) (hp : 0 < p) (h : IsPowerSeries α p F a)
    (h' : IsPowerSeries α p G b) (hFG : F =ᵐ[polyMeasure ι α] G) : a = b := by
  sorry

/-- The power series of a polynomial. -/
theorem isPowerSeries_polyFun (α p : ℝ) (P : MvPolynomial ι ℂ) :
    IsPowerSeries α p (polyFun P) fun κ ↦ P.coeff κ := by
  sorry

/-- The norm is the limit of the norms of the polynomials. -/
theorem tendsto_polyNorm (hp : 0 < p) {P : ℕ → MvPolynomial ι ℂ}
    (h : Tendsto (fun k ↦ polyNorm α p (F - polyFun (P k))) atTop (𝓝 0)) :
    Tendsto (fun k ↦ polyNorm α p (polyFun (P k))) atTop (𝓝 (polyNorm α p F)) := by
  sorry

/-- Bounded linear maps on the polynomials extend to the spaces `A^p_α`. -/
theorem IsPowerSeries.exists_map {κ' : Type*} (hq : 0 < q)
    (T : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial κ' ℂ) (C : ℝ≥0)
    (hT : ∀ P, polyNorm β q (polyFun (T P)) ≤ C * polyNorm α p (polyFun P))
    {b : (κ' →₀ ℕ) → ℂ} (hb : ∀ P : ℕ → MvPolynomial ι ℂ,
      (∀ κ, Tendsto (fun k ↦ (P k).coeff κ) atTop (𝓝 (a κ))) →
        ∀ l, Tendsto (fun k ↦ (T (P k)).coeff l) atTop (𝓝 (b l)))
    (hp : 0 < p) (hF : IsPowerSeries α p F a) :
    ∃ G, IsPowerSeries β q G b ∧ polyNorm β q G ≤ C * polyNorm α p F := by
  sorry

/-- The coefficients determine the function. -/
theorem IsPowerSeries.ae_eq (hα : 1 ≤ α) (hp : 0 < p) (h : IsPowerSeries α p F a)
    (h' : IsPowerSeries α p G a) : F =ᵐ[polyMeasure ι α] G := by
  sorry

/-- The pointwise estimate (15) for polynomials. -/
theorem enorm_polyFun_le (hα : 1 ≤ α) (hp : 0 < p) (P : MvPolynomial ι ℂ) {z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (hz2 : Summable fun i ↦ ‖z i‖ ^ 2) :
    ‖polyFun P z‖ₑ ≤ ENNReal.ofReal ((∏' i, (1 - ‖z i‖ ^ 2)⁻¹) ^ (α / p)) *
      polyNorm α p (polyFun P) := by
  sorry

/-- The power series (16) converges absolutely in `𝔻^ι ∩ ℓ²`, and its sum satisfies (15). -/
theorem IsPowerSeries.summable (hα : 1 ≤ α) (hp : 0 < p) (h : IsPowerSeries α p F a) {z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ < 1) (hz2 : Summable fun i ↦ ‖z i‖ ^ 2) :
    Summable (fun κ ↦ a κ * monomialFun κ z) ∧
      ‖∑' κ, a κ * monomialFun κ z‖ₑ ≤
        ENNReal.ofReal ((∏' i, (1 - ‖z i‖ ^ 2)⁻¹) ^ (α / p)) * polyNorm α p F := by
  sorry

/-- For `α > 1` and finitely many variables the function is the sum of its power series. -/
theorem IsPowerSeries.ae_eq_tsum [Finite ι] (hα : 1 < α) (hp : 0 < p) (h : IsPowerSeries α p F a) :
    F =ᵐ[polyMeasure ι α] fun z ↦ ∑' κ, a κ * monomialFun κ z := by
  sorry

/-- The norm of `A²_α(𝔻^ι)`, (17). -/
theorem IsPowerSeries.polyNorm_two_sq (hα : 1 ≤ α) (h : IsPowerSeries α 2 F a) :
    polyNorm α 2 F ^ 2 = ∑' κ, ‖a κ‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff α κ) := by
  sorry

/-- Every sequence with finite norm (17) is the sequence of coefficients of a function of
`A²_α(𝔻^ι)`. -/
theorem exists_isPowerSeries_two (hα : 1 ≤ α)
    (h : ∑' κ, ‖a κ‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff α κ) < ∞) :
    ∃ F, IsPowerSeries α 2 F a := by
  sorry

/-- The inclusion of `A^p_α(𝔻^ι)` in `A^q_β(𝔻^ι)`. The two functions with the same power series are
different in general, because the measures are mutually singular when `ι` is infinite. -/
theorem IsPowerSeries.exists_inclusion (hp : 0 < p) (hpq : p ≤ q) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (h : q / β ≤ p / α) (hF : IsPowerSeries α p F a) :
    ∃ G, IsPowerSeries β q G a ∧ polyNorm β q G ≤ polyNorm α p F := by
  sorry

/-- **Lemma 8**. -/
theorem lemma8 (hF : IsPowerSeries 2 1 F a) :
    ∃ G, IsPowerSeries 4 2 G a ∧ polyNorm 4 2 G ≤ polyNorm 2 1 F := by
  sorry

/-- **Lemma 9**, first part. -/
theorem dilate_contractive_iff (hp : 0 < p) (hpq : p ≤ q) {r : ι → ℝ}
    (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) :
    (∀ P : MvPolynomial ι ℂ, polyNorm 2 q (dilate r (polyFun P)) ≤ polyNorm 2 p (polyFun P)) ↔
      ∀ i, r i ≤ √(p / q) := by
  sorry

/-- **Lemma 9**, second part, with the condition `r_j < 1` for the exceptional indices, which is
missing in the paper. -/
theorem dilate_bounded (hp : 0 < p) (hpq : p ≤ q) {r : ι → ℝ} (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1)
    (hfin : {i | √(p / q) < r i}.Finite) (h1 : ∀ i, √(p / q) < r i → r i < 1) :
    ∃ C : ℝ≥0, ∀ P : MvPolynomial ι ℂ,
      polyNorm 2 q (dilate r (polyFun P)) ≤ C * polyNorm 2 p (polyFun P) := by
  sorry

/-- The condition `r_j < 1` in the second part of Lemma 9 is necessary when `p < q`. -/
theorem not_dilate_bounded (hp : 0 < p) (hpq : p < q) {r : ι → ℝ} {i : ι} (hi : r i = 1) :
    ¬ ∃ C : ℝ≥0, ∀ P : MvPolynomial ι ℂ,
      polyNorm 2 q (dilate r (polyFun P)) ≤ C * polyNorm 2 p (polyFun P) := by
  sorry

/-- Lemma 9 for all the functions of the space. -/
theorem IsPowerSeries.exists_dilate (hp : 0 < p) (hpq : p ≤ q) {r : ι → ℝ} {C : ℝ≥0}
    (hC : ∀ P : MvPolynomial ι ℂ,
      polyNorm 2 q (dilate r (polyFun P)) ≤ C * polyNorm 2 p (polyFun P))
    (hF : IsPowerSeries 2 p F a) :
    ∃ G, IsPowerSeries 2 q G (fun κ ↦ a κ * κ.prod fun i k ↦ (r i : ℂ) ^ k) ∧
      polyNorm 2 q G ≤ C * polyNorm 2 p F := by
  sorry

end ContractiveBergman
