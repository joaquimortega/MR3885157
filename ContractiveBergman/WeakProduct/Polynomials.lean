/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Polydisc

/-!
# Polynomials and the pairing with a symbol

General facts used in Sections 4 and 5 of the paper (weak products, Hilbert–Schmidt forms, the
diagonal operator and Carleson measures): algebra of `polyFun`, the triangle and Hölder
inequalities for the norms of `A^p(𝔻^ι)` with respect to `𝐦₂` and series in `A¹`, the pairing
`symbolPairing` as a linear map, bounds for the coefficients of a polynomial, and integrals with
respect to the circle measure and `𝐦₂` on the disc.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman.WeakProduct

variable {ι : Type*}

/-! ### Polynomials and measurability -/

/-- Polynomials are a.e. strongly measurable. -/
theorem aesm_polyFun (P : MvPolynomial ι ℂ) :
    AEStronglyMeasurable (polyFun P) (polyMeasure ι 2) :=
  (measurable_polyFun P).aestronglyMeasurable

/-- Polynomials belong to `L²(𝐦_α)`. -/
theorem memLp_polyFun (α : ℝ) (P : MvPolynomial ι ℂ) : MemLp (polyFun P) 2 (polyMeasure ι α) := by
  have h := polyNorm_polyFun_lt_top α 2 P
  rw [polyNorm, ENNReal.ofReal_ofNat] at h
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 h

/-- `polyFun` is additive. -/
theorem polyFun_add (P Q : MvPolynomial ι ℂ) :
    polyFun (P + Q) = polyFun P + polyFun Q := by
  ext z; simp [polyFun]

/-- `polyFun` is multiplicative. -/
theorem polyFun_mul (P Q : MvPolynomial ι ℂ) :
    polyFun (P * Q) = polyFun P * polyFun Q := by
  ext z; simp [polyFun]

/-- `polyFun` commutes with scalars. -/
theorem polyFun_smul (c : ℂ) (P : MvPolynomial ι ℂ) :
    polyFun (c • P) = c • polyFun P := by
  ext z; simp [polyFun, MvPolynomial.smul_eval]

/-- `polyFun` commutes with finite sums. -/
theorem polyFun_sum {J : Type*} (s : Finset J) (P : J → MvPolynomial ι ℂ) :
    polyFun (∑ j ∈ s, P j) = ∑ j ∈ s, polyFun (P j) := by
  ext z; simp [polyFun, map_sum, Finset.sum_apply]

/-- Homogeneity of `polyNorm`. -/
theorem polyNorm_smul (p : ℝ) (c : ℂ) (F : (ι → ℂ) → ℂ) :
    polyNorm 2 p (c • F) = ‖c‖ₑ * polyNorm 2 p F :=
  eLpNorm_const_smul c F _ _

/-- The triangle inequality, `p ≥ 1`. -/
theorem polyNorm_add_le (F G : (ι → ℂ) → ℂ) {p : ℝ} (hp : 1 ≤ p) :
    polyNorm 2 p (F + G) ≤ polyNorm 2 p F + polyNorm 2 p G :=
  eLpNorm_add_le (by rwa [ENNReal.one_le_ofReal])

/-- Symmetry of the distance. -/
theorem polyNorm_sub_comm (p : ℝ) (F G : (ι → ℂ) → ℂ) :
    polyNorm 2 p (F - G) = polyNorm 2 p (G - F) :=
  eLpNorm_sub_comm _ _ _ _

/-- The norm of `0`. -/
theorem polyNorm_zero (p : ℝ) : polyNorm 2 p (0 : (ι → ℂ) → ℂ) = 0 :=
  eLpNorm_zero

/-- A function at finite distance of a polynomial is measurable. -/
theorem aesm_of_polyNorm_sub_ne_top {p : ℝ} {F : (ι → ℂ) → ℂ} {P : MvPolynomial ι ℂ}
    (h : polyNorm 2 p (F - polyFun P) ≠ ∞) : AEStronglyMeasurable F (polyMeasure ι 2) := by
  have h1 : AEStronglyMeasurable (F - polyFun P) (polyMeasure ι 2) := by
    by_contra hc
    exact h (eLpNorm_of_not_aestronglyMeasurable hc)
  simpa using h1.add (aesm_polyFun P)

/-- The functions of `A^p` are a.e. strongly measurable. -/
theorem aesm_of_memBergmanPoly {p : ℝ} {F : (ι → ℂ) → ℂ}
    (hF : MemBergmanPoly 2 p F) : AEStronglyMeasurable F (polyMeasure ι 2) := by
  obtain ⟨P, hP⟩ := hF 1 one_pos
  exact aesm_of_polyNorm_sub_ne_top hP.ne_top

/-- Polynomials belong to `A^p`. -/
theorem memBergmanPoly_polyFun (p : ℝ) (P : MvPolynomial ι ℂ) :
    MemBergmanPoly 2 p (polyFun P) := fun ε hε ↦
  ⟨P, by rwa [sub_self, polyNorm_zero]⟩

/-- `0` belongs to `A^p`. -/
theorem memBergmanPoly_zero (p : ℝ) : MemBergmanPoly 2 p (0 : (ι → ℂ) → ℂ) :=
  fun ε hε ↦ ⟨0, by rwa [polyFun_zero, sub_zero, polyNorm_zero]⟩

/-- `A^p` is stable under scalars. -/
theorem memBergmanPoly_const_smul {p : ℝ} {F : (ι → ℂ) → ℂ} (hF : MemBergmanPoly 2 p F)
    (c : ℂ) : MemBergmanPoly 2 p (c • F) := by
  intro ε hε
  obtain ⟨P, hP⟩ := hF (ε / ‖c‖ₑ) (ENNReal.div_pos hε.ne' eNorm_ne_top)
  refine ⟨c • P, ?_⟩
  rw [polyFun_smul, ← smul_sub, polyNorm_smul, mul_comm]
  exact ENNReal.mul_lt_of_lt_div hP

/-- The functions of `A^p`, `p ≥ 1`, have finite norm. -/
theorem polyNorm_lt_top_of_memBergmanPoly {p : ℝ} (hp : 1 ≤ p) {F : (ι → ℂ) → ℂ}
    (hF : MemBergmanPoly 2 p F) : polyNorm 2 p F < ∞ := by
  obtain ⟨P, hP⟩ := hF 1 one_pos
  have h := polyNorm_add_le (F - polyFun P) (polyFun P) hp
  rw [sub_add_cancel] at h
  exact h.trans_lt (ENNReal.add_lt_top.2
    ⟨hP.trans ENNReal.one_lt_top, polyNorm_polyFun_lt_top 2 p P⟩)

/-- The norm of `A¹` as an integral. -/
theorem polyNorm_one_eq {F : (ι → ℂ) → ℂ}
    (hF : AEStronglyMeasurable F (polyMeasure ι 2)) :
    polyNorm 2 1 F = ∫⁻ z, ‖F z‖ₑ ∂polyMeasure ι 2 := by
  rw [polyNorm, ENNReal.ofReal_one, eLpNorm_one_eq_lintegral_eNorm hF]

/-- Hölder's inequality. -/
theorem polyNorm_one_mul_le {F G : (ι → ℂ) → ℂ}
    (hF : AEStronglyMeasurable F (polyMeasure ι 2))
    (hG : AEStronglyMeasurable G (polyMeasure ι 2)) :
    polyNorm 2 1 (F * G) ≤ polyNorm 2 2 F * polyNorm 2 2 G := by
  have := eLpNorm_smul_le_mul_eLpNorm (p := 2) (q := 2) (r := 1) hF hG
  simpa only [polyNorm, ENNReal.ofReal_one, ENNReal.ofReal_ofNat, smul_eq_mul, Pi.smul_def',
    Pi.mul_def] using this

/-! ### Series in `A¹` -/

/-- An absolutely convergent series in `A¹` converges a.e. -/
theorem ae_summable_of_tsum_polyNorm_ne_top {J : Type*} [Countable J]
    {F : J → (ι → ℂ) → ℂ} (hF : ∀ j, AEStronglyMeasurable (F j) (polyMeasure ι 2))
    (h : ∑' j, polyNorm 2 1 (F j) ≠ ∞) : ∀ᵐ z ∂polyMeasure ι 2, Summable fun j ↦ F j z := by
  have h1 : ∫⁻ z, ∑' j, ‖F j z‖ₑ ∂polyMeasure ι 2 ≠ ∞ := by
    rw [lintegral_tsum fun j ↦ (hF j).eNorm]
    rwa [tsum_congr fun j ↦ (polyNorm_one_eq (hF j)).symm]
  filter_upwards [ae_lt_top' (AEMeasurable.tsum fun j ↦ (hF j).eNorm) h1] with z hz
  exact .of_eNorm hz.ne

/-- The a.e. sum of measurable functions is measurable. -/
theorem aesm_of_ae_hasSum {F : ℕ → (ι → ℂ) → ℂ} {f : (ι → ℂ) → ℂ}
    (hF : ∀ k, AEStronglyMeasurable (F k) (polyMeasure ι 2))
    (hf : ∀ᵐ z ∂polyMeasure ι 2, HasSum (fun k ↦ F k z) (f z)) :
    AEStronglyMeasurable f (polyMeasure ι 2) :=
  aestronglyMeasurable_of_tendsto_ae atTop (f := fun n z ↦ ∑ k ∈ Finset.range n, F k z)
    (fun _ ↦ Finset.aestronglyMeasurable_fun_sum _ fun k _ ↦ hF k)
    (hf.mono fun _ hz ↦ hz.tendsto_sum_nat)

/-- The triangle inequality for series in `A¹`. -/
theorem polyNorm_one_le_tsum {F : ℕ → (ι → ℂ) → ℂ} {f : (ι → ℂ) → ℂ}
    (hF : ∀ k, AEStronglyMeasurable (F k) (polyMeasure ι 2))
    (hf : ∀ᵐ z ∂polyMeasure ι 2, HasSum (fun k ↦ F k z) (f z)) :
    polyNorm 2 1 f ≤ ∑' k, polyNorm 2 1 (F k) := by
  rw [polyNorm_one_eq (aesm_of_ae_hasSum hF hf), tsum_congr fun k ↦ polyNorm_one_eq (hF k),
    ← lintegral_tsum fun k ↦ (hF k).eNorm]
  exact lintegral_mono_ae (hf.mono fun z hz ↦ hz.tsum_eq ▸ eNorm_tsum_le_tsum_eNorm)

/-- A series of polynomials that converges absolutely in `A¹` has a sum. -/
theorem exists_sum_polyFun (Q : ℕ → MvPolynomial ι ℂ)
    (h : ∑' k, polyNorm 2 1 (polyFun (Q k)) ≠ ∞) :
    ∃ F : (ι → ℂ) → ℂ, (∀ᵐ z ∂polyMeasure ι 2, HasSum (fun k ↦ polyFun (Q k) z) (F z)) ∧
      Tendsto (fun n ↦ polyNorm 2 1 (F - polyFun (∑ k ∈ Finset.range n, Q k))) atTop (𝓝 0) := by
  refine ⟨fun z ↦ ∑' k, polyFun (Q k) z, ?_⟩
  have hae : ∀ᵐ z ∂polyMeasure ι 2, HasSum (fun k ↦ polyFun (Q k) z) (∑' k, polyFun (Q k) z) :=
    (ae_summable_of_tsum_polyNorm_ne_top (fun k ↦ aesm_polyFun (Q k)) h).mono
      fun _ hz ↦ hz.hasSum
  refine ⟨hae, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (ENNReal.tendsto_sum_nat_add _ h) (fun _ ↦ zero_le) fun n ↦ ?_⟩
  refine polyNorm_one_le_tsum (fun k ↦ aesm_polyFun (Q (k + n))) (hae.mono fun z hz ↦ ?_)
  rw [polyFun_sum, Pi.sub_apply, Finset.sum_apply]
  exact (hasSum_nat_add_iff' n).2 hz

/-! ### The pairing with a symbol -/

/-- The pairing as a sum over any set containing the support. -/
theorem symbolPairing_eq_sum (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) {P : MvPolynomial ι ℂ}
    {s : Finset (ι →₀ ℕ)} (h : P.support ⊆ s) :
    symbolPairing α ρ P = ∑ κ ∈ s, P.coeff κ * ρ κ / multiCoeff α κ := by
  refine Finset.sum_subset h fun x _ hx ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 hx, zero_mul, zero_div]

/-- `P ↦ ⟨P, φ⟩` as a linear map. -/
noncomputable def pairingLin (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) : MvPolynomial ι ℂ →ₗ[ℂ] ℂ where
  toFun := symbolPairing α ρ
  map_add' P Q := by
    classical
    rw [symbolPairing_eq_sum α ρ MvPolynomial.support_add,
      symbolPairing_eq_sum α ρ (Finset.subset_union_left (s₂ := Q.support)),
      symbolPairing_eq_sum α ρ (Finset.subset_union_right (s₁ := P.support)),
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun κ _ ↦ by
      rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_mul, add_div]
  map_smul' c P := by
    rw [symbolPairing_eq_sum α ρ MvPolynomial.support_smul, symbolPairing, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun κ _ ↦ by
      rw [AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply, smul_eq_mul, mul_assoc, mul_div_assoc]

/-- The pairing of a monomial. -/
theorem symbolPairing_monomial (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) (μ : ι →₀ ℕ) (c : ℂ) :
    symbolPairing α ρ (MvPolynomial.monomial μ c) = c * ρ μ / multiCoeff α μ := by
  classical
  rw [symbolPairing_eq_sum α ρ MvPolynomial.support_monomial_subset, Finset.sum_singleton,
    MvPolynomial.coeff_monomial, ite_eq_left rfl]

/-! ### Bounds for the coefficients -/

/-- A coefficient is bounded by the norm of `A²_α`. -/
theorem enorm_coeff_sq_div_le {α : ℝ} (hα : 1 ≤ α) (P : MvPolynomial ι ℂ) (κ : ι →₀ ℕ) :
    ‖P.coeff κ‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff α κ) ≤ polyNorm α 2 (polyFun P) ^ 2 := by
  rw [polyNorm_two_sq_polyFun hα]
  by_cases h : κ ∈ P.support
  · exact Finset.single_le_sum
      (f := fun l ↦ ‖P.coeff l‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff α l)) (fun _ _ ↦ zero_le) h
  · simp [MvPolynomial.notMem_support_iff.1 h]

/-- The coefficients of a polynomial and its norm in `A¹`. -/
theorem enorm_coeff_le (P : MvPolynomial ι ℂ) (κ : ι →₀ ℕ) :
    ‖P.coeff κ‖ₑ ≤ ENNReal.ofReal (multiCoeff 4 κ) * polyNorm 2 1 (polyFun P) := by
  set c : ℝ≥0∞ := ENNReal.ofReal (multiCoeff 4 κ)
  have hc1 : 1 ≤ c := ENNReal.one_le_ofReal.2 (one_le_multiCoeff (by norm_num) κ)
  have h := polyNorm_le_polyNorm (ι := ι) (p := 1) (q := 2) (α := 2) (β := 4) one_pos
    one_le_two one_le_two (by norm_num) (by norm_num) P
  have h2 := (enorm_coeff_sq_div_le (by norm_num : (1 : ℝ) ≤ 4) P κ).trans
    (pow_le_pow_left h 2)
  rw [ENNReal.div_le_iff (zero_lt_one.trans_le hc1).ne' ENNReal.ofReal_ne_top] at h2
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h2.trans ?_)
  rw [mul_pow, mul_comm, sq c]
  exact mul_le_mul_left (le_mul_of_one_le_left' hc1) _

/-- Monomials are in the unit ball of `A²`. -/
theorem polyNorm_two_monomial_le (κ : ι →₀ ℕ) :
    polyNorm 2 2 (polyFun (MvPolynomial.monomial κ (1 : ℂ))) ≤ 1 := by
  classical
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
  rw [polyNorm_two_sq_polyFun one_le_two, MvPolynomial.support_monomial, ite_eq_right one_ne_zero,
    Finset.sum_singleton, MvPolynomial.coeff_monomial, ite_eq_left rfl, eNorm_one, one_pow,
    one_div, ENNReal.inv_le_one, ENNReal.one_le_ofReal]
  exact one_le_multiCoeff one_le_two κ

/-- The constant `1` is in the unit ball of `A²`. -/
theorem polyNorm_two_one_le : polyNorm 2 2 (polyFun (1 : MvPolynomial ι ℂ)) ≤ 1 := by
  simpa using polyNorm_two_monomial_le (ι := ι) 0

/-- The norm of `A²` separates the polynomials. -/
theorem eq_zero_of_polyNorm_two_eq_zero {P : MvPolynomial ι ℂ}
    (h : polyNorm 2 2 (polyFun P) = 0) : P = 0 := by
  ext κ
  have := enorm_coeff_sq_div_le one_le_two P κ
  rw [h, zero_pow two_ne_zero, nonpos_iff_eq_zero, ENNReal.div_eq_zero_iff] at this
  rcases this with h1 | h1
  · simpa using h1
  · exact absurd h1 ENNReal.ofReal_ne_top

/-! ### The circle and the disc -/

/-- `𝐦₁` is the circle measure. -/
theorem bergmanMeasure_one : bergmanMeasure 1 = circleMeasure :=
  ite_eq_left le_rfl

/-- The circle measure is a probability measure. -/
instance isProbabilityMeasure_circleMeasure : IsProbabilityMeasure circleMeasure :=
  bergmanMeasure_one ▸ isProbabilityMeasure_bergmanMeasure 1

/-- The circle measure is carried by the unit circle. -/
theorem ae_norm_eq_one_circleMeasure : ∀ᵐ ζ ∂circleMeasure, ‖ζ‖ = 1 := by
  have hm : Measurable fun θ : UnitAddCircle ↦ (AddCircle.toCircle θ : ℂ) :=
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable
  rw [circleMeasure, ae_map_iff hm.aemeasurable]
  · exact Eventually.of_forall fun θ ↦ Circle.norm_coe _
  · exact measurableSet_eq_fun measurable_norm measurable_const

/-- The integral of a function of `|w|²` against `𝐦₂`: `|w|²` is uniformly distributed on
`[0, 1]`. -/
theorem lintegral_bergmanMeasure_two {g : ℝ → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ w, g (‖w‖ ^ 2) ∂bergmanMeasure 2 = ∫⁻ t in Icc (0 : ℝ) 1, g t := by
  have hm : Measurable fun y : ℝ × ℂ ↦ (√(1 - y.1 ^ (1 / ((2 : ℝ) - 1))) : ℂ) * y.2 := by
    fun_prop
  have hmg : Measurable fun w : ℂ ↦ g (‖w‖ ^ 2) := by fun_prop
  have h1 : ∫⁻ w, g (‖w‖ ^ 2) ∂bergmanMeasure 2 =
      ∫⁻ x in Icc (0 : ℝ) 1, g (1 - x) := by
    rw [bergmanMeasure_eq_map one_lt_two, lintegral_map hmg hm,
      lintegral_prod _ (by exact (hmg.comp hm).aemeasurable)]
    refine setLIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
    have h2 : ∀ᵐ ζ ∂circleMeasure,
        g (‖(√(1 - x ^ (1 / ((2 : ℝ) - 1))) : ℂ) * ζ‖ ^ 2) = g (1 - x) := by
      filter_upwards [ae_norm_eq_one_circleMeasure] with ζ hζ
      have h3 : 1 / ((2 : ℝ) - 1) = 1 := by norm_num
      rw [norm_mul, hζ, mul_one, h3, Real.rpow_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
        Real.sq_sqrt (sub_nonneg.2 hx.2)]
    rw [lintegral_congr_ae h2, lintegral_const, measure_univ, mul_one]
  have h4 : MeasurePreserving (fun x : ℝ ↦ 1 - x) (volume.restrict (Icc (0 : ℝ) 1))
      (volume.restrict (Icc (0 : ℝ) 1)) := by
    have h := (volume.measurePreserving_sub_left (1 : ℝ)).restrict_preimage
      (measurableSet_Icc (a := (0 : ℝ)) (b := 1))
    rwa [preimage_const_sub_Icc, sub_self, sub_zero] at h
  rw [h1]
  exact h4.lintegral_comp hg

/-- The moments of `𝐦₂`: `∫ |w|^p d𝐦₂ = 2 / (2 + p)`. -/
theorem lintegral_enorm_rpow_bergmanMeasure_two {p : ℝ} (hp : 0 < p) :
    ∫⁻ w, ‖w‖ₑ ^ p ∂bergmanMeasure 2 = ENNReal.ofReal (2 / (2 + p)) := by
  have h : ∀ w : ℂ, ‖w‖ₑ ^ p = ENNReal.ofReal ((‖w‖ ^ 2) ^ (p / 2)) := fun w ↦ by
    rw [← Real.rpow_natCast_mul (norm_nonneg _), show ((2 : ℕ) : ℝ) * (p / 2) = p by
      push_cast; ring, ← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le]
  simp only [h]
  have hc : Continuous fun t : ℝ ↦ t ^ (p / 2) :=
    Real.continuous_rpow_const (by positivity)
  rw [lintegral_bergmanMeasure_two (g := fun t ↦ ENNReal.ofReal (t ^ (p / 2)))
    hc.measurable.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht ↦
      Real.rpow_nonneg ht.1 _)), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by linarith)), Real.one_rpow, Real.zero_rpow (by positivity)]
  congr 1
  field_simp
  ring

end ContractiveBergman.WeakProduct
