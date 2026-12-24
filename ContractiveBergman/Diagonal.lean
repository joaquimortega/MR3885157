/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Polydisc
public import ContractiveBergman.WeakProduct.Polynomials
public import TauCeti.Analysis.SpecificLimits.Normed

/-!
# The diagonal operator and singular numbers: Lemmas 18 and 19 and Theorem 20

Section 4 of the paper (Bayart, Brevig, Haimi, Ortega-Cerdà and Perfekt, MR3885157).  The diagonal
operator `D f(w) = f(w, w)` maps polynomials in the variables indexed by `ι × Fin 2` to
polynomials in the variables indexed by `ι`, and it is a contraction from `H²` to `A²`
(`polyNorm_diagonal_le`).  It has a right inverse `ℰ` which is an isometry: the coefficient of
`z^κ` divided by `c₂(κ)` is put on every monomial that `D` sends to `z^κ`, and there are `c₂(κ)`
such monomials.  On functions, `ℰ` has coefficients `extendCoeff` and an integral formula
(`IsPowerSeries.exists_extend`, `integral_extensionKernel`).  As `D` is the adjoint of `ℰ`, the
forms `H_φ` on `A²` and `H_{ℰφ}` on `H²` have the same singular numbers, norms and Schatten norms
(`singularNumber_extendCoeff`, `hankelNorm_extendCoeff`, `schattenPow_extendCoeff`).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {ι : Type*}

open WeakProduct

/-- Monomials are polynomial functions. -/
private theorem monomialFun_eq_polyFun (κ : ι →₀ ℕ) :
    monomialFun κ = polyFun (MvPolynomial.monomial κ 1) := by
  funext z
  simp [polyFun, MvPolynomial.eval_monomial, monomialFun]

/-- Monomials have modulus at most `1` almost everywhere. -/
private theorem ae_norm_monomialFun_le (α : ℝ) (κ : ι →₀ ℕ) :
    ∀ᵐ z ∂polyMeasure ι α, ‖monomialFun κ z‖ ≤ 1 :=
  (ae_norm_le_one_polyMeasure α κ.support).mono fun _ hz ↦ norm_monomialFun_le_one κ hz

/-- The norm formula (17) with real integrals. -/
private theorem integral_norm_sq_polyFun {α : ℝ} (hα : 1 ≤ α) (R : MvPolynomial ι ℂ)
    (S : Finset (ι →₀ ℕ)) (hS : R.support ⊆ S) :
    ∫ z, ‖polyFun R z‖ ^ 2 ∂polyMeasure ι α =
      ∑ κ ∈ S, ‖R.coeff κ‖ ^ 2 / multiCoeff α κ := by
  have h1 : polyNorm α 2 (polyFun R) ^ 2 =
      ENNReal.ofReal (∫ z, ‖polyFun R z‖ ^ 2 ∂polyMeasure ι α) := by
    rw [polyNorm, ENNReal.ofReal_ofNat, (memLp_polyFun α R).eLpNorm_eq_integral_rpow_norm
      two_ne_zero ENNReal.ofNat_ne_top, ENNReal.toReal_ofNat]
    have h0 : 0 ≤ ∫ z, ‖polyFun R z‖ ^ 2 ∂polyMeasure ι α :=
      integral_nonneg fun _ ↦ sq_nonneg _
    simp only [Real.rpow_two]
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h0]
    norm_num
  have h2 : polyNorm α 2 (polyFun R) ^ 2 =
      ENNReal.ofReal (∑ κ ∈ R.support, ‖R.coeff κ‖ ^ 2 / multiCoeff α κ) := by
    rw [polyNorm_two_sq_polyFun hα, ENNReal.ofReal_sum_of_nonneg]
    · refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [ENNReal.ofReal_div_of_pos (multiCoeff_pos (by linarith) κ),
        ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    · exact fun κ _ ↦ div_nonneg (sq_nonneg _) (multiCoeff_pos (by linarith) κ).le
  have h3 := h1.symm.trans h2
  rw [ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun κ _ ↦ div_nonneg (sq_nonneg _) (multiCoeff_pos (by linarith) κ).le)]
    at h3
  rw [h3]
  refine Finset.sum_subset hS fun κ _ hκ ↦ ?_
  simp [MvPolynomial.notMem_support_iff.1 hκ]

/-- The monomials are orthogonal in `A²_α`. -/
private theorem integral_polyFun_mul_conj_monomialFun {α : ℝ} (hα : 1 ≤ α) (P : MvPolynomial ι ℂ)
    (κ : ι →₀ ℕ) :
    ∫ z, polyFun P z * conj (monomialFun κ z) ∂polyMeasure ι α =
      P.coeff κ / multiCoeff α κ := by
  classical
  set Q : MvPolynomial ι ℂ := MvPolynomial.monomial κ 1 with hQ
  set S := P.support ∪ {κ}
  have hsupp (c : ℂ) : (P + c • Q).support ⊆ S :=
    MvPolynomial.support_add.trans (Finset.union_subset_union_right
      (MvPolynomial.support_smul.trans MvPolynomial.support_monomial_subset))
  have hint (c : ℂ) : Integrable (fun z ↦ ((‖polyFun P z + c * polyFun Q z‖ ^ 2 : ℝ) : ℂ))
      (polyMeasure ι α) :=
    (((memLp_polyFun α P).add ((memLp_polyFun α Q).const_mul c)).integrable_norm_pow
      two_ne_zero).ofReal
  have hval (c : ℂ) : ∫ z, ((‖polyFun P z + c * polyFun Q z‖ ^ 2 : ℝ) : ℂ) ∂polyMeasure ι α =
      ∑ ν ∈ S, ((‖P.coeff ν + c * Q.coeff ν‖ ^ 2 / multiCoeff α ν : ℝ) : ℂ) := by
    have h : ∀ z, polyFun P z + c * polyFun Q z = polyFun (P + c • Q) z := fun z ↦ by
      simp [polyFun, MvPolynomial.smul_eval]
    simp only [h]
    rw [integral_complex_ofReal, integral_norm_sq_polyFun hα _ S (hsupp c), Complex.ofReal_sum]
    exact Finset.sum_congr rfl fun ν _ ↦ by simp [smul_eq_mul]
  have hpol (x y : ℂ) : x * conj y = (((‖x + 1 * y‖ ^ 2 : ℝ) : ℂ) -
      ((‖x + (-1) * y‖ ^ 2 : ℝ) : ℂ) + Complex.I * ((‖x + Complex.I * y‖ ^ 2 : ℝ) : ℂ)
      - Complex.I * ((‖x + (-Complex.I) * y‖ ^ 2 : ℝ) : ℂ)) / 4 := by
    have h := inner_eq_sum_norm_sq_div_four (𝕜 := ℂ) y x
    simp only [RCLike.inner_apply, RCLike.I_to_complex, smul_eq_mul,
      RCLike.ofReal_eq_complex_ofReal,
      add_comm y, norm_sub_rev y] at h
    have h1 : ‖Complex.I * x - y‖ = ‖x + Complex.I * y‖ := by
      rw [show Complex.I * x - y = Complex.I * (x + Complex.I * y) by
        rw [mul_add, ← mul_assoc, Complex.I_mul_I]; ring, norm_mul, Complex.norm_I, one_mul]
    have h2 : ‖Complex.I * x + y‖ = ‖x - Complex.I * y‖ := by
      rw [show Complex.I * x + y = Complex.I * (x - Complex.I * y) by
        rw [mul_sub, ← mul_assoc, Complex.I_mul_I]; ring, norm_mul, Complex.norm_I, one_mul]
    simp only [one_mul, neg_mul, ← sub_eq_add_neg, Complex.ofReal_pow, h, h1, h2]
    ring
  have h1 : ∫ z, polyFun P z * conj (polyFun Q z) ∂polyMeasure ι α =
      ∑ ν ∈ S, P.coeff ν * conj (Q.coeff ν) / multiCoeff α ν := by
    simp_rw [hpol (polyFun P _) (polyFun Q _)]
    rw [integral_div, integral_sub (by
      exact ((hint 1).sub (hint (-1))).add ((hint _).const_mul _)) ((hint _).const_mul _),
      integral_add (by exact (hint 1).sub (hint (-1))) ((hint _).const_mul _),
      integral_sub (hint _) (hint _), integral_const_mul, integral_const_mul, hval, hval, hval,
      hval, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib,
      ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [hpol (P.coeff ν) (Q.coeff ν)]
    simp only [Complex.ofReal_div]
    ring
  rw [monomialFun_eq_polyFun, ← hQ, h1,
    Finset.sum_eq_single_of_mem κ (Finset.mem_union_right _ (Finset.mem_singleton_self κ))]
  · simp [hQ]
  · intro ν _ hν
    simp [hQ, MvPolynomial.coeff_monomial, hν.symm]

/-- The coefficients of a function of `A²_α` are its Fourier coefficients. -/
private theorem integral_mul_conj_monomialFun {α : ℝ} (hα : 1 ≤ α) {F : (ι → ℂ) → ℂ}
    {a : (ι →₀ ℕ) → ℂ} (h : IsPowerSeries α 2 F a) :
    MemLp F 2 (polyMeasure ι α) ∧ ∀ κ : ι →₀ ℕ,
      ∫ z, F z * conj (monomialFun κ z) ∂polyMeasure ι α = a κ / multiCoeff α κ := by
  obtain ⟨P, hP, hc⟩ := h
  simp only [polyNorm, ENNReal.ofReal_ofNat] at hP
  have hev : ∀ᶠ k in atTop, MemLp (F - polyFun (P k)) 2 (polyMeasure ι α) := by
    filter_upwards [hP.eventually_lt_const zero_lt_one] with k hk
    rw [MemLp, inhmgELpNorm_eq_eLpNorm one_le_two]
    exact hk.trans ENNReal.one_lt_top
  have hF : MemLp F 2 (polyMeasure ι α) := by
    obtain ⟨k, hk⟩ := hev.exists
    simpa using hk.add (memLp_polyFun α (P k))
  refine ⟨hF, fun κ ↦ ?_⟩
  have hm : AEStronglyMeasurable (fun z ↦ conj (monomialFun κ z)) (polyMeasure ι α) := by
    rw [monomialFun_eq_polyFun]
    exact Complex.continuous_conj.comp_aestronglyMeasurable
      (measurable_polyFun _).aestronglyMeasurable
  have hb : ∀ᵐ z ∂polyMeasure ι α, ‖conj (monomialFun κ z)‖ ≤ 1 := by
    simpa only [RCLike.norm_conj] using ae_norm_monomialFun_le α κ
  have hint {G : (ι → ℂ) → ℂ} (hG : MemLp G 2 (polyMeasure ι α)) :
      Integrable (fun z ↦ G z * conj (monomialFun κ z)) (polyMeasure ι α) :=
    (hG.integrable one_le_two).mul_bdd hm hb
  have hlim : Tendsto (fun k ↦ ∫ z, polyFun (P k) z * conj (monomialFun κ z) ∂polyMeasure ι α)
      atTop (𝓝 (∫ z, F z * conj (monomialFun κ z) ∂polyMeasure ι α)) := by
    refine tendsto_integral_of_L1' _
      (Eventually.of_forall fun k ↦ hint (memLp_polyFun α (P k))) ?_
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hP
      (Eventually.of_forall fun _ ↦ zero_le) ?_
    filter_upwards with k
    refine le_trans ?_ (eLpNorm_le_eLpNorm_of_exponent_le one_le_two)
    refine eLpNorm_mono_ae
      (((hint (memLp_polyFun α (P k))).sub (hint hF)).aestronglyMeasurable) ?_
    filter_upwards [hb] with z hz
    simp only [Pi.sub_apply]
    rw [← sub_mul, norm_mul, norm_sub_rev]
    exact mul_le_of_le_one_right (norm_nonneg _) hz
  simp only [integral_polyFun_mul_conj_monomialFun hα] at hlim
  exact tendsto_nhds_unique hlim ((hc κ).div_const _)

/-! ### The fibres of `l ↦ l.mapDomain Prod.fst` -/

/-- The exponent with `l_{(i, 0)} = x_i` and `l_{(i, 1)} = y_i`. -/
private def pairExp (x : (ι →₀ ℕ) × (ι →₀ ℕ)) : ι × Fin 2 →₀ ℕ :=
  x.1.mapDomain (fun i ↦ (i, 0)) + x.2.mapDomain (fun i ↦ (i, 1))

private theorem pairExp_apply_zero (x : (ι →₀ ℕ) × (ι →₀ ℕ)) (i : ι) :
    pairExp x (i, 0) = x.1 i := by
  have h0 : Function.Injective fun i : ι ↦ (i, (0 : Fin 2)) := fun _ _ h ↦ (Prod.mk.inj h).1
  rw [pairExp, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective h0,
    Finsupp.mapDomain_of_notMem_range _ _ (by simp), add_zero]

private theorem pairExp_apply_one (x : (ι →₀ ℕ) × (ι →₀ ℕ)) (i : ι) : pairExp x (i, 1) = x.2 i := by
  have h1 : Function.Injective fun i : ι ↦ (i, (1 : Fin 2)) := fun _ _ h ↦ (Prod.mk.inj h).1
  rw [pairExp, Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective h1,
    Finsupp.mapDomain_of_notMem_range _ _ (by simp), zero_add]

private theorem pairExp_injective : Function.Injective (pairExp (ι := ι)) := by
  intro x y h
  refine Prod.ext (Finsupp.ext fun i ↦ ?_) (Finsupp.ext fun i ↦ ?_)
  · rw [← pairExp_apply_zero x, ← pairExp_apply_zero y, h]
  · rw [← pairExp_apply_one x, ← pairExp_apply_one y, h]

private theorem mapDomain_fst_pairExp (x : (ι →₀ ℕ) × (ι →₀ ℕ)) :
    (pairExp x).mapDomain Prod.fst = x.1 + x.2 := by
  rw [pairExp, Finsupp.mapDomain_add, ← Finsupp.mapDomain_comp, ← Finsupp.mapDomain_comp]
  simp

/-- The set of the `l` with `l.mapDomain Prod.fst = κ`. -/
private def fibre (κ : ι →₀ ℕ) : Finset (ι × Fin 2 →₀ ℕ) := by
  classical exact (Finset.HasAntidiagonal.antidiagonal κ).image pairExp

private theorem mem_fibre {κ : ι →₀ ℕ} {l : ι × Fin 2 →₀ ℕ} :
    l ∈ fibre κ ↔ l.mapDomain Prod.fst = κ := by
  classical
  simp only [fibre, Finset.mem_image, Finset.HasAntidiagonal.mem_antidiagonal]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rw [mapDomain_fst_pairExp, hx]
  · intro h
    have h0 : Function.Injective fun i : ι ↦ (i, (0 : Fin 2)) := fun _ _ h ↦ (Prod.mk.inj h).1
    have h1 : Function.Injective fun i : ι ↦ (i, (1 : Fin 2)) := fun _ _ h ↦ (Prod.mk.inj h).1
    set x : (ι →₀ ℕ) × (ι →₀ ℕ) := (l.comapDomain _ h0.injOn, l.comapDomain _ h1.injOn)
    have hl : pairExp x = l := by
      refine Finsupp.ext fun ⟨i, j⟩ ↦ ?_
      fin_cases j
      · exact pairExp_apply_zero x i
      · exact pairExp_apply_one x i
    exact ⟨x, by rw [← mapDomain_fst_pairExp, hl, h], hl⟩

/-- The fibre over `κ` has `c_2(κ) = ∏ (κ_i + 1)` elements. -/
private theorem card_fibre (κ : ι →₀ ℕ) : ((fibre κ).card : ℝ) = multiCoeff 2 κ := by
  classical
  rw [fibre, Finset.card_image_of_injective _ pairExp_injective, show (2 : ℝ) = 1 + 1 by norm_num,
    ← sum_antidiagonal_multiCoeff]
  simp [multiCoeff_one]

/-- A sum over all the exponents, grouped by fibres. -/
private theorem tsum_fibre (f : (ι × Fin 2 →₀ ℕ) → ℝ≥0∞) :
    ∑' l, f l = ∑' κ, ∑ l ∈ fibre κ, f l := by
  rw [← tsum_fiberwise f (Finsupp.mapDomain Prod.fst)]
  refine tsum_congr fun κ ↦ ?_
  have h : (Finsupp.mapDomain Prod.fst) ⁻¹' {κ} = (fibre κ : Set (ι × Fin 2 →₀ ℕ)) := by
    ext l
    simp [mem_fibre]
  rw [tsum_congr_set_coe f h]
  exact Finset.tsum_subtype' _ f

/-- The coefficient of `D P` at `κ` is the sum of the coefficients of `P` at the exponents in the
support of `P` which lie over `κ`. -/
private theorem coeff_diagonal_eq_sum_filter [DecidableEq ι] (P : MvPolynomial (ι × Fin 2) ℂ)
    (κ : ι →₀ ℕ) :
    (diagonal P).coeff κ = ∑ l ∈ P.support with l.mapDomain Prod.fst = κ, P.coeff l := by
  rw [Finset.sum_filter]
  conv_lhs => rw [P.as_sum]
  rw [map_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [diagonal, MvPolynomial.rename_monomial, MvPolynomial.coeff_monomial]

/-- The coefficient of `D P` is the sum of the coefficients of `P` over the fibre. -/
private theorem coeff_diagonal (P : MvPolynomial (ι × Fin 2) ℂ) (κ : ι →₀ ℕ) :
    (diagonal P).coeff κ = ∑ l ∈ fibre κ, P.coeff l := by
  classical
  rw [coeff_diagonal_eq_sum_filter]
  refine Finset.sum_subset (fun l hl ↦ mem_fibre.2 (Finset.mem_filter.1 hl).2) fun l hl h ↦ ?_
  rw [Finset.mem_filter, not_and] at h
  by_contra hc
  exact h (MvPolynomial.mem_support_iff.2 hc) (mem_fibre.1 hl)

/-- The extension `ℰ` on polynomials. -/
private def extendPoly : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial (ι × Fin 2) ℂ :=
  (MvPolynomial.basisMonomials ι ℂ).constr ℂ fun κ ↦
    ∑ l ∈ fibre κ, MvPolynomial.monomial l (multiCoeff 2 κ : ℂ)⁻¹

private theorem extendPoly_monomial (κ : ι →₀ ℕ) (c : ℂ) :
    extendPoly (MvPolynomial.monomial κ c) =
      c • ∑ l ∈ fibre κ, MvPolynomial.monomial l (multiCoeff 2 κ : ℂ)⁻¹ := by
  have h : MvPolynomial.monomial κ c = c • MvPolynomial.basisMonomials ι ℂ κ := by
    rw [MvPolynomial.coe_basisMonomials, MvPolynomial.smul_monomial, smul_eq_mul, mul_one]
  rw [h, map_smul, extendPoly, Module.Basis.constr_basis]

private theorem coeff_extendPoly (P : MvPolynomial ι ℂ) (l : ι × Fin 2 →₀ ℕ) :
    (extendPoly P).coeff l = extendCoeff (fun κ ↦ P.coeff κ) l := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial κ c =>
    simp only [extendPoly_monomial, extendCoeff, AddMonoidAlgebra.coeff_smul, Finsupp.smul_apply,
      MvPolynomial.coeff_sum,
      MvPolynomial.coeff_monomial, smul_eq_mul]
    rw [Finset.sum_ite_eq']
    by_cases h : l.mapDomain Prod.fst = κ
    · rw [ite_eq_left (mem_fibre.2 h), ite_eq_left h.symm, h, div_eq_mul_inv]
    · rw [ite_eq_right (mt mem_fibre.1 h), ite_eq_right (Ne.symm h), mul_zero, zero_div]
  | add p q hp hq =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, hp, hq]
    simp only [extendCoeff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, add_div]

/-- `D ∘ ℰ = id`. -/
private theorem diagonal_extendPoly (P : MvPolynomial ι ℂ) : diagonal (extendPoly P) = P := by
  induction P using MvPolynomial.induction_on' with
  | monomial κ c =>
    have h : ∀ l ∈ fibre κ, diagonal (MvPolynomial.monomial l (multiCoeff 2 κ : ℂ)⁻¹) =
        MvPolynomial.monomial κ (multiCoeff 2 κ : ℂ)⁻¹ := fun l hl ↦ by
      rw [diagonal, MvPolynomial.rename_monomial, mem_fibre.1 hl]
    have hc : (multiCoeff 2 κ : ℂ) ≠ 0 := by
      exact_mod_cast (multiCoeff_pos two_pos κ).ne'
    have hcard : ((fibre κ).card : ℂ) = multiCoeff 2 κ := by exact_mod_cast card_fibre κ
    rw [extendPoly_monomial, map_smul, map_sum, Finset.sum_congr rfl h, Finset.sum_const,
      ← Nat.cast_smul_eq_nsmul ℂ, hcard, smul_smul, MvPolynomial.smul_monomial, smul_eq_mul,
      mul_assoc, mul_inv_cancel₀ hc, mul_one]
  | add p q hp hq => rw [map_add, map_add, hp, hq]

/-- The sum of `‖a_κ / c_2(κ)‖²` over the fibre of `κ`. -/
private theorem sum_fibre_enorm_extendCoeff (a : (ι →₀ ℕ) → ℂ) (κ : ι →₀ ℕ) :
    ∑ l ∈ fibre κ, ‖extendCoeff a l‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff 1 l) =
      ‖a κ‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff 2 κ) := by
  have h : ∀ l ∈ fibre κ, ‖extendCoeff a l‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff 1 l) =
      ‖a κ / multiCoeff 2 κ‖ₑ ^ 2 := fun l hl ↦ by
    rw [multiCoeff_one, ENNReal.ofReal_one, div_one, extendCoeff, mem_fibre.1 hl]
  have hc := multiCoeff_pos two_pos κ
  have hc0 : ENNReal.ofReal (multiCoeff 2 κ) ≠ 0 := (ENNReal.ofReal_pos.2 hc).ne'
  have he : ‖(multiCoeff 2 κ : ℂ)‖ₑ = ENNReal.ofReal (multiCoeff 2 κ) := by
    rw [← ofReal_norm, Complex.norm_of_nonneg hc.le]
  have hcard : ((fibre κ).card : ℝ≥0∞) = ENNReal.ofReal (multiCoeff 2 κ) := by
    rw [← card_fibre, ENNReal.ofReal_natCast]
  rw [Finset.sum_congr rfl h, Finset.sum_const, nsmul_eq_mul, hcard, div_eq_mul_inv (a κ),
    eNorm_mul, eNorm_inv (by exact_mod_cast hc.ne'), he, div_eq_mul_inv (‖a κ‖ₑ ^ 2), mul_pow,
    sq (ENNReal.ofReal (multiCoeff 2 κ))⁻¹, mul_left_comm, ← mul_assoc
    (ENNReal.ofReal (multiCoeff 2 κ)), ENNReal.mul_inv_cancel hc0 ENNReal.ofReal_ne_top, one_mul]

/-- `ℰ` is an isometry on polynomials. -/
private theorem polyNorm_extendPoly (P : MvPolynomial ι ℂ) :
    polyNorm 1 2 (polyFun (extendPoly P)) = polyNorm 2 2 (polyFun P) := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).injective ?_
  have h1 := (isPowerSeries_polyFun 1 2 (extendPoly P)).polyNorm_two_sq le_rfl
  have h2 := (isPowerSeries_polyFun 2 2 P).polyNorm_two_sq one_le_two
  rw [h1, h2, tsum_fibre]
  refine tsum_congr fun κ ↦ ?_
  simp only [coeff_extendPoly]
  exact sum_fibre_enorm_extendCoeff _ κ

/-! ### The product of geometric series -/

/-- The expansion of `∏_{x ∈ T} (1 - u_x)⁻¹` into monomials, where `u` vanishes outside the
finite set `T`. -/
private theorem summable_hasSum_monomialFun {X : Type*} (T : Finset X) (u : X → ℂ)
    (hu : ∀ x, ‖u x‖ < 1) (h0 : ∀ x ∉ T, u x = 0) :
    Summable (fun l : X →₀ ℕ ↦ ‖monomialFun l u‖) ∧
      HasSum (fun l : X →₀ ℕ ↦ monomialFun l u) (∏ x ∈ T, (1 - u x)⁻¹) := by
  set e : T ↪ X := Function.Embedding.subtype _
  set g : (T → ℕ) → X →₀ ℕ := fun l ↦ (Finsupp.equivFunOnFinite.symm l).embDomain e
  have hg : Function.Injective g :=
    (Finsupp.embDomain_injective e).comp Finsupp.equivFunOnFinite.symm.injective
  have hzero : ∀ l ∉ range g, monomialFun l u = 0 := by
    intro l hl
    by_contra hne
    have hsub : (l.support : Set X) ⊆ range e := fun x hx ↦ by
      refine ⟨⟨x, by_contra fun hxT ↦ hne (Finset.prod_eq_zero hx ?_)⟩, rfl⟩
      simp only [h0 x hxT, zero_pow (Finsupp.mem_support_iff.1 hx)]
    refine hl ⟨fun x ↦ l x, ?_⟩
    have h : g (fun x ↦ l x) = (l.comapDomain e e.injective.injOn).embDomain e :=
      congrArg (Finsupp.embDomain e) (Finsupp.ext fun _ ↦ rfl)
    rw [h, Finsupp.embDomain_eq_mapDomain, Finsupp.mapDomain_comapDomain _ e.injective _ hsub]
  have hcomp : (fun l : X →₀ ℕ ↦ monomialFun l u) ∘ g = fun l ↦ ∏ x : T, u x ^ l x := by
    funext l
    simp only [Function.comp_apply, g, monomialFun, Finsupp.prod_embDomain]
    rw [Finsupp.prod_fintype _ _ fun _ ↦ pow_zero _]
    rfl
  constructor
  · refine (hg.summable_iff fun l hl ↦ by rw [hzero l hl, norm_zero]).1 ?_
    refine (TauCeti.hasSum_prod_geometric_of_norm_lt_one (r := fun x : T ↦ ‖u x‖)
      fun x ↦ by rw [norm_norm]; exact hu x).summable.congr fun l ↦ ?_
    simp only [Function.comp_apply, ← norm_pow, ← norm_prod]
    exact congrArg norm (congrFun hcomp l).symm
  · rw [← hg.hasSum_iff hzero, hcomp, ← Finset.prod_coe_sort T]
    exact TauCeti.hasSum_prod_geometric_of_norm_lt_one fun x : T ↦ hu x

/-- **Lemma 18** (`ι` with one element) and its tensorization: `D` is a contraction from `H²` to
`A²`. -/
theorem polyNorm_diagonal_le (P : MvPolynomial (ι × Fin 2) ℂ) :
    polyNorm 2 2 (polyFun (diagonal P)) ≤ polyNorm 1 2 (polyFun P) := by
  refine (ENNReal.pow_right_strictMono two_ne_zero).le_iff_le.1 ?_
  have h1 := (isPowerSeries_polyFun 1 2 P).polyNorm_two_sq le_rfl
  have h2 := (isPowerSeries_polyFun 2 2 (diagonal P)).polyNorm_two_sq one_le_two
  rw [h1, h2, tsum_fibre]
  refine tsum_le_tsum fun κ ↦ ?_
  simp only [coeff_diagonal, multiCoeff_one, ENNReal.ofReal_one, div_one]
  refine ENNReal.div_le_of_le_mul ?_
  have h : ‖∑ l ∈ fibre κ, P.coeff l‖₊ ^ 2 ≤ (fibre κ).card * ∑ l ∈ fibre κ, ‖P.coeff l‖₊ ^ 2 :=
    (pow_le_pow_left (nnNorm_sum_le _ _) 2).trans sq_sum_le_card_mul_sum_sq
  rw [← card_fibre, ENNReal.ofReal_natCast, mul_comm]
  simp only [eNorm_eq_nnNorm]
  exact_mod_cast h

/-- `D f(w) = f(w, w)`. -/
theorem polyFun_diagonal (P : MvPolynomial (ι × Fin 2) ℂ) (w : ι → ℂ) :
    polyFun (diagonal P) w = polyFun P fun x ↦ w x.1 := by
  rw [polyFun, polyFun, diagonal, MvPolynomial.eval_rename]
  rfl

/-- **Theorem 20 (a)**: `ℰ` is an isometry from `A²(𝔻^ι)` into `H²(𝔻^{ι × 2})`. -/
theorem IsPowerSeries.exists_extend {F : (ι → ℂ) → ℂ} {a : (ι →₀ ℕ) → ℂ}
    (h : IsPowerSeries 2 2 F a) :
    ∃ G, IsPowerSeries 1 2 G (extendCoeff a) ∧ polyNorm 1 2 G = polyNorm 2 2 F := by
  have hb : ∀ P : ℕ → MvPolynomial ι ℂ,
      (∀ κ, Tendsto (fun k ↦ (P k).coeff κ) atTop (𝓝 (a κ))) →
        ∀ l, Tendsto (fun k ↦ (extendPoly (P k)).coeff l) atTop (𝓝 (extendCoeff a l)) := by
    intro P hP l
    simp only [coeff_extendPoly, extendCoeff]
    exact (hP _).div_const _
  obtain ⟨G, hG, -⟩ := IsPowerSeries.exists_map (β := 1) (q := 2) two_pos extendPoly 1
    (fun P ↦ by rw [ENNReal.coe_one, one_mul, polyNorm_extendPoly]) hb two_pos h
  refine ⟨G, hG, (ENNReal.pow_right_strictMono two_ne_zero).injective ?_⟩
  rw [hG.polyNorm_two_sq le_rfl, h.polyNorm_two_sq one_le_two, tsum_fibre]
  exact tsum_congr fun κ ↦ sum_fibre_enorm_extendCoeff _ κ

/-- The integral formula for `ℰ`, at the points `ξ` with finitely many nonzero coordinates. -/
theorem integral_extensionKernel {F : (ι → ℂ) → ℂ} {a : (ι →₀ ℕ) → ℂ} (h : IsPowerSeries 2 2 F a)
    (s : Finset ι) {ξ : ι × Fin 2 → ℂ} (hξ : ∀ x, ‖ξ x‖ < 1) (hs : ∀ x, x.1 ∉ s → ξ x = 0) :
    ∑' l, extendCoeff a l * monomialFun l ξ =
      ∫ z, F z * ∏ i ∈ s, (1 - ξ (i, 0) * conj (z i))⁻¹ * (1 - ξ (i, 1) * conj (z i))⁻¹
        ∂polyMeasure ι 2 := by
  obtain ⟨hF, hcoef⟩ := integral_mul_conj_monomialFun one_le_two h
  set T : Finset (ι × Fin 2) := s ×ˢ Finset.univ with hT
  have h0 : ∀ x ∉ T, ξ x = 0 := fun x hx ↦ hs x (by simpa [hT] using hx)
  have hsum := (summable_hasSum_monomialFun T ξ hξ h0).1
  have hmono : ∀ (l : ι × Fin 2 →₀ ℕ) (z : ι → ℂ),
      monomialFun l (fun x ↦ ξ x * conj (z x.1)) =
        monomialFun l ξ * conj (monomialFun (l.mapDomain Prod.fst) z) := by
    intro l z
    have h1 : (l.mapDomain Prod.fst).prod (fun i k ↦ z i ^ k) = l.prod fun x k ↦ z x.1 ^ k :=
      Finsupp.prod_mapDomain_index (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)
    simp only [monomialFun, h1]
    simp only [Finsupp.prod, map_prod, map_pow, mul_pow, Finset.prod_mul_distrib]
  set S : Set (ι × Fin 2 →₀ ℕ) := Function.support fun l ↦ monomialFun l ξ
  have : Countable S := (hsum.of_norm.countable_support).to_subtype
  set f : S → (ι → ℂ) → ℂ := fun l z ↦
    monomialFun l.val ξ * (F z * conj (monomialFun (l.val.mapDomain Prod.fst) z))
  have hFi : Integrable F (polyMeasure ι 2) := hF.integrable one_le_two
  have hm : ∀ κ : ι →₀ ℕ, AEStronglyMeasurable (fun z ↦ conj (monomialFun κ z))
      (polyMeasure ι 2) := fun κ ↦ by
    rw [monomialFun_eq_polyFun]
    exact Complex.continuous_conj.comp_aestronglyMeasurable
      (measurable_polyFun _).aestronglyMeasurable
  have hb : ∀ κ : ι →₀ ℕ, ∀ᵐ z ∂polyMeasure ι 2, ‖conj (monomialFun κ z)‖ ≤ 1 := fun κ ↦ by
    simpa only [RCLike.norm_conj] using ae_norm_monomialFun_le 2 κ
  have hfi : ∀ l, Integrable (f l) (polyMeasure ι 2) := fun l ↦
    (hFi.mul_bdd (hm _) (hb _)).const_mul _
  have hfs : Summable fun l ↦ ∫ z, ‖f l z‖ ∂polyMeasure ι 2 := by
    refine Summable.of_nonneg_of_le (fun l ↦ integral_nonneg fun _ ↦ norm_nonneg _) (fun l ↦ ?_)
      ((hsum.comp_injective Subtype.val_injective).mul_right (∫ z, ‖F z‖ ∂polyMeasure ι 2))
    rw [← integral_const_mul]
    refine integral_mono_ae (hfi l).norm (hFi.norm.const_mul _) ?_
    filter_upwards [hb (l.val.mapDomain Prod.fst)] with z hz
    simp only [f, norm_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (norm_nonneg _) hz) (norm_nonneg _)
  have hK : ∀ᵐ z ∂polyMeasure ι 2, ∑' l, f l z =
      F z * ∏ i ∈ s, (1 - ξ (i, 0) * conj (z i))⁻¹ * (1 - ξ (i, 1) * conj (z i))⁻¹ := by
    filter_upwards [ae_norm_le_one_polyMeasure 2 s] with z hz
    have hu : ∀ x : ι × Fin 2, ‖ξ x * conj (z x.1)‖ < 1 := fun x ↦ by
      by_cases hx : x.1 ∈ s
      · rw [norm_mul, RCLike.norm_conj]
        exact (mul_le_of_le_one_right (norm_nonneg _) (hz _ hx)).trans_lt (hξ x)
      · simp [hs x hx]
    have h := (summable_hasSum_monomialFun T _ hu fun x hx ↦ by rw [h0 x hx, zero_mul]).2
    have hp : ∏ x ∈ T, (1 - ξ x * conj (z x.1))⁻¹ =
        ∏ i ∈ s, (1 - ξ (i, 0) * conj (z i))⁻¹ * (1 - ξ (i, 1) * conj (z i))⁻¹ := by
      rw [hT, Finset.prod_product]
      exact Finset.prod_congr rfl fun i _ ↦ Fin.prod_univ_two _
    rw [← hp, ← h.tsum_eq, ← tsum_mul_left]
    have hf : ∀ l : S, f l z = F z * monomialFun l.val (fun x ↦ ξ x * conj (z x.1)) := fun l ↦ by
      simp only [f, hmono]
      ring
    rw [tsum_congr hf]
    refine tsum_subtype_eq_of_support_subset
      (f := fun l ↦ F z * monomialFun l (fun x ↦ ξ x * conj (z x.1))) fun l hl hl0 ↦ hl ?_
    simp only [hmono, hl0, zero_mul, mul_zero]
  refine Eq.trans ?_ ((integral_tsum_of_summable_integral_norm hfi hfs).trans
    (integral_congr_ae hK))
  rw [← tsum_subtype_eq_of_support_subset (s := S)
    (f := fun l ↦ extendCoeff a l * monomialFun l ξ) fun l hl h0 ↦ hl (by simp [h0])]
  refine tsum_congr fun l ↦ ?_
  simp only [f]
  rw [integral_const_mul, hcoef, extendCoeff, mul_comm]

/-- `D` is the adjoint of `ℰ`: `⟨f, ℰφ⟩ = ⟨D f, φ⟩`. -/
theorem symbolPairing_extendCoeff (ρ : (ι →₀ ℕ) → ℂ) (P : MvPolynomial (ι × Fin 2) ℂ) :
    symbolPairing 1 (extendCoeff ρ) P = symbolPairing 2 ρ (diagonal P) := by
  classical
  have hmaps : ∀ l ∈ P.support, l.mapDomain Prod.fst ∈
      P.support.image (Finsupp.mapDomain Prod.fst) := fun l hl ↦ Finset.mem_image_of_mem _ hl
  have hsub : (diagonal P).support ⊆ P.support.image (Finsupp.mapDomain Prod.fst) := by
    intro κ hκ
    rw [MvPolynomial.mem_support_iff, coeff_diagonal] at hκ
    obtain ⟨l, hl, h⟩ := Finset.exists_ne_zero_of_sum_ne_zero hκ
    exact Finset.mem_image.2 ⟨l, MvPolynomial.mem_support_iff.2 h, mem_fibre.1 hl⟩
  rw [symbolPairing, symbolPairing, ← Finset.sum_fiberwise_of_maps_to hmaps,
    Finset.sum_subset hsub fun κ _ hκ ↦ by
      rw [MvPolynomial.notMem_support_iff.1 hκ, zero_mul, zero_div]]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [coeff_diagonal_eq_sum_filter, Finset.sum_mul, Finset.sum_div]
  refine Finset.sum_congr rfl fun l hl ↦ ?_
  rw [extendCoeff, (Finset.mem_filter.1 hl).2, multiCoeff_one, Complex.ofReal_one, div_one,
    mul_div_assoc]

/-- The singular number `s_0` is the norm. -/
theorem singularNumber_zero (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) :
    singularNumber 0 α ρ = hankelNorm α ρ := by
  refine le_antisymm (iInf₂_le_of_le 0 (by simp) (by simp [hankelNorm])) ?_
  refine le_iInf₂ fun K hK ↦ ?_
  have : K = 0 := by
    have h0 : Module.rank ℂ (LinearMap.range K) = 0 := by simpa [LinearMap.rank] using hK
    rw [rank_zero_iff] at h0
    exact LinearMap.range_eq_bot.1 (Submodule.subsingleton_iff_eq_bot.1 h0)
  simp [this, hankelNorm]

/-- **Lemma 19** (`ι` with one element) and **Theorem 20 (b)**: the forms `H_φ` on `A²(𝔻^ι)` and
`H_{ℰφ}` on `H²(𝔻^{ι × 2})` have the same singular numbers. -/
theorem singularNumber_extendCoeff (n : ℕ) (ρ : (ι →₀ ℕ) → ℂ) :
    singularNumber n 1 (extendCoeff ρ) = singularNumber n 2 ρ := by
  have hrank : ∀ {V W : Type _} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
      (K : V →ₗ[ℂ] V →ₗ[ℂ] ℂ) (D : W →ₗ[ℂ] V), LinearMap.rank K ≤ n →
      LinearMap.rank (K.compl₁₂ D D) ≤ n := by
    intro V W _ _ _ _ K D hK
    have h : K.compl₁₂ D D = (LinearMap.lcomp ℂ ℂ D).comp (K.comp D) := by ext; simp
    rw [h]
    exact (LinearMap.rank_comp_le_right _ _).trans ((LinearMap.rank_comp_le_left _ _).trans hK)
  apply le_antisymm
  · refine le_iInf₂ fun K hK ↦ ?_
    set D : MvPolynomial (ι × Fin 2) ℂ →ₗ[ℂ] MvPolynomial ι ℂ := diagonal.toLinearMap
    refine iInf₂_le_of_le (K.compl₁₂ D D) (hrank K D hK) ?_
    refine iSup₂_le fun f g ↦ iSup₂_le fun hf hg ↦ ?_
    refine le_iSup₂_of_le (diagonal f) (diagonal g) <| le_iSup₂_of_le
      ((polyNorm_diagonal_le f).trans hf) ((polyNorm_diagonal_le g).trans hg) <| le_of_eq ?_
    dsimp only
    rw [symbolPairing_extendCoeff, map_mul]
    rfl
  · refine le_iInf₂ fun K hK ↦ ?_
    refine iInf₂_le_of_le (K.compl₁₂ extendPoly extendPoly) (hrank K extendPoly hK) ?_
    refine iSup₂_le fun f g ↦ iSup₂_le fun hf hg ↦ ?_
    refine le_iSup₂_of_le (extendPoly f) (extendPoly g) <| le_iSup₂_of_le
      ((polyNorm_extendPoly f).trans_le hf) ((polyNorm_extendPoly g).trans_le hg) <| le_of_eq ?_
    dsimp only
    rw [symbolPairing_extendCoeff, map_mul, diagonal_extendPoly, diagonal_extendPoly]
    rfl

/-- **Theorem 20 (b)**: equality of the norms. -/
theorem hankelNorm_extendCoeff (ρ : (ι →₀ ℕ) → ℂ) :
    hankelNorm 1 (extendCoeff ρ) = hankelNorm 2 ρ := by
  rw [← singularNumber_zero, ← singularNumber_zero, singularNumber_extendCoeff]

/-- **Theorem 20 (b)**: equality of the Schatten norms. -/
theorem schattenPow_extendCoeff (p : ℝ) (ρ : (ι →₀ ℕ) → ℂ) :
    schattenPow p 1 (extendCoeff ρ) = schattenPow p 2 ρ := by
  simp only [schattenPow, singularNumber_extendCoeff]

end ContractiveBergman
