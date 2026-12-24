/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Inclusion
public import ContractiveBergman.MultiCoeff
public import ContractiveBergman.Tensor

/-!
# Polynomials in the Bergman spaces of the infinite polydisc

Basic facts on the polynomials `P : MvPolynomial ι ℂ` as functions on the polydisc, for the
spaces of Section 2 of Bayart, Brevig, Haimi, Ortega-Cerdà and Perfekt, *Contractive inequalities
for Bergman spaces and multiplicative Hankel forms*: measurability and finiteness of the norms;
dilations and the inclusions `‖P‖_{β,q} ≤ ‖P‖_{α,p}`, which follow from their one-variable versions
by tensorization (`eLpNorm_dilate_le`); the orthogonality of the monomials, proved with the rotation
invariance of the one-variable measures, which gives the norm (17) of `A²_α`; the bound of the
coefficients by the norm, obtained by comparison with `A²_β`, `β = twoExp α p`; and bounds for sums
of the coefficients `c_α(κ)`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {ι : Type*} {α β p q : ℝ}

/-- The product measure on the polydisc is a probability measure. -/
instance isProbabilityMeasure_polyMeasure (α : ℝ) : IsProbabilityMeasure (polyMeasure ι α) := by
  unfold polyMeasure
  infer_instance

/-- A polynomial as a finite sum of monomials. -/
theorem polyFun_eq_sum (P : MvPolynomial ι ℂ) (z : ι → ℂ) :
    polyFun P z = ∑ κ ∈ P.support, P.coeff κ * monomialFun κ z :=
  MvPolynomial.eval_eq z P

/-- `polyFun` commutes with subtraction. -/
theorem polyFun_sub (P Q : MvPolynomial ι ℂ) : polyFun (P - Q) = polyFun P - polyFun Q := by
  funext z
  simp [polyFun]

/-- `polyFun` of the zero polynomial. -/
@[simp] theorem polyFun_zero : polyFun (0 : MvPolynomial ι ℂ) = 0 := by
  funext z
  simp [polyFun]

/-- Almost every point has its coordinates of a finite set in the closed disc. -/
theorem ae_norm_le_one_polyMeasure (α : ℝ) (s : Finset ι) :
    ∀ᵐ z ∂polyMeasure ι α, ∀ i ∈ s, ‖z i‖ ≤ 1 := by
  rw [eventually_all_finset]
  intro i _
  have h := measurePreserving_eval_infinitePi (fun _ : ι ↦ bergmanMeasure α) i
  exact h.quasiMeasurePreserving.ae (ae_norm_le_one_bergmanMeasure α)

/-- A monomial is bounded by one on the closed polydisc. -/
theorem norm_monomialFun_le_one (κ : ι →₀ ℕ) {z : ι → ℂ} (hz : ∀ i ∈ κ.support, ‖z i‖ ≤ 1) :
    ‖monomialFun κ z‖ ≤ 1 := by
  rw [monomialFun, Finsupp.prod, norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
  rw [norm_pow]
  exact pow_le_one₀ (norm_nonneg _) (hz i hi)

/-- A polynomial is bounded on the closed polydisc by the sum of the moduli of its
coefficients. -/
theorem enorm_polyFun_le_sum (P : MvPolynomial ι ℂ) {z : ι → ℂ} (hz : ∀ i ∈ P.vars, ‖z i‖ ≤ 1) :
    ‖polyFun P z‖ₑ ≤ ∑ κ ∈ P.support, ‖P.coeff κ‖ₑ := by
  rw [polyFun_eq_sum]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun κ hκ ↦ ?_)
  have h1 : ‖monomialFun κ z‖ₑ ≤ 1 := by
    rw [← ofReal_norm, ENNReal.ofReal_le_one]
    refine norm_monomialFun_le_one κ fun i hi ↦ hz i ?_
    exact (MvPolynomial.mem_vars_iff_mem_support i).2 ⟨κ, hκ, hi⟩
  rw [eNorm_mul]
  exact mul_le_of_le_one_right' h1

/-- A polynomial depends only on its variables. -/
theorem polyFun_congr (P : MvPolynomial ι ℂ) {z w : ι → ℂ} (h : ∀ i ∈ P.vars, z i = w i) :
    polyFun P z = polyFun P w :=
  MvPolynomial.eval₂Hom_congr' rfl (fun i hi _ ↦ h i hi) rfl

/-- The norm of a polynomial is at most the sum of the moduli of its coefficients. -/
theorem polyNorm_polyFun_le_sum (α p : ℝ) (P : MvPolynomial ι ℂ) :
    polyNorm α p (polyFun P) ≤ ∑ κ ∈ P.support, ‖P.coeff κ‖ₑ := by
  have h : ∀ᵐ z ∂polyMeasure ι α, ‖polyFun P z‖ₑ ≤ ∑ κ ∈ P.support, ‖P.coeff κ‖ₑ := by
    filter_upwards [ae_norm_le_one_polyMeasure α P.vars] with z hz
    exact enorm_polyFun_le_sum P hz
  refine (eLpNorm_le_of_ae_eNorm_bound (measurable_polyFun P).aestronglyMeasurable h).trans ?_
  simp

/-- The norm of a polynomial is finite. -/
theorem polyNorm_polyFun_ne_top (α p : ℝ) (P : MvPolynomial ι ℂ) :
    polyNorm α p (polyFun P) ≠ ∞ :=
  ne_top_of_le_ne_top (ENNReal.sum_ne_top.2 fun _ _ ↦ eNorm_ne_top)
    (polyNorm_polyFun_le_sum α p P)

/-- A polynomial is in `L²` of the product measure. -/
theorem memLp_polyFun (α : ℝ) (P : MvPolynomial ι ℂ) :
    MemLp (polyFun P) 2 (polyMeasure ι α) := by
  have hb : ∀ᵐ z ∂polyMeasure ι α, ‖polyFun P z‖ ≤ ∑ κ ∈ P.support, ‖P.coeff κ‖ := by
    filter_upwards [ae_norm_le_one_polyMeasure α P.vars] with z hz
    rw [polyFun_eq_sum]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ hκ ↦ ?_)
    rw [norm_mul]
    refine mul_le_of_le_one_right (norm_nonneg _) (norm_monomialFun_le_one κ fun i hi ↦ hz i ?_)
    exact (MvPolynomial.mem_vars_iff_mem_support i).2 ⟨κ, hκ, hi⟩
  exact MemLp.of_bound (measurable_polyFun P).aestronglyMeasurable _ hb

/-- A polynomial as the sum of its monomials over all the exponents. -/
theorem hasSum_coeff_mul_monomialFun (P : MvPolynomial ι ℂ) (z : ι → ℂ) :
    HasSum (fun κ ↦ P.coeff κ * monomialFun κ z) (polyFun P z) := by
  rw [polyFun_eq_sum]
  refine hasSum_sum_of_ne_finset_zero fun κ hκ ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 hκ, zero_mul]

/-- A polynomial in the single variable `z_i`. -/
theorem polyFun_aeval_X (i : ι) (Q : Polynomial ℂ) (z : ι → ℂ) :
    polyFun (Polynomial.aeval (MvPolynomial.X i) Q) z = Q.eval (z i) := by
  rw [polyFun, ← MvPolynomial.coe_aeval_eq_eval, RingHom.coe_coe,
    ← Polynomial.aeval_algHom_apply, MvPolynomial.aeval_X]
  rfl

/-- A product of polynomials in different variables. -/
theorem polyFun_prod_aeval_X (S : Finset ι) (Q : ι → Polynomial ℂ) (z : ι → ℂ) :
    polyFun (∏ i ∈ S, Polynomial.aeval (MvPolynomial.X i) (Q i)) z =
      ∏ i ∈ S, (Q i).eval (z i) := by
  rw [polyFun, map_prod]
  exact Finset.prod_congr rfl fun i _ ↦ polyFun_aeval_X i (Q i) z

/-! ### Dilations -/

/-- The dilation of polynomials, as a linear map. -/
noncomputable def dilateLin (r : ι → ℝ) : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ :=
  (MvPolynomial.aeval fun i ↦ MvPolynomial.C (r i : ℂ) * MvPolynomial.X i).toLinearMap

/-- `dilateLin` is the dilation of the corresponding functions. -/
theorem polyFun_dilateLin (r : ι → ℝ) (P : MvPolynomial ι ℂ) :
    polyFun (dilateLin r P) = dilate r (polyFun P) := by
  funext z
  simp only [polyFun, dilate, dilateLin, AlgHom.toLinearMap_apply]
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add P Q hP hQ => simp [hP, hQ]
  | mul_X P i hP => simp [hP]

/-- The dilation of a monomial. -/
theorem dilateLin_monomial (r : ι → ℝ) (κ : ι →₀ ℕ) (c : ℂ) :
    dilateLin r (MvPolynomial.monomial κ c) =
      MvPolynomial.monomial κ (c * κ.prod fun i k ↦ (r i : ℂ) ^ k) := by
  rw [dilateLin, AlgHom.toLinearMap_apply, MvPolynomial.aeval_monomial,
    MvPolynomial.monomial_eq, map_mul, MvPolynomial.algebraMap_eq, mul_assoc]
  congr 1
  rw [map_finsuppProd, ← Finsupp.prod_mul]
  refine Finsupp.prod_congr fun i _ ↦ ?_
  rw [mul_pow, map_pow]

/-- The coefficients of a dilation. -/
theorem coeff_dilateLin (r : ι → ℝ) (P : MvPolynomial ι ℂ) (κ : ι →₀ ℕ) :
    (dilateLin r P).coeff κ = P.coeff κ * κ.prod fun i k ↦ (r i : ℂ) ^ k := by
  classical
  induction P using MvPolynomial.induction_on' with
  | monomial l c =>
    rw [dilateLin_monomial, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    split_ifs with h
    · rw [h]
    · rw [zero_mul]
  | add P Q hP hQ =>
    rw [map_add, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, AddMonoidAlgebra.coeff_add,
      Finsupp.add_apply, hP, hQ, add_mul]

/-! ### One variable -/

/-- The norm of a polynomial of one variable is its `L^p` norm. -/
theorem bergmanNorm_eval (hα : 1 ≤ α) (hp : 0 < p) (Q : Polynomial ℂ) :
    bergmanNorm α p (fun w ↦ Q.eval w) =
      eLpNorm (fun w ↦ Q.eval w) (ENNReal.ofReal p) (bergmanMeasure α) :=
  bergmanNorm_eq_of_continuousOn hα hp Q.differentiableOn Q.continuous.continuousOn

/-- The norm of a dilation of a polynomial of one variable is its `L^p` norm. -/
theorem bergmanNorm_eval_mul (hα : 1 ≤ α) (hp : 0 < p) (c : ℂ) (Q : Polynomial ℂ) :
    bergmanNorm α p (fun w ↦ Q.eval (c * w)) =
      eLpNorm (fun w ↦ Q.eval (c * w)) (ENNReal.ofReal p) (bergmanMeasure α) := by
  have h := bergmanNorm_eval hα hp (Q.comp (Polynomial.C c * Polynomial.X))
  simpa [Polynomial.eval_comp] using h

/-! ### Contractions on the polynomials -/

/-- Dilations with factors in `[0, 1]` are contractions of `A^p_α(𝔻^ι)`. -/
theorem polyNorm_dilate_le (hα : 1 ≤ α) (hp : 0 < p) {r : ι → ℝ}
    (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) (P : MvPolynomial ι ℂ) :
    polyNorm α p (dilate r (polyFun P)) ≤ polyNorm α p (polyFun P) := by
  have h := eLpNorm_dilate_le (ι := ι) (q := p) hp le_rfl (fun _ ↦ bergmanMeasure α)
    (fun _ ↦ bergmanMeasure α) r (fun _ ↦ 1) ∅ (fun _ _ ↦ rfl) (fun i Q ↦ by
      rw [one_mul, ← bergmanNorm_eval_mul hα hp, ← bergmanNorm_eval hα hp]
      exact bergmanNorm_dilate_le hα hp Q.differentiableOn (hr i)) P
  simpa [polyNorm, polyMeasure] using h

/-- The inclusions of Section 2 on the polydisc. -/
theorem polyNorm_le_polyNorm (hp : 0 < p) (hpq : p ≤ q) (hα : 1 ≤ α) (hβ : 1 ≤ β)
    (h : q / β ≤ p / α) (P : MvPolynomial ι ℂ) :
    polyNorm β q (polyFun P) ≤ polyNorm α p (polyFun P) := by
  have hq : 0 < q := hp.trans_le hpq
  have h' := eLpNorm_dilate_le (ι := ι) (q := q) hp hpq (fun _ ↦ bergmanMeasure β)
    (fun _ ↦ bergmanMeasure α) (fun _ ↦ 1) (fun _ ↦ 1) ∅ (fun _ _ ↦ rfl) (fun _ Q ↦ by
      simp only [Complex.ofReal_one, one_mul]
      rw [← bergmanNorm_eval hβ hq, ← bergmanNorm_eval hα hp]
      exact bergmanNorm_le_bergmanNorm hp hpq hα hβ h Q.differentiableOn) P
  have e : dilate (fun _ ↦ (1 : ℝ)) (polyFun P) = polyFun P := by
    funext z
    simp [dilate]
  simpa [polyNorm, polyMeasure, e] using h'

/-! ### The measures on the disc -/

/-- A point of `[0, 1] × 𝕋` in the parametrization of `bergmanMeasure_eq_map`. -/
theorem ae_mem_Icc_and_norm_le_one :
    ∀ᵐ y ∂(volume.restrict (Icc (0 : ℝ) 1)).prod circleMeasure,
      y.1 ∈ Icc (0 : ℝ) 1 ∧ ‖y.2‖ ≤ 1 := by
  have h1 : ∀ᵐ x ∂volume.restrict (Icc (0 : ℝ) 1), x ∈ Icc (0 : ℝ) 1 :=
    ae_restrict_mem measurableSet_Icc
  have h2 : ∀ᵐ w ∂circleMeasure, ‖w‖ ≤ 1 :=
    ae_norm_eq_one_circleMeasure.mono fun _ h ↦ h.le
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae h1,
    Measure.quasiMeasurePreserving_snd.ae h2] with y hy1 hy2
  exact ⟨hy1, hy2⟩

/-- The points `√(1 - x^t) w` with `x ≥ 0` and `‖w‖ ≤ 1` are in the closed disc. -/
theorem norm_sqrt_one_sub_rpow_mul_le_one {x : ℝ} (hx : 0 ≤ x) (t : ℝ) {w : ℂ} (hw : ‖w‖ ≤ 1) :
    ‖(√(1 - x ^ t) : ℂ) * w‖ ≤ 1 := by
  have h : √(1 - x ^ t) ≤ 1 :=
    Real.sqrt_le_one.2 (sub_le_self _ (Real.rpow_nonneg hx t))
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul h hw (norm_nonneg _) zero_le_one).trans_eq (mul_one _)

/-! ### Orthogonality of the monomials -/

/-- The measure of the circle is invariant under rotations. -/
theorem integral_circleMeasure_rotate (u : Circle) {g : ℂ → ℂ} (hg : Continuous g) :
    ∫ w, g (u * w) ∂circleMeasure = ∫ w, g w ∂circleMeasure := by
  obtain ⟨t, ht⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective u
  rw [AddCircle.homeomorphCircle_apply] at ht
  have hm : Measurable fun θ : UnitAddCircle ↦ (AddCircle.toCircle θ : ℂ) :=
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable
  unfold circleMeasure
  have hg' : Continuous fun w ↦ g (u * w) := hg.comp (continuous_const_mul _)
  rw [integral_map (f := fun w ↦ g (u * w)) hm.aemeasurable hg'.aestronglyMeasurable,
    integral_map (f := g) hm.aemeasurable hg.aestronglyMeasurable,
    ← integral_add_left_eq_self
      (fun θ : UnitAddCircle ↦ g (AddCircle.toCircle θ : ℂ)) t]
  simp [AddCircle.toCircle_add, ht]

/-- The measures `m_α` are invariant under rotations. -/
theorem integral_bergmanMeasure_rotate (hα : 1 ≤ α) (u : Circle) {g : ℂ → ℂ}
    (hg : Continuous g) : ∫ w, g (u * w) ∂bergmanMeasure α = ∫ w, g w ∂bergmanMeasure α := by
  rcases hα.eq_or_lt with rfl | h
  · rw [bergmanMeasure_one]
    exact integral_circleMeasure_rotate u hg
  have : IsProbabilityMeasure (volume.restrict (Icc (0 : ℝ) 1)) := ⟨by simp⟩
  have hm : Measurable fun y : ℝ × ℂ ↦ (√(1 - y.1 ^ (1 / (α - 1))) : ℂ) * y.2 := by fun_prop
  rw [bergmanMeasure_eq_map h,
    integral_map hm.aemeasurable (by exact (hg.comp
      (continuous_const_mul _)).aestronglyMeasurable),
    integral_map hm.aemeasurable hg.aestronglyMeasurable]
  have hb : ∀ v : ℂ → ℂ, Continuous v →
      Integrable (fun y : ℝ × ℂ ↦ v ((√(1 - y.1 ^ (1 / (α - 1))) : ℂ) * y.2))
        ((volume.restrict (Icc (0 : ℝ) 1)).prod circleMeasure) := by
    intro v hv
    obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hv.continuousOn
    refine Integrable.of_bound (hv.measurable.comp hm).aestronglyMeasurable C ?_
    filter_upwards [ae_mem_Icc_and_norm_le_one] with y hy
    exact hC _ (mem_closedBall_zero_iff.2 (norm_sqrt_one_sub_rpow_mul_le_one hy.1.1 _ hy.2))
  rw [integral_prod _ (by exact hb _ (hg.comp (continuous_const_mul (u : ℂ)))),
    integral_prod _ (hb g hg)]
  refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
  have := integral_circleMeasure_rotate u
    (g := fun w ↦ g ((√(1 - x ^ (1 / (α - 1))) : ℂ) * w)) (hg.comp (continuous_const_mul _))
  refine Eq.trans (integral_congr_ae (ae_of_all _ fun w ↦ ?_)) this
  simp only [mul_left_comm]

/-- The moments of `m_α`. -/
theorem integral_pow_mul_conj_pow (hα : 1 ≤ α) (j k : ℕ) :
    ∫ w, w ^ j * conj w ^ k ∂bergmanMeasure α =
      if j = k then ((binomCoeff α j)⁻¹ : ℂ) else 0 := by
  split_ifs with h
  · subst h
    have hc : 0 < binomCoeff α j := binomCoeff_pos (one_pos.trans_le hα) j
    have h2 : bergmanNorm α 2 (fun w ↦ w ^ j) ^ 2 =
        ∑' i, ‖(if i = j then 1 else 0 : ℂ)‖ₑ ^ 2 / ENNReal.ofReal (binomCoeff α i) := by
      refine bergmanNorm_two_sq hα fun w _ ↦ ?_
      convert hasSum_ite_eq j (w ^ j) using 2 with i
      split_ifs with hi
      · rw [hi, one_mul]
      · rw [zero_mul]
    rw [tsum_eq_single j fun i hi ↦ by simp [hi]] at h2
    have h3 := bergmanNorm_eval (p := 2) hα two_pos (Polynomial.X ^ j)
    simp only [Polynomial.eval_pow, Polynomial.eval_X] at h3
    rw [h3, ENNReal.ofReal_ofNat] at h2
    have hmem : MemLp (fun w : ℂ ↦ w ^ j) 2 (bergmanMeasure α) := by
      refine MemLp.of_bound (by fun_prop) 1 ?_
      filter_upwards [ae_norm_le_one_bergmanMeasure α] with w hw
      rw [norm_pow]
      exact pow_le_one₀ (norm_nonneg _) hw
    have h4 := hmem.eLpNorm_eq_integral_rpow_norm two_ne_zero ENNReal.ofNat_ne_top
    rw [h4, ENNReal.toReal_ofNat] at h2
    have h5 : 0 ≤ ∫ w : ℂ, ‖w ^ j‖ ^ (2 : ℝ) ∂bergmanMeasure α :=
      integral_nonneg fun _ ↦ by positivity
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul h5] at h2
    norm_num at h2
    rw [← ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg fun _ ↦ by positivity) (inv_nonneg.2 hc.le)] at h2
    have h6 : ∀ w : ℂ, w ^ j * conj w ^ j = (((‖w‖ ^ j) ^ 2 : ℝ) : ℂ) := by
      intro w
      rw [← mul_pow, Complex.mul_conj']
      push_cast
      ring
    simp_rw [h6]
    rw [integral_complex_ofReal, h2, Complex.ofReal_inv]
  · have hjk : ((j : ℝ) - k) ≠ 0 := sub_ne_zero.2 (by exact_mod_cast h)
    set u : Circle := Circle.exp (Real.pi / (j - k)) with hu
    have h1 := integral_bergmanMeasure_rotate hα u
      (g := fun w ↦ w ^ j * conj w ^ k) (by fun_prop)
    have h2 : (u : ℂ) ^ j * conj (u : ℂ) ^ k = -1 := by
      rw [hu, Circle.coe_exp, ← Complex.exp_conj, ← Complex.exp_natCast_mul,
        ← Complex.exp_natCast_mul,
        ← Complex.exp_add, ← Complex.exp_pi_mul_I]
      congr 1
      rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
      have h3 : ((j : ℂ) - k) ≠ 0 := by exact_mod_cast hjk
      push_cast
      field_simp
      ring
    have h4 : ∀ w : ℂ, (u * w) ^ j * conj (u * w) ^ k = -(w ^ j * conj w ^ k) := by
      intro w
      rw [map_mul, mul_pow, mul_pow]
      linear_combination (w ^ j * conj w ^ k) * h2
    simp_rw [h4, integral_neg] at h1
    linear_combination (-1 / 2 : ℂ) * h1

/-- The monomials are orthogonal, with `‖z^κ‖² = 1 / c_α(κ)`. -/
theorem integral_monomialFun_mul_conj [DecidableEq ι] (hα : 1 ≤ α) (κ l : ι →₀ ℕ) :
    ∫ z, monomialFun κ z * conj (monomialFun l z) ∂polyMeasure ι α =
      if κ = l then ((multiCoeff α κ)⁻¹ : ℂ) else 0 := by
  set s : Finset ι := κ.support ∪ l.support with hs
  have hprod : ∀ (m : ι →₀ ℕ), m.support ⊆ s → ∀ z : ι → ℂ,
      monomialFun m z = ∏ i : s, z i ^ m i := by
    intro m hm z
    rw [monomialFun, Finsupp.prod_of_support_subset m hm _ fun _ _ ↦ pow_zero _]
    exact (Finset.prod_coe_sort s fun i ↦ z i ^ m i).symm
  set g : (s → ℂ) → ℂ := fun y ↦ ∏ i : s, y i ^ κ i * conj (y i) ^ l i with hg
  have h1 : ∀ z : ι → ℂ, monomialFun κ z * conj (monomialFun l z) = g (s.restrict z) := by
    intro z
    rw [hprod κ Finset.subset_union_left, hprod l Finset.subset_union_right, map_prod,
      ← Finset.prod_mul_distrib]
    simp [hg]
  simp_rw [h1]
  have hgm : Continuous g := by fun_prop
  rw [← integral_map (Finset.measurable_restrict s).aemeasurable hgm.aestronglyMeasurable,
    polyMeasure, Measure.infinitePi_map_restrict, hg,
    integral_fintype_prod_eq_prod (𝕜 := ℂ)
      (f := fun (i : s) (w : ℂ) ↦ w ^ κ i * conj w ^ l i)]
  simp_rw [integral_pow_mul_conj_pow hα]
  split_ifs with h
  · subst h
    simp only [ite_true]
    rw [multiCoeff, Finsupp.prod_of_support_subset κ (g := fun _ k ↦ binomCoeff α k)
      (Finset.subset_union_left : κ.support ⊆ s) (by simp [binomCoeff]),
      ← Finset.prod_coe_sort s, Complex.ofReal_prod, Finset.prod_inv_distrib]
  · obtain ⟨i, hi⟩ := DFunLike.ne_iff.1 h
    have his : i ∈ s := by
      rw [hs, Finset.mem_union, Finsupp.mem_support_iff, Finsupp.mem_support_iff]
      omega
    exact Finset.prod_eq_zero (Finset.mem_univ (⟨i, his⟩ : s)) (ite_eq_right hi)

/-- The square of the `L²` norm as an integral. -/
private theorem eLpNorm_two_sq_eq_lintegral {X : Type*} {m : MeasurableSpace X} {μ : Measure X}
    {f : X → ℂ} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f (ENNReal.ofReal 2) μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  rw [ENNReal.ofReal_ofNat]
  have h := eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (p := 2) (f := f) two_ne_zero hf
  norm_num at h
  exact h

/-- The norm (17) of a polynomial. -/
theorem polyNorm_two_sq_polyFun (hα : 1 ≤ α) (P : MvPolynomial ι ℂ) :
    polyNorm α 2 (polyFun P) ^ 2 =
      ∑ κ ∈ P.support, ‖P.coeff κ‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff α κ) := by
  classical
  have hα0 : 0 < α := one_pos.trans_le hα
  have hm : ∀ κ : ι →₀ ℕ, Measurable (monomialFun κ) := fun κ ↦ by
    unfold monomialFun Finsupp.prod
    fun_prop
  have hint : ∀ κ l : ι →₀ ℕ,
      Integrable (fun z ↦ monomialFun κ z * conj (monomialFun l z)) (polyMeasure ι α) := by
    intro κ l
    refine Integrable.of_bound ((hm κ).mul
      (Complex.continuous_conj.measurable.comp (hm l))).aestronglyMeasurable 1 ?_
    filter_upwards [ae_norm_le_one_polyMeasure α (κ.support ∪ l.support)] with z hz
    rw [norm_mul, Complex.norm_conj]
    have h1 := norm_monomialFun_le_one κ fun i hi ↦ hz i (Finset.mem_union_left _ hi)
    have h2 := norm_monomialFun_le_one l fun i hi ↦ hz i (Finset.mem_union_right _ hi)
    nlinarith [norm_nonneg (monomialFun κ z), norm_nonneg (monomialFun l z)]
  have key : ∫ z, polyFun P z * conj (polyFun P z) ∂polyMeasure ι α =
      ∑ κ ∈ P.support, P.coeff κ * conj (P.coeff κ) * ((multiCoeff α κ)⁻¹ : ℂ) := by
    have h1 : ∀ z, polyFun P z * conj (polyFun P z) =
        ∑ κ ∈ P.support, ∑ l ∈ P.support, P.coeff κ * conj (P.coeff l) *
          (monomialFun κ z * conj (monomialFun l z)) := by
      intro z
      rw [polyFun_eq_sum, map_sum, Finset.sum_mul_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      rw [map_mul]
      ring
    simp_rw [h1]
    rw [integral_finsetSum _ fun κ _ ↦ integrable_finsetSum _ fun l _ ↦ (hint κ l).const_mul _]
    refine Finset.sum_congr rfl fun κ hκ ↦ ?_
    rw [integral_finsetSum _ fun l _ ↦ (hint κ l).const_mul _]
    simp_rw [integral_const_mul, integral_monomialFun_mul_conj hα, mul_ite, mul_zero]
    rw [Finset.sum_ite_eq, ite_eq_left hκ]
  have hreal : ∫ z, ‖polyFun P z‖ ^ 2 ∂polyMeasure ι α =
      ∑ κ ∈ P.support, ‖P.coeff κ‖ ^ 2 / multiCoeff α κ := by
    apply Complex.ofReal_injective
    rw [← integral_complex_ofReal]
    simp_rw [Complex.mul_conj'] at key
    push_cast
    simpa only [div_eq_mul_inv] using key
  have hsq : Integrable (fun z ↦ ‖polyFun P z‖ ^ 2) (polyMeasure ι α) :=
    (memLp_polyFun α P).integrable_norm_pow two_ne_zero
  rw [polyNorm, eLpNorm_two_sq_eq_lintegral (measurable_polyFun P).aestronglyMeasurable]
  have h2 : ∀ z, ‖polyFun P z‖ₑ ^ 2 = ENNReal.ofReal (‖polyFun P z‖ ^ 2) := by
    intro z
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  simp_rw [h2]
  rw [← ofReal_integral_eq_lintegral_ofReal hsq (ae_of_all _ fun _ ↦ sq_nonneg _), hreal,
    ENNReal.ofReal_sum_of_nonneg fun κ _ ↦
      div_nonneg (sq_nonneg _) (multiCoeff_pos hα0 κ).le]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [ENNReal.ofReal_div_of_pos (multiCoeff_pos hα0 κ), ENNReal.ofReal_pow (norm_nonneg _),
    ofReal_norm]

/-- The norm (17) of a polynomial, as the image of a real sum. -/
theorem polyNorm_two_sq_polyFun_ofReal (hα : 1 ≤ α) (P : MvPolynomial ι ℂ) :
    polyNorm α 2 (polyFun P) ^ 2 =
      ENNReal.ofReal (∑ κ ∈ P.support, ‖P.coeff κ‖ ^ 2 / multiCoeff α κ) := by
  have hc : ∀ κ : ι →₀ ℕ, 0 < multiCoeff α κ := multiCoeff_pos (one_pos.trans_le hα)
  rw [polyNorm_two_sq_polyFun hα,
    ENNReal.ofReal_sum_of_nonneg fun κ _ ↦ div_nonneg (sq_nonneg _) (hc κ).le]
  refine Finset.sum_congr rfl fun κ _ ↦ ?_
  rw [ENNReal.ofReal_div_of_pos (hc κ), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-! ### The coefficients -/

/-- The exponent `β` with `‖P‖_{β,2} ≤ ‖P‖_{α,p}`. -/
noncomputable def twoExp (α p : ℝ) : ℝ := max α (2 * α / p)

/-- The exponent `twoExp α p` is at least one. -/
theorem one_le_twoExp (hα : 1 ≤ α) : 1 ≤ twoExp α p := hα.trans (le_max_left _ _)

/-- `‖P‖_{β,2} ≤ ‖P‖_{α,p}` for `β = twoExp α p`. -/
theorem polyNorm_twoExp_le (hα : 1 ≤ α) (hp : 0 < p) (P : MvPolynomial ι ℂ) :
    polyNorm (twoExp α p) 2 (polyFun P) ≤ polyNorm α p (polyFun P) := by
  have : 0 < α := one_pos.trans_le hα
  rcases le_total p 2 with h | h
  · have e : twoExp α p = 2 * α / p := by
      refine max_eq_right ?_
      rw [le_div_iff₀ hp]
      nlinarith
    refine polyNorm_le_polyNorm hp h hα (one_le_twoExp hα) (le_of_eq ?_) P
    rw [e]
    field_simp
  · have e : twoExp α p = α := by
      refine max_eq_left ?_
      rw [div_le_iff₀ hp]
      nlinarith
    rw [e]
    exact eLpNorm_le_eLpNorm_of_exponent_le (ENNReal.ofReal_le_ofReal h)

/-- The sum (17) over a finite set of indices is bounded by the norm. -/
theorem sum_coeff_div_le (hα : 1 ≤ α) (hp : 0 < p) (A : Finset (ι →₀ ℕ)) (P : MvPolynomial ι ℂ) :
    ∑ κ ∈ A, ‖P.coeff κ‖ₑ ^ 2 / ENNReal.ofReal (multiCoeff (twoExp α p) κ) ≤
      polyNorm α p (polyFun P) ^ 2 := by
  refine le_trans ?_ (pow_le_pow_left (polyNorm_twoExp_le hα hp P) 2)
  rw [polyNorm_two_sq_polyFun (one_le_twoExp hα)]
  refine Finset.sum_le_sum_of_ne_zero fun κ _ h ↦ ?_
  rw [MvPolynomial.mem_support_iff]
  intro h0
  simp [h0] at h

/-- A coefficient is bounded by the norm. -/
theorem enorm_coeff_le_sqrt (hα : 1 ≤ α) (hp : 0 < p) (κ : ι →₀ ℕ) (P : MvPolynomial ι ℂ) :
    ‖P.coeff κ‖ₑ ≤ ENNReal.ofReal (√(multiCoeff (twoExp α p) κ)) * polyNorm α p (polyFun P) := by
  have hc : 0 < multiCoeff (twoExp α p) κ :=
    multiCoeff_pos (one_pos.trans_le (one_le_twoExp hα)) κ
  have h := sum_coeff_div_le hα hp {κ} P
  rw [Finset.sum_singleton, ENNReal.div_le_iff (by simpa using hc) ENNReal.ofReal_ne_top] at h
  refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 (h.trans_eq ?_)
  rw [mul_pow, ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hc.le, mul_comm]

/-! ### Sums of the coefficients `c_α(κ)` -/

/-- `c_α(κ) ≥ 1` for `α ≥ 1`. -/
theorem one_le_multiCoeff (hα : 1 ≤ α) (κ : ι →₀ ℕ) : 1 ≤ multiCoeff α κ :=
  Finset.one_le_prod₀ fun _ _ ↦ one_le_binomCoeff hα _

/-- The partial sums of `∑ c_α(j) x^j` are bounded by `(1 - x)^{-α}`. -/
theorem sum_binomCoeff_mul_le (hα : 0 < α) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) (N : ℕ) :
    ∑ j ∈ Finset.range N, binomCoeff α j * x ^ j ≤ (1 - x) ^ (-α) := by
  have h := hasSum_binomCoeff α (w := (x : ℂ)) (by rwa [Complex.norm_real, Real.norm_of_nonneg hx0])
  have h1 : (1 - (x : ℂ)) ^ (-α : ℂ) = (((1 - x) ^ (-α) : ℝ) : ℂ) := by
    rw [Complex.ofReal_cpow (by linarith)]
    push_cast
    rfl
  rw [h1] at h
  have h2 : HasSum (fun j ↦ binomCoeff α j * x ^ j) ((1 - x) ^ (-α)) := by
    rw [← Complex.hasSum_ofReal]
    simpa using h
  exact sum_le_hasSum _ (fun j _ ↦ mul_nonneg (binomCoeff_pos hα j).le (pow_nonneg hx0 _)) h2

/-- Finite sums of `c_α(κ) x^κ` over indices supported in `S`. -/
theorem sum_multiCoeff_mul_le (hα : 0 < α) {x : ι → ℝ} (hx0 : ∀ i, 0 ≤ x i) (hx1 : ∀ i, x i < 1)
    (S : Finset ι) (A : Finset (ι →₀ ℕ)) (hA : ∀ κ ∈ A, κ.support ⊆ S) :
    ∑ κ ∈ A, multiCoeff α κ * (κ.prod fun i k ↦ x i ^ k) ≤ ∏ i ∈ S, (1 - x i) ^ (-α) := by
  classical
  set N := A.sup (fun κ ↦ S.sup κ) + 1 with hN
  set f : ι → ℕ → ℝ := fun i j ↦ binomCoeff α j * x i ^ j
  have hf0 : ∀ i j, 0 ≤ f i j := fun i j ↦
    mul_nonneg (binomCoeff_pos hα j).le (pow_nonneg (hx0 i) _)
  have h1 : ∀ κ ∈ A, multiCoeff α κ * (κ.prod fun i k ↦ x i ^ k) = ∏ i ∈ S, f i (κ i) := by
    intro κ hκ
    rw [multiCoeff, Finsupp.prod_of_support_subset κ (hA κ hκ) _ (by simp [binomCoeff]),
      Finsupp.prod_of_support_subset κ (hA κ hκ) _ (by simp), ← Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl h1]
  set e : (ι →₀ ℕ) → (∀ i ∈ S, ℕ) := fun κ i _ ↦ κ i
  have hinj : Set.InjOn e A := by
    intro κ hκ l hl h
    ext i
    by_cases hi : i ∈ S
    · exact congrFun (congrFun h i) hi
    · rw [Finsupp.notMem_support_iff.1 fun h' ↦ hi (hA κ hκ h'),
        Finsupp.notMem_support_iff.1 fun h' ↦ hi (hA l hl h')]
  have h2 : ∑ κ ∈ A, ∏ i ∈ S, f i (κ i) =
      ∑ g ∈ A.image e, ∏ i ∈ S.attach, f i.val (g i.val i.property) := by
    rw [Finset.sum_image hinj]
    exact Finset.sum_congr rfl fun κ _ ↦ (Finset.prod_attach S fun i ↦ f i (κ i)).symm
  have h3 : A.image e ⊆ S.pi fun _ ↦ Finset.range N := by
    intro g hg
    obtain ⟨κ, hκ, rfl⟩ := Finset.mem_image.1 hg
    rw [Finset.mem_pi]
    intro i hi
    rw [Finset.mem_range, hN, Nat.lt_succ_iff]
    exact (Finset.le_sup (f := κ) hi).trans (Finset.le_sup (f := fun κ : ι →₀ ℕ ↦ S.sup κ) hκ)
  rw [h2]
  refine (Finset.sum_le_sum_of_subset_of_nonneg h3 fun g _ _ ↦
    Finset.prod_nonneg fun i _ ↦ hf0 _ _).trans ?_
  rw [← Finset.prod_sum]
  exact Finset.prod_le_prod₀ (fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hf0 _ _)
    fun i _ ↦ sum_binomCoeff_mul_le hα (hx0 i) (hx1 i) N

/-! ### The pairing with a symbol -/

/-- The pairing as a sum over any set containing the support. -/
theorem symbolPairing_eq_sum (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) {P : MvPolynomial ι ℂ}
    {s : Finset (ι →₀ ℕ)} (h : P.support ⊆ s) :
    symbolPairing α ρ P = ∑ κ ∈ s, P.coeff κ * ρ κ / multiCoeff α κ := by
  refine Finset.sum_subset h fun x _ hx ↦ ?_
  rw [MvPolynomial.notMem_support_iff.1 hx, zero_mul, zero_div]

/-- `P ↦ ⟨P, φ⟩` as a linear map. -/
noncomputable def symbolPairingₗ (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) : MvPolynomial ι ℂ →ₗ[ℂ] ℂ where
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

end ContractiveBergman
