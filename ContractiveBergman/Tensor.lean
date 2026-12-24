/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.OneVar
public import TauCeti.MeasureTheory.Integral.MinkowskiIntegral

/-!
# Tensorization

Dilation inequalities `‖f(r_i ·)‖_{L^q(μ_i)} ≤ K_i ‖f‖_{L^p(ν_i)}`, `p ≤ q`, for polynomials of
one variable give the inequality for polynomials of several variables, for the product measures and
the product of the constants (`eLpNorm_dilate_le`). This is the argument of Section 3 of Bayart,
Brevig, Haimi, Ortega-Cerdà and Perfekt, Trans. Amer. Math. Soc. 371 (2019): induction on the
number of variables, with Minkowski's integral inequality. See `blueprint/M05_Tensor.md`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {ι : Type*}

/-- Polynomials are measurable for the product σ-algebra. -/
theorem measurable_polyFun (P : MvPolynomial ι ℂ) : Measurable (polyFun P) := by
  have h : polyFun P = fun z ↦ ∑ κ ∈ P.support, P.coeff κ * ∏ i ∈ κ.support, z i ^ κ i := by
    funext z
    exact MvPolynomial.eval_eq z P
  rw [h]
  fun_prop

/-- The first variable of a product of `n + 1` probability measures is split off. -/
private lemma lintegral_pi_eq_lintegral_prod_cons {n : ℕ} (m : Fin (n + 1) → Measure ℂ)
    [∀ i, IsProbabilityMeasure (m i)] {G : (Fin (n + 1) → ℂ) → ℝ≥0∞} (hG : Measurable G) :
    ∫⁻ z, G z ∂Measure.pi m =
      ∫⁻ w, G (Fin.cons w.1 w.2) ∂(m 0).prod (Measure.pi fun j : Fin n ↦ m j.succ) := by
  have he := (measurePreserving_piFinSuccAbove m 0).symm
  simp only [Fin.succAbove_zero] at he
  rw [← he.lintegral_comp hG]
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv_apply,
    Fin.insertNth_zero']

private lemma continuous_finCons (n : ℕ) :
    Continuous fun w : ℂ × (Fin n → ℂ) ↦ (Fin.cons w.1 w.2 : Fin (n + 1) → ℂ) := by
  refine continuous_pi fun i ↦ Fin.cases ?_ (fun k ↦ ?_) i
  · simpa only [Fin.cons_zero] using continuous_fst
  · simp only [Fin.cons_succ]
    exact (continuous_apply k).comp continuous_snd

/-- The induction hypothesis applied to `y ↦ P(a, y)`, for a fixed value `a` of the first
variable. -/
private lemma lintegral_dilate_fiber_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {n : ℕ}
    (μ ν : Fin n → Measure ℂ) (r : Fin n → ℝ) (K : ℝ≥0∞)
    (ih : ∀ Q : MvPolynomial (Fin n) ℂ,
      eLpNorm (dilate r (polyFun Q)) (ENNReal.ofReal q) (Measure.pi μ) ≤
        K * eLpNorm (polyFun Q) (ENNReal.ofReal p) (Measure.pi ν))
    (P : MvPolynomial (Fin (n + 1)) ℂ) (a : ℂ) :
    ∫⁻ y, ‖polyFun P (Fin.cons a fun j ↦ (r j : ℂ) * y j)‖ₑ ^ q ∂Measure.pi μ ≤
      K ^ q * (∫⁻ y, ‖polyFun P (Fin.cons a y)‖ₑ ^ p ∂Measure.pi ν) ^ (q / p) := by
  set Q : MvPolynomial (Fin n) ℂ :=
    (MvPolynomial.finSuccEquiv ℂ n P).eval (MvPolynomial.C a) with hQ
  have hQe : ∀ y, polyFun Q y = polyFun P (Fin.cons a y) := fun y ↦ by
    rw [polyFun, polyFun, MvPolynomial.eval_eq_eval_mv_eval', Polynomial.eval_map, hQ,
      ← Polynomial.eval₂_at_apply, MvPolynomial.eval_C]
  have hdm : Measurable (dilate r (polyFun Q)) :=
    (measurable_polyFun Q).comp (Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_mul _)
  have := ih Q
  rw [eLpNorm_ofReal_eq_lintegral hq hdm.aestronglyMeasurable,
    eLpNorm_ofReal_eq_lintegral hp (measurable_polyFun Q).aestronglyMeasurable] at this
  have := ENNReal.rpow_le_rpow this hq.le
  rw [← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    ENNReal.mul_rpow_of_nonneg _ _ hq.le, ← ENNReal.rpow_mul (∫⁻ _, _ ∂_),
    show 1 / p * q = q / p by ring] at this
  simpa only [dilate, hQe] using this

/-- The one-variable hypothesis applied to `x ↦ P(x, y)`, for fixed `y`. -/
private lemma rpow_lintegral_dilate_first_le {p q : ℝ} (hp : 0 < p) (hq : 0 < q) {n : ℕ}
    (μ ν : Measure ℂ) (r : ℝ) (K : ℝ≥0∞)
    (h : ∀ R : Polynomial ℂ,
      eLpNorm (fun z ↦ R.eval ((r : ℂ) * z)) (ENNReal.ofReal q) μ ≤
        K * eLpNorm R.eval (ENNReal.ofReal p) ν)
    (P : MvPolynomial (Fin (n + 1)) ℂ) (y : Fin n → ℂ) :
    (∫⁻ x, (‖polyFun P (Fin.cons ((r : ℂ) * x) y)‖ₑ ^ p) ^ (q / p) ∂μ) ^ (1 / (q / p)) ≤
      K ^ p * ∫⁻ x, ‖polyFun P (Fin.cons x y)‖ₑ ^ p ∂ν := by
  set R : Polynomial ℂ := (MvPolynomial.finSuccEquiv ℂ n P).map (MvPolynomial.eval y)
  have hRe : ∀ x, R.eval x = polyFun P (Fin.cons x y) := fun x ↦
    (MvPolynomial.eval_eq_eval_mv_eval' y x P).symm
  have h0 := h R
  rw [eLpNorm_ofReal_eq_lintegral hq (g := fun z ↦ R.eval ((r : ℂ) * z))
      (R.continuous.comp (continuous_const_mul _)).aestronglyMeasurable,
    eLpNorm_ofReal_eq_lintegral hp R.continuous.aestronglyMeasurable] at h0
  have := ENNReal.rpow_le_rpow h0 hp.le
  rw [ENNReal.mul_rpow_of_nonneg _ _ hp.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
    one_div_mul_cancel hp.ne', ENNReal.rpow_one,
    show 1 / q * p = 1 / (q / p) by rw [one_div_div]; ring] at this
  simp only [hRe] at this
  simpa only [← ENNReal.rpow_mul, mul_div_cancel₀ q hp.ne'] using this

/-- The inequality of `eLpNorm_dilate_le` for `n` variables, by induction on `n`. -/
private lemma eLpNorm_dilate_le_fin {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (n : ℕ)
    (μ ν : Fin n → Measure ℂ) [∀ i, IsProbabilityMeasure (μ i)]
    [∀ i, IsProbabilityMeasure (ν i)] (r : Fin n → ℝ) (K : Fin n → ℝ≥0∞)
    (h : ∀ (i : Fin n) (P : Polynomial ℂ),
      eLpNorm (fun z ↦ P.eval ((r i : ℂ) * z)) (ENNReal.ofReal q) (μ i) ≤
        K i * eLpNorm P.eval (ENNReal.ofReal p) (ν i))
    (P : MvPolynomial (Fin n) ℂ) :
    eLpNorm (dilate r (polyFun P)) (ENNReal.ofReal q) (Measure.pi μ) ≤
      (∏ i, K i) * eLpNorm (polyFun P) (ENNReal.ofReal p) (Measure.pi ν) := by
  have hq : 0 < q := hp.trans_le hpq
  induction n with
  | zero =>
    have h0 : ∀ z : Fin 0 → ℂ, polyFun P z = polyFun P 0 := fun z ↦
      congrArg _ (Subsingleton.elim _ _)
    have h1 : dilate r (polyFun P) = fun _ ↦ polyFun P 0 := funext fun z ↦ h0 _
    have h2 : polyFun P = fun _ ↦ polyFun P 0 := funext h0
    rw [h1, h2, eLpNorm_const _ (ENNReal.ofReal_pos.2 hq).ne' (IsProbabilityMeasure.ne_zero _),
      eLpNorm_const _ (ENNReal.ofReal_pos.2 hp).ne' (IsProbabilityMeasure.ne_zero _)]
    simp
  | succ n ih =>
    have hdm : Measurable (dilate r (polyFun P)) :=
      (measurable_polyFun P).comp (Measurable.of_eval fun i ↦ (measurable_pi_apply i).const_mul _)
    rw [eLpNorm_ofReal_eq_lintegral hq hdm.aestronglyMeasurable,
      eLpNorm_ofReal_eq_lintegral hp (measurable_polyFun P).aestronglyMeasurable]
    set μ' : Fin n → Measure ℂ := fun j ↦ μ j.succ
    set ν' : Fin n → Measure ℂ := fun j ↦ ν j.succ
    set r' : Fin n → ℝ := fun j ↦ r j.succ with hr'
    set K' := ∏ j : Fin n, K j.succ
    have hcons := continuous_finCons n
    have hev : Continuous fun w : ℂ × (Fin n → ℂ) ↦ polyFun P (Fin.cons w.1 w.2) :=
      (MvPolynomial.continuous_eval P).comp hcons
    have hdil : ∀ (x : ℂ) (y : Fin n → ℂ), dilate r (polyFun P) (Fin.cons x y) =
        polyFun P (Fin.cons ((r 0 : ℂ) * x) fun j ↦ (r' j : ℂ) * y j) := fun x y ↦ by
      refine congrArg (polyFun P) (funext fun i ↦ ?_)
      refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [hr']
    set g : ℂ → (Fin n → ℂ) → ℝ≥0∞ := fun x y ↦
      ‖polyFun P (Fin.cons ((r 0 : ℂ) * x) y)‖ₑ ^ p
    have hgm : Measurable (Function.uncurry g) :=
      (hev.comp ((continuous_const.mul continuous_fst).prodMk
        continuous_snd)).measurable.eNorm.pow_const p
    set t := q / p with ht
    have ht1 : 1 ≤ t := (one_le_div hp).2 hpq
    have htp : 1 / t * (1 / p) = 1 / q := by
      rw [ht]
      field_simp
    -- the induction hypothesis in the variables `y`
    have hL : ∫⁻ z, ‖dilate r (polyFun P) z‖ₑ ^ q ∂Measure.pi μ ≤
        K' ^ q * ∫⁻ x, (∫⁻ y, g x y ∂Measure.pi ν') ^ t ∂μ 0 := by
      have hm : Measurable fun z ↦ ‖dilate r (polyFun P) z‖ₑ ^ q := hdm.eNorm.pow_const q
      rw [lintegral_pi_eq_lintegral_prod_cons μ hm, lintegral_prod, ← lintegral_const_mul]
      · refine lintegral_mono fun x ↦ ?_
        simp only [hdil]
        exact lintegral_dilate_fiber_le hp hq μ' ν' r' K'
          (ih μ' ν' r' (fun j ↦ K j.succ) fun j ↦ h j.succ) P _
      · exact (hgm.lintegral_prod_right').pow_const t
      · exact (hm.comp hcons.measurable).aemeasurable
    have hR : ∫⁻ y, ∫⁻ x, ‖polyFun P (Fin.cons x y)‖ₑ ^ p ∂ν 0 ∂Measure.pi ν' =
        ∫⁻ z, ‖polyFun P z‖ₑ ^ p ∂Measure.pi ν := by
      have hm : Measurable fun z ↦ ‖polyFun P z‖ₑ ^ p :=
        (measurable_polyFun P).eNorm.pow_const p
      rw [lintegral_pi_eq_lintegral_prod_cons ν hm, lintegral_prod_symm]
      exact (hm.comp hcons.measurable).aemeasurable
    -- Minkowski's inequality and the one-variable hypothesis in the variable `x`
    have hM : (∫⁻ x, (∫⁻ y, g x y ∂Measure.pi ν') ^ t ∂μ 0) ^ (1 / t) ≤
        K 0 ^ p * ∫⁻ z, ‖polyFun P z‖ₑ ^ p ∂Measure.pi ν := by
      refine (TauCeti.lintegral_Lp_lintegral_le hgm.aemeasurable ht1).trans ?_
      rw [← hR, ← lintegral_const_mul]
      · exact lintegral_mono fun y ↦
          rpow_lintegral_dilate_first_le hp hq (μ 0) (ν 0) (r 0) (K 0) (h 0) P y
      · exact (((measurable_polyFun P).comp hcons.measurable).eNorm.pow_const p)
          |>.lintegral_prod_left'
    calc (∫⁻ z, ‖dilate r (polyFun P) z‖ₑ ^ q ∂Measure.pi μ) ^ (1 / q)
        ≤ (K' ^ q * ∫⁻ x, (∫⁻ y, g x y ∂Measure.pi ν') ^ t ∂μ 0) ^ (1 / q) :=
          ENNReal.rpow_le_rpow hL (by positivity)
      _ = K' * ((∫⁻ x, (∫⁻ y, g x y ∂Measure.pi ν') ^ t ∂μ 0) ^ (1 / t)) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / q),
            ← ENNReal.rpow_mul K', mul_one_div_cancel hq.ne', ENNReal.rpow_one,
            ← ENNReal.rpow_mul (∫⁻ _, _ ∂_), htp]
      _ ≤ K' * (K 0 ^ p * ∫⁻ z, ‖polyFun P z‖ₑ ^ p ∂Measure.pi ν) ^ (1 / p) := by
          gcongr
      _ = (∏ i, K i) * (∫⁻ z, ‖polyFun P z‖ₑ ^ p ∂Measure.pi ν) ^ (1 / p) := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity : (0 : ℝ) ≤ 1 / p),
            ← ENNReal.rpow_mul, mul_one_div_cancel hp.ne', ENNReal.rpow_one, Fin.prod_univ_succ,
            ← mul_assoc, mul_comm K']

/-- The variables in the range of an injective `f` have the product law. -/
private lemma map_comp_infinitePi {n : ℕ} {f : Fin n → ι} (hf : Function.Injective f)
    (μ : ι → Measure ℂ) [∀ i, IsProbabilityMeasure (μ i)] :
    (Measure.infinitePi μ).map (fun z ↦ z ∘ f) = Measure.pi fun j ↦ μ (f j) := by
  have hm : Measurable fun z : ι → ℂ ↦ z ∘ f :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (f j)
  refine (Measure.pi_eq fun t ht ↦ ?_).symm
  have hpre : (fun z : ι → ℂ ↦ z ∘ f) ⁻¹' univ.pi t =
      Set.pi (Finset.univ.map ⟨f, hf⟩) (Function.extend f t fun _ ↦ univ) := by
    ext z
    simp [Set.mem_pi, hf.extend_apply]
  rw [Measure.map_apply hm (MeasurableSet.univ_pi ht), hpre, Measure.infinitePi_pi,
    Finset.prod_map]
  · simp [hf.extend_apply]
  · intro i hi
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.1 hi
    simpa [hf.extend_apply] using ht j

/-- **Tensorization** by Minkowski's inequality: inequalities `‖f(r_i ·)‖_{L^q(μ_i)} ≤ K_i
‖f‖_{L^p(ν_i)}` for the polynomials of one variable give the inequality for polynomials of several
variables with the product of the constants. -/
theorem eLpNorm_dilate_le {p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (μ ν : ι → Measure ℂ)
    [∀ i, IsProbabilityMeasure (μ i)] [∀ i, IsProbabilityMeasure (ν i)]
    (r : ι → ℝ) (K : ι → ℝ≥0∞)
    (s : Finset ι) (hK : ∀ i ∉ s, K i = 1)
    (h : ∀ (i : ι) (P : Polynomial ℂ),
      eLpNorm (fun z ↦ P.eval ((r i : ℂ) * z)) (ENNReal.ofReal q) (μ i) ≤
        K i * eLpNorm P.eval (ENNReal.ofReal p) (ν i))
    (P : MvPolynomial ι ℂ) :
    eLpNorm (dilate r (polyFun P)) (ENNReal.ofReal q) (Measure.infinitePi μ) ≤
      (∏ i ∈ s, K i) * eLpNorm (polyFun P) (ENNReal.ofReal p) (Measure.infinitePi ν) := by
  have hp0 : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hq0 : ENNReal.ofReal q ≠ 0 := (ENNReal.ofReal_pos.2 (hp.trans_le hpq)).ne'
  have hK1 : ∀ i, 1 ≤ K i := fun i ↦ by
    have := h i 1
    simp only [Polynomial.eval_one] at this
    rw [eLpNorm_const _ hq0 (IsProbabilityMeasure.ne_zero _),
      eLpNorm_const _ hp0 (IsProbabilityMeasure.ne_zero _)] at this
    simpa using this
  obtain ⟨n, f, hf, Q, rfl⟩ := MvPolynomial.exists_fin_rename P
  have hprod : ∏ j, K (f j) ≤ ∏ i ∈ s, K i := by
    classical
    have h1 : ∏ j, K (f j) = ∏ i ∈ Finset.univ.image f ∩ s, K i := by
      rw [← Finset.prod_image hf.injOn]
      exact (Finset.prod_subset Finset.inter_subset_left fun i hi h ↦
        hK i fun hs ↦ h (Finset.mem_inter.2 ⟨hi, hs⟩)).symm
    rw [h1]
    exact Finset.prod_le_prod_of_subset_of_one_le Finset.inter_subset_right fun i _ _ ↦ hK1 i
  have hm : Measurable fun z : ι → ℂ ↦ z ∘ f :=
    Measurable.of_eval fun j ↦ measurable_pi_apply (f j)
  have hpush : ∀ (m : ι → Measure ℂ) [∀ i, IsProbabilityMeasure (m i)] (e : ℝ≥0∞)
      (G : (Fin n → ℂ) → ℂ), Measurable G →
      eLpNorm (fun z ↦ G (z ∘ f)) e (Measure.infinitePi m) =
        eLpNorm G e (Measure.pi fun j ↦ m (f j)) := by
    intro m _ e G hG
    rw [← map_comp_infinitePi hf m]
    exact (eLpNorm_map_measure hG.aestronglyMeasurable hm.aemeasurable).symm
  have hL : dilate r (polyFun (MvPolynomial.rename f Q)) =
      fun z ↦ dilate (r ∘ f) (polyFun Q) (z ∘ f) :=
    funext fun z ↦ MvPolynomial.eval_rename f _ Q
  have hR : polyFun (MvPolynomial.rename f Q) = fun z ↦ polyFun Q (z ∘ f) :=
    funext fun z ↦ MvPolynomial.eval_rename f z Q
  have hdm : Measurable (dilate (r ∘ f) (polyFun Q)) :=
    (measurable_polyFun Q).comp (Measurable.of_eval fun i ↦
      (measurable_pi_apply i).const_mul _)
  rw [hL, hR, hpush μ _ _ hdm, hpush ν _ _ (measurable_polyFun Q)]
  refine (eLpNorm_dilate_le_fin hp hpq n _ _ (r ∘ f) (fun j ↦ K (f j)) (fun j ↦ h (f j)) Q).trans ?_
  gcongr

end ContractiveBergman
