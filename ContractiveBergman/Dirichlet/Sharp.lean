/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Polydisc
public import ContractiveBergman.Dirichlet.Basic

/-!
# The pointwise estimate in the half-plane is sharp

The constant `ζ(2 Re s)^{2/p}` of the estimate (21) of Bayart, Brevig, Haimi, Ortega-Cerdà and
Perfekt, *Contractive inequalities for Bergman spaces and multiplicative Hankel forms*, cannot be
improved. Through the Bohr lift the point `s` is the point `w = (p^{-s})_p` of the polydisc, and the
constant is the product over the primes of the constants `(1 - |w_p|²)^{-2/p}` of the one-variable
estimate (6). For finitely many primes we take, in each variable, a polynomial which is nearly
extremal at `w_p` (a Taylor polynomial of a dilation of an extremal function), and then the product
of these polynomials.
-/

@[expose] public section

open MeasureTheory Metric Set Filter ProbabilityTheory
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {p : ℝ}

/-- A dilation of an extremal function of the pointwise estimate (6) is nearly extremal, and it is
analytic beyond the closed disc. -/
private theorem exists_analytic_lt_enorm_apply (hp : 0 < p) {w : ℂ} (hw : ‖w‖ < 1) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ (g : ℂ → ℂ) (R : ℝ≥0), 1 < R ∧ DifferentiableOn ℂ g (closedBall 0 R) ∧
      ENNReal.ofReal (θ * (1 - ‖w‖ ^ 2) ^ (-(2 / p))) *
          eLpNorm g (ENNReal.ofReal p) (bergmanMeasure 2) < ‖g w‖ₑ := by
  obtain ⟨f, hf, hfw, heq⟩ :=
    exists_enorm_apply_eq_bergmanNorm (by norm_num : (1 : ℝ) ≤ 2) hp hw
  set K : ℝ := (1 - ‖w‖ ^ 2) ^ (-(2 / p)) 
  set B := bergmanNorm 2 p f with hB
  have hK0 : 0 < K := by
    have : ‖w‖ ^ 2 < 1 := by nlinarith [norm_nonneg w]
    exact Real.rpow_pos_of_pos (by linarith) _
  have hB0 : B ≠ 0 := by
    intro h
    rw [h, mul_zero, eNorm_eq_zero] at heq
    exact hfw heq
  have hBt : B ≠ ∞ := hf.norm_lt_top.ne
  have hlt : ENNReal.ofReal (θ * K) * B < ‖f w‖ₑ := by
    rw [heq, ENNReal.mul_lt_mul_iff_left hB0 hBt, ENNReal.ofReal_lt_ofReal_iff hK0]
    exact mul_lt_of_lt_one_left hK0 hθ.2
  -- a dilation of `f`
  have hcont : ContinuousAt f w :=
    (hf.differentiableOn.differentiableAt
      (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hw))).continuousAt
  have hlim : Tendsto (fun ρ : ℝ ↦ ‖f (ρ * w)‖ₑ) (𝓝[<] 1) (𝓝 ‖f w‖ₑ) := by
    have h1 : Tendsto (fun ρ : ℝ ↦ (ρ : ℂ) * w) (𝓝 1) (𝓝 w) := by
      have := (Complex.continuous_ofReal.tendsto (1 : ℝ)).mul_const w
      simpa using this
    exact (hcont.tendsto.comp (h1.mono_left nhdsWithin_le_nhds)).eNorm
  obtain ⟨ρ, hρlt, hρ⟩ : ∃ ρ : ℝ, ENNReal.ofReal (θ * K) * B < ‖f (ρ * w)‖ₑ ∧ ρ ∈ Ioo 0 1 :=
    ((hlim.eventually_const_lt hlt).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  set g : ℂ → ℂ := fun z ↦ f (ρ * z)
  have hgB : eLpNorm g (ENNReal.ofReal p) (bergmanMeasure 2) ≤ B :=
    le_iSup₂ (f := fun (r : ℝ) (_ : r ∈ Ioo (0 : ℝ) 1) ↦
      eLpNorm (fun z ↦ f (r * z)) (ENNReal.ofReal p) (bergmanMeasure 2)) ρ hρ
  set R : ℝ≥0 := ((1 + ρ⁻¹) / 2).toNNReal
  have hρi : 1 < ρ⁻¹ := (one_lt_inv₀ hρ.1).2 hρ.2
  have hRv : (R : ℝ) = (1 + ρ⁻¹) / 2 := Real.coe_toNNReal _ (by linarith)
  have hR1 : 1 < R := by
    rw [← NNReal.coe_lt_coe, hRv, NNReal.coe_one]
    linarith
  have hgd : DifferentiableOn ℂ g (closedBall 0 R) := by
    refine hf.differentiableOn.comp (differentiableOn_id.const_mul _) fun z hz ↦ ?_
    rw [mem_closedBall_zero_iff, hRv] at hz
    rw [mem_ball_zero_iff]
    change ‖(ρ : ℂ) * z‖ < 1
    rw [norm_mul, Complex.norm_of_nonneg hρ.1.le]
    refine (mul_le_mul_of_nonneg_left hz hρ.1.le).trans_lt ?_
    rw [← mul_div_assoc, mul_add, mul_inv_cancel₀ hρ.1.ne']
    linarith [hρ.2]
  exact ⟨g, R, hR1, hgd, lt_of_le_of_lt (mul_le_mul_right hgB _) hρlt⟩

/-- A function which is analytic beyond the closed disc is approximated by polynomials, pointwise on
the closed disc and in the norm of `L^p(m_2)`. -/
private theorem exists_polynomial_tendsto_eLpNorm (hp : 0 < p) {g : ℂ → ℂ} {R : ℝ≥0}
    (hR1 : 1 < R) (hgd : DifferentiableOn ℂ g (closedBall 0 R)) :
    ∃ T : ℕ → Polynomial ℂ,
      (∀ z : ℂ, ‖z‖ ≤ 1 → Tendsto (fun M ↦ (T M).eval z) atTop (𝓝 (g z))) ∧
      Tendsto (fun M ↦ eLpNorm (T M).eval (ENNReal.ofReal p) (bergmanMeasure 2)) atTop
        (𝓝 (eLpNorm g (ENNReal.ofReal p) (bergmanMeasure 2))) := by
  have hps := hgd.hasFPowerSeriesOnBall (zero_lt_one.trans hR1)
  set P := cauchyPowerSeries g 0 R
  set c : ℕ → ℂ := fun n ↦ P.coeff n with hc
  have hsum : Summable fun n ↦ ‖c n‖ := by
    have h1 : ((1 : ℝ≥0) : ℝ≥0∞) < P.radius :=
      lt_of_lt_of_le (by exact_mod_cast hR1) hps.r_le
    have h2 := P.summable_norm_mul_pow h1
    simp only [NNReal.coe_one, one_pow, mul_one] at h2
    simpa only [hc, ← P.norm_apply_eq_norm_coef] using h2
  set T : ℕ → Polynomial ℂ := fun M ↦ ∑ n ∈ Finset.range M, Polynomial.monomial n (c n) with hT
  have hTe : ∀ M z, (T M).eval z = ∑ n ∈ Finset.range M, c n * z ^ n := by
    intro M z
    rw [hT, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun n _ ↦ Polynomial.eval_monomial
  have hconv : ∀ z : ℂ, ‖z‖ ≤ 1 → Tendsto (fun M ↦ (T M).eval z) atTop (𝓝 (g z)) := by
    intro z hz
    have hz' : z ∈ eball (0 : ℂ) R := by
      rw [Metric.eball_coe, mem_ball_zero_iff]
      exact hz.trans_lt (by exact_mod_cast hR1)
    have := (hps.hasSum hz').tendsto_sum_nat
    simp only [zero_add] at this
    refine this.congr fun M ↦ ?_
    rw [hTe]
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [P.apply_eq_pow_smul_coeff, smul_eq_mul, mul_comm]
  have hbound : ∀ M, ∀ z : ℂ, ‖z‖ ≤ 1 → ‖(T M).eval z‖ ≤ ∑' n, ‖c n‖ := by
    intro M z hz
    rw [hTe]
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun n _ ↦ ?_).trans
      (hsum.sum_le_tsum (Finset.range M) fun _ _ ↦ norm_nonneg _))
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) hz)
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hTm : ∀ M, AEStronglyMeasurable (T M).eval (bergmanMeasure 2) := fun M ↦
    (T M).continuous.aestronglyMeasurable
  have hgm : AEStronglyMeasurable g (bergmanMeasure 2) := by
    refine aestronglyMeasurable_of_tendsto_ae atTop hTm ?_
    filter_upwards [ae_norm_le_one_bergmanMeasure 2] with z hz
    exact hconv z hz
  have hN : Tendsto (fun M ↦ eLpNorm (T M).eval (ENNReal.ofReal p) (bergmanMeasure 2)) atTop
      (𝓝 (eLpNorm g (ENNReal.ofReal p) (bergmanMeasure 2))) := by
    simp only [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top (hTm _),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hgm,
      ENNReal.toReal_ofReal hp.le]
    refine (ENNReal.continuous_rpow_const.tendsto _).comp ?_
    refine tendsto_lintegral_of_dominated_convergence
      (fun _ ↦ ENNReal.ofReal (∑' n, ‖c n‖) ^ p)
      (fun M ↦ (T M).continuous.measurable.eNorm.pow_const _) (fun M ↦ ?_) ?_ ?_
    · filter_upwards [ae_norm_le_one_bergmanMeasure 2] with z hz
      refine ENNReal.rpow_le_rpow ?_ hp.le
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (hbound M z hz)
    · rw [lintegral_const, measure_univ, mul_one]
      exact ENNReal.rpow_ne_top_of_nonneg hp.le ENNReal.ofReal_ne_top
    · filter_upwards [ae_norm_le_one_bergmanMeasure 2] with z hz
      exact (ENNReal.continuous_rpow_const.tendsto _).comp (hconv z hz).eNorm
  exact ⟨T, hconv, hN⟩

/-- Polynomials approximate the extremal functions of the pointwise estimate (6). -/
private theorem exists_polynomial_lt_enorm_eval (hp : 0 < p) {w : ℂ} (hw : ‖w‖ < 1) {θ : ℝ}
    (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ T : Polynomial ℂ,
      ENNReal.ofReal (θ * (1 - ‖w‖ ^ 2) ^ (-(2 / p))) *
          eLpNorm T.eval (ENNReal.ofReal p) (bergmanMeasure 2) < ‖T.eval w‖ₑ := by
  obtain ⟨g, R, hR1, hgd, hlt⟩ := exists_analytic_lt_enorm_apply hp hw hθ
  obtain ⟨T, hconv, hN⟩ := exists_polynomial_tendsto_eLpNorm hp hR1 hgd
  have h1 := ENNReal.Tendsto.const_mul hN
    (a := ENNReal.ofReal (θ * (1 - ‖w‖ ^ 2) ^ (-(2 / p)))) (Or.inr ENNReal.ofReal_ne_top)
  obtain ⟨M, hM⟩ := (h1.eventually_lt (hconv w hw.le).eNorm hlt).exists
  exact ⟨T M, hM⟩

/-! ### Several variables -/

/-- The norm of a product of polynomials in different variables. -/
private theorem polyNorm_prod_aeval (hp : 0 < p) (S : Finset Nat.Primes)
    (T : Nat.Primes → Polynomial ℂ) :
    polyNorm 2 p (polyFun (∏ q ∈ S, Polynomial.aeval (MvPolynomial.X q) (T q))) =
      ∏ q ∈ S, eLpNorm (T q).eval (ENNReal.ofReal p) (bergmanMeasure 2) := by
  have hpne : ENNReal.ofReal p ≠ 0 := (ENNReal.ofReal_pos.2 hp).ne'
  have hev := polyFun_prod_aeval_X S T
  set X : Nat.Primes → ℂ → ℝ≥0∞ := fun q z ↦ ‖(T q).eval z‖ₑ ^ p with hX
  have hXm : ∀ q, Measurable (X q) := fun q ↦ (T q).continuous.measurable.eNorm.pow_const _
  have hind : iIndepFun (fun q (z : Nat.Primes → ℂ) ↦ X q (z q)) (polyMeasure Nat.Primes 2) :=
    iIndepFun_infinitePi hXm
  have hint : ∫⁻ z, ∏ q ∈ S, X q (z q) ∂polyMeasure Nat.Primes 2 =
      ∏ q ∈ S, ∫⁻ w, X q w ∂bergmanMeasure 2 := by
    rw [lintegral_prod_eq_prod_lintegral_of_indepFun S _ hind
      fun q ↦ (hXm q).comp (measurable_pi_apply q)]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [← lintegral_map (hXm q) (measurable_pi_apply q), polyMeasure]
    exact congrArg (fun μ ↦ ∫⁻ w, X q w ∂μ)
      (Measure.infinitePi_map_eval (fun _ : Nat.Primes ↦ bergmanMeasure 2) q)
  have hm1 : AEStronglyMeasurable
      (polyFun (∏ q ∈ S, Polynomial.aeval (MvPolynomial.X q) (T q)))
      (polyMeasure Nat.Primes 2) := by
    refine Measurable.aestronglyMeasurable ?_
    rw [funext hev]
    exact Finset.measurable_prod _ fun q _ ↦
      (T q).continuous.measurable.comp (measurable_pi_apply q)
  have hm2 : ∀ q, eLpNorm (T q).eval (ENNReal.ofReal p) (bergmanMeasure 2) =
      (∫⁻ w, X q w ∂bergmanMeasure 2) ^ (1 / p) := fun q ↦ by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top
      (T q).continuous.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le]
  rw [polyNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal hpne ENNReal.ofReal_ne_top hm1,
    ENNReal.toReal_ofReal hp.le]
  simp only [hm2]
  rw [ENNReal.prod_rpow_of_nonneg (by positivity), ← hint]
  congr 1
  refine lintegral_congr fun z ↦ ?_
  rw [hev, eNorm_eq_nnNorm, nnNorm_prod, ENNReal.ofNNReal_finsetProd,
    ← ENNReal.prod_rpow_of_nonneg hp.le]
  simp only [hX, eNorm_eq_nnNorm]

/-- A product of one-variable polynomials, normalized, is nearly extremal at a point of the
polydisc. -/
private theorem exists_polynomial_prod_le_norm (hp : 0 < p) {w : Nat.Primes → ℂ}
    (hw : ∀ q, ‖w q‖ < 1) (S : Finset Nat.Primes) {θ : ℝ} (hθ : θ ∈ Ioo (0 : ℝ) 1) :
    ∃ Q : MvPolynomial Nat.Primes ℂ, polyNorm 2 p (polyFun Q) ≤ 1 ∧
      θ ^ S.card * ∏ q ∈ S, (1 - ‖w q‖ ^ 2) ^ (-(2 / p)) ≤ ‖polyFun Q w‖ := by
  set K : Nat.Primes → ℝ := fun q ↦ (1 - ‖w q‖ ^ 2) ^ (-(2 / p))
  have hK0 : ∀ q, 0 < K q := fun q ↦
    Real.rpow_pos_of_pos (sub_pos.2 (pow_lt_one₀ (norm_nonneg _) (hw q) two_ne_zero)) _
  choose T hT using fun q ↦ exists_polynomial_lt_enorm_eval hp (hw q) hθ
  set N : Nat.Primes → ℝ≥0∞ := fun q ↦
    eLpNorm (T q).eval (ENNReal.ofReal p) (bergmanMeasure 2)
  have hθK : ∀ q, 0 < θ * K q := fun q ↦ mul_pos hθ.1 (hK0 q)
  have hNt : ∀ q, N q ≠ ∞ := fun q h ↦ by
    have := hT q
    rw [show eLpNorm (T q).eval (ENNReal.ofReal p) (bergmanMeasure 2) = ∞ from h,
      ENNReal.mul_top (ENNReal.ofReal_pos.2 (hθK q)).ne'] at this
    exact not_top_lt this
  have hN0 : ∀ q, N q ≠ 0 := fun q h ↦ by
    have hd : DifferentiableOn ℂ (T q).eval (ball 0 1) := (T q).differentiableOn
    have h1 := enorm_apply_le_bergmanNorm (by norm_num : (1 : ℝ) ≤ 2) hp hd (hw q)
    rw [bergmanNorm_eq_of_continuousOn (by norm_num : (1 : ℝ) ≤ 2) hp hd
      (T q).continuous.continuousOn,
      show eLpNorm (T q).eval (ENNReal.ofReal p) (bergmanMeasure 2) = 0 from h, mul_zero,
      nonpos_iff_eq_zero] at h1
    have h2 := hT q
    rw [h1] at h2
    exact not_lt_zero h2
  set n : Nat.Primes → ℝ := fun q ↦ (N q).toReal
  have hn0 : ∀ q, 0 < n q := fun q ↦ ENNReal.toReal_pos (hN0 q) (hNt q)
  have hnN : ∀ q, N q = ENNReal.ofReal (n q) := fun q ↦ (ENNReal.ofReal_toReal (hNt q)).symm
  have hTn : ∀ q, θ * K q * n q ≤ ‖(T q).eval (w q)‖ := fun q ↦ by
    have h : ENNReal.ofReal (θ * K q) * N q < ‖(T q).eval (w q)‖ₑ := hT q
    rw [hnN, ← ENNReal.ofReal_mul (hθK q).le, ← ofReal_norm] at h
    exact (ENNReal.ofReal_lt_ofReal_iff'.1 h).1.le
  set m : ℝ := ∏ q ∈ S, n q with hm
  have hm0 : 0 < m := Finset.prod_pos fun q _ ↦ hn0 q
  set P : MvPolynomial Nat.Primes ℂ := ∏ q ∈ S, Polynomial.aeval (MvPolynomial.X q) (T q) with hP
  set Q : MvPolynomial Nat.Primes ℂ := ((m : ℂ)⁻¹) • P with hQ
  have hQf : polyFun Q = (m : ℂ)⁻¹ • polyFun P := by
    funext z
    simp [hQ, polyFun, MvPolynomial.smul_eval]
  have hmn : ‖((m : ℂ))⁻¹‖ = m⁻¹ := by
    rw [norm_inv, Complex.norm_of_nonneg hm0.le]
  refine ⟨Q, le_of_eq ?_, ?_⟩
  · have h1 : polyNorm 2 p (polyFun P) = ENNReal.ofReal m := by
      rw [hP, polyNorm_prod_aeval hp, hm,
        ENNReal.ofReal_prod_of_nonneg fun q _ ↦ (hn0 q).le]
      exact Finset.prod_congr rfl fun q _ ↦ hnN q
    rw [hQf, polyNorm, eLpNorm_const_smul, ← polyNorm, h1, ← ofReal_norm, hmn,
      ← ENNReal.ofReal_mul (inv_nonneg.2 hm0.le), inv_mul_cancel₀ hm0.ne', ENNReal.ofReal_one]
  · have hPw : polyFun P w = ∏ q ∈ S, (T q).eval (w q) := polyFun_prod_aeval_X S T w
    rw [hQf, Pi.smul_apply, smul_eq_mul, norm_mul, hmn, hPw, norm_prod, le_inv_mul_iff₀ hm0]
    refine le_of_eq_of_le ?_ (Finset.prod_le_prod₀
      (fun q _ ↦ (mul_pos (hθK q) (hn0 q)).le) fun q _ ↦ hTn q)
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, hm]
    ring

private theorem tsum_succ_rpow_neg_pos {r : ℝ} (hr : 1 < r) :
    0 < ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-r) := by
  have h := (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (neg_lt_neg hr))
  exact h.tsum_pos (fun _ ↦ by positivity) 0 (by simp)

/-- Finitely many primes, and factors `θ < 1`, lose arbitrarily little of the constant
`ζ(2σ)^{2/p}`. -/
private theorem exists_finset_lt_prod {σ : ℝ} (hσ : 1 / 2 < σ) {w : Nat.Primes → ℂ}
    (hw : ∀ q : Nat.Primes, ‖w q‖ = (q : ℝ) ^ (-σ)) (hw1 : ∀ q, ‖w q‖ < 1) {c : ℝ}
    (hc : c < (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(2 * σ))) ^ (2 / p)) :
    ∃ (S : Finset Nat.Primes) (θ : ℝ), θ ∈ Ioo (0 : ℝ) 1 ∧
      c < θ ^ S.card * ∏ q ∈ S, (1 - ‖w q‖ ^ 2) ^ (-(2 / p)) := by
  set Z : ℝ := ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(2 * σ))
  have hZ0 : 0 < Z := tsum_succ_rpow_neg_pos (by linarith)
  have hpos : ∀ q, 0 < 1 - ‖w q‖ ^ 2 := fun q ↦
    sub_pos.2 (pow_lt_one₀ (norm_nonneg _) (hw1 q) two_ne_zero)
  set K : Nat.Primes → ℝ := fun q ↦ (1 - ‖w q‖ ^ 2) ^ (-(2 / p))
  have htend : Tendsto (fun S : Finset Nat.Primes ↦ ∏ q ∈ S, K q) atTop (𝓝 (Z ^ (2 / p))) := by
    have h1 : Tendsto (fun S : Finset Nat.Primes ↦
        ∏ q ∈ S, (1 - (q : ℝ) ^ (-(2 * σ)))⁻¹) atTop (𝓝 Z) :=
      hasProd_primes_rpow (show 1 < 2 * σ by linarith)
    refine (h1.rpow_const (p := 2 / p) (Or.inl hZ0.ne')).congr fun S ↦ ?_
    have h2 : ∀ q : Nat.Primes, (q : ℝ) ^ (-(2 * σ)) = ‖w q‖ ^ 2 := fun q ↦ by
      rw [hw, ← Real.rpow_mul_natCast (Nat.cast_nonneg _)]
      congr 1
      push_cast
      ring
    simp only [h2]
    rw [← Real.finsetProd_rpow _ _ fun q _ ↦ (inv_pos.2 (hpos q)).le]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    rw [Real.inv_rpow (hpos q).le, ← Real.rpow_neg (hpos q).le]
  obtain ⟨S, hS⟩ := (htend.eventually_const_lt hc).exists
  have h1 : Tendsto (fun θ : ℝ ↦ θ ^ S.card * ∏ q ∈ S, K q) (𝓝[<] 1) (𝓝 (∏ q ∈ S, K q)) := by
    have := ((continuous_pow S.card).tendsto (1 : ℝ)).mul_const (∏ q ∈ S, K q)
    rw [one_pow, one_mul] at this
    exact this.mono_left nhdsWithin_le_nhds
  obtain ⟨θ, hθc, hθ⟩ := ((h1.eventually_const_lt hS).and (Ioo_mem_nhdsLT zero_lt_one)).exists
  exact ⟨S, θ, hθ, hθc⟩

/-- A polynomial is the Bohr lift of a finite Dirichlet series, which takes at `s` the value of the
polynomial at `(q^{-s})_q`. -/
private theorem exists_isBohrLift_polyFun (p : ℝ) (Q : MvPolynomial Nat.Primes ℂ) (s : ℂ) :
    ∃ a : ℕ → ℂ, IsBohrLift p a (polyFun Q) ∧
      ∑' n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s) = polyFun Q (bohrPoint s) := by
  obtain ⟨a, ha⟩ := exists_comp_primeProd fun κ ↦ Q.coeff κ
  refine ⟨a, ?_, ?_⟩
  · unfold IsBohrLift
    simp only [ha]
    exact isPowerSeries_polyFun 2 p Q
  · rw [← tsum_comp_primeProd fun k ↦ a k * (k : ℂ) ^ (-s)]
    simp only [ha, ← monomialFun_bohrPoint]
    rw [tsum_eq_sum (s := Q.support) fun κ hκ ↦ by
      rw [MvPolynomial.notMem_support_iff.1 hκ, zero_mul], polyFun_eq_sum]

/-- The constant in the pointwise estimate (21) is the best possible at every point. -/
theorem exists_isBohrLift_lt_enorm_tsum (hp : 0 < p) {s : ℂ} (hs : 1 / 2 < s.re) {c : ℝ}
    (hc : c < (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(2 * s.re))) ^ (2 / p)) :
    ∃ (a : ℕ → ℂ) (F : (Nat.Primes → ℂ) → ℂ), IsBohrLift p a F ∧ polyNorm 2 p F ≤ 1 ∧
      ENNReal.ofReal c < ‖∑' n : ℕ, a (n + 1) * ((n + 1 : ℕ) : ℂ) ^ (-s)‖ₑ := by
  have hσ : 0 < s.re := lt_trans (by norm_num) hs
  have hw1 := norm_bohrPoint_lt_one hσ
  have hc' : max c 0 < (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-(2 * s.re))) ^ (2 / p) := by
    exact max_lt hc (Real.rpow_pos_of_pos (tsum_succ_rpow_neg_pos (by linarith)) _)
  obtain ⟨S, θ, hθ, hlt⟩ := exists_finset_lt_prod hs (norm_bohrPoint s) hw1 hc'
  obtain ⟨Q, hQ1, hQ⟩ := exists_polynomial_prod_le_norm hp hw1 S hθ
  obtain ⟨a, ha, hval⟩ := exists_isBohrLift_polyFun p Q s
  refine ⟨a, polyFun Q, ha, hQ1, ?_⟩
  have h1 : max c 0 < ‖polyFun Q (bohrPoint s)‖ := hlt.trans_le hQ
  rw [hval, ← ofReal_norm]
  exact (ENNReal.ofReal_lt_ofReal_iff ((le_max_right c 0).trans_lt h1)).2
    ((le_max_left c 0).trans_lt h1)

end ContractiveBergman
