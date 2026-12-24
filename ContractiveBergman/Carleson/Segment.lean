/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Defs
public import ContractiveBergman.DivisorFun
public import ContractiveBergman.Dirichlet.Basic

/-!
# The measure on the segment: the two inequalities of Theorem 24

Section 5 of the paper (Bayart, Brevig, Haimi, Ortega-Cerdà and Perfekt, MR3885157).  Let `μ` be
the image of the Lebesgue measure on `[0, 1]` under `σ ↦ (p^{-1/2-σ})_p`.

* `exists_segment_le`: `∫ |P|² dμ ≤ C ‖P‖²_{H²}` for polynomials `P`.  Expanding the square leads
  to a bilinear form with kernel bounded by `4 / (√(mn) (X + Y))`, where `X = 1 + log m` and
  `Y = 1 + log n`, and a Schur test over dyadic blocks of `X`.
* `exists_segment_lt`: the analogue for trigonometric polynomials fails.  With
  `W(s) = ∑_{κ ∈ ℤ^{(ℙ)}} q_+(κ)^{-s}`, `q_+(κ) = ∏ p^{|κ_p|}`, a bound would give
  `∫₀¹ W(1 + ε + σ)² dσ ≤ C W(1 + 2ε)`.  The identity `ζ(s)² = ζ(2s) W(s)`, obtained from the
  decomposition of a pair of exponents into its greatest common divisor and a coprime pair, shows
  that this is false for small `ε`.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman.Carleson

/-! ### The integers `primeProd κ` -/

private theorem primeProd_add (κ l : Nat.Primes →₀ ℕ) :
    primeProd (κ + l) = primeProd κ * primeProd l :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) (fun _ _ _ ↦ pow_add _ _ _)

/-- `primeProd κ ≥ 1`. -/
theorem one_le_primeProd (κ : Nat.Primes →₀ ℕ) : (1 : ℝ) ≤ primeProd κ := by
  exact_mod_cast Nat.one_le_iff_ne_zero.2 (primeProd_ne_zero κ)

/-- The monomial `z^κ` at the real point `(p^{-t})_p`. -/
theorem prod_rpow_eq (κ : Nat.Primes →₀ ℕ) (t : ℝ) :
    ∏ p ∈ κ.support, (((p : ℕ) : ℝ) ^ (-t)) ^ κ p = (primeProd κ : ℝ) ^ (-t) := by
  rw [primeProd, Finsupp.prod, Nat.cast_prod, ← Real.finsetProd_rpow _ _ fun _ _ ↦ by positivity]
  refine Finset.prod_congr rfl fun p _ ↦ ?_
  rw [Nat.cast_pow, Real.rpow_pow_comm (by positivity)]

/-- The point `(p^{-t})_p` for real `t`. -/
theorem bohrPoint_ofReal (t : ℝ) (p : Nat.Primes) :
    bohrPoint (t : ℂ) p = ((((p : ℕ) : ℝ) ^ (-t) : ℝ) : ℂ) := by
  rw [bohrPoint, Complex.ofReal_cpow (by positivity)]
  simp

/-- A polynomial at a real point of the segment. -/
private theorem norm_polyFun_bohrPoint_le (P : MvPolynomial Nat.Primes ℂ) (t : ℝ) :
    ‖polyFun P (bohrPoint (t : ℂ))‖ ≤
      ∑ κ ∈ P.support, ‖P.coeff κ‖ * (primeProd κ : ℝ) ^ (-t) := by
  rw [polyFun, MvPolynomial.eval_eq]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun κ _ ↦ ?_)
  rw [norm_mul, norm_prod, ← prod_rpow_eq]
  refine le_of_eq (congrArg _ (Finset.prod_congr rfl fun p _ ↦ ?_))
  rw [norm_pow, bohrPoint_ofReal, Complex.norm_of_nonneg (by positivity)]

/-! ### The kernel and the Schur test -/

/-- `∫₀¹ N^{-σ} dσ ≤ 4 / (log N + 2)`. -/
private theorem integral_rpow_neg_le {N : ℝ} (hN : 1 ≤ N) :
    (∫ σ in (0 : ℝ)..1, N ^ (-σ)) * (Real.log N + 2) ≤ 4 := by
  set L := Real.log N
  have hL0 : 0 ≤ L := Real.log_nonneg hN
  have hN0 : 0 < N := by linarith
  have he : (fun σ : ℝ ↦ N ^ (-σ)) = fun σ ↦ Real.exp (-(L * σ)) := by
    funext σ
    rw [Real.rpow_def_of_pos hN0, mul_neg]
  rw [he]
  have hc : Continuous fun σ : ℝ ↦ Real.exp (-(L * σ)) := by fun_prop
  set I := ∫ σ in (0 : ℝ)..1, Real.exp (-(L * σ)) with hI
  have h1 : I ≤ 1 := by
    have h := intervalIntegral.integral_mono_on (μ := volume) zero_le_one
      (hc.intervalIntegrable _ _) (intervalIntegrable_const (c := (1 : ℝ))) fun σ hσ ↦ by
        exact Real.exp_le_one_iff.2 (neg_nonpos.2 (mul_nonneg hL0 hσ.1))
    simpa using h
  have h2 : I * L ≤ 1 := by
    have h : ∫ σ in (0 : ℝ)..1, Real.exp (-(L * σ)) * L =
        -Real.exp (-(L * 1)) - -Real.exp (-(L * 0)) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun σ ↦ -Real.exp (-(L * σ))) (fun σ _ ↦ ?_)
        ((hc.mul continuous_const).intervalIntegrable _ _)
      have h := (((hasDerivAt_id σ).const_mul L).fun_neg.exp).fun_neg
      simp only [id, mul_one] at h
      exact h.congr_deriv (by ring)
    rw [intervalIntegral.integral_mul_const, ← hI] at h
    rw [h]
    simp only [mul_one, mul_zero, neg_zero, Real.exp_zero]
    linarith [Real.exp_pos (-L)]
  nlinarith

/-- The sum of `(1/r)^{d j}` over a set where `d` is injective. -/
private theorem sum_pow_le_of_injOn {q : ℝ} (hq : 0 ≤ q) (hq1 : q < 1) (s : Finset ℕ) (d : ℕ → ℕ)
    (hd : InjOn d s) : ∑ j ∈ s, q ^ d j ≤ (1 - q)⁻¹ := by
  rw [← Finset.sum_image (f := fun k ↦ q ^ k) hd, ← tsum_geometric_of_lt_one hq hq1]
  exact (summable_geometric_of_lt_one hq hq1).sum_le_tsum _ fun _ _ ↦ pow_nonneg hq _

/-- The dyadic sum `∑_j a r^j / (a² + r^{2j})` is bounded uniformly in `a ≥ 1`. -/
private theorem sum_dyadic_le {r a : ℝ} (hr : 1 < r) (ha : 0 < a) (j0 : ℕ) (h0 : r ^ j0 ≤ a)
    (h1 : a ≤ r ^ (j0 + 1)) (s : Finset ℕ) :
    ∑ j ∈ s, a * r ^ j / (a ^ 2 + (r ^ j) ^ 2) ≤ 2 * (1 - r⁻¹)⁻¹ := by
  have hr0 : 0 < r := by linarith
  have hq : (0 : ℝ) ≤ r⁻¹ := by positivity
  have hq1 : r⁻¹ < 1 := inv_lt_one_of_one_lt₀ hr
  rw [← Finset.sum_filter_add_sum_filter_not s (· ≤ j0), two_mul]
  refine add_le_add ?_ ?_
  · refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_)
      (sum_pow_le_of_injOn hq hq1 _ (fun j ↦ j0 - j) fun x hx y hy hxy ↦ ?_)
    · have hj := (Finset.mem_filter.1 hj).2
      have h2 : a * r ^ j / (a ^ 2 + (r ^ j) ^ 2) ≤ r ^ j / a := by
        rw [div_le_div_iff₀ (by positivity) ha]
        nlinarith [pow_pos hr0 j, sq_nonneg (r ^ j)]
      refine h2.trans ?_
      have h3 : r⁻¹ ^ (j0 - j) = r ^ j / r ^ j0 := by
        rw [inv_pow, pow_sub₀ _ hr0.ne' hj, mul_inv, inv_inv, inv_mul_eq_div]
      rw [h3]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h0
    · have hx := (Finset.mem_filter.1 hx).2
      have hy := (Finset.mem_filter.1 hy).2
      simp only at hxy
      omega
  · refine le_trans (Finset.sum_le_sum fun j hj ↦ ?_)
      (sum_pow_le_of_injOn hq hq1 _ (fun j ↦ j - (j0 + 1)) fun x hx y hy hxy ↦ ?_)
    · have hj : j0 + 1 ≤ j := by
        have := (Finset.mem_filter.1 hj).2
        omega
      have h2 : a * r ^ j / (a ^ 2 + (r ^ j) ^ 2) ≤ a / r ^ j := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_nonneg ha.le (sq_nonneg a)]
      refine h2.trans ?_
      have h3 : r⁻¹ ^ (j - (j0 + 1)) = r ^ (j0 + 1) / r ^ j := by
        rw [inv_pow, pow_sub₀ _ hr0.ne' hj, mul_inv, inv_inv, inv_mul_eq_div]
      rw [h3]
      gcongr
    · have hx := (Finset.mem_filter.1 hx).2
      have hy := (Finset.mem_filter.1 hy).2
      simp only at hxy
      omega

/-- The row sums of the Schur test. -/
private theorem sum_row_le : ∃ C : ℝ, 0 ≤ C ∧ ∀ X : ℝ, 1 ≤ X → ∀ T : Finset ℕ, (∀ n ∈ T, n ≠ 0) →
    ∑ n ∈ T, 4 * √X / (√(1 + Real.log n) * (X + (1 + Real.log n))) / n ≤ C := by
  set r : ℝ := √2 with hr
  have hr1 : 1 < r := by
    rw [hr, Real.lt_sqrt zero_le_one]
    norm_num
  have hr0 : 0 < r := by linarith
  have hr2 : ∀ j : ℕ, (r ^ j) ^ 2 = 2 ^ j := fun j ↦ by
    rw [← pow_mul, mul_comm, pow_mul, hr, Real.sq_sqrt zero_le_two]
  have hC : 0 ≤ (1 - r⁻¹)⁻¹ := inv_nonneg.2 (sub_nonneg.2 (inv_le_one_of_one_le₀ hr1.le))
  refine ⟨8 * Real.exp 1 * (2 * (1 - r⁻¹)⁻¹), by positivity, fun X hX T hT ↦ ?_⟩
  set a := √X with ha
  have ha0 : 0 < a := Real.sqrt_pos.2 (by linarith)
  have ha2 : a ^ 2 = X := Real.sq_sqrt (by linarith)
  have hY : ∀ n ∈ T, (1 : ℝ) ≤ 1 + Real.log n := fun n hn ↦ by
    have : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (hT n hn)
    linarith [Real.log_nonneg this]
  -- the dyadic block of a real number `≥ 1`
  have hlog : ∀ Y : ℝ, 1 ≤ Y → (2 : ℝ) ^ Nat.log 2 ⌊Y⌋₊ ≤ Y ∧
      Y < 2 ^ (Nat.log 2 ⌊Y⌋₊ + 1) := by
    intro Y hY
    have h1 : ⌊Y⌋₊ ≠ 0 := (Nat.floor_pos.2 hY).ne'
    constructor
    · refine le_trans ?_ (Nat.floor_le (by linarith : 0 ≤ Y))
      exact_mod_cast Nat.pow_log_le_self 2 h1
    · have h2 := Nat.lt_pow_succ_log_self one_lt_two ⌊Y⌋₊
      have h3 : ⌊Y⌋₊ + 1 ≤ 2 ^ (Nat.log 2 ⌊Y⌋₊ + 1) := h2
      refine (Nat.lt_floor_add_one Y).trans_le ?_
      exact_mod_cast h3
  set J : ℕ → ℕ := fun n ↦ Nat.log 2 ⌊1 + Real.log n⌋₊
  rw [← Finset.sum_fiberwise_of_maps_to (g := J) (t := T.image J)
    fun n hn ↦ Finset.mem_image_of_mem _ hn]
  have hblock : ∀ j ∈ T.image J, ∑ n ∈ T with J n = j,
      4 * a / (√(1 + Real.log n) * (X + (1 + Real.log n))) / n ≤
        8 * Real.exp 1 * (a * r ^ j / (a ^ 2 + (r ^ j) ^ 2)) := by
    intro j _
    have hmem : ∀ n ∈ T.filter (J · = j), (2 : ℝ) ^ j ≤ 1 + Real.log n ∧
        1 + Real.log n < 2 ^ (j + 1) := fun n hn ↦ by
      obtain ⟨hnT, rfl⟩ := Finset.mem_filter.1 hn
      exact hlog _ (hY n hnT)
    have h1 : ∑ n ∈ T with J n = j, (1 : ℝ) / n ≤ Real.exp 1 * 2 ^ (j + 1) := by
      have h := sum_divisorFun_block_le zero_le_one j (T.filter (J · = j)) fun n hn ↦
        ⟨hT n (Finset.mem_filter.1 hn).1, (hmem n hn).2⟩
      rw [Real.rpow_one] at h
      refine le_trans (le_of_eq (Finset.sum_congr rfl fun n hn ↦ ?_)) h
      obtain ⟨κ, -, rfl⟩ := bijOn_primeProd.surjOn (hT n (Finset.mem_filter.1 hn).1)
      rw [divisorFun_primeProd, multiCoeff_one]
    have h2 : ∀ n ∈ T.filter (J · = j),
        4 * a / (√(1 + Real.log n) * (X + (1 + Real.log n))) / n ≤
          4 * a / (r ^ j * (a ^ 2 + (r ^ j) ^ 2)) * (1 / n) := fun n hn ↦ by
      have h3 := (hmem n hn).1
      have h4 : r ^ j ≤ √(1 + Real.log n) := by
        refine Real.le_sqrt_of_sq_le ?_
        rwa [hr2]
      rw [mul_one_div, ha2, hr2]
      gcongr
    refine (Finset.sum_le_sum h2).trans ?_
    rw [← Finset.mul_sum]
    refine (mul_le_mul_of_nonneg_left h1 (by positivity)).trans (le_of_eq ?_)
    rw [pow_succ (2 : ℝ), ← hr2]
    have := (pow_pos hr0 j).ne'
    field_simp
    ring
  refine (Finset.sum_le_sum hblock).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have h := hlog X hX
  set j0 := Nat.log 2 ⌊X⌋₊
  refine sum_dyadic_le hr1 ha0 j0 ?_ ?_ _
  · refine Real.le_sqrt_of_sq_le ?_
    rw [hr2]
    exact h.1
  · rw [ha, Real.sqrt_le_left (by positivity), hr2]
    exact h.2.le

/-- The kernel `4 / (√(mn) (X + Y))` of the Schur test, where `m = primeProd i`,
`n = primeProd j`, `X = 1 + log m` and `Y = 1 + log n`. -/
private def schurKernel (i j : Nat.Primes →₀ ℕ) : ℝ :=
  4 / (√(primeProd i) * √(primeProd j) *
    ((1 + Real.log (primeProd i)) + (1 + Real.log (primeProd j))))

/-- Expanding the square and integrating term by term bounds the integral of the square of a
Dirichlet polynomial over the segment by the bilinear form with kernel `schurKernel`. -/
private theorem integral_sq_sum_le_schurKernel (S : Finset (Nat.Primes →₀ ℕ))
    (x : (Nat.Primes →₀ ℕ) → ℝ) (hx : ∀ κ, 0 ≤ x κ) :
    ∫ σ in (0 : ℝ)..1, (∑ κ ∈ S, x κ * (primeProd κ : ℝ) ^ (-(1 / 2 + σ))) ^ 2 ≤
      ∑ i ∈ S, ∑ j ∈ S, schurKernel i j * x i * x j := by
  set n : (Nat.Primes →₀ ℕ) → ℝ := fun κ ↦ primeProd κ
  set Y : (Nat.Primes →₀ ℕ) → ℝ := fun κ ↦ 1 + Real.log (n κ) with hYd
  have hn1 : ∀ κ, 1 ≤ n κ := one_le_primeProd
  have hn0 : ∀ κ, 0 < n κ := fun κ ↦ zero_lt_one.trans_le (hn1 κ)
  have hY0 : ∀ κ, 0 < Y κ := fun κ ↦ by
    simp only [hYd]
    linarith [Real.log_nonneg (hn1 κ)]
  change ∫ σ in (0 : ℝ)..1, (∑ κ ∈ S, x κ * n κ ^ (-(1 / 2 + σ))) ^ 2 ≤ _
  have hci : ∀ i j : Nat.Primes →₀ ℕ, Continuous fun σ : ℝ ↦
      x i * x j / (√(n i) * √(n j)) * (n i * n j) ^ (-σ) := fun i j ↦
    continuous_const.mul (Continuous.rpow continuous_const (by fun_prop)
      fun _ ↦ Or.inl (mul_pos (hn0 i) (hn0 j)).ne')
  have he : ∀ σ : ℝ, (∑ κ ∈ S, x κ * n κ ^ (-(1 / 2 + σ))) ^ 2 = ∑ i ∈ S, ∑ j ∈ S,
      x i * x j / (√(n i) * √(n j)) * (n i * n j) ^ (-σ) := fun σ ↦ by
    simp only [sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    have hs : ∀ k, n k ^ (-(1 / 2 + σ)) = (√(n k))⁻¹ * n k ^ (-σ) := fun k ↦ by
      rw [neg_add, Real.rpow_add (hn0 k), Real.rpow_neg (hn0 k).le (1 / 2),
        ← Real.sqrt_eq_rpow]
    rw [hs, hs, Real.mul_rpow (hn0 i).le (hn0 j).le]
    ring
  simp only [he]
  rw [intervalIntegral.integral_finsetSum fun i _ ↦
    (continuous_finsetSum _ fun j _ ↦ hci i j).intervalIntegrable _ _]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  rw [intervalIntegral.integral_finsetSum fun j _ ↦ (hci i j).intervalIntegrable _ _]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  rw [intervalIntegral.integral_const_mul]
  have h := integral_rpow_neg_le (one_le_mul_of_one_le_of_one_le (hn1 i) (hn1 j))
  rw [Real.log_mul (hn0 i).ne' (hn0 j).ne'] at h
  have hYY : Real.log (n i) + Real.log (n j) + 2 = Y i + Y j := by
    simp only [hYd]
    ring
  rw [hYY, ← le_div_iff₀ (add_pos (hY0 i) (hY0 j))] at h
  have hx0 : 0 ≤ x i * x j / (√(n i) * √(n j)) :=
    div_nonneg (mul_nonneg (hx _) (hx _)) (by positivity)
  refine (mul_le_mul_of_nonneg_left h hx0).trans (le_of_eq ?_)
  change _ = 4 / (√(n i) * √(n j) * (Y i + Y j)) * x i * x j
  simp only [div_eq_mul_inv, mul_inv]
  ring

/-- The bilinear form with kernel `schurKernel` is bounded: Schur test with the weights
`√n √(1 + log n)`, whose row sums are bounded by `sum_row_le`. -/
private theorem exists_sum_schurKernel_le : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (S : Finset (Nat.Primes →₀ ℕ)) (x : (Nat.Primes →₀ ℕ) → ℝ),
      ∑ i ∈ S, ∑ j ∈ S, schurKernel i j * x i * x j ≤ C * ∑ κ ∈ S, x κ ^ 2 := by
  obtain ⟨C, hC, hrow⟩ := sum_row_le
  refine ⟨C, hC, fun S x ↦ ?_⟩
  set n : (Nat.Primes →₀ ℕ) → ℝ := fun κ ↦ primeProd κ
  set Y : (Nat.Primes →₀ ℕ) → ℝ := fun κ ↦ 1 + Real.log (n κ) with hYd
  have hn1 : ∀ κ, 1 ≤ n κ := one_le_primeProd
  have hn0 : ∀ κ, 0 < n κ := fun κ ↦ zero_lt_one.trans_le (hn1 κ)
  have hY1 : ∀ κ, 1 ≤ Y κ := fun κ ↦ by
    simp only [hYd]
    linarith [Real.log_nonneg (hn1 κ)]
  have hY0 : ∀ κ, 0 < Y κ := fun κ ↦ zero_lt_one.trans_le (hY1 κ)
  set K : (Nat.Primes →₀ ℕ) → (Nat.Primes →₀ ℕ) → ℝ :=
    fun i j ↦ 4 / (√(n i) * √(n j) * (Y i + Y j))
  change ∑ i ∈ S, ∑ j ∈ S, K i j * x i * x j ≤ _
  have h := sum_sum_mul_le_of_schur S K
    (fun i _ j _ ↦ div_nonneg zero_le_four (mul_nonneg (by positivity)
      (add_pos (hY0 i) (hY0 j)).le))
    (fun i _ j _ ↦ by simp only [K, mul_comm (√(n i)), add_comm (Y i)])
    (fun i ↦ √(n i) * √(Y i))
    (fun i _ ↦ mul_pos (Real.sqrt_pos.2 (hn0 i)) (Real.sqrt_pos.2 (hY0 i))) C
    (fun i _ ↦ ?_) x x
  · rwa [mul_assoc, Real.mul_self_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at h
  · have hinj : InjOn primeProd S := fun a _ b _ hab ↦
      bijOn_primeProd.injOn (mem_univ a) (mem_univ b) hab
    have hr := hrow (Y i) (hY1 i) (S.image primeProd) fun m hm ↦ by
      obtain ⟨κ, -, rfl⟩ := Finset.mem_image.1 hm
      exact primeProd_ne_zero κ
    rw [Finset.sum_image hinj] at hr
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)) hr
    change K i j * (√(n i) * √(Y i)) / (√(n j) * √(Y j)) =
      4 * √(Y i) / (√(Y j) * (Y i + Y j)) / n j
    have := (Real.sqrt_pos.2 (hn0 i)).ne'
    have := (Real.sqrt_pos.2 (hn0 j)).ne'
    have := (Real.sqrt_pos.2 (hY0 j)).ne'
    have := (add_pos (hY0 i) (hY0 j)).ne'
    have := (hn0 j).ne'
    simp only [K]
    field_simp
    rw [Real.sq_sqrt (hn0 j).le]
    ring

/-- **Theorem 24**, the inequality: the integral of `|P|²` over the segment is bounded by the sum of
the squares of the coefficients. -/
theorem exists_segment_le : ∃ C : ℝ≥0, ∀ P : MvPolynomial Nat.Primes ℂ,
    ∫⁻ σ in Icc (0 : ℝ) 1, ‖polyFun P (bohrPoint (1 / 2 + (σ : ℂ)))‖ₑ ^ (2 : ℝ) ≤
      C * ∑ κ ∈ P.support, ‖P.coeff κ‖ₑ ^ 2 := by
  obtain ⟨C, hC, hschur⟩ := exists_sum_schurKernel_le
  refine ⟨C.toNNReal, fun P ↦ ?_⟩
  set S := P.support
  set x : (Nat.Primes →₀ ℕ) → ℝ := fun κ ↦ ‖P.coeff κ‖
  set f : ℝ → ℝ := fun σ ↦ (∑ κ ∈ S, x κ * (primeProd κ : ℝ) ^ (-(1 / 2 + σ))) ^ 2
  have hfc : Continuous f := by
    refine (continuous_finsetSum _ fun κ _ ↦ continuous_const.mul ?_).pow 2
    exact Continuous.rpow continuous_const (by fun_prop)
      fun _ ↦ Or.inl (zero_lt_one.trans_le (one_le_primeProd κ)).ne'
  have h1 : ∫⁻ σ in Icc (0 : ℝ) 1, ‖polyFun P (bohrPoint (1 / 2 + (σ : ℂ)))‖ₑ ^ (2 : ℝ) ≤
      ∫⁻ σ in Icc (0 : ℝ) 1, ENNReal.ofReal (f σ) := by
    refine lintegral_mono fun σ ↦ ?_
    have h := norm_polyFun_bohrPoint_le P (1 / 2 + σ)
    push_cast at h
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) zero_le_two,
      Real.rpow_two]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) h 2)
  have h2 : ∫⁻ σ in Icc (0 : ℝ) 1, ENNReal.ofReal (f σ) =
      ENNReal.ofReal (∫ σ in (0 : ℝ)..1, f σ) := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfc.integrableOn_Icc
      (Eventually.of_forall fun _ ↦ sq_nonneg _), integral_Icc_eq_integral_Ioc,
      intervalIntegral.integral_of_le zero_le_one]
  refine h1.trans (h2.trans_le ((ENNReal.ofReal_le_ofReal
    ((integral_sq_sum_le_schurKernel S x fun _ ↦ norm_nonneg _).trans (hschur S x))).trans
      (le_of_eq ?_)))
  rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine congrArg _ (Finset.sum_congr rfl fun κ _ ↦ ?_)
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

/-! ### The functions which show that the measure is not `L²`-Carleson -/

/-- The integer `q_+(κ) = ∏ p^{|κ_p|}`. -/
def absProd (κ : Nat.Primes →₀ ℤ) : ℕ := primeProd (κ.mapRange Int.natAbs Int.natAbs_zero)

/-- `q_+(κ) > 0`. -/
theorem absProd_pos (κ : Nat.Primes →₀ ℤ) : (0 : ℝ) < absProd κ :=
  zero_lt_one.trans_le (one_le_primeProd _)

/-- `Z(s) = ∑ N(α)^{-s}`, the zeta function as a sum over the exponents. -/
private def zetaSum (s : ℝ) : ℝ≥0∞ :=
  ∑' α : Nat.Primes →₀ ℕ, ENNReal.ofReal ((primeProd α : ℝ) ^ (-s))

/-- `W(s) = ∑ q_+(κ)^{-s}` over `κ ∈ ℤ^{(ℙ)}`. -/
private def absSum (s : ℝ) : ℝ≥0∞ :=
  ∑' κ : Nat.Primes →₀ ℤ, ENNReal.ofReal ((absProd κ : ℝ) ^ (-s))

/-- Pairs of exponents correspond to a greatest common divisor and a coprime pair. -/
private def gcdEquiv : (Nat.Primes →₀ ℕ) × (Nat.Primes →₀ ℕ) ≃
    (Nat.Primes →₀ ℕ) × (Nat.Primes →₀ ℤ) where
  toFun x := (x.1 ⊓ x.2,
    x.1.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero - x.2.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero)
  invFun y := (y.1 + y.2.mapRange Int.toNat Int.toNat_zero,
    y.1 + (-y.2).mapRange Int.toNat Int.toNat_zero)
  left_inv x := by
    refine Prod.ext (Finsupp.ext fun p ↦ ?_) (Finsupp.ext fun p ↦ ?_) <;>
      simp only [Finsupp.add_apply, Finsupp.inf_apply, Finsupp.mapRange_apply, Finsupp.neg_apply,
        Finsupp.sub_apply] <;> omega
  right_inv y := by
    refine Prod.ext (Finsupp.ext fun p ↦ ?_) (Finsupp.ext fun p ↦ ?_) <;>
      simp only [Finsupp.add_apply, Finsupp.inf_apply, Finsupp.mapRange_apply, Finsupp.neg_apply,
        Finsupp.sub_apply] <;> omega

/-- `ζ(s)² = ζ(2s) W(s)`. -/
private theorem zetaSum_mul_self (s : ℝ) : zetaSum s * zetaSum s = zetaSum (2 * s) * absSum s := by
  have hprod : ∀ {X Y : Type} (f : X → ℝ≥0∞) (g : Y → ℝ≥0∞),
      (∑' x, f x) * ∑' y, g y = ∑' z : X × Y, f z.1 * g z.2 := fun f g ↦ by
    rw [tsum_prod', ← ENNReal.tsum_mul_right]
    exact tsum_congr fun x ↦ ENNReal.tsum_mul_left.symm
  rw [zetaSum, zetaSum, absSum, hprod, hprod, ← gcdEquiv.symm.tsum_eq]
  refine tsum_congr fun ⟨g, κ⟩ ↦ ?_
  have key : ∀ a b c : Nat.Primes →₀ ℕ, a + b = g + g + c →
      (primeProd a : ℝ) ^ (-s) * (primeProd b : ℝ) ^ (-s) =
        (primeProd g : ℝ) ^ (-(2 * s)) * (primeProd c : ℝ) ^ (-s) := by
    intro a b c h
    have h' := congrArg (fun k ↦ (primeProd k : ℝ)) h
    simp only [primeProd_add, Nat.cast_mul] at h'
    rw [← Real.mul_rpow (by positivity) (by positivity), h',
      Real.mul_rpow (by positivity) (by positivity), neg_mul_eq_mul_neg, two_mul,
      Real.rpow_add (zero_lt_one.trans_le (one_le_primeProd g)),
      Real.mul_rpow (by positivity) (by positivity)]
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  refine congrArg _ (key _ _ (κ.mapRange Int.natAbs Int.natAbs_zero) (Finsupp.ext fun p ↦ ?_))
  change (g p + (κ p).toNat) + (g p + (-κ p).toNat) = g p + g p + (κ p).natAbs
  omega

/-- `Z` is the zeta function. -/
private theorem zetaSum_eq {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-s)) ∧
      zetaSum s = ENNReal.ofReal (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)) := by
  have hsum : Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) ^ (-s)) :=
    (summable_nat_add_iff 1).2 (Real.summable_nat_rpow.2 (by linarith))
  refine ⟨hsum, ?_⟩
  rw [ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hsum, zetaSum]
  exact tsum_comp_primeProd fun n : ℕ ↦ ENNReal.ofReal ((n : ℝ) ^ (-s))

/-- The bounds of the zeta function given by the integral test. -/
private theorem zeta_bounds {s : ℝ} (hs : 1 < s) :
    1 / (s - 1) ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s) ∧
      ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
  have hsum := (zetaSum_eq hs).1
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-s)) (Ici ((1 : ℕ) : ℝ)) := fun a ha b _ hab ↦
    Real.rpow_le_rpow_of_nonpos (zero_lt_one.trans_le (Nat.cast_one (R := ℝ) ▸ ha)) hab
      (by linarith)
  have hnn : ∀ t ∈ Ioi ((1 : ℕ) : ℝ), 0 ≤ t ^ (-s) := fun t ht ↦
    Real.rpow_nonneg ((Nat.cast_nonneg _).trans (le_of_lt ht)) _
  have hint : ∫ x in Ioi ((1 : ℕ) : ℝ), x ^ (-s) = 1 / (s - 1) := by
    rw [Nat.cast_one, integral_Ioi_rpow_of_lt (by linarith) one_pos, Real.one_rpow,
      show -s + 1 = -(s - 1) by ring, neg_div_neg_eq]
  constructor
  · rw [← hint]
    exact hanti.integral_le_tsum_comp_add 1 (Real.summable_nat_rpow.2 (by linarith)) hnn
  · have h := hanti.tsum_comp_add_le_integral 1
      (by rw [Nat.cast_one]; exact integrableOn_Ioi_rpow_of_lt (by linarith) one_pos) hnn
    rw [hsum.tsum_eq_zero_add, ← hint]
    exact add_le_add (by simp) h

/-- The upper bound of `W`. -/
private theorem absSum_le {s : ℝ} (hs : 1 < s) :
    absSum s ≤ ENNReal.ofReal ((1 + 1 / (s - 1)) ^ 2) := by
  have h1 : 1 ≤ zetaSum (2 * s) := by
    refine le_trans (le_of_eq ?_)
      (CompleteLattice.summable.le_tsum (0 : Nat.Primes →₀ ℕ) fun _ _ ↦ zero_le)
    simp [primeProd]
  have h2 : zetaSum s ≤ ENNReal.ofReal (1 + 1 / (s - 1)) := by
    rw [(zetaSum_eq hs).2]
    exact ENNReal.ofReal_le_ofReal (zeta_bounds hs).2
  have h0 : 0 ≤ 1 + 1 / (s - 1) := by
    have : 0 < s - 1 := by linarith
    positivity
  calc absSum s ≤ zetaSum (2 * s) * absSum s := le_mul_of_one_le_left zero_le h1
    _ = zetaSum s * zetaSum s := (zetaSum_mul_self s).symm
    _ ≤ _ := by
      rw [ENNReal.ofReal_pow h0, sq]
      exact mul_le_mul' h2 h2

/-- The lower bound of `W`. -/
private theorem le_absSum {s : ℝ} (hs : 1 < s) : ENNReal.ofReal ((s - 1)⁻¹ ^ 2 / 2) ≤ absSum s := by
  have h1 : zetaSum (2 * s) ≤ 2 := by
    have h2 : (1 : ℝ) < 2 * s := by linarith
    rw [(zetaSum_eq h2).2, ← ENNReal.ofReal_ofNat]
    refine ENNReal.ofReal_le_ofReal ((zeta_bounds h2).2.trans ?_)
    have : 1 / (2 * s - 1) ≤ 1 := by
      rw [div_le_one (by linarith)]
      linarith
    linarith
  have h3 : ENNReal.ofReal (s - 1)⁻¹ ≤ zetaSum s := by
    rw [(zetaSum_eq hs).2, ← one_div]
    exact ENNReal.ofReal_le_ofReal (zeta_bounds hs).1
  have h4 : ENNReal.ofReal ((s - 1)⁻¹ ^ 2) ≤ 2 * absSum s := by
    have : 0 < s - 1 := by linarith
    rw [ENNReal.ofReal_pow (by positivity), sq]
    exact (mul_le_mul' h3 h3).trans ((zetaSum_mul_self s).trans_le (mul_le_mul' h1 le_rfl))
  rw [ENNReal.ofReal_div_of_pos two_pos, ENNReal.ofReal_ofNat]
  exact ENNReal.div_le_of_le_mul' h4

/-- **Theorem 24**, the divergence. -/
theorem exists_segment_lt (C : ℝ≥0) : ∃ (ε : ℝ) (T : Finset (Nat.Primes →₀ ℤ)),
    C * ∑ κ ∈ T, ENNReal.ofReal ((absProd κ : ℝ) ^ (-(1 + 2 * ε))) <
      ∫⁻ σ in Icc (0 : ℝ) 1,
        ENNReal.ofReal ((∑ κ ∈ T, (absProd κ : ℝ) ^ (-(1 + ε + σ))) ^ 2) := by
  set ε : ℝ := 1 / (128 * (C + 1)) with hε
  have hε0 : 0 < ε := by positivity
  have hε2 : ε ≤ 1 / 2 := by
    rw [hε, div_le_div_iff₀ (by positivity) two_pos]
    linarith
  refine ⟨ε, ?_⟩
  by_contra hcon
  push Not at hcon
  set F : Finset (Nat.Primes →₀ ℤ) → ℝ → ℝ≥0∞ := fun T σ ↦
    (∑ κ ∈ T, ENNReal.ofReal ((absProd κ : ℝ) ^ (-(1 + ε + σ)))) ^ 2
  have hFm : ∀ T, Measurable (F T) := fun T ↦ by
    refine (Finset.measurable_sum _ fun κ _ ↦ ?_).pow_const 2
    exact (Continuous.rpow continuous_const (by fun_prop)
      fun _ ↦ Or.inl (absProd_pos κ).ne').measurable.ennreal_ofReal
  have hmono : Monotone F := fun S T h σ ↦
    pow_le_pow_left (Finset.sum_le_sum_of_subset h) 2
  have hsup : ∀ σ : ℝ, ⨆ T, F T σ = absSum (1 + ε + σ) ^ 2 := fun σ ↦ by
    rw [absSum, tsum_eq_iSup_sum]
    exact ((ENNReal.powOrderIso 2 two_ne_zero).map_iSup _).symm
  have h1 : ∫⁻ σ in Icc (0 : ℝ) 1, absSum (1 + ε + σ) ^ 2 ≤ C * absSum (1 + 2 * ε) := by
    simp only [← hsup]
    rw [lintegral_iSup_directed_of_measurable hFm hmono.directed_le]
    refine iSup_le fun T ↦ ?_
    have he : ∀ σ : ℝ, F T σ =
        ENNReal.ofReal ((∑ κ ∈ T, (absProd κ : ℝ) ^ (-(1 + ε + σ))) ^ 2) := fun σ ↦ by
      rw [ENNReal.ofReal_pow (Finset.sum_nonneg fun _ _ ↦ by positivity),
        ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ by positivity]
    simp only [he]
    exact (hcon T).trans
      (mul_le_mul' le_rfl (CompleteLattice.summable.sum_le_tsum _ fun _ _ ↦ zero_le))
  have h2 : ENNReal.ofReal (ε⁻¹ ^ 4 / 64 * ε) ≤
      ∫⁻ σ in Icc (0 : ℝ) 1, absSum (1 + ε + σ) ^ 2 := by
    refine le_trans ?_ (lintegral_mono_set (Icc_subset_Icc le_rfl (show ε ≤ 1 by linarith)))
    have hc : ∫⁻ _ in Icc (0 : ℝ) ε, ENNReal.ofReal (ε⁻¹ ^ 4 / 64) =
        ENNReal.ofReal (ε⁻¹ ^ 4 / 64 * ε) := by
      rw [setLIntegral_const, Real.volume_Icc, sub_zero, ← ENNReal.ofReal_mul (by positivity)]
    rw [← hc]
    refine setLIntegral_mono' measurableSet_Icc fun σ hσ ↦ ?_
    have hσ0 := hσ.1
    have h := le_absSum (s := 1 + ε + σ) (by linarith)
    refine le_trans ?_ (pow_le_pow_left h 2)
    rw [← ENNReal.ofReal_pow (by positivity), show 1 + ε + σ - 1 = ε + σ by ring]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : (2 * ε)⁻¹ ≤ (ε + σ)⁻¹ := inv_anti₀ (by positivity) (by linarith [hσ.2])
    have h4 := pow_le_pow_left₀ (by positivity) h3 4
    have h5 : ε⁻¹ ^ 4 / 64 = ((2 * ε)⁻¹ ^ 4) ^ 1 / 4 := by
      rw [mul_inv, pow_one, mul_pow]
      ring
    rw [h5, pow_one, div_pow, ← pow_mul]
    norm_num only
    linarith
  have h3 := h2.trans (h1.trans (mul_le_mul' le_rfl
    (absSum_le (s := 1 + 2 * ε) (by linarith))))
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_mul C.coe_nonneg,
    ENNReal.ofReal_le_ofReal_iff (by positivity), show 1 + 2 * ε - 1 = 2 * ε by ring] at h3
  have h4 : (1 + 1 / (2 * ε)) ^ 2 ≤ ε⁻¹ ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    have : 1 ≤ 1 / (2 * ε) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have h : 1 / (2 * ε) + 1 / (2 * ε) = ε⁻¹ := by
      field_simp
      norm_num
    linarith
  have h5 := h3.trans (mul_le_mul_of_nonneg_left h4 C.coe_nonneg)
  have h6 : ε⁻¹ ^ 4 / 64 * ε = ε⁻¹ ^ 2 * (ε⁻¹ / 64) := by
    have := hε0.ne'
    field_simp
  rw [h6, mul_comm (C : ℝ)] at h5
  have h7 := le_of_mul_le_mul_left h5 (by positivity)
  have h8 : ε⁻¹ = 128 * (C + 1) := by rw [hε, one_div, inv_inv]
  rw [h8] at h7
  linarith

end ContractiveBergman.Carleson
