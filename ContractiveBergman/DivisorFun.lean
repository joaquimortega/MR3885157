/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.MultiCoeff

/-!
# General divisor functions

The divisor functions `d_α` of Section 4 of Bayart, Brevig, Haimi, Ortega-Cerdà and Perfekt,
*Contractive inequalities for Bergman spaces and multiplicative Hankel forms*, defined through the
factorization by `d_α(∏ p^{κ_p}) = ∏ c_α(κ_p)`.

The exponents `κ` are in bijection with the positive integers. Since `d_α` is multiplicative, the
identities (19), `∑ d_α(n) n^{-s} = ζ(s)^α`, and (20), `d_α * d_β = d_{α+β}`, follow from the
corresponding facts on the coefficients `c_α(k)` at prime powers, (19) through Euler products. The
paper uses the asymptotic formula (26) for the partial sums of `d_α(n) / n`; here it is replaced by
the upper bound `e (1 + log x)^α`, proved with Rankin's trick. The file also has a Schur test for
finite sums, used for the bilinear forms of Theorems 10, 13 and 23, and the Dirichlet series of
`|μ|`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {α β : ℝ}

/-! ### Basic facts -/

/-- The embedding of the primes into the integers. -/
private def primesEmb : Nat.Primes ↪ ℕ := Function.Embedding.subtype _

private theorem primeProd_eq_prod_embDomain (κ : Nat.Primes →₀ ℕ) :
    primeProd κ = (κ.embDomain primesEmb).prod (· ^ ·) := by
  rw [Finsupp.prod_embDomain]
  rfl

private theorem factorization_primeProd (κ : Nat.Primes →₀ ℕ) :
    (primeProd κ).factorization = κ.embDomain primesEmb := by
  rw [primeProd_eq_prod_embDomain]
  refine Nat.factorization_prod_pow_eq_self fun p hp ↦ ?_
  rw [Finsupp.support_embDomain, Finset.mem_map] at hp
  obtain ⟨q, _, rfl⟩ := hp
  exact q.property

private theorem binomCoeff_nonneg (hα : 0 ≤ α) (j : ℕ) : 0 ≤ binomCoeff α j :=
  Finset.prod_nonneg fun _ _ ↦ by positivity

/-- `d_α(n) > 0` for `α > 0`. -/
theorem divisorFun_pos (hα : 0 < α) (n : ℕ) : 0 < divisorFun α n := by
  unfold divisorFun Finsupp.prod
  exact Finset.prod_pos fun _ _ ↦ binomCoeff_pos hα _

private theorem divisorFun_nonneg (hα : 0 ≤ α) (n : ℕ) : 0 ≤ divisorFun α n := by
  unfold divisorFun Finsupp.prod
  exact Finset.prod_nonneg fun _ _ ↦ binomCoeff_nonneg hα _

private theorem divisorFun_mul {m n : ℕ} (h : Nat.Coprime m n) (hm : m ≠ 0) (hn : n ≠ 0) :
    divisorFun α (m * n) = divisorFun α m * divisorFun α n := by
  rw [divisorFun, Nat.factorization_mul hm hn]
  exact Finsupp.prod_add_index_of_disjoint h.disjoint_primeFactors _

private theorem divisorFun_prime_pow {p : ℕ} (hp : p.Prime) (k : ℕ) :
    divisorFun α (p ^ k) = binomCoeff α k := by
  rw [divisorFun, hp.factorization_pow, Finsupp.prod_single_index]
  simp [binomCoeff]

private theorem divisorFun_one_right (α : ℝ) : divisorFun α 1 = 1 := by
  simp [divisorFun]

private theorem divisorFun_one_left (n : ℕ) : divisorFun 1 n = 1 := by
  unfold divisorFun Finsupp.prod
  refine Finset.prod_eq_one fun _ _ ↦ Finset.prod_eq_one fun j _ ↦ ?_
  rw [add_comm]
  exact div_self (by positivity)

/-- `d_α` as an arithmetic function. -/
private noncomputable def divisorArith (α : ℝ) : ArithmeticFunction ℝ :=
  ⟨fun n ↦ if n = 0 then 0 else divisorFun α n, rfl⟩

private theorem divisorArith_apply {n : ℕ} (hn : n ≠ 0) : divisorArith α n = divisorFun α n :=
  ite_eq_right hn

private theorem isMultiplicative_divisorArith (α : ℝ) : (divisorArith α).IsMultiplicative := by
  refine ArithmeticFunction.IsMultiplicative.iff_ne_zero.2 ⟨?_, fun hm hn h ↦ ?_⟩
  · rw [divisorArith_apply one_ne_zero, divisorFun_one_right]
  · rw [divisorArith_apply (mul_ne_zero hm hn), divisorArith_apply hm, divisorArith_apply hn,
      divisorFun_mul h hm hn]

private theorem divisorArith_mul (α β : ℝ) :
    divisorArith α * divisorArith β = divisorArith (α + β) := by
  refine (ArithmeticFunction.IsMultiplicative.eq_iff_eq_on_prime_powers _
    ((isMultiplicative_divisorArith α).mul (isMultiplicative_divisorArith β)) _
    (isMultiplicative_divisorArith _)).2 fun p k hp ↦ ?_
  have h0 : ∀ i, p ^ i ≠ 0 := fun i ↦ pow_ne_zero i hp.ne_zero
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal
    (fun a b ↦ divisorArith α a * divisorArith β b), Nat.sum_divisors_prime_pow hp,
    divisorArith_apply (h0 k), divisorFun_prime_pow hp, ← sum_antidiagonal_binomCoeff,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ binomCoeff α a * binomCoeff β b)]
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hi
  rw [Nat.pow_div hi hp.pos, divisorArith_apply (h0 _), divisorArith_apply (h0 _),
    divisorFun_prime_pow hp, divisorFun_prime_pow hp]

/-! ### The Euler product -/

private theorem summable_nat_rpow_neg {s : ℝ} (hs : 1 < s) :
    Summable fun n : ℕ ↦ (n : ℝ) ^ (-s) :=
  Real.summable_nat_rpow.2 (by linarith)

private theorem prime_rpow_neg_lt_one {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0 < s) :
    (p : ℝ) ^ (-s) < 1 :=
  Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast hp.one_lt) (neg_neg_of_pos hs)

private theorem pow_rpow_neg (p k : ℕ) (s : ℝ) :
    ((p ^ k : ℕ) : ℝ) ^ (-s) = ((p : ℝ) ^ (-s)) ^ k := by
  rw [Nat.cast_pow, Real.rpow_pow_comm p.cast_nonneg]

/-- The terms of `∑ d_α(n) n^{-s}` are multiplicative. -/
private theorem divisorFun_mul_rpow (α : ℝ) {s : ℝ} (hs : 0 < s) {m n : ℕ} (h : Nat.Coprime m n) :
    divisorFun α (m * n) * ((m * n : ℕ) : ℝ) ^ (-s) =
      (divisorFun α m * (m : ℝ) ^ (-s)) * (divisorFun α n * (n : ℝ) ^ (-s)) := by
  rcases eq_or_ne m 0 with rfl | hm
  · simp [Real.zero_rpow (neg_ne_zero.2 hs.ne')]
  rcases eq_or_ne n 0 with rfl | hn
  · simp [Real.zero_rpow (neg_ne_zero.2 hs.ne')]
  rw [divisorFun_mul h hm hn, Nat.cast_mul, Real.mul_rpow m.cast_nonneg n.cast_nonneg]
  ring

/-- The local factor of `∑ d_α(n) n^{-s}`. -/
private theorem hasSum_divisorFun_prime_pow (α : ℝ) {p : ℕ} (hp : p.Prime) {s : ℝ} (hs : 0 < s) :
    HasSum (fun k ↦ divisorFun α (p ^ k) * ((p ^ k : ℕ) : ℝ) ^ (-s))
      ((1 - (p : ℝ) ^ (-s)) ^ (-α)) := by
  have h1 := prime_rpow_neg_lt_one hp hs
  have h0 : 0 ≤ (p : ℝ) ^ (-s) := by positivity
  rw [← Complex.hasSum_ofReal, Complex.ofReal_cpow (sub_nonneg.2 h1.le)]
  have := hasSum_binomCoeff α (w := (((p : ℝ) ^ (-s) : ℝ) : ℂ))
    (by rwa [Complex.norm_real, Real.norm_of_nonneg h0])
  simp only [divisorFun_prime_pow hp, pow_rpow_neg]
  push_cast at this ⊢
  exact this

/-- `∑ d_α(n) n^{-s}` over the `N`-smooth numbers is a finite product. -/
private theorem hasSum_smoothNumbers_divisorFun (α : ℝ) {s : ℝ} (hs : 0 < s) (N : ℕ) :
    HasSum (fun m : N.smoothNumbers ↦ divisorFun α m * ((m : ℕ) : ℝ) ^ (-s))
      (∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-s)) ^ (-α)) := by
  have h := EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum
    (f := fun n : ℕ ↦ divisorFun α n * (n : ℝ) ^ (-s)) (by simp [divisorFun_one_right])
    (fun hmn ↦ divisorFun_mul_rpow α hs hmn)
    (fun hp ↦ (hasSum_divisorFun_prime_pow α hp hs).summable.norm) N
  rw [Finset.prod_congr rfl fun p hp ↦
    (hasSum_divisorFun_prime_pow α (Nat.prime_of_mem_primesBelow hp) hs).tsum_eq] at h
  exact h.2

private theorem prod_primesBelow_le {s : ℝ} (hs : 1 < s) (N : ℕ) :
    ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-s)) ^ (-1 : ℝ) ≤ ∑' n : ℕ, (n : ℝ) ^ (-s) := by
  have h := hasSum_smoothNumbers_divisorFun 1 (zero_lt_one.trans hs) N
  simp only [divisorFun_one_left, one_mul] at h
  rw [← h.tsum_eq]
  exact (summable_nat_rpow_neg hs).tsum_subtype_le _ _ (fun _ ↦ by positivity)

/-- The partial sums of `∑ d_α(n) n^{-s}` are bounded by `ζ(s)^α`. -/
private theorem sum_divisorFun_rpow_le (hα : 0 ≤ α) {s : ℝ} (hs : 1 < s) (t : Finset ℕ)
    (ht : ∀ n ∈ t, n ≠ 0) :
    ∑ n ∈ t, divisorFun α n * (n : ℝ) ^ (-s) ≤ (∑' n : ℕ, (n : ℝ) ^ (-s)) ^ α := by
  set N := t.sup id + 1
  have hs0 : 0 < s := zero_lt_one.trans hs
  have h := hasSum_smoothNumbers_divisorFun α hs0 N
  have hmem : ∀ n ∈ t, n ∈ N.smoothNumbers := fun n hn ↦
    Nat.mem_smoothNumbers_of_lt (Nat.pos_of_ne_zero (ht n hn))
      (Nat.lt_succ_of_le (Finset.le_sup (f := id) hn))
  have h1 : ∀ p ∈ N.primesBelow, 0 ≤ 1 - (p : ℝ) ^ (-s) := fun p hp ↦
    sub_nonneg.2 (prime_rpow_neg_lt_one (Nat.prime_of_mem_primesBelow hp) hs0).le
  calc ∑ n ∈ t, divisorFun α n * (n : ℝ) ^ (-s)
      = ∑ m ∈ t.subtype (· ∈ N.smoothNumbers), divisorFun α m * ((m : ℕ) : ℝ) ^ (-s) := by
        rw [Finset.sum_subtype_of_mem (fun n ↦ divisorFun α n * (n : ℝ) ^ (-s)) hmem]
    _ ≤ ∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-s)) ^ (-α) :=
        sum_le_hasSum _ (fun _ _ ↦ mul_nonneg (divisorFun_nonneg hα _) (by positivity)) h
    _ = (∏ p ∈ N.primesBelow, (1 - (p : ℝ) ^ (-s)) ^ (-1 : ℝ)) ^ α := by
        rw [← Real.finsetProd_rpow _ _ fun p hp ↦ Real.rpow_nonneg (h1 p hp) _]
        refine Finset.prod_congr rfl fun p hp ↦ ?_
        rw [← Real.rpow_mul (h1 p hp), neg_one_mul]
    _ ≤ _ := Real.rpow_le_rpow
        (Finset.prod_nonneg fun p hp ↦ Real.rpow_nonneg (h1 p hp) _)
        (prod_primesBelow_le hs N) hα

private theorem tsum_nat_rpow_neg_le {s : ℝ} (hs : 1 < s) :
    ∑' n : ℕ, (n : ℝ) ^ (-s) ≤ 1 + 1 / (s - 1) := by
  have : 0 < s - 1 := by linarith
  refine Real.tsum_le_of_sum_range_le (fun _ ↦ by positivity) fun N ↦ ?_
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (Nat.le_add_right N 2))
    fun _ _ _ ↦ by positivity).trans ?_
  have hanti : AntitoneOn (fun x : ℝ ↦ x ^ (-s)) (Icc ((1 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ)) :=
    fun a ha b _ hab ↦ Real.rpow_le_rpow_of_nonpos
      (lt_of_lt_of_le (by simp) ha.1) hab (by linarith)
  have h := hanti.sum_le_integral_Ico (Nat.le_add_left 1 N)
  have h0 : (0 : ℝ) ∉ uIcc ((1 : ℕ) : ℝ) ((N + 1 : ℕ) : ℝ) := by
    rw [uIcc_of_le (by exact_mod_cast Nat.le_add_left 1 N)]
    exact fun h ↦ by norm_num at h
  rw [integral_rpow (Or.inr ⟨by linarith, h0⟩)] at h
  have hI : (((N + 1 : ℕ) : ℝ) ^ (-s + 1) - ((1 : ℕ) : ℝ) ^ (-s + 1)) / (-s + 1) ≤
      1 / (s - 1) := by
    rw [Nat.cast_one, Real.one_rpow, show -s + 1 = -(s - 1) by ring, div_neg, ← neg_div, neg_sub]
    gcongr
    exact sub_le_self _ (by positivity)
  rw [Finset.sum_range_succ', Finset.sum_range_succ', Nat.cast_zero,
    Real.zero_rpow (by linarith : -s ≠ 0), add_zero, zero_add, Nat.cast_one, Real.one_rpow,
    add_comm]
  rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel] at h
  refine add_le_add le_rfl (le_trans (le_of_eq ?_) (h.trans hI))
  exact Finset.sum_congr rfl fun i _ ↦ by rw [add_comm 1 i]

/-! ### The statements -/

/-- `κ ↦ ∏ p^{κ_p}` is a bijection onto the positive integers. -/
theorem bijOn_primeProd : BijOn primeProd univ {n | n ≠ 0} := by
  refine ⟨fun κ _ ↦ ?_, fun a _ b _ hab ↦ ?_, fun n hn ↦ ?_⟩
  · exact Finset.prod_ne_zero_iff.2 fun p _ ↦ pow_ne_zero _ p.prop.ne_zero
  · refine Finsupp.embDomain_injective primesEmb ?_
    rw [← factorization_primeProd, ← factorization_primeProd, hab]
  · have hrange : (n.factorization.support : Set ℕ) ⊆ Set.range primesEmb := fun p hp ↦
      ⟨⟨p, Nat.prime_of_mem_primeFactors hp⟩, rfl⟩
    refine ⟨n.factorization.comapDomain primesEmb primesEmb.injective.injOn, mem_univ _, ?_⟩
    rw [primeProd_eq_prod_embDomain, Finsupp.embDomain_comapDomain hrange]
    exact Nat.prod_factorization_pow_eq_self hn

/-- `c_α(κ(n)) = d_α(n)`. -/
theorem divisorFun_primeProd (α : ℝ) (κ : Nat.Primes →₀ ℕ) :
    divisorFun α (primeProd κ) = multiCoeff α κ := by
  rw [divisorFun, factorization_primeProd, Finsupp.prod_embDomain]
  rfl

/-- Formula (19), for real `s > 1`. -/
theorem hasSum_divisorFun (hα : 0 ≤ α) {s : ℝ} (hs : 1 < s) :
    HasSum (fun n : ℕ ↦ divisorFun α (n + 1) * ((n + 1 : ℕ) : ℝ) ^ (-s))
      ((∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)) ^ α) := by
  set f : ℕ → ℝ := fun n ↦ divisorFun α n * (n : ℝ) ^ (-s) with hf
  have hs0 : 0 < s := zero_lt_one.trans hs
  have hf0 : f 0 = 0 := by simp [hf, Real.zero_rpow (neg_ne_zero.2 hs0.ne')]
  have hfnn : ∀ n, 0 ≤ f n := fun n ↦ mul_nonneg (divisorFun_nonneg hα _) (by positivity)
  have hsum : Summable f := by
    refine summable_of_sum_le (c := (∑' n : ℕ, (n : ℝ) ^ (-s)) ^ α) (fun n ↦ hfnn n) fun t ↦ ?_
    rw [← Finset.sum_erase t hf0]
    exact sum_divisorFun_rpow_le hα hs _ fun n hn ↦ Finset.ne_of_mem_erase hn
  have hzsum := summable_nat_rpow_neg hs
  have hz : (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-s)) = ∑' n : ℕ, (n : ℝ) ^ (-s) := by
    rw [hzsum.tsum_eq_zero_add, Nat.cast_zero, Real.zero_rpow (neg_ne_zero.2 hs0.ne'), zero_add]
  have hzpos : 0 < ∑' n : ℕ, (n : ℝ) ^ (-s) :=
    hzsum.tsum_pos (fun _ ↦ by positivity) 1 (by simp)
  -- the Euler products of `ζ` and of the series of `d_β`
  have hprod : ∀ β : ℝ, Summable (fun n : ℕ ↦ divisorFun β n * (n : ℝ) ^ (-s)) →
      HasProd (fun p : Nat.Primes ↦ (1 - (p : ℝ) ^ (-s)) ^ (-β))
        (∑' n : ℕ, divisorFun β n * (n : ℝ) ^ (-s)) := by
    intro β hβ
    have h := EulerProduct.eulerProduct_hasProd
      (f := fun n : ℕ ↦ divisorFun β n * (n : ℝ) ^ (-s)) (by simp [divisorFun_one_right])
      (fun h ↦ divisorFun_mul_rpow β hs0 h) hβ.norm
      (by simp [Real.zero_rpow (neg_ne_zero.2 hs0.ne')])
    exact h.congr_fun fun p ↦ (hasSum_divisorFun_prime_pow β p.prop hs0).tsum_eq.symm
  have h1 := hprod 1 (by simpa only [divisorFun_one_left, one_mul] using hzsum)
  simp only [divisorFun_one_left, one_mul] at h1
  have h2 : HasProd (fun p : Nat.Primes ↦ (1 - (p : ℝ) ^ (-s)) ^ (-α))
      ((∑' n : ℕ, (n : ℝ) ^ (-s)) ^ α) := by
    have hnn : ∀ p : Nat.Primes, 0 ≤ 1 - (p : ℝ) ^ (-s) := fun p ↦
      sub_nonneg.2 (prime_rpow_neg_lt_one p.prop hs0).le
    refine (Filter.Tendsto.rpow_const h1 (Or.inl hzpos.ne')).congr fun t ↦ ?_
    rw [← Real.finsetProd_rpow _ _ fun p _ ↦ Real.rpow_nonneg (hnn p) _]
    refine Finset.prod_congr rfl fun p _ ↦ ?_
    rw [← Real.rpow_mul (hnn p), neg_one_mul]
  have htsum : ∑' n, f n = (∑' n : ℕ, (n : ℝ) ^ (-s)) ^ α := (hprod α hsum).unique h2
  rw [hz, ← htsum]
  have := (hasSum_nat_add_iff' (f := f) 1).2 hsum.hasSum
  simpa only [Finset.sum_range_one, hf0, sub_zero] using this

/-- Formula (20); in the paper `d_{αβ}` is a misprint for `d_{α+β}`. -/
theorem sum_divisorsAntidiagonal_divisorFun (α β : ℝ) {l : ℕ} (hl : l ≠ 0) :
    ∑ x ∈ l.divisorsAntidiagonal, divisorFun α x.1 * divisorFun β x.2 = divisorFun (α + β) l := by
  rw [← divisorArith_apply hl, ← divisorArith_mul, ArithmeticFunction.mul_apply]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have h := Nat.ne_zero_of_mem_divisorsAntidiagonal hx
  rw [divisorArith_apply h.1, divisorArith_apply h.2]

/-- `d_2` is the usual divisor function. -/
theorem divisorFun_two {n : ℕ} (hn : n ≠ 0) : divisorFun 2 n = n.divisors.card := by
  rw [show (2 : ℝ) = 1 + 1 by norm_num, ← sum_divisorsAntidiagonal_divisorFun 1 1 hn]
  simp only [divisorFun_one_left, mul_one, Finset.sum_const, nsmul_eq_mul]
  rw [← Nat.map_div_right_divisors, Finset.card_map]

/-- For an integer `k`, `d_k(n)` is the number of ways to write `n` as a product of `k` positive
integers. -/
theorem divisorFun_natCast (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    divisorFun k n = Nat.card {x : Fin k → ℕ // ∏ i, x i = n} := by
  induction k generalizing n with
  | zero =>
    rcases eq_or_ne n 1 with rfl | h1
    · have : Unique {x : Fin 0 → ℕ // ∏ i, x i = 1} :=
        ⟨⟨⟨Fin.elim0, by simp⟩⟩, fun x ↦ Subtype.ext (Subsingleton.elim _ _)⟩
      rw [divisorFun_one_right, Nat.card_unique, Nat.cast_one]
    · have : IsEmpty {x : Fin 0 → ℕ // ∏ i, x i = n} :=
        ⟨fun x ↦ h1 (by simpa using x.property.symm)⟩
      rw [Nat.card_of_isEmpty, Nat.cast_zero]
      obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.2 (show 1 < n by omega)
      rw [← Nat.support_factorization] at hp
      refine Finset.prod_eq_zero hp ?_
      obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Finsupp.mem_support_iff.1 hp)
      simp only [hm]
      exact Finset.prod_eq_zero (Finset.mem_range.2 m.succ_pos) (by simp)
  | succ k ih =>
    have hfin : ∀ b : ℕ, b ≠ 0 → Finite {x : Fin k → ℕ // ∏ i, x i = b} := fun b hb ↦ by
      refine Finite.of_injective
        (β := Fin k → b.divisors) (fun x i ↦ ⟨x.val i, Nat.mem_divisors.2 ⟨?_, hb⟩⟩)
        fun x y h ↦ Subtype.ext (funext fun i ↦ congrArg Subtype.val (congrFun h i))
      exact (Finset.dvd_prod_of_mem x.val (Finset.mem_univ i)).trans (dvd_of_eq x.property)
    have hfin' : ∀ y : n.divisorsAntidiagonal, Finite {x : Fin k → ℕ // ∏ i, x i = y.val.2} :=
      fun y ↦ hfin _ (Nat.ne_zero_of_mem_divisorsAntidiagonal y.property).2
    let e : {x : Fin (k + 1) → ℕ // ∏ i, x i = n} ≃
        Σ y : n.divisorsAntidiagonal, {x : Fin k → ℕ // ∏ i, x i = y.val.2} :=
      { toFun := fun x ↦ ⟨⟨(x.val 0, ∏ i, Fin.tail x.val i), Nat.mem_divisorsAntidiagonal.2
          ⟨(Fin.prod_univ_succ x.val).symm.trans x.property, hn⟩⟩, ⟨Fin.tail x.val, rfl⟩⟩
        invFun := fun z ↦ ⟨Fin.cons z.1.val.1 z.2.val, by
          rw [Fin.prod_cons, z.2.property]
          exact (Nat.mem_divisorsAntidiagonal.1 z.1.property).1⟩
        left_inv := fun x ↦ Subtype.ext (Fin.cons_self_tail x.val)
        right_inv := by
          rintro ⟨⟨⟨a, b⟩, hy⟩, ⟨x, hx⟩⟩
          dsimp only at hx
          subst hx
          rfl }
    rw [Nat.card_congr e, Nat.card_sigma, Nat.cast_sum, Nat.cast_succ, add_comm,
      ← sum_divisorsAntidiagonal_divisorFun 1 k hn,
      ← Finset.sum_coe_sort n.divisorsAntidiagonal]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [divisorFun_one_left, one_mul, ih (Nat.ne_zero_of_mem_divisorsAntidiagonal y.property).2]

/-- `d_α(n) = α^{Ω(n)}` when `n` is square-free. -/
theorem divisorFun_of_squarefree {n : ℕ} (hn : Squarefree n) :
    divisorFun α n = α ^ ArithmeticFunction.cardFactors n := by
  rw [← (ArithmeticFunction.cardDistinctFactors_eq_cardFactors_iff_squarefree
    hn.ne_zero).2 hn, ArithmeticFunction.cardDistinctFactors_eq_length_dedup_primeFactorsList,
    ← List.card_toFinset,
    Nat.toFinset_factors, divisorFun, Finsupp.prod, Nat.support_factorization,
    ← Finset.prod_const]
  refine Finset.prod_congr rfl fun p hp ↦ ?_
  have h1 : n.factorization p = 1 := le_antisymm (hn.natFactorization_le_one p)
    (Nat.Prime.factorization_pos_of_dvd (Nat.prime_of_mem_primeFactors hp) hn.ne_zero
      (Nat.dvd_of_mem_primeFactors hp))
  simp [h1, binomCoeff]

/-- `d_4 ≤ d³`, used in Theorem 17. -/
theorem divisorFun_four_le (n : ℕ) : divisorFun 4 n ≤ divisorFun 2 n ^ 3 := by
  rcases eq_or_ne n 0 with rfl | hn
  · simp [divisorFun]
  obtain ⟨κ, -, rfl⟩ := bijOn_primeProd.surjOn hn
  rw [divisorFun_primeProd, divisorFun_primeProd]
  exact multiCoeff_four_le κ

/-- An elementary bound that replaces the asymptotic formula (26). -/
theorem sum_divisorFun_div_le (hα : 0 ≤ α) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, divisorFun α n / n ≤ Real.exp 1 * (1 + Real.log x) ^ α := by
  rcases hx.eq_or_lt with rfl | hx1
  · simp [divisorFun_one_right]
  set L := Real.log x with hL
  have hL0 : 0 < L := Real.log_pos hx1
  have hs : 1 < 1 + 1 / L := lt_add_of_pos_right _ (by positivity)
  have h1 : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      divisorFun α n / n ≤ Real.exp 1 * (divisorFun α n * (n : ℝ) ^ (-(1 + 1 / L))) := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hnx : (n : ℝ) ≤ x := (Nat.le_floor_iff (by linarith)).1 hn.2
    have he : (n : ℝ) ^ (1 / L) ≤ Real.exp 1 := by
      refine (Real.rpow_le_rpow hn0.le hnx (by positivity)).trans_eq ?_
      rw [Real.rpow_def_of_pos (by linarith), ← hL, mul_one_div_cancel hL0.ne']
    have hinv : (n : ℝ)⁻¹ = (n : ℝ) ^ (-(1 + 1 / L)) * (n : ℝ) ^ (1 / L) := by
      rw [← Real.rpow_add hn0, ← Real.rpow_neg_one]
      congr 1
      ring
    rw [div_eq_mul_inv, hinv, ← mul_assoc, mul_comm (Real.exp 1)]
    exact mul_le_mul_of_nonneg_left he
      (mul_nonneg (divisorFun_nonneg hα _) (by positivity))
  refine (Finset.sum_le_sum h1).trans ?_
  rw [← Finset.mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_divisorFun_rpow_le hα hs _ fun n hn ↦
    Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hn).1).trans ?_
  refine Real.rpow_le_rpow (tsum_nonneg fun _ ↦ by positivity)
    ((tsum_nat_rpow_neg_le hs).trans_eq ?_) hα
  rw [add_sub_cancel_left, one_div_one_div]

/-- The sums of `d_{α+1}`. -/
theorem sum_divisorFun_add_one_le (hα : 0 ≤ α) {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, divisorFun (α + 1) n ≤ Real.exp 1 * x * (1 + Real.log x) ^ α := by
  have hx0 : 0 ≤ x := by linarith
  have h1 : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, divisorFun (α + 1) n =
      ∑ n ∈ Finset.Ioc 0 ⌊x⌋₊,
        (divisorArith α * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) n := by
    have hz : (ArithmeticFunction.zeta : ArithmeticFunction ℝ) = divisorArith 1 := by
      ext n
      rcases eq_or_ne n 0 with rfl | hn
      · simp
      · rw [divisorArith_apply hn, divisorFun_one_left, ArithmeticFunction.natCoe_apply,
          ArithmeticFunction.zeta_apply_ne hn, Nat.cast_one]
    rw [hz, divisorArith_mul, ← Finset.Icc_add_one_left_eq_Ioc]
    refine Finset.sum_congr rfl fun n hn ↦ (divisorArith_apply ?_).symm
    exact Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hn).1
  rw [h1, ArithmeticFunction.sum_Ioc_mul_zeta_eq_sum, ← Finset.Icc_add_one_left_eq_Ioc, zero_add]
  have h2 : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊,
      divisorArith α n * ((⌊x⌋₊ / n : ℕ) : ℝ) ≤ x * (divisorFun α n / n) := by
    intro n hn
    have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hn).1
    rw [divisorArith_apply hn0, mul_div_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (divisorFun_nonneg hα _)
    exact Nat.cast_div_le.trans (div_le_div_of_nonneg_right (Nat.floor_le hx0) n.cast_nonneg)
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.mul_sum, mul_comm (Real.exp 1), mul_assoc]
  exact mul_le_mul_of_nonneg_left (sum_divisorFun_div_le hα hx) hx0

/-- The sum of `d_α(n) / n` over the blocks `2^j ≤ 1 + log n < 2^{j+1}`. -/
theorem sum_divisorFun_block_le (hα : 0 ≤ α) (j : ℕ) (s : Finset ℕ)
    (hs : ∀ n ∈ s, n ≠ 0 ∧ 1 + Real.log n < 2 ^ (j + 1)) :
    ∑ n ∈ s, divisorFun α n / n ≤ Real.exp 1 * (2 ^ (j + 1)) ^ α := by
  have h2 : (1 : ℝ) ≤ 2 ^ (j + 1) := one_le_pow₀ one_le_two
  set x := Real.exp (2 ^ (j + 1) - 1) with hx
  have hx1 : 1 ≤ x := Real.one_le_exp (by linarith)
  have hsub : s ⊆ Finset.Icc 1 ⌊x⌋₊ := fun n hn ↦ by
    obtain ⟨hn0, hlog⟩ := hs n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    refine Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hn0, Nat.le_floor ?_⟩
    rw [hx, ← Real.log_le_iff_le_exp hnpos]
    linarith
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
    div_nonneg (divisorFun_nonneg hα _) n.cast_nonneg).trans
    ((sum_divisorFun_div_le hα hx1).trans_eq ?_)
  rw [hx, Real.log_exp, add_sub_cancel]

/-- An elementary Schur test for sums over the integers. -/
theorem sum_sum_mul_le_of_schur {κ : Type*} (s : Finset κ) (K : κ → κ → ℝ)
    (hK : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j) (hsymm : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i) (g : κ → ℝ)
    (hg : ∀ i ∈ s, 0 < g i) (C : ℝ) (h : ∀ i ∈ s, ∑ j ∈ s, K i j * g i / g j ≤ C) (x y : κ → ℝ) :
    ∑ i ∈ s, ∑ j ∈ s, K i j * x i * y j ≤ C * √(∑ i ∈ s, x i ^ 2) * √(∑ i ∈ s, y i ^ 2) := by
  rcases s.eq_empty_or_nonempty with rfl | ⟨i0, hi0⟩
  · simp
  have hC : 0 ≤ C := le_trans (Finset.sum_nonneg fun j hj ↦
    div_nonneg (mul_nonneg (hK _ hi0 _ hj) (hg _ hi0).le) (hg _ hj).le) (h i0 hi0)
  set X := ∑ i ∈ s, x i ^ 2
  set Y := ∑ i ∈ s, y i ^ 2
  have hX : 0 ≤ X := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hY : 0 ≤ Y := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have cs := Finset.sum_mul_sq_le_sq_mul_sq (s ×ˢ s)
    (fun q ↦ √(K q.1 q.2 * g q.1 / g q.2) * x q.1) (fun q ↦ √(K q.1 q.2 * g q.2 / g q.1) * y q.2)
  have e1 : ∑ q ∈ s ×ˢ s, (√(K q.1 q.2 * g q.1 / g q.2) * x q.1) *
      (√(K q.1 q.2 * g q.2 / g q.1) * y q.2) = ∑ i ∈ s, ∑ j ∈ s, K i j * x i * y j := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun j hj ↦ ?_
    have a := hg i hi; have b := hg j hj; have k := hK i hi j hj
    have : √(K i j * g i / g j) * √(K i j * g j / g i) = K i j := by
      rw [← Real.sqrt_mul (by positivity)]
      rw [show K i j * g i / g j * (K i j * g j / g i) = K i j ^ 2 by field_simp]
      exact Real.sqrt_sq k
    simp only
    linear_combination x i * y j * this
  have e2 : ∑ q ∈ s ×ˢ s, (√(K q.1 q.2 * g q.1 / g q.2) * x q.1) ^ 2 ≤ C * X := by
    rw [Finset.sum_product, Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    calc _ = (∑ j ∈ s, K i j * g i / g j) * x i ^ 2 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j hj ↦ ?_
          have a := hg i hi; have b := hg j hj; have k := hK i hi j hj
          rw [mul_pow, Real.sq_sqrt (by positivity)]
      _ ≤ _ := mul_le_mul_of_nonneg_right (h i hi) (sq_nonneg _)
  have e3 : ∑ q ∈ s ×ˢ s, (√(K q.1 q.2 * g q.2 / g q.1) * y q.2) ^ 2 ≤ C * Y := by
    rw [Finset.sum_product_right, Finset.mul_sum]
    refine Finset.sum_le_sum fun j hj ↦ ?_
    calc _ = (∑ i ∈ s, K j i * g j / g i) * y j ^ 2 := by
          rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
          have a := hg i hi; have b := hg j hj; have k := hK i hi j hj
          rw [mul_pow, Real.sq_sqrt (by positivity), hsymm i hi j hj]
      _ ≤ _ := mul_le_mul_of_nonneg_right (h j hj) (sq_nonneg _)
  rw [e1] at cs
  refine le_of_abs_le (abs_le_of_sq_le_sq (cs.trans ((mul_le_mul e2 e3
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)).trans (le_of_eq ?_)))
    (by positivity))
  rw [mul_pow, mul_pow, Real.sq_sqrt hX, Real.sq_sqrt hY]; ring

/-- The Euler product `∑ |μ(n)| n^{-s} = ∏ (1 + p^{-s})`. The proof follows
`TauCeti.LSeries_moebius_sq_eulerProduct_hasProd` (Apache-2.0). -/
private theorem hasProd_abs_moebius {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun p : Nat.Primes ↦ 1 + (p : ℂ) ^ (-s))
      (∑' n : ℕ, ((|ArithmeticFunction.moebius n| : ℤ) : ℂ) * (n : ℂ) ^ (-s)) ∧
    Summable fun n : ℕ ↦ ((|ArithmeticFunction.moebius n| : ℤ) : ℂ) * (n : ℂ) ^ (-s) := by
  set f : ℕ → ℂ := fun n ↦ ((|ArithmeticFunction.moebius n| : ℤ) : ℂ) * (n : ℂ) ^ (-s) with hf
  have hsum : Summable fun n ↦ ‖f n‖ := by
    refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun n ↦ ?_)
      (summable_nat_rpow_neg hs)
    rcases eq_or_ne n 0 with rfl | hn
    · simp [hf, Real.zero_rpow (neg_ne_zero.2 (zero_lt_one.trans hs).ne')]
    rw [hf, norm_mul, Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn), Complex.neg_re,
      Complex.norm_intCast]
    exact mul_le_of_le_one_left (by positivity)
      (by exact_mod_cast (abs_abs _).trans_le ArithmeticFunction.abs_moebius_le_one)
  have hlocal (p : Nat.Primes) : ∑' e : ℕ, f ((p : ℕ) ^ e) = 1 + (p : ℂ) ^ (-s) := by
    rw [tsum_eq_sum (s := {0, 1})]
    · simp [hf, ArithmeticFunction.moebius_apply_prime p.prop]
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at he
      simp [hf, ArithmeticFunction.moebius_apply_prime_pow p.prop he.1, he.2]
  have h := EulerProduct.eulerProduct_hasProd (f := f) (by simp [hf])
    (fun {m n} hmn ↦ by
      simp only [hf]
      rw [ArithmeticFunction.isMultiplicative_moebius.map_mul_of_coprime hmn, abs_mul,
        Nat.cast_mul, Complex.natCast_mul_cpow]
      push_cast
      ring) hsum
    (by simp [hf])
  exact ⟨h.congr_fun fun p ↦ (hlocal p).symm, hsum.of_norm⟩

/-- The remark after Theorem 12: `∑ |μ(n)| n^{-s} = ζ(s) / ζ(2s)`. -/
theorem hasSum_abs_moebius {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ ↦ ((|ArithmeticFunction.moebius n| : ℤ) : ℂ) * (n : ℂ) ^ (-s))
      (riemannZeta s / riemannZeta (2 * s)) := by
  obtain ⟨hprod, hsum⟩ := hasProd_abs_moebius hs
  have hs2 : 1 < (2 * s).re := by
    simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
    linarith
  have hz : riemannZeta (2 * s) ≠ 0 := riemannZeta_ne_zero_of_one_lt_re hs2
  have hfactor (p : Nat.Primes) :
      (1 - (p : ℂ) ^ (-(2 * s)))⁻¹ * (1 + (p : ℂ) ^ (-s)) = (1 - (p : ℂ) ^ (-s))⁻¹ := by
    have hexp : (p : ℂ) ^ (-(2 * s)) = ((p : ℂ) ^ (-s)) ^ 2 := by
      rw [show -(2 * s) = -s + -s by ring,
        Complex.cpow_add _ _ (Nat.cast_ne_zero.mpr p.prop.ne_zero), pow_two]
    have h1 := Complex.one_sub_prime_cpow_ne_zero p.prop hs
    have h2 := Complex.one_sub_prime_cpow_ne_zero p.prop hs2
    rw [hexp] at h2 ⊢
    field_simp
    ring
  have h := (riemannZeta_eulerProduct_hasProd hs2).mul hprod
  simp only [hfactor] at h
  rw [(riemannZeta_eulerProduct_hasProd hs).unique h, mul_div_cancel_left₀ _ hz]
  exact hsum.hasSum

end ContractiveBergman
