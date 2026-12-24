/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.HilbertForm.Basic

/-!
# The Hilbert type form is not compact

The second part of Theorem 13 of Bayart, Brevig, Haimi, Ortega-Cerdà and Perfekt, *Contractive
inequalities for Bergman spaces and multiplicative Hankel forms*. The paper tests the form on
reproducing kernels. Here we use the polynomials `f_k = 8^{-k} ∑_{n ∈ B_k} (d(n)/√n) z^{κ(n)}`
supported on the blocks `B_k = {8^k ≤ 1 + log n < 8^{k+1}}`. Their norms are bounded, the diagonal
entries `H(f_k f_k)` are bounded below, and the other entries decay like `8^{-|k-l|}`. So on a
sparse subsequence the matrix `H(f_k f_l)` dominates a multiple of the identity, and no form of
finite rank is close to `H`, since a combination of `rank K + 1` of these polynomials is in the
kernel of `K`.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

/-! ### The blocks `8^k ≤ 1 + log n < 8^{k+1}` -/

/-- The block `B_k = {n ≥ 1 : 8^k ≤ 1 + log n < 8^{k+1}}`. -/
private noncomputable def block (k : ℕ) : Finset ℕ :=
  (Finset.Icc 1 ⌊Real.exp (8 ^ (k + 1))⌋₊).filter fun n ↦
    (8 : ℝ) ^ k ≤ 1 + Real.log n ∧ 1 + Real.log n < 8 ^ (k + 1)

private theorem mem_block {k n : ℕ} : n ∈ block k ↔
    n ≠ 0 ∧ (8 : ℝ) ^ k ≤ 1 + Real.log n ∧ 1 + Real.log n < 8 ^ (k + 1) := by
  rw [block, Finset.mem_filter, Finset.mem_Icc]
  refine ⟨fun h ↦ ⟨Nat.one_le_iff_ne_zero.1 h.1.1, h.2⟩,
    fun h ↦ ⟨⟨Nat.one_le_iff_ne_zero.2 h.1, ?_⟩, h.2⟩⟩
  have hn : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero h.1
  refine Nat.le_floor ?_
  rw [← Real.log_le_iff_le_exp hn]
  linarith [h.2.2]

private theorem two_le_of_mem_block {k n : ℕ} (hk : 1 ≤ k) (h : n ∈ block k) : 2 ≤ n := by
  obtain ⟨hn0, h1, -⟩ := mem_block.1 h
  have h8 : (8 : ℝ) ≤ 8 ^ k := le_self_pow₀ (by norm_num) (by omega)
  rcases eq_or_ne n 1 with rfl | hn1
  · rw [Nat.cast_one, Real.log_one] at h1
    linarith
  · omega

/-- `S_k = ∑_{n ∈ B_k} d(n) / n`. -/
private noncomputable def blockSum (k : ℕ) : ℝ := ∑ n ∈ block k, divisorFun 2 n / n

private theorem blockSum_le (k : ℕ) : blockSum k ≤ 64 * Real.exp 1 * 64 ^ k := by
  set x := Real.exp (8 ^ (k + 1) - 1) with hx
  have h8 : (1 : ℝ) ≤ 8 ^ (k + 1) := one_le_pow₀ (by norm_num)
  have hx1 : 1 ≤ x := Real.one_le_exp (by linarith)
  have hsub : block k ⊆ Finset.Icc 1 ⌊x⌋₊ := fun n hn ↦ by
    obtain ⟨hn0, -, h⟩ := mem_block.1 hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn0
    refine Finset.mem_Icc.2 ⟨Nat.one_le_iff_ne_zero.2 hn0, Nat.le_floor ?_⟩
    rw [hx, ← Real.log_le_iff_le_exp hnpos]
    linarith
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦
    div_nonneg (divisorFun_pos two_pos n).le n.cast_nonneg).trans
    ((sum_divisorFun_div_le (by norm_num) hx1).trans_eq ?_)
  rw [hx, Real.log_exp, add_sub_cancel, Real.rpow_two, ← pow_mul, mul_comm (k + 1), pow_mul,
    show (8 : ℝ) ^ 2 = 64 by norm_num, pow_succ]
  ring

/-- `∑_{n ≤ x} d(n)/n ≥ (∑_{a ≤ √x} 1/a)²`. -/
private theorem sq_harmonic_le (M N : ℕ) (h : M * M ≤ N) :
    (∑ a ∈ Finset.Icc 1 M, (a : ℝ)⁻¹) ^ 2 ≤ ∑ n ∈ Finset.Icc 1 N, divisorFun 2 n / n := by
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  have hmaps : ∀ x ∈ Finset.Icc 1 M ×ˢ Finset.Icc 1 M, x.1 * x.2 ∈ Finset.Icc 1 N := by
    intro x hx
    rw [Finset.mem_product, Finset.mem_Icc, Finset.mem_Icc] at hx
    exact Finset.mem_Icc.2 ⟨Nat.mul_le_mul hx.1.1 hx.2.1,
      (Nat.mul_le_mul hx.1.2 hx.2.2).trans h⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  refine Finset.sum_le_sum fun n hn ↦ ?_
  have hn0 : n ≠ 0 := Nat.one_le_iff_ne_zero.1 (Finset.mem_Icc.1 hn).1
  have h1 : ∀ x ∈ (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun x ↦ x.1 * x.2 = n),
      (x.1 : ℝ)⁻¹ * (x.2 : ℝ)⁻¹ = (n : ℝ)⁻¹ := by
    intro x hx
    rw [← (Finset.mem_filter.1 hx).2, Nat.cast_mul, mul_inv]
  have h2 : (Finset.Icc 1 M ×ˢ Finset.Icc 1 M).filter (fun x ↦ x.1 * x.2 = n) ⊆
      n.divisorsAntidiagonal := fun x hx ↦
    Nat.mem_divisorsAntidiagonal.2 ⟨(Finset.mem_filter.1 hx).2, hn0⟩
  rw [Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv,
    divisorFun_two hn0]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  refine Nat.cast_le.2 ((Finset.card_le_card h2).trans_eq ?_)
  rw [← Nat.map_div_right_divisors, Finset.card_map]

private theorem le_blockSum {k : ℕ} (hk : 1 ≤ k) : 9 * 64 ^ k ≤ blockSum k := by
  have h8 : (8 : ℝ) ≤ 8 ^ k := le_self_pow₀ (by norm_num) (by omega)
  have h8s : (8 : ℝ) ^ (k + 1) = 8 * 8 ^ k := by rw [pow_succ, mul_comm]
  set x := Real.exp (8 ^ (k + 1) - 2) with hx
  set y := Real.exp (8 ^ k - 1) with hy
  have hx1 : 1 ≤ x := Real.one_le_exp (by linarith)
  have hy1 : 1 ≤ y := Real.one_le_exp (by linarith)
  -- the sum up to `x`
  have hbig : ((8 ^ (k + 1) - 2) / 2) ^ 2 ≤ ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, divisorFun 2 n / n := by
    have hs : 0 ≤ √x := Real.sqrt_nonneg _
    have hM : ⌊√x⌋₊ * ⌊√x⌋₊ ≤ ⌊x⌋₊ := by
      refine Nat.le_floor ?_
      rw [Nat.cast_mul]
      refine (mul_le_mul (Nat.floor_le hs) (Nat.floor_le hs) (Nat.cast_nonneg _) hs).trans_eq ?_
      exact Real.mul_self_sqrt (by linarith)
    refine le_trans ?_ (sq_harmonic_le _ _ hM)
    have hlog : Real.log √x = (8 ^ (k + 1) - 2) / 2 := by
      rw [Real.log_sqrt (by linarith), hx, Real.log_exp]
    refine pow_le_pow_left₀ (by linarith) ?_ 2
    rw [← hlog]
    refine (log_le_harmonic_floor _ hs).trans_eq ?_
    rw [harmonic_eq_sum_Icc]
    push_cast
    rfl
  -- the sum below the block
  have hsmall : ∑ n ∈ Finset.Icc 1 ⌊y⌋₊, divisorFun 2 n / n ≤ Real.exp 1 * 64 ^ k := by
    refine (sum_divisorFun_div_le (by norm_num) hy1).trans_eq ?_
    rw [hy, Real.log_exp, add_sub_cancel, Real.rpow_two, ← pow_mul, mul_comm k, pow_mul,
      show (8 : ℝ) ^ 2 = 64 by norm_num]
  have hsub : Finset.Icc 1 ⌊x⌋₊ ⊆ Finset.Icc 1 ⌊y⌋₊ ∪ block k := by
    intro n hn
    rw [Finset.mem_Icc] at hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast hn.1
    have hnx : Real.log n ≤ 8 ^ (k + 1) - 2 := by
      rw [Real.log_le_iff_le_exp hnpos]
      exact (Nat.le_floor_iff (by linarith)).1 hn.2
    rw [Finset.mem_union]
    by_cases h : (8 : ℝ) ^ k ≤ 1 + Real.log n
    · exact Or.inr (mem_block.2 ⟨by omega, h, by linarith⟩)
    · refine Or.inl (Finset.mem_Icc.2 ⟨hn.1, Nat.le_floor ?_⟩)
      rw [hy, ← Real.log_le_iff_le_exp hnpos]
      linarith
  have hnn : ∀ n : ℕ, 0 ≤ divisorFun 2 n / n := fun n ↦
    div_nonneg (divisorFun_pos two_pos n).le n.cast_nonneg
  have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ ↦ hnn n
  have h2 := Finset.sum_union_inter (s₁ := Finset.Icc 1 ⌊y⌋₊) (s₂ := block k)
    (f := fun n : ℕ ↦ divisorFun 2 n / n)
  have h3 : 0 ≤ ∑ n ∈ Finset.Icc 1 ⌊y⌋₊ ∩ block k, divisorFun 2 n / n :=
    Finset.sum_nonneg fun n _ ↦ hnn n
  have h4 : (7 / 2 * 8 ^ k) ^ 2 ≤ (((8 : ℝ) ^ (k + 1) - 2) / 2) ^ 2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have h5 : ((7 : ℝ) / 2 * 8 ^ k) ^ 2 = 49 / 4 * 64 ^ k := by
    rw [mul_pow, ← pow_mul, mul_comm k, pow_mul]
    norm_num
  have h6 : Real.exp 1 * 64 ^ k ≤ 3 * 64 ^ k :=
    mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le (by positivity)
  have h7 : (0 : ℝ) ≤ 64 ^ k := by positivity
  unfold blockSum
  linarith

/-! ### The polynomials -/

/-- The exponents `κ` with `primeProd κ` in the block. -/
private noncomputable def blockExp (k : ℕ) : Finset (Nat.Primes →₀ ℕ) :=
  (block k).preimage primeProd (bijOn_primeProd.injOn.mono (subset_univ _))

private theorem mem_blockExp {k : ℕ} {κ : Nat.Primes →₀ ℕ} :
    κ ∈ blockExp k ↔ primeProd κ ∈ block k := Finset.mem_preimage

private theorem sum_blockExp {M : Type*} [AddCommMonoid M] (k : ℕ) (g : ℕ → M) :
    ∑ κ ∈ blockExp k, g (primeProd κ) = ∑ n ∈ block k, g n := by
  refine Finset.sum_preimage primeProd (block k) _ g fun n hn h ↦ (h ?_).elim
  obtain ⟨κ, -, hκ⟩ := bijOn_primeProd.surjOn (mem_block.1 hn).1
  exact ⟨κ, hκ⟩

/-- The coefficient `8^{-k} d(n) / √n`. -/
private noncomputable def blockCoeff (k n : ℕ) : ℝ := (8 ^ k)⁻¹ * (divisorFun 2 n / √n)

/-- The polynomial `f_k = 8^{-k} ∑_{n ∈ B_k} (d(n) / √n) z^{κ(n)}`. -/
private noncomputable def blockPoly (k : ℕ) : MvPolynomial Nat.Primes ℂ :=
  ∑ κ ∈ blockExp k, MvPolynomial.monomial κ (blockCoeff k (primeProd κ) : ℂ)

private theorem coeff_blockPoly (k : ℕ) (κ : Nat.Primes →₀ ℕ) :
    (blockPoly k).coeff κ =
      if κ ∈ blockExp k then (blockCoeff k (primeProd κ) : ℂ) else 0 := by
  rw [blockPoly, MvPolynomial.coeff_sum]
  simp only [MvPolynomial.coeff_monomial]
  exact Finset.sum_ite_eq' (blockExp k) κ fun x ↦ (blockCoeff k (primeProd x) : ℂ)

/-- The entries `h_{kl} = H(f_k f_l)`. -/
private noncomputable def blockForm (k l : ℕ) : ℝ :=
  ∑ m ∈ block k, ∑ n ∈ block l, blockCoeff k m * blockCoeff l n * hilbertKernel (m * n)

private theorem blockForm_eq (k l : ℕ) :
    symbolPairingₗ 2 hilbertSymbol (blockPoly k * blockPoly l) = (blockForm k l : ℂ) := by
  rw [blockPoly, blockPoly, Finset.sum_mul_sum]
  simp only [map_sum, MvPolynomial.monomial_mul_monomial, symbolPairingₗ_monomial,
    hilbertSymbol_div, primeProd_add, blockForm]
  push_cast
  rw [← sum_blockExp k fun m ↦ ∑ n ∈ block l,
    (blockCoeff k m : ℂ) * (blockCoeff l n : ℂ) * (hilbertKernel (m * n) : ℂ)]
  exact Finset.sum_congr rfl fun κ _ ↦ sum_blockExp l fun n ↦
    (blockCoeff k (primeProd κ) : ℂ) * (blockCoeff l n : ℂ) *
      (hilbertKernel (primeProd κ * n) : ℂ)

private theorem blockTerm_eq (k l : ℕ) {m n : ℕ} (hm : m ≠ 0) (hn : n ≠ 0) :
    blockCoeff k m * blockCoeff l n * hilbertKernel (m * n) =
      (8 ^ k)⁻¹ * (8 ^ l)⁻¹ * (divisorFun 2 m / m * (divisorFun 2 n / n) *
        (Real.log ((m : ℝ) * n) ^ 2)⁻¹) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have h : (blockCoeff k m * blockCoeff l n * hilbertKernel (m * n)) =
      (8 ^ k)⁻¹ * (8 ^ l)⁻¹ * (divisorFun 2 m / √m ^ 2 * (divisorFun 2 n / √n ^ 2) *
        (Real.log ((m : ℝ) * n) ^ 2)⁻¹) := by
    rw [blockCoeff, blockCoeff, hilbertKernel, Nat.cast_mul, Real.sqrt_mul hm0.le]
    generalize (Real.log ((m : ℝ) * n) ^ 2) = L
    ring
  rw [h, Real.sq_sqrt hm0.le, Real.sq_sqrt hn0.le]

private theorem blockForm_nonneg (k l : ℕ) : 0 ≤ blockForm k l :=
  Finset.sum_nonneg fun m _ ↦ Finset.sum_nonneg fun n _ ↦ mul_nonneg
    (mul_nonneg
      (mul_nonneg (by positivity) (div_nonneg (divisorFun_pos two_pos m).le (Real.sqrt_nonneg _)))
      (mul_nonneg (by positivity) (div_nonneg (divisorFun_pos two_pos n).le (Real.sqrt_nonneg _))))
    (hilbertKernel_nonneg _)

private theorem blockForm_comm (k l : ℕ) : blockForm k l = blockForm l k := by
  rw [blockForm, blockForm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun m _ ↦ ?_
  rw [mul_comm m, mul_comm (blockCoeff k m)]

private theorem blockSum_mul (k l : ℕ) (c : ℝ) :
    ∑ m ∈ block k, ∑ n ∈ block l, c * (divisorFun 2 m / m * (divisorFun 2 n / n)) =
      c * (blockSum k * blockSum l) := by
  rw [blockSum, blockSum, Finset.sum_mul_sum, Finset.mul_sum]
  exact Finset.sum_congr rfl fun m _ ↦ (Finset.mul_sum _ _ _).symm

private theorem le_blockForm_self {k : ℕ} (hk : 1 ≤ k) : 81 / 256 ≤ blockForm k k := by
  have h64 : (64 : ℝ) ^ k = 8 ^ k * 8 ^ k := by
    rw [← mul_pow]
    norm_num
  set c : ℝ := (8 ^ k)⁻¹ * (8 ^ k)⁻¹ * ((2 * 8 ^ (k + 1)) ^ 2)⁻¹ with hc
  have h1 : c * (blockSum k * blockSum k) ≤ blockForm k k := by
    rw [← blockSum_mul]
    refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ ?_
    obtain ⟨hm0, -, hmu⟩ := mem_block.1 hm
    obtain ⟨hn0, -, hnu⟩ := mem_block.1 hn
    rw [blockTerm_eq k k hm0 hn0, hc, mul_assoc ((8 ^ k)⁻¹ * (8 ^ k)⁻¹),
      mul_comm (((2 * 8 ^ (k + 1)) ^ 2)⁻¹)]
    have hm2 : (2 : ℝ) ≤ m := by exact_mod_cast two_le_of_mem_block hk hm
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
    have hlog : 0 < Real.log ((m : ℝ) * n) :=
      Real.log_pos (by nlinarith)
    have hle : Real.log ((m : ℝ) * n) ≤ 2 * 8 ^ (k + 1) := by
      rw [Real.log_mul (by positivity) (by positivity)]
      linarith
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ?_) (by positivity)
    · exact inv_anti₀ (pow_pos hlog 2) (pow_le_pow_left₀ hlog.le hle 2)
    · exact mul_nonneg (div_nonneg (divisorFun_pos two_pos m).le (Nat.cast_nonneg _))
        (div_nonneg (divisorFun_pos two_pos n).le (Nat.cast_nonneg _))
  refine le_trans ?_ h1
  have h2 := le_blockSum hk
  have h3 : (9 * 64 ^ k) * (9 * 64 ^ k) ≤ blockSum k * blockSum k :=
    mul_le_mul h2 h2 (by positivity) (le_trans (by positivity) h2)
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h3 (by positivity))
  rw [hc, h64, pow_succ]
  field_simp
  ring

private theorem blockForm_le {k l : ℕ} (hlk : l < k) :
    blockForm k l ≤ 4 * (64 * Real.exp 1) ^ 2 * (8 ^ l / 8 ^ k) := by
  have h8 : (2 : ℝ) ≤ 8 ^ k := le_trans (by norm_num) (le_self_pow₀ (by norm_num : (1 : ℝ) ≤ 8)
    (by omega : k ≠ 0))
  have h64 : ∀ j : ℕ, (64 : ℝ) ^ j = 8 ^ j * 8 ^ j := fun j ↦ by
    rw [← mul_pow]
    norm_num
  set c : ℝ := (8 ^ k)⁻¹ * (8 ^ l)⁻¹ * ((8 ^ k / 2) ^ 2)⁻¹ with hc
  have h1 : blockForm k l ≤ c * (blockSum k * blockSum l) := by
    rw [← blockSum_mul]
    refine Finset.sum_le_sum fun m hm ↦ Finset.sum_le_sum fun n hn ↦ ?_
    obtain ⟨hm0, hml, -⟩ := mem_block.1 hm
    obtain ⟨hn0, -, -⟩ := mem_block.1 hn
    rw [blockTerm_eq k l hm0 hn0, hc, mul_assoc ((8 ^ k)⁻¹ * (8 ^ l)⁻¹),
      mul_comm (((8 ^ k / 2) ^ 2)⁻¹)]
    have hmpos : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero hm0
    have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.2 hn0
    have hle : 8 ^ k / 2 ≤ Real.log ((m : ℝ) * n) := by
      refine le_trans ?_ (Real.log_le_log hmpos (le_mul_of_one_le_right hmpos.le hn1))
      linarith
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ ?_) (by positivity)
    · exact inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hle 2)
    · exact mul_nonneg (div_nonneg (divisorFun_pos two_pos m).le (Nat.cast_nonneg _))
        (div_nonneg (divisorFun_pos two_pos n).le (Nat.cast_nonneg _))
  refine h1.trans ?_
  have h3 : blockSum k * blockSum l ≤
      (64 * Real.exp 1 * 64 ^ k) * (64 * Real.exp 1 * 64 ^ l) :=
    mul_le_mul (blockSum_le k) (blockSum_le l)
      (Finset.sum_nonneg fun n _ ↦ div_nonneg (divisorFun_pos two_pos n).le (Nat.cast_nonneg _))
      (by positivity)
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans_eq ?_
  rw [hc, h64, h64]
  field_simp
  ring

/-! ### The norms -/

private theorem sum_norm_sq_blockCoeff_le (k : ℕ) :
    ∑ κ ∈ blockExp k, ‖(blockPoly k).coeff κ‖ ^ 2 / multiCoeff 2 κ ≤ 64 * Real.exp 1 := by
  have h64 : (64 : ℝ) ^ k = 8 ^ k * 8 ^ k := by
    rw [← mul_pow]
    norm_num
  have h : ∀ κ ∈ blockExp k, ‖(blockPoly k).coeff κ‖ ^ 2 / multiCoeff 2 κ =
      (64 ^ k)⁻¹ * (divisorFun 2 (primeProd κ) / primeProd κ) := by
    intro κ hκ
    have hn : (0 : ℝ) < primeProd κ := by
      exact_mod_cast Nat.pos_of_ne_zero (primeProd_ne_zero κ)
    have hd := (divisorFun_pos two_pos (primeProd κ)).ne'
    rw [coeff_blockPoly, ite_eq_left hκ, Complex.norm_real, Real.norm_eq_abs, sq_abs,
      ← divisorFun_primeProd, blockCoeff, mul_pow, div_pow, Real.sq_sqrt hn.le, h64]
    field_simp
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum,
    sum_blockExp k fun n ↦ divisorFun 2 n / n, inv_mul_le_iff₀ (by positivity),
    mul_comm (64 ^ k : ℝ)]
  exact blockSum_le k

private theorem disjoint_block {k l : ℕ} (h : k < l) : Disjoint (block k) (block l) := by
  rw [Finset.disjoint_left]
  intro n hk hl
  have h1 := (mem_block.1 hk).2.2
  have h2 := (mem_block.1 hl).2.1
  have h3 : (8 : ℝ) ^ (k + 1) ≤ 8 ^ l := pow_le_pow_right₀ (by norm_num) h
  linarith

/-! ### The sparse subsequence -/

private theorem sum_range_pow_dist_le {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / 2) (R i : ℕ)
    (hi : i < R) :
    ∑ j ∈ (Finset.range R).erase i, r ^ Nat.dist i j ≤ 4 * r := by
  have hgeo : ∀ N, ∑ d ∈ Finset.range N, r ^ (d + 1) ≤ 2 * r := by
    intro N
    have h1 : ∑ d ∈ Finset.range N, r ^ d ≤ 2 := by
      refine le_trans (Finset.sum_le_sum fun d _ ↦ pow_le_pow_left₀ hr0 hr d) ?_
      exact sum_geometric_two_le N
    simp only [pow_succ, ← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right h1 hr0
  have hsplit : (Finset.range R).erase i = Finset.range i ∪ Finset.Ico (i + 1) R := by
    ext j
    simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  have hdisj : Disjoint (Finset.range i) (Finset.Ico (i + 1) R) := by
    rw [Finset.disjoint_left]
    intro j h1 h2
    rw [Finset.mem_range] at h1
    rw [Finset.mem_Ico] at h2
    omega
  have h1 : ∑ j ∈ Finset.range i, r ^ Nat.dist i j ≤ 2 * r := by
    rw [← Finset.sum_range_reflect]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun d hd ↦ ?_) (hgeo i)
    rw [Finset.mem_range] at hd
    rw [Nat.dist_eq_sub_of_le_right (by omega)]
    congr 1
    omega
  have h2 : ∑ j ∈ Finset.Ico (i + 1) R, r ^ Nat.dist i j ≤ 2 * r := by
    rw [Finset.sum_Ico_eq_sum_range]
    refine le_of_eq_of_le (Finset.sum_congr rfl fun d _ ↦ ?_) (hgeo _)
    rw [Nat.dist_eq_sub_of_le (by omega)]
    congr 1
    omega
  rw [hsplit, Finset.sum_union hdisj]
  linarith

/-- The off-diagonal row sums of a sparse subsequence are small. -/
private theorem exists_sparse : ∃ t : ℕ, 1 ≤ t ∧ ∀ R i : ℕ, i < R →
    ∑ j ∈ (Finset.range R).erase i, blockForm (t * (i + 1)) (t * (j + 1)) ≤ 81 / 512 := by
  set A : ℝ := 4 * (64 * Real.exp 1) ^ 2
  have hA0 : 0 < A := by positivity
  have hlim : Tendsto (fun t : ℕ ↦ A * (4 * (1 / 8 : ℝ) ^ t)) atTop (𝓝 0) := by
    have := ((tendsto_pow_atTop_nhds_zero_of_lt_one (show (0 : ℝ) ≤ 1 / 8 by norm_num)
      (by norm_num)).const_mul 4).const_mul A
    simpa using this
  obtain ⟨t, ht, ht1⟩ := ((hlim.eventually_le_const (show (0 : ℝ) < 81 / 512 by norm_num)).and
    (eventually_ge_atTop 1)).exists
  refine ⟨t, ht1, fun R i hi ↦ le_trans ?_ ht⟩
  set r : ℝ := (1 / 8) ^ t with hr
  have hr0 : 0 ≤ r := by positivity
  have hr1 : r ≤ 1 / 2 := by
    refine le_trans (pow_le_of_le_one (by norm_num) (by norm_num) (by omega)) (by norm_num)
  have hpow : ∀ a b : ℕ, a ≤ b → (8 : ℝ) ^ (t * (a + 1)) / 8 ^ (t * (b + 1)) = r ^ (b - a) := by
    intro a b hab
    have e : t * (b + 1) = t * (a + 1) + t * (b - a) := by
      rw [← mul_add]
      congr 1
      omega
    rw [e, pow_add, div_mul_cancel_left₀ (by positivity), hr, ← pow_mul, one_div, inv_pow]
  have hbound : ∀ j ∈ (Finset.range R).erase i,
      blockForm (t * (i + 1)) (t * (j + 1)) ≤ A * r ^ Nat.dist i j := by
    intro j hj
    have hne := (Finset.mem_erase.1 hj).1
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Nat.dist_eq_sub_of_le_right h.le, ← hpow j i h.le]
      exact blockForm_le (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
    · rw [Nat.dist_eq_sub_of_le h.le, ← hpow i j h.le, blockForm_comm]
      exact blockForm_le (Nat.mul_lt_mul_of_pos_left (by omega) (by omega))
  refine (Finset.sum_le_sum hbound).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_range_pow_dist_le hr0 hr1 R i hi) hA0.le

/-- The diagonal of a symmetric nonnegative matrix dominates. -/
private theorem le_norm_sum_of_diag {R : ℕ} (h : Fin R → Fin R → ℝ) (c : Fin R → ℂ)
    (h0 : ∀ i j, 0 ≤ h i j) (hsymm : ∀ i j, h i j = h j i) (hdiag : ∀ i, 81 / 256 ≤ h i i)
    (hoff : ∀ i, ∑ j ∈ Finset.univ.erase i, h i j ≤ 81 / 512) :
    81 / 512 * ∑ i, ‖c i‖ ^ 2 ≤ ‖∑ i, ∑ j, c i * conj (c j) * (h i j : ℂ)‖ := by
  set D : ℂ := ∑ i, c i * conj (c i) * (h i i : ℂ) with hD
  set E : ℂ := ∑ i, ∑ j ∈ Finset.univ.erase i, c i * conj (c j) * (h i j : ℂ) with hE
  have hsplit : ∑ i, ∑ j, c i * conj (c j) * (h i j : ℂ) = D + E := by
    rw [hD, hE, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ i)).symm
  have hDv : D = ((∑ i, ‖c i‖ ^ 2 * h i i : ℝ) : ℂ) := by
    rw [hD]
    push_cast
    exact Finset.sum_congr rfl fun i _ ↦ by rw [Complex.mul_conj']
  have hDge : 81 / 256 * ∑ i, ‖c i‖ ^ 2 ≤ ‖D‖ := by
    rw [hDv, Complex.norm_of_nonneg (Finset.sum_nonneg fun i _ ↦
      mul_nonneg (sq_nonneg _) (h0 i i)), Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left (hdiag i) (sq_nonneg _)
  have hEle : ‖E‖ ≤ 81 / 512 * ∑ i, ‖c i‖ ^ 2 := by
    set F : Fin R → Fin R → ℝ := fun i j ↦ if j ≠ i then h i j else 0 with hF
    have hF' : ∀ (g : Fin R → Fin R → ℝ) (i : Fin R),
        ∑ j ∈ Finset.univ.erase i, g i j = ∑ j, if j ≠ i then g i j else 0 := by
      intro g i
      rw [← Finset.sum_filter, Finset.filter_ne']
    have h1 : ‖E‖ ≤ ∑ i, ∑ j, (‖c i‖ ^ 2 * F i j / 2 + ‖c j‖ ^ 2 * F i j / 2) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_sum_le _ _).trans ?_)
      rw [hF' fun i j ↦ ‖c i * conj (c j) * (h i j : ℂ)‖]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hij : j ≠ i
      · simp only [hF, ite_eq_left hij]
        rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_of_nonneg (h0 i j)]
        have := mul_le_mul_of_nonneg_right (two_mul_le_add_sq ‖c i‖ ‖c j‖) (h0 i j)
        linarith
      · simp only [hF, ite_eq_right hij, mul_zero, zero_div, add_zero, le_refl]
    have h2 : ∑ i, ∑ j, ‖c j‖ ^ 2 * F i j / 2 = ∑ i, ∑ j, ‖c i‖ ^ 2 * F i j / 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [hF, ne_comm, hsymm j i]
    refine h1.trans ?_
    simp only [Finset.sum_add_distrib]
    rw [h2, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    simp only [add_halves, ← Finset.mul_sum]
    rw [mul_comm (81 / 512 : ℝ)]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg _)
    refine le_of_eq_of_le ?_ (hoff i)
    rw [hF']
  rw [hsplit]
  have := norm_sub_norm_le D (-E)
  rw [norm_neg, sub_neg_eq_add] at this
  linarith

/-! ### Combinations of the polynomials of different blocks -/

section Combination

variable {R : ℕ} {ν : Fin R → ℕ}

private theorem notMem_blockExp_of_ne (hν : Function.Injective ν) {i j : Fin R} (hij : i ≠ j)
    {κ : Nat.Primes →₀ ℕ} (hi : κ ∈ blockExp (ν i)) : κ ∉ blockExp (ν j) := by
  intro hj
  rw [mem_blockExp] at hi hj
  rcases lt_or_gt_of_ne (hν.ne hij) with h | h
  · exact Finset.disjoint_left.1 (disjoint_block h) hi hj
  · exact Finset.disjoint_left.1 (disjoint_block h) hj hi

private theorem coeff_sum_blockPoly (d : Fin R → ℂ) (κ : Nat.Primes →₀ ℕ) :
    (∑ j, d j • blockPoly (ν j)).coeff κ = ∑ j, d j * (blockPoly (ν j)).coeff κ := by
  rw [MvPolynomial.coeff_sum]
  simp only [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul]

private theorem coeff_zero_sum_blockPoly (hν1 : ∀ j, 1 ≤ ν j) (d : Fin R → ℂ) :
    (∑ j, d j • blockPoly (ν j)).coeff 0 = 0 := by
  rw [coeff_sum_blockPoly]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  rw [coeff_blockPoly, ite_eq_right, mul_zero]
  intro h
  rw [mem_blockExp, primeProd_zero] at h
  exact absurd (two_le_of_mem_block (hν1 j) h) (by norm_num)

/-- The blocks are disjoint, so the norms of the polynomials add in square. -/
private theorem polyNorm_sq_sum_blockPoly_le (hν : Function.Injective ν) (d : Fin R → ℂ) :
    polyNorm 2 2 (polyFun (∑ j, d j • blockPoly (ν j))) ^ 2 ≤
      ENNReal.ofReal (64 * Real.exp 1 * ∑ i, ‖d i‖ ^ 2) := by
  set S := Finset.univ.biUnion fun i : Fin R ↦ blockExp (ν i) with hS
  have hsupp : (∑ j, d j • blockPoly (ν j)).support ⊆ S := by
    intro κ hκ
    rw [MvPolynomial.mem_support_iff, coeff_sum_blockPoly] at hκ
    by_contra h
    refine hκ (Finset.sum_eq_zero fun j _ ↦ ?_)
    rw [coeff_blockPoly, ite_eq_right, mul_zero]
    exact fun hj ↦ h (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hj⟩)
  have hnn : ∀ κ, 0 ≤ ‖(∑ j, d j • blockPoly (ν j)).coeff κ‖ ^ 2 / multiCoeff 2 κ := fun κ ↦
    div_nonneg (sq_nonneg _) (multiCoeff_pos two_pos κ).le
  rw [polyNorm_two_sq_polyFun_ofReal one_le_two]
  refine ENNReal.ofReal_le_ofReal ((Finset.sum_le_sum_of_subset_of_nonneg hsupp
    fun κ _ _ ↦ hnn κ).trans ?_)
  rw [hS, Finset.sum_biUnion fun i _ j _ hij ↦
    Finset.disjoint_left.2 fun κ hi ↦ notMem_blockExp_of_ne hν hij hi, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h : ∀ κ ∈ blockExp (ν i),
      ‖(∑ j, d j • blockPoly (ν j)).coeff κ‖ ^ 2 / multiCoeff 2 κ =
        ‖d i‖ ^ 2 * (‖(blockPoly (ν i)).coeff κ‖ ^ 2 / multiCoeff 2 κ) := by
    intro κ hκ
    have e : (∑ j, d j • blockPoly (ν j)).coeff κ = d i * (blockPoly (ν i)).coeff κ := by
      rw [coeff_sum_blockPoly]
      refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) fun h ↦ (h (Finset.mem_univ i)).elim
      rw [coeff_blockPoly, ite_eq_right (notMem_blockExp_of_ne hν hji.symm hκ), mul_zero]
    rw [e, norm_mul, mul_pow, mul_div_assoc]
  rw [Finset.sum_congr rfl h, ← Finset.mul_sum, mul_comm (64 * Real.exp 1)]
  exact mul_le_mul_of_nonneg_left (sum_norm_sq_blockCoeff_le _) (sq_nonneg _)

/-- The value of the form on combinations of the polynomials. -/
private theorem symbolPairing_sum_blockPoly (c d : Fin R → ℂ) :
    symbolPairing 2 hilbertSymbol
        ((∑ j, c j • blockPoly (ν j)) * ∑ j, d j • blockPoly (ν j)) =
      ∑ i, ∑ j, c i * d j * (blockForm (ν i) (ν j) : ℂ) := by
  rw [← symbolPairingₗ_apply, Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [smul_mul_smul_comm, map_smul, blockForm_eq, smul_eq_mul]

end Combination

/-- A linear map of finite rank vanishes on a nontrivial combination of any `rank + 1` vectors. -/
private theorem exists_combination_eq_zero {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W] (K : V →ₗ[ℂ] W) (hK : LinearMap.rank K < Cardinal.aleph0) :
    ∃ R : ℕ, ∀ F : Fin R → V, ∃ c : Fin R → ℂ, K (∑ j, c j • F j) = 0 ∧ ∃ j, c j ≠ 0 := by
  have : FiniteDimensional ℂ (LinearMap.range K) := Module.rank_lt_aleph0_iff.1 hK
  refine ⟨Module.finrank ℂ (LinearMap.range K) + 1, fun F ↦ ?_⟩
  have hdep : ¬ LinearIndependent ℂ fun j ↦ (⟨K (F j), F j, rfl⟩ : LinearMap.range K) := by
    intro h
    have := h.fintype_card_le_finrank
    rw [Fintype.card_fin] at this
    omega
  obtain ⟨c, hc, hne⟩ := Fintype.not_linearIndependent_iff.1 hdep
  refine ⟨c, ?_, hne⟩
  have := congrArg (Submodule.subtype _) hc
  simpa only [map_sum, map_smul, map_zero, Submodule.subtype_apply] using this

/-- On the sparse subsequence the form dominates the sum of the squares of the coefficients. -/
private theorem le_norm_symbolPairing_sparse {t R : ℕ} (ht1 : 1 ≤ t)
    (ht : ∀ i < R, ∑ j ∈ (Finset.range R).erase i,
      blockForm (t * (i + 1)) (t * (j + 1)) ≤ 81 / 512) (c : Fin R → ℂ) :
    81 / 512 * ∑ i, ‖c i‖ ^ 2 ≤ ‖symbolPairing 2 hilbertSymbol
      ((∑ j, c j • blockPoly (t * (j.val + 1))) *
        ∑ j, conj (c j) • blockPoly (t * (j.val + 1)))‖ := by
  rw [symbolPairing_sum_blockPoly (ν := fun j : Fin R ↦ t * (j.val + 1))]
  refine le_norm_sum_of_diag (fun i j ↦ blockForm (t * (i.val + 1)) (t * (j.val + 1))) c
    (fun _ _ ↦ blockForm_nonneg _ _) (fun _ _ ↦ blockForm_comm _ _)
    (fun i ↦ le_blockForm_self (Nat.mul_pos ht1 i.val.succ_pos)) fun i ↦ ?_
  refine le_of_eq_of_le ?_ (ht i.val i.isLt)
  refine Finset.sum_bij (fun j _ ↦ j.val) (fun j hj ↦ ?_) (fun a _ b _ h ↦ Fin.ext h)
    (fun b hb ↦ ?_) fun j _ ↦ rfl
  · rw [Finset.mem_erase, Finset.mem_range]
    exact ⟨fun h ↦ (Finset.mem_erase.1 hj).1 (Fin.ext h), j.isLt⟩
  · rw [Finset.mem_erase, Finset.mem_range] at hb
    exact ⟨⟨b, hb.2⟩, Finset.mem_erase.2 ⟨fun h ↦ hb.1 (congrArg Fin.val h),
      Finset.mem_univ _⟩, rfl⟩

/-- **Theorem 13**: the form is not compact on `𝒜²₀ × 𝒜²₀`: it is not a limit of forms of finite
rank. -/
theorem hilbertSymbol_not_compact :
    ∃ c > (0 : ℝ), ∀ K : MvPolynomial Nat.Primes ℂ →ₗ[ℂ] MvPolynomial Nat.Primes ℂ →ₗ[ℂ] ℂ,
      LinearMap.rank K < Cardinal.aleph0 →
      ∃ f g : MvPolynomial Nat.Primes ℂ, f.coeff 0 = 0 ∧ g.coeff 0 = 0 ∧
        polyNorm 2 2 (polyFun f) ≤ 1 ∧ polyNorm 2 2 (polyFun g) ≤ 1 ∧
        c ≤ ‖symbolPairing 2 hilbertSymbol (f * g) - K f g‖ := by
  set C : ℝ := 64 * Real.exp 1
  have hC0 : 0 < C := by positivity
  refine ⟨81 / 512 / C, by positivity, fun K hK ↦ ?_⟩
  obtain ⟨t, ht1, ht⟩ := exists_sparse
  obtain ⟨R, hR⟩ := exists_combination_eq_zero K hK
  set ν : Fin R → ℕ := fun j ↦ t * (j.val + 1)
  have hν : Function.Injective ν := fun a b h ↦
    Fin.ext (Nat.succ_injective (Nat.eq_of_mul_eq_mul_left ht1 h))
  have hν1 : ∀ j, 1 ≤ ν j := fun j ↦ Nat.mul_pos ht1 (Nat.succ_pos _)
  -- a combination in the kernel of `K`, and the combination with the conjugate coefficients
  obtain ⟨c, hKf, j0, hj0⟩ := hR fun j ↦ blockPoly (ν j)
  set f := ∑ j, c j • blockPoly (ν j) with hf
  set g := ∑ j, conj (c j) • blockPoly (ν j) with hg
  set Q : ℝ := ∑ i, ‖c i‖ ^ 2
  have hQ0 : 0 < Q := Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨j0, Finset.mem_univ _, pow_pos (norm_pos_iff.2 hj0) 2⟩
  have hbig : 81 / 512 * Q ≤ ‖symbolPairing 2 hilbertSymbol (f * g)‖ :=
    le_norm_symbolPairing_sparse ht1 (ht R) c
  -- normalization
  set N : ℝ := C * Q with hN
  have hN0 : 0 < N := mul_pos hC0 hQ0
  set s : ℂ := (((√N)⁻¹ : ℝ) : ℂ) with hs
  have hsn : ‖s‖ = (√N)⁻¹ := Complex.norm_of_nonneg (by positivity)
  have hss : s * s = (N : ℂ)⁻¹ := by
    rw [hs, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hN0.le, Complex.ofReal_inv]
  have hunit : ∀ d : Fin R → ℂ, (∀ i, ‖d i‖ = ‖c i‖) →
      polyNorm 2 2 (polyFun (s • ∑ j, d j • blockPoly (ν j))) ≤ 1 := by
    intro d hd
    have e : polyFun (s • ∑ j, d j • blockPoly (ν j)) =
        s • polyFun (∑ j, d j • blockPoly (ν j)) := by
      funext z
      simp [polyFun, MvPolynomial.smul_eval]
    have hnorm := polyNorm_sq_sum_blockPoly_le hν d
    simp only [hd] at hnorm
    rw [e, polyNorm, eLpNorm_const_smul, ← polyNorm]
    refine (ENNReal.pow_le_pow_left_iff two_ne_zero).1 ?_
    rw [one_pow, mul_pow]
    refine (mul_le_mul_right hnorm _).trans_eq ?_
    rw [← ofReal_norm, hsn, ← ENNReal.ofReal_pow (by positivity), inv_pow, Real.sq_sqrt hN0.le,
      ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ hN0.ne', ENNReal.ofReal_one]
  refine ⟨s • f, s • g, ?_, ?_, hunit c fun _ ↦ rfl, hunit _ fun i ↦ RCLike.norm_conj _, ?_⟩
  · rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, hf, coeff_zero_sum_blockPoly hν1,
      mul_zero]
  · rw [MvPolynomial.smul_eq_C_mul, MvPolynomial.coeff_C_mul, hg, coeff_zero_sum_blockPoly hν1,
      mul_zero]
  have hK0 : K (s • f) (s • g) = 0 := by
    simp only [map_smul, hKf, LinearMap.zero_apply, smul_zero]
  rw [hK0, sub_zero, smul_mul_smul_comm, hss, ← symbolPairingₗ_apply, map_smul,
    symbolPairingₗ_apply, smul_eq_mul, norm_mul, norm_inv, Complex.norm_of_nonneg hN0.le,
    le_inv_mul_iff₀ hN0]
  refine le_of_eq_of_le ?_ hbig
  rw [hN]
  field_simp

end ContractiveBergman
