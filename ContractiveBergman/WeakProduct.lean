/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Polydisc
public import ContractiveBergman.OneVar
public import ContractiveBergman.WeakProduct.Polynomials

/-!
# Weak products: Lemma 14 and Theorem 15
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

open WeakProduct

variable {ι : Type*}

/-! ### The weak norm -/

private theorem weakNorm_le_of {f : (ι → ℂ) → ℂ} (g h : ℕ → (ι → ℂ) → ℂ)
    (hg : ∀ k, MemBergmanPoly 2 2 (g k)) (hh : ∀ k, MemBergmanPoly 2 2 (h k))
    (hf : ∀ᵐ z ∂polyMeasure ι 2, HasSum (fun k ↦ g k z * h k z) (f z)) :
    weakNorm f ≤ ∑' k, polyNorm 2 2 (g k) * polyNorm 2 2 (h k) :=
  iInf₂_le_of_le g h <| iInf₂_le_of_le hg hh <| iInf_le _ hf

private theorem le_weakNorm {f : (ι → ℂ) → ℂ} {a : ℝ≥0∞}
    (H : ∀ g h : ℕ → (ι → ℂ) → ℂ, (∀ k, MemBergmanPoly 2 2 (g k)) →
      (∀ k, MemBergmanPoly 2 2 (h k)) →
      (∀ᵐ z ∂polyMeasure ι 2, HasSum (fun k ↦ g k z * h k z) (f z)) →
      a ≤ ∑' k, polyNorm 2 2 (g k) * polyNorm 2 2 (h k)) : a ≤ weakNorm f :=
  le_iInf₂ fun g h ↦ le_iInf₂ fun hg hh ↦ le_iInf fun hf ↦ H g h hg hh hf

/-- A weak norm of a single product. -/
private theorem weakNorm_le_mul {f g h : (ι → ℂ) → ℂ} (hg : MemBergmanPoly 2 2 g)
    (hh : MemBergmanPoly 2 2 h) (hf : f =ᵐ[polyMeasure ι 2] g * h) :
    weakNorm f ≤ polyNorm 2 2 g * polyNorm 2 2 h := by
  have h0 : MemBergmanPoly 2 2 (0 : (ι → ℂ) → ℂ) := memBergmanPoly_zero 2
  refine (weakNorm_le_of (Pi.single 0 g) (Pi.single 0 h) (fun k ↦ ?_) (fun k ↦ ?_) ?_).trans_eq ?_
  · rcases eq_or_ne k 0 with rfl | hk
    · rwa [Pi.single_eq_same]
    · rwa [Pi.single_eq_of_ne hk]
  · rcases eq_or_ne k 0 with rfl | hk
    · rwa [Pi.single_eq_same]
    · rwa [Pi.single_eq_of_ne hk]
  · filter_upwards [hf] with z hz
    rw [hz]
    have := hasSum_single (f := fun k ↦ (Pi.single 0 g : ℕ → (ι → ℂ) → ℂ) k z *
      (Pi.single 0 h : ℕ → (ι → ℂ) → ℂ) k z) 0 fun k hk ↦ by simp [Pi.single_eq_of_ne hk]
    simpa using this
  · rw [tsum_eq_single 0 fun k hk ↦ by rw [Pi.single_eq_of_ne hk, polyNorm_zero, zero_mul]]
    simp

private theorem weakNorm_polyFun_mul_le (f g : MvPolynomial ι ℂ) :
    weakNorm (polyFun (f * g)) ≤ polyNorm 2 2 (polyFun f) * polyNorm 2 2 (polyFun g) :=
  weakNorm_le_mul (memBergmanPoly_polyFun 2 f) (memBergmanPoly_polyFun 2 g)
    (by rw [polyFun_mul])

private theorem weakNorm_polyFun_ne_top (P : MvPolynomial ι ℂ) : weakNorm (polyFun P) ≠ ∞ := by
  refine ne_top_of_le_ne_top ?_ (mul_one P ▸ weakNorm_polyFun_mul_le P 1)
  exact ENNReal.mul_ne_top (polyNorm_polyFun_lt_top 2 2 P).ne (polyNorm_polyFun_lt_top 2 2 1).ne

/-- `‖f‖_{A¹} ≤ ‖f‖_{A² ⊙ A²}`. -/
theorem polyNorm_one_le_weakNorm (f : (ι → ℂ) → ℂ) :
    polyNorm 2 1 f ≤ weakNorm f := by
  refine le_weakNorm fun g h hg hh hf ↦ ?_
  exact (polyNorm_one_le_tsum (F := fun k ↦ g k * h k)
    (fun k ↦ (aesm_of_memBergmanPoly (hg k)).mul (aesm_of_memBergmanPoly (hh k)))
    hf).trans (tsum_le_tsum fun k ↦
      polyNorm_one_mul_le (aesm_of_memBergmanPoly (hg k)) (aesm_of_memBergmanPoly (hh k)))

/-! ### The norm of a Hankel form -/

private theorem enorm_symbolPairing_mul_le_of_le (ρ : (ι →₀ ℕ) → ℂ) {f g : MvPolynomial ι ℂ}
    (hf : polyNorm 2 2 (polyFun f) ≤ 1) (hg : polyNorm 2 2 (polyFun g) ≤ 1) :
    ‖symbolPairing 2 ρ (f * g)‖ₑ ≤ hankelNorm 2 ρ :=
  le_iSup₂_of_le f g <| le_iSup₂_of_le hf hg le_rfl

private theorem enorm_symbolPairing_mul_le (ρ : (ι →₀ ℕ) → ℂ) (f g : MvPolynomial ι ℂ) :
    ‖symbolPairing 2 ρ (f * g)‖ₑ ≤
      hankelNorm 2 ρ * (polyNorm 2 2 (polyFun f) * polyNorm 2 2 (polyFun g)) := by
  have h0 : symbolPairing 2 ρ (0 : MvPolynomial ι ℂ) = 0 := (pairingLin 2 ρ).map_zero
  rcases eq_or_ne f 0 with rfl | hf
  · simp [h0]
  rcases eq_or_ne g 0 with rfl | hg
  · simp [h0]
  have key : ∀ P : MvPolynomial ι ℂ, P ≠ 0 → ∃ c : ℂ, ‖c‖ₑ = (polyNorm 2 2 (polyFun P))⁻¹ ∧
      polyNorm 2 2 (polyFun (c • P)) ≤ 1 := by
    intro P hP
    have h1 : polyNorm 2 2 (polyFun P) ≠ 0 := fun h ↦ hP (eq_zero_of_polyNorm_two_eq_zero h)
    have h2 := (polyNorm_polyFun_lt_top 2 2 P).ne
    have h3 : 0 < (polyNorm 2 2 (polyFun P)).toReal := ENNReal.toReal_pos h1 h2
    have h4 : ‖((polyNorm 2 2 (polyFun P)).toReal : ℂ)⁻¹‖ₑ = (polyNorm 2 2 (polyFun P))⁻¹ := by
      rw [← ofReal_norm, norm_inv, Complex.norm_of_nonneg h3.le, ENNReal.ofReal_inv_of_pos h3,
        ENNReal.ofReal_toReal h2]
    refine ⟨_, h4, ?_⟩
    rw [polyFun_smul, polyNorm_smul, h4, ENNReal.inv_mul_cancel h1 h2]
  obtain ⟨c, hc, hc1⟩ := key f hf
  obtain ⟨d, hd, hd1⟩ := key g hg
  have h := enorm_symbolPairing_mul_le_of_le ρ hc1 hd1
  have e : symbolPairing 2 ρ (c • f * d • g) = c * d * symbolPairing 2 ρ (f * g) := by
    rw [smul_mul_smul_comm]
    exact (pairingLin 2 ρ).map_smul (c * d) (f * g)
  have ha : polyNorm 2 2 (polyFun f) ≠ 0 := fun h ↦ hf (eq_zero_of_polyNorm_two_eq_zero h)
  have hb : polyNorm 2 2 (polyFun g) ≠ 0 := fun h ↦ hg (eq_zero_of_polyNorm_two_eq_zero h)
  have ha' := (polyNorm_polyFun_lt_top 2 2 f).ne
  have hb' := (polyNorm_polyFun_lt_top 2 2 g).ne
  rw [e, eNorm_mul, eNorm_mul, hc, hd, ← ENNReal.mul_inv (.inl ha) (.inl ha'), mul_comm,
    ← div_eq_mul_inv, ENNReal.div_le_iff (mul_ne_zero ha hb) (ENNReal.mul_ne_top ha' hb')] at h
  exact h

private theorem enorm_coeff_symbol_le (ρ : (ι →₀ ℕ) → ℂ) (κ : ι →₀ ℕ) :
    ‖ρ κ / multiCoeff 2 κ‖ₑ ≤ hankelNorm 2 ρ := by
  have h := enorm_symbolPairing_mul_le_of_le ρ (polyNorm_two_one_le (ι := ι))
    (polyNorm_two_monomial_le κ)
  rwa [one_mul, symbolPairing_monomial, one_mul] at h

/-- A symbol that defines a bounded functional on `A¹` generates a bounded Hankel form. -/
theorem hankelNorm_le_functionalNorm (ρ : (ι →₀ ℕ) → ℂ) :
    hankelNorm 2 ρ ≤ functionalNorm 1 ρ := by
  refine iSup₂_le fun f g ↦ iSup₂_le fun hf hg ↦ le_iSup₂_of_le (f * g) ?_ le_rfl
  rw [polyFun_mul]
  exact (polyNorm_one_mul_le (aesm_polyFun f) (aesm_polyFun g)).trans (mul_le_one hf hg)

/-! ### Approximation of a weak factorization by polynomials -/

private theorem exists_polyNorm_sub_tendsto {p : ℝ} {F : (ι → ℂ) → ℂ}
    (hF : MemBergmanPoly 2 p F) : ∃ P : ℕ → MvPolynomial ι ℂ,
      Tendsto (fun n ↦ polyNorm 2 p (F - polyFun (P n))) atTop (𝓝 0) := by
  choose P hP using fun n : ℕ ↦ hF ((n : ℝ≥0∞) + 1)⁻¹ (ENNReal.inv_pos.2 (by simp))
  refine ⟨P, tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_
    (fun _ ↦ zero_le) fun n ↦ (hP n).le⟩
  have := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  simpa using this

private theorem exists_polyFun_mul_near {g h : (ι → ℂ) → ℂ} (hg : MemBergmanPoly 2 2 g)
    (hh : MemBergmanPoly 2 2 h) {ε : ℝ≥0∞} (hε : ε ≠ 0) : ∃ G H : MvPolynomial ι ℂ,
      polyNorm 2 1 (g * h - polyFun (G * H)) ≤ ε ∧
        polyNorm 2 2 (polyFun G) * polyNorm 2 2 (polyFun H) ≤
          polyNorm 2 2 g * polyNorm 2 2 h + ε := by
  obtain ⟨P, hP⟩ := exists_polyNorm_sub_tendsto hg
  obtain ⟨Q, hQ⟩ := exists_polyNorm_sub_tendsto hh
  set a := polyNorm 2 2 g
  set b := polyNorm 2 2 h
  have ha' : a ≠ ∞ := (polyNorm_lt_top_of_memBergmanPoly one_le_two hg).ne
  have hb' : b ≠ ∞ := (polyNorm_lt_top_of_memBergmanPoly one_le_two hh).ne
  set e := fun n ↦ polyNorm 2 2 (g - polyFun (P n))
  set d := fun n ↦ polyNorm 2 2 (h - polyFun (Q n))
  have h1 : Tendsto (fun n ↦ (a + e n) * d n + e n * b) atTop (𝓝 0) := by
    have t1 : Tendsto (fun n ↦ (a + e n) * d n) atTop (𝓝 ((a + 0) * 0)) :=
      ENNReal.Tendsto.mul (tendsto_const_nhds.add hP) (.inr ENNReal.zero_ne_top) hQ
        (.inr (by simpa using ha'))
    have t2 : Tendsto (fun n ↦ e n * b) atTop (𝓝 (0 * b)) :=
      ENNReal.Tendsto.mul_const hP (.inr hb')
    simpa using t1.add t2
  have h2 : Tendsto (fun n ↦ (a + e n) * (b + d n)) atTop (𝓝 (a * b)) := by
    have t : Tendsto (fun n ↦ (a + e n) * (b + d n)) atTop (𝓝 ((a + 0) * (b + 0))) :=
      ENNReal.Tendsto.mul (tendsto_const_nhds.add hP) (.inr (by simpa using hb'))
        (tendsto_const_nhds.add hQ) (.inr (by simpa using ha'))
    simpa using t
  have hPn (n : ℕ) : polyNorm 2 2 (polyFun (P n)) ≤ a + e n := by
    have := polyNorm_add_le (polyFun (P n) - g) g one_le_two
    rw [sub_add_cancel, polyNorm_sub_comm, add_comm] at this
    exact this
  have hQn (n : ℕ) : polyNorm 2 2 (polyFun (Q n)) ≤ b + d n := by
    have := polyNorm_add_le (polyFun (Q n) - h) h one_le_two
    rw [sub_add_cancel, polyNorm_sub_comm, add_comm] at this
    exact this
  have hlt : a * b < a * b + ε := ENNReal.lt_add_right (ENNReal.mul_ne_top ha' hb') hε
  obtain ⟨n, hn1, hn2⟩ := ((h1.eventually_le_const (pos_iff_ne_zero.2 hε)).and
    (h2.eventually_le_const hlt)).exists
  refine ⟨P n, Q n, ?_, (mul_le_mul' (hPn n) (hQn n)).trans hn2⟩
  have e1 : g * h - polyFun (P n * Q n) =
      polyFun (P n) * (h - polyFun (Q n)) + (g - polyFun (P n)) * h := by
    rw [polyFun_mul]; ring
  have m1 := (aesm_of_memBergmanPoly hh).sub (aesm_polyFun (Q n))
  have m2 := (aesm_of_memBergmanPoly hg).sub (aesm_polyFun (P n))
  rw [e1]
  refine (polyNorm_add_le _ _ le_rfl).trans (le_trans (add_le_add ?_ ?_) hn1)
  · exact (polyNorm_one_mul_le (aesm_polyFun _) m1).trans (mul_le_mul_left (hPn n) _)
  · exact polyNorm_one_mul_le m2 (aesm_of_memBergmanPoly hh)

/-- The common step of Lemma 14: a weak factorization with finite sum is approximated in `A¹` by
finite weak factorizations into polynomials. -/
private theorem exists_approx {f : (ι → ℂ) → ℂ} {g h : ℕ → (ι → ℂ) → ℂ}
    (hg : ∀ k, MemBergmanPoly 2 2 (g k)) (hh : ∀ k, MemBergmanPoly 2 2 (h k))
    (hf : ∀ᵐ z ∂polyMeasure ι 2, HasSum (fun k ↦ g k z * h k z) (f z))
    (hW : ∑' k, polyNorm 2 2 (g k) * polyNorm 2 2 (h k) ≠ ∞) :
    ∃ G H : ℕ → ℕ → MvPolynomial ι ℂ,
      Tendsto (fun N ↦ polyNorm 2 1 (f - polyFun (∑ k ∈ Finset.range N, G N k * H N k)))
        atTop (𝓝 0) ∧
      ∀ N, ∑ k ∈ Finset.range N, polyNorm 2 2 (polyFun (G N k)) * polyNorm 2 2 (polyFun (H N k)) ≤
        ∑' k, polyNorm 2 2 (g k) * polyNorm 2 2 (h k) + ((N : ℝ≥0∞) + 1)⁻¹ := by
  set ε : ℕ → ℝ≥0∞ := fun N ↦ ((N : ℝ≥0∞) + 1)⁻¹ / ((N : ℝ≥0∞) + 1)
  have hε (N : ℕ) : ε N ≠ 0 :=
    (ENNReal.div_pos (ENNReal.inv_ne_zero.2 (by simp)) (by simp)).ne'
  have hsum (N : ℕ) : ∑ _k ∈ Finset.range N, ε N ≤ ((N : ℝ≥0∞) + 1)⁻¹ := by
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact (mul_le_mul_left le_self_add _).trans ENNReal.mul_div_le
  choose G H h1 h2 using fun N k ↦ exists_polyFun_mul_near (hg k) (hh k) (hε N)
  refine ⟨G, H, ?_, fun N ↦ ?_⟩
  swap
  · refine (Finset.sum_le_sum fun k _ ↦ h2 N k).trans ?_
    rw [Finset.sum_add_distrib]
    exact add_le_add (sum_le_tsum _) (hsum N)
  have hm (k : ℕ) : AEStronglyMeasurable (g k * h k) (polyMeasure ι 2) :=
    (aesm_of_memBergmanPoly (hg k)).mul (aesm_of_memBergmanPoly (hh k))
  have hbound (N : ℕ) :
      polyNorm 2 1 (f - polyFun (∑ k ∈ Finset.range N, G N k * H N k)) ≤
        ∑' k, polyNorm 2 2 (g (k + N)) * polyNorm 2 2 (h (k + N)) + ((N : ℝ≥0∞) + 1)⁻¹ := by
    have e : f - polyFun (∑ k ∈ Finset.range N, G N k * H N k) =
        (f - ∑ k ∈ Finset.range N, g k * h k) +
          ∑ k ∈ Finset.range N, (g k * h k - polyFun (G N k * H N k)) := by
      rw [polyFun_sum, Finset.sum_sub_distrib]; ring
    rw [e]
    refine (polyNorm_add_le _ _ le_rfl).trans (add_le_add ?_ ?_)
    · refine (polyNorm_one_le_tsum (F := fun k ↦ g (k + N) * h (k + N)) (fun k ↦ hm _)
        (hf.mono fun z hz ↦ ?_)).trans
        (tsum_le_tsum fun k ↦
          polyNorm_one_mul_le (aesm_of_memBergmanPoly (hg _)) (aesm_of_memBergmanPoly (hh _)))
      rw [Pi.sub_apply, Finset.sum_apply]
      exact (hasSum_nat_add_iff' N).2 hz
    · refine le_trans ?_ (hsum N)
      exact (eLpNorm_sum_le (ENNReal.one_le_ofReal.2 le_rfl)).trans
        (Finset.sum_le_sum fun k _ ↦ h1 N k)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hbound
  have t := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  simpa using (ENNReal.tendsto_sum_nat_add _ hW).add t

private theorem enorm_symbolPairing_sum_le (ρ : (ι →₀ ℕ) → ℂ) (s : Finset ℕ)
    (G H : ℕ → MvPolynomial ι ℂ) :
    ‖symbolPairing 2 ρ (∑ k ∈ s, G k * H k)‖ₑ ≤
      hankelNorm 2 ρ * ∑ k ∈ s, polyNorm 2 2 (polyFun (G k)) * polyNorm 2 2 (polyFun (H k)) := by
  have e : symbolPairing 2 ρ (∑ k ∈ s, G k * H k) = ∑ k ∈ s, symbolPairing 2 ρ (G k * H k) :=
    map_sum (pairingLin 2 ρ) _ _
  rw [e, Finset.mul_sum]
  exact (eNorm_sum_le _ _).trans
    (Finset.sum_le_sum fun k _ ↦ enorm_symbolPairing_mul_le ρ (G k) (H k))

/-- A bound for the limit of the pairings. -/
private theorem enorm_le_of_tendsto_pairing {ρ : (ι →₀ ℕ) → ℂ} (hρ : hankelNorm 2 ρ ≠ ∞) {x : ℂ}
    {W : ℝ≥0∞} {R : ℕ → MvPolynomial ι ℂ} (hR : Tendsto (fun N ↦ symbolPairing 2 ρ (R N)) atTop
      (𝓝 x)) (h : ∀ N, ‖symbolPairing 2 ρ (R N)‖ₑ ≤ hankelNorm 2 ρ * (W + ((N : ℝ≥0∞) + 1)⁻¹)) :
    ‖x‖ₑ ≤ hankelNorm 2 ρ * W := by
  have t := (tendsto_add_atTop_iff_nat 1).2 ENNReal.tendsto_inv_nat_nhds_zero
  have t' : Tendsto (fun N : ℕ ↦ hankelNorm 2 ρ * (W + ((N : ℝ≥0∞) + 1)⁻¹)) atTop
      (𝓝 (hankelNorm 2 ρ * (W + 0))) :=
    ENNReal.Tendsto.const_mul (tendsto_const_nhds.add (by simpa using t)) (.inr hρ)
  rw [add_zero] at t'
  exact le_of_tendsto_of_tendsto' hR.eNorm t' h

/-- If the norm of the form is finite and `⟨·, φ⟩` is bounded on the sum of products, the bound
passes to the weak norm. -/
private theorem enorm_le_hankelNorm_mul_weakNorm {ρ : (ι →₀ ℕ) → ℂ} (h0 : hankelNorm 2 ρ ≠ 0)
    (hρ : hankelNorm 2 ρ ≠ ∞) {f : (ι → ℂ) → ℂ} {x : ℂ}
    (H : ∀ g h : ℕ → (ι → ℂ) → ℂ, (∀ k, MemBergmanPoly 2 2 (g k)) →
      (∀ k, MemBergmanPoly 2 2 (h k)) →
      (∀ᵐ z ∂polyMeasure ι 2, HasSum (fun k ↦ g k z * h k z) (f z)) →
      ∑' k, polyNorm 2 2 (g k) * polyNorm 2 2 (h k) ≠ ∞ →
      ‖x‖ₑ ≤ hankelNorm 2 ρ * ∑' k, polyNorm 2 2 (g k) * polyNorm 2 2 (h k)) :
    ‖x‖ₑ ≤ hankelNorm 2 ρ * weakNorm f := by
  rw [← ENNReal.div_le_iff' h0 hρ]
  refine le_weakNorm fun g h hg hh hf ↦ ?_
  rw [ENNReal.div_le_iff' h0 hρ]
  by_cases hW : ∑' k, polyNorm 2 2 (g k) * polyNorm 2 2 (h k) = ∞
  · rw [hW, ENNReal.mul_top h0]
    exact le_top
  exact H g h hg hh hf hW

/-! ### Lemma 14 -/

private theorem hankelNorm_ne_top_of_finsupp (ρ : (ι →₀ ℕ) →₀ ℂ) :
    hankelNorm 2 (fun κ ↦ ρ κ) ≠ ∞ := by
  have hB : (∑ κ ∈ ρ.support, ‖ρ κ / multiCoeff 2 κ‖ₑ * ENNReal.ofReal (multiCoeff 4 κ)) ≠ ∞ :=
    ENNReal.sum_ne_top.2 fun _ _ ↦ ENNReal.mul_ne_top eNorm_ne_top ENNReal.ofReal_ne_top
  refine ne_top_of_le_ne_top hB ((hankelNorm_le_functionalNorm _).trans (iSup₂_le fun P hP ↦ ?_))
  classical
  have e : symbolPairing 2 (fun κ ↦ ρ κ) P =
      ∑ κ ∈ ρ.support, P.coeff κ * (ρ κ / multiCoeff 2 κ) := by
    rw [symbolPairing_eq_sum 2 _ (Finset.subset_union_left (s₂ := ρ.support))]
    simp_rw [mul_div_assoc]
    refine (Finset.sum_subset Finset.subset_union_right fun κ _ hκ ↦ ?_).symm
    rw [Finsupp.notMem_support_iff.1 hκ, zero_div, mul_zero]
  rw [e]
  refine (eNorm_sum_le _ _).trans (Finset.sum_le_sum fun κ _ ↦ ?_)
  rw [eNorm_mul, mul_comm]
  exact mul_le_mul_right ((enorm_coeff_le P κ).trans (mul_le_of_le_one_right' hP)) _

/-- The coefficients with finitely supported symbol: the easy half of Lemma 14 for all functions. -/
theorem enorm_sum_le_hankelNorm_mul_weakNorm {f : (ι → ℂ) → ℂ} {a : (ι →₀ ℕ) → ℂ}
    (hf : IsPowerSeries 2 1 f a) (ρ : (ι →₀ ℕ) →₀ ℂ) :
    ‖∑ κ ∈ ρ.support, a κ * ρ κ / multiCoeff 2 κ‖ₑ ≤
      hankelNorm 2 (fun κ ↦ ρ κ) * weakNorm f := by
  have hρ := hankelNorm_ne_top_of_finsupp ρ
  by_cases h0 : hankelNorm 2 (fun κ ↦ ρ κ) = 0
  · rw [Finset.sum_eq_zero fun κ _ ↦ ?_]
    · simp
    have := enorm_coeff_symbol_le (fun κ ↦ ρ κ) κ
    rw [h0, nonpos_iff_eq_zero, eNorm_eq_zero] at this
    rw [mul_div_assoc, this, mul_zero]
  refine enorm_le_hankelNorm_mul_weakNorm h0 hρ fun g h hg hh hsum hW ↦ ?_
  obtain ⟨G, H, hR, hW'⟩ := exists_approx hg hh hsum hW
  set R := fun N ↦ ∑ k ∈ Finset.range N, G N k * H N k
  obtain ⟨P, hP, hPa⟩ := hf
  have hcoeff (κ : ι →₀ ℕ) : Tendsto (fun N ↦ (R N).coeff κ) atTop (𝓝 (a κ)) := by
    have h1 : Tendsto (fun N ↦ polyNorm 2 1 (polyFun (R N - P N))) atTop (𝓝 0) := by
      have t := hP.add hR
      rw [add_zero] at t
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ ↦ zero_le)
        fun N ↦ ?_
      have e : polyFun (R N - P N) = (f - polyFun (P N)) + -(f - polyFun (R N)) := by
        rw [polyFun_sub]; ring
      rw [e]
      refine (polyNorm_add_le _ _ le_rfl).trans_eq ?_
      rw [show polyNorm 2 1 (-(f - polyFun (R N))) = polyNorm 2 1 (f - polyFun (R N)) from
        eLpNorm_neg _ _ _]
    have h2 : Tendsto (fun N ↦ (R N - P N).coeff κ) atTop (𝓝 0) := by
      rw [tendsto_iff_eNorm_sub_tendsto_zero]
      simp only [sub_zero]
      have t : Tendsto (fun N ↦ ENNReal.ofReal (multiCoeff 4 κ) *
          polyNorm 2 1 (polyFun (R N - P N))) atTop (𝓝 0) := by
        simpa using ENNReal.Tendsto.const_mul h1 (.inr ENNReal.ofReal_ne_top)
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t (fun _ ↦ zero_le)
        fun N ↦ enorm_coeff_le _ _
    simpa using h2.add (hPa κ)
  have hpair : Tendsto (fun N ↦ symbolPairing 2 (fun κ ↦ ρ κ) (R N)) atTop
      (𝓝 (∑ κ ∈ ρ.support, a κ * ρ κ / multiCoeff 2 κ)) := by
    classical
    have e (N : ℕ) : symbolPairing 2 (fun κ ↦ ρ κ) (R N) =
        ∑ κ ∈ ρ.support, (R N).coeff κ * ρ κ / multiCoeff 2 κ := by
      rw [symbolPairing_eq_sum 2 _ (Finset.subset_union_left (s₂ := ρ.support))]
      refine (Finset.sum_subset Finset.subset_union_right fun κ _ hκ ↦ ?_).symm
      rw [Finsupp.notMem_support_iff.1 hκ, mul_zero, zero_div]
    simp_rw [e]
    exact tendsto_finsetSum _ fun κ _ ↦ ((hcoeff κ).mul_const _).div_const _
  refine enorm_le_of_tendsto_pairing hρ hpair fun N ↦ ?_
  exact (enorm_symbolPairing_sum_le _ _ _ _).trans (mul_le_mul_right (hW' N) _)

/-! ### Dilations of polynomials -/

/-- `z_i ↦ r_i z_i` on polynomials. -/
private noncomputable def dil (r : ι → ℝ) : MvPolynomial ι ℂ →ₐ[ℂ] MvPolynomial ι ℂ :=
  MvPolynomial.aeval fun i ↦ MvPolynomial.C (r i : ℂ) * MvPolynomial.X i

private theorem polyFun_dil (r : ι → ℝ) (P : MvPolynomial ι ℂ) :
    polyFun (dil r P) = dilate r (polyFun P) := by
  ext z
  unfold polyFun dilate dil
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p i hp => simp [hp]

private theorem coeff_dil (r : ι → ℝ) (P : MvPolynomial ι ℂ) (κ : ι →₀ ℕ) :
    (dil r P).coeff κ = P.coeff κ * κ.prod fun i k ↦ (r i : ℂ) ^ k := by
  obtain ⟨Q, hQ, hc⟩ := exists_dilate_polyFun r P
  have : dil r P = Q := MvPolynomial.funext fun z ↦
    congrFun ((polyFun_dil r P).trans hQ) z
  rw [this, hc]

private theorem polyNorm_dil_le {r : ι → ℝ} (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1)
    (P : MvPolynomial ι ℂ) : polyNorm 2 2 (polyFun (dil r P)) ≤ polyNorm 2 2 (polyFun P) := by
  rw [polyFun_dil]
  exact polyNorm_dilate_le one_le_two two_pos hr P

/-- The series `∑ c_4(κ) r^{|κ|}` over the `κ` supported in a finite set converges. -/
private theorem exists_sum_multiCoeff_mul_le (S : Finset ι) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∃ B : ℝ, ∀ t : Finset (ι →₀ ℕ), (∀ κ ∈ t, κ.support ⊆ S) →
      ∑ κ ∈ t, multiCoeff 4 κ * κ.prod (fun _ k ↦ r ^ k) ≤ B := by
  classical
  set u : ℕ → ℝ := fun j ↦ binomCoeff 4 j * r ^ j
  have hu0 (j : ℕ) : 0 ≤ u j := mul_nonneg (binomCoeff_pos four_pos j).le (pow_nonneg hr0 j)
  have hs : Summable u := by
    have h := (hasSum_binomCoeff 4 (w := (r : ℂ))
      (by rwa [Complex.norm_of_nonneg hr0])).summable.norm
    refine h.congr fun j ↦ ?_
    rw [norm_mul, norm_pow, Complex.norm_of_nonneg hr0,
      Complex.norm_of_nonneg (binomCoeff_pos four_pos j).le]
  refine ⟨∏ _i ∈ S, ∑' j, u j, fun t ht ↦ ?_⟩
  set N := t.sup (fun κ ↦ S.sup fun i ↦ κ i) + 1
  have hsub : t ⊆ S.finsupp fun _ ↦ Finset.range N := fun κ hκ ↦ by
    rw [Finset.mem_finsupp_iff]
    refine ⟨ht κ hκ, fun i hi ↦ Finset.mem_range.2 (Nat.lt_succ_of_le ?_)⟩
    exact (Finset.le_sup (f := fun i ↦ κ i) hi).trans
      (Finset.le_sup (f := fun κ ↦ S.sup fun i ↦ κ i) hκ)
  have e : ∀ κ ∈ S.finsupp fun _ ↦ Finset.range N,
      multiCoeff 4 κ * κ.prod (fun _ k ↦ r ^ k) = ∏ i ∈ S, u (κ i) := fun κ hκ ↦ by
    have h := (Finset.mem_finsupp_iff.1 hκ).1
    rw [multiCoeff, ← Finsupp.prod_mul,
      Finsupp.prod_of_support_subset _ h _ fun i _ ↦ by simp [binomCoeff]]
  have h0 (κ : ι →₀ ℕ) : 0 ≤ multiCoeff 4 κ * κ.prod (fun _ k ↦ r ^ k) :=
    mul_nonneg (multiCoeff_pos four_pos κ).le (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr0 _)
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub fun κ _ _ ↦ h0 κ).trans ?_
  rw [Finset.sum_congr rfl e]
  have e2 : ∑ κ ∈ S.finsupp (fun _ ↦ Finset.range N), ∏ i ∈ S, u (κ i) =
      ∏ _i ∈ S, ∑ j ∈ Finset.range N, u j := by
    rw [Finset.prod_sum, Finset.finsupp, Finset.sum_map]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [← Finset.prod_attach S]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    simp [Finsupp.indicator_of_mem i.property]
  rw [e2]
  rw [Finset.prod_const, Finset.prod_const]
  exact pow_le_pow_left₀ (Finset.sum_nonneg fun j _ ↦ hu0 j)
    (hs.sum_le_tsum _ fun j _ ↦ hu0 j) _

/-- The dilated pairing is bounded by the norm in `A¹`, uniformly. -/
private theorem exists_enorm_symbolPairing_dil_le {ρ : (ι →₀ ℕ) → ℂ} (hρ : hankelNorm 2 ρ ≠ ∞)
    (S : Finset ι) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ι → ℝ) (ht : ∀ i ∈ S, t i = r)
    (ht' : ∀ i ∉ S, t i = 0) :
    ∃ C : ℝ≥0∞, C ≠ ∞ ∧ ∀ Q : MvPolynomial ι ℂ,
      ‖symbolPairing 2 ρ (dil t Q)‖ₑ ≤ C * polyNorm 2 1 (polyFun Q) := by
  classical
  obtain ⟨B, hB⟩ := exists_sum_multiCoeff_mul_le S hr0 hr1
  refine ⟨hankelNorm 2 ρ * ENNReal.ofReal B, ENNReal.mul_ne_top hρ ENNReal.ofReal_ne_top,
    fun Q ↦ ?_⟩
  set s := Q.support.filter fun κ ↦ κ.support ⊆ S
  have hsupp : (dil t Q).support ⊆ Q.support := fun κ hκ ↦ by
    rw [MvPolynomial.mem_support_iff, coeff_dil] at hκ
    exact MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hκ)
  have e : symbolPairing 2 ρ (dil t Q) =
      ∑ κ ∈ s, Q.coeff κ * (r : ℂ) ^ (∑ i ∈ κ.support, κ i) * (ρ κ / multiCoeff 2 κ) := by
    rw [symbolPairing_eq_sum 2 ρ hsupp]
    refine (Finset.sum_subset (Finset.filter_subset _ _) fun κ hκ hκs ↦ ?_).symm.trans
      (Finset.sum_congr rfl fun κ hκ ↦ ?_)
    · have : ¬ κ.support ⊆ S := fun h ↦ hκs (Finset.mem_filter.2 ⟨hκ, h⟩)
      obtain ⟨i, hi, hiS⟩ := Finset.not_subset.1 this
      have : (κ.prod fun i k ↦ (t i : ℂ) ^ k) = 0 :=
        Finset.prod_eq_zero hi (by
          change (t i : ℂ) ^ κ i = 0
          rw [ht' i hiS, Complex.ofReal_zero, zero_pow (Finsupp.mem_support_iff.1 hi)])
      rw [coeff_dil, this, mul_zero, zero_mul, zero_div]
    · have h := (Finset.mem_filter.1 hκ).2
      have : (κ.prod fun i k ↦ (t i : ℂ) ^ k) = (r : ℂ) ^ (∑ i ∈ κ.support, κ i) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        change (t i : ℂ) ^ κ i = (r : ℂ) ^ κ i
        rw [ht i (h hi)]
      rw [coeff_dil, this, mul_div_assoc]
  have hterm (κ : ι →₀ ℕ) :
      ‖Q.coeff κ * (r : ℂ) ^ (∑ i ∈ κ.support, κ i) * (ρ κ / multiCoeff 2 κ)‖ₑ ≤
        hankelNorm 2 ρ * ENNReal.ofReal (multiCoeff 4 κ * κ.prod (fun _ k ↦ r ^ k)) *
          polyNorm 2 1 (polyFun Q) := by
    have h1 : ‖(r : ℂ) ^ (∑ i ∈ κ.support, κ i)‖ₑ =
        ENNReal.ofReal (κ.prod fun _ k ↦ r ^ k) := by
      rw [← ofReal_norm, norm_pow, Complex.norm_of_nonneg hr0, ← Finset.prod_pow_eq_pow_sum]
      rfl
    rw [eNorm_mul, eNorm_mul, h1, ENNReal.ofReal_mul (multiCoeff_pos four_pos κ).le]
    refine (mul_le_mul' (mul_le_mul_left (enorm_coeff_le Q κ) _)
      (enorm_coeff_symbol_le ρ κ)).trans_eq ?_
    ring
  rw [e]
  refine (eNorm_sum_le _ _).trans ((Finset.sum_le_sum fun κ _ ↦ hterm κ).trans ?_)
  have hn : ∀ κ ∈ s, 0 ≤ multiCoeff 4 κ * κ.prod (fun _ k ↦ r ^ k) := fun κ _ ↦
    mul_nonneg (multiCoeff_pos four_pos κ).le (Finset.prod_nonneg fun _ _ ↦ pow_nonneg hr0 _)
  rw [← Finset.sum_mul, ← Finset.mul_sum, ← ENNReal.ofReal_sum_of_nonneg hn]
  gcongr
  exact hB s fun κ hκ ↦ (Finset.mem_filter.1 hκ).2

/-- `|⟨P, φ⟩| ≤ ‖H_φ‖ ‖P‖_{A² ⊙ A²}` for the polynomials. -/
private theorem enorm_symbolPairing_le_weakNorm {ρ : (ι →₀ ℕ) → ℂ} (hρ : hankelNorm 2 ρ ≠ ∞)
    (P : MvPolynomial ι ℂ) :
    ‖symbolPairing 2 ρ P‖ₑ ≤ hankelNorm 2 ρ * weakNorm (polyFun P) := by
  classical
  by_cases h0 : hankelNorm 2 ρ = 0
  · have : symbolPairing 2 ρ P = 0 := by
      refine Finset.sum_eq_zero fun κ _ ↦ ?_
      have := enorm_coeff_symbol_le ρ κ
      rw [h0, nonpos_iff_eq_zero, eNorm_eq_zero] at this
      rw [mul_div_assoc, this, mul_zero]
    simp [this]
  refine enorm_le_hankelNorm_mul_weakNorm h0 hρ fun g h hg hh hsum hW ↦ ?_
  obtain ⟨G, H, hR, hW'⟩ := exists_approx hg hh hsum hW
  set R := fun N ↦ ∑ k ∈ Finset.range N, G N k * H N k
  set t : ℝ → ι → ℝ := fun r i ↦ if i ∈ P.vars then r else 0 with ht
  have key (r : ℝ) (hr : r ∈ Ioo (0 : ℝ) 1) : ‖symbolPairing 2 ρ (dil (t r) P)‖ₑ ≤
      hankelNorm 2 ρ * ∑' k, polyNorm 2 2 (g k) * polyNorm 2 2 (h k) := by
    have htI (i : ι) : t r i ∈ Icc (0 : ℝ) 1 := by
      simp only [ht]
      split_ifs
      · exact ⟨hr.1.le, hr.2.le⟩
      · exact ⟨le_rfl, zero_le_one⟩
    obtain ⟨C, hC, hCb⟩ := exists_enorm_symbolPairing_dil_le hρ P.vars hr.1.le hr.2 (t r)
      (fun i hi ↦ ite_eq_left hi) fun i hi ↦ ite_eq_right hi
    have hlim : Tendsto (fun N ↦ symbolPairing 2 ρ (dil (t r) (R N))) atTop
        (𝓝 (symbolPairing 2 ρ (dil (t r) P))) := by
      rw [tendsto_iff_eNorm_sub_tendsto_zero]
      have t0 : Tendsto (fun N ↦ C * polyNorm 2 1 (polyFun (R N - P))) atTop (𝓝 0) := by
        have h1 : Tendsto (fun N ↦ polyNorm 2 1 (polyFun (R N - P))) atTop (𝓝 0) :=
          hR.congr fun N ↦ by rw [polyNorm_sub_comm, polyFun_sub]
        simpa using ENNReal.Tendsto.const_mul h1 (.inr hC)
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds t0 (fun _ ↦ zero_le)
        fun N ↦ ?_
      have e : symbolPairing 2 ρ (dil (t r) (R N)) - symbolPairing 2 ρ (dil (t r) P) =
          symbolPairing 2 ρ (dil (t r) (R N - P)) := by
        rw [map_sub]
        exact (map_sub (pairingLin 2 ρ) _ _).symm
      simp only [e]
      exact hCb _
    refine enorm_le_of_tendsto_pairing hρ hlim fun N ↦ ?_
    have e : dil (t r) (R N) = ∑ k ∈ Finset.range N, dil (t r) (G N k) * dil (t r) (H N k) := by
      simp only [R, map_sum, map_mul]
    rw [e]
    refine (enorm_symbolPairing_sum_le _ _ _ _).trans (mul_le_mul_right ?_ _)
    exact (Finset.sum_le_sum fun k _ ↦
      mul_le_mul' (polyNorm_dil_le htI _) (polyNorm_dil_le htI _)).trans (hW' N)
  have hcont : Tendsto (fun r : ℝ ↦ symbolPairing 2 ρ (dil (t r) P)) (𝓝[<] 1)
      (𝓝 (symbolPairing 2 ρ P)) := by
    have hsupp (r : ℝ) : (dil (t r) P).support ⊆ P.support := fun κ hκ ↦ by
      rw [MvPolynomial.mem_support_iff, coeff_dil] at hκ
      exact MvPolynomial.mem_support_iff.2 (left_ne_zero_of_mul hκ)
    have e (r : ℝ) : symbolPairing 2 ρ (dil (t r) P) =
        ∑ κ ∈ P.support, P.coeff κ * (r : ℂ) ^ (∑ i ∈ κ.support, κ i) * ρ κ /
          multiCoeff 2 κ := by
      rw [symbolPairing_eq_sum 2 ρ (hsupp r)]
      refine Finset.sum_congr rfl fun κ hκ ↦ ?_
      have : (κ.prod fun i k ↦ (t r i : ℂ) ^ k) = (r : ℂ) ^ (∑ i ∈ κ.support, κ i) := by
        rw [← Finset.prod_pow_eq_pow_sum]
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have : i ∈ P.vars := (MvPolynomial.mem_vars_iff_mem_support i).2 ⟨κ, hκ, hi⟩
        change (t r i : ℂ) ^ κ i = (r : ℂ) ^ κ i
        simp only [ht, ite_eq_left this]
      rw [coeff_dil, this]
    have hc : Continuous fun r : ℝ ↦
        ∑ κ ∈ P.support, P.coeff κ * (r : ℂ) ^ (∑ i ∈ κ.support, κ i) * ρ κ /
          multiCoeff 2 κ := by fun_prop
    have := (hc.tendsto 1).mono_left (nhdsWithin_le_nhds (s := Iio (1 : ℝ)))
    simp only [Complex.ofReal_one, one_pow, mul_one] at this
    exact this.congr fun r ↦ (e r).symm
  refine le_of_tendsto hcont.eNorm ?_
  filter_upwards [Ioo_mem_nhdsLT (zero_lt_one' ℝ)] with r hr using key r hr

/-- **Lemma 14**, first part: `‖H_φ‖` is the norm of `φ` in the dual of `A² ⊙ A²`. -/
theorem hankelNorm_eq_iSup_weakNorm (ρ : (ι →₀ ℕ) → ℂ) :
    hankelNorm 2 ρ =
      ⨆ (P : MvPolynomial ι ℂ) (_ : weakNorm (polyFun P) ≤ 1), ‖symbolPairing 2 ρ P‖ₑ := by
  refine le_antisymm (iSup₂_le fun f g ↦ iSup₂_le fun hf hg ↦ ?_) (iSup₂_le fun P hP ↦ ?_)
  · exact le_iSup₂_of_le (f * g) ((weakNorm_polyFun_mul_le f g).trans (mul_le_one hf hg)) le_rfl
  by_cases hρ : hankelNorm 2 ρ = ∞
  · rw [hρ]
    exact le_top
  exact (enorm_symbolPairing_le_weakNorm hρ P).trans (mul_le_of_le_one_right' hP)

/-! ### The weak norm as a seminorm on the polynomials -/

private theorem exists_weakFactorization_lt {f : (ι → ℂ) → ℂ} (hf : weakNorm f ≠ ∞) {ε : ℝ≥0∞}
    (hε : ε ≠ 0) : ∃ g h : ℕ → (ι → ℂ) → ℂ, (∀ j, MemBergmanPoly 2 2 (g j)) ∧
      (∀ j, MemBergmanPoly 2 2 (h j)) ∧
      (∀ᵐ z ∂polyMeasure ι 2, HasSum (fun j ↦ g j z * h j z) (f z)) ∧
      ∑' j, polyNorm 2 2 (g j) * polyNorm 2 2 (h j) < weakNorm f + ε := by
  have h1 : weakNorm f < weakNorm f + ε := ENNReal.lt_add_right hf hε
  conv_lhs at h1 => rw [weakNorm]
  simp only [iInf_lt_iff] at h1
  obtain ⟨g, h, hg, hh, hgh, hlt⟩ := h1
  exact ⟨g, h, hg, hh, hgh, hlt⟩

/-- The weak norm is countably subadditive. Adapted from `Nehari.weakNorm_le_tsum` of MR2993031
(`NehariPolydisc/WeakFactorization.lean`). -/
private theorem weakNorm_le_tsum {F : ℕ → (ι → ℂ) → ℂ} {f : (ι → ℂ) → ℂ}
    (hf : ∀ᵐ z ∂polyMeasure ι 2, HasSum (fun k ↦ F k z) (f z)) :
    weakNorm f ≤ ∑' k, weakNorm (F k) := by
  rcases eq_or_ne (∑' k, weakNorm (F k)) ∞ with hS | hS
  · rw [hS]; exact le_top
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  obtain ⟨δ, hδ, hδε⟩ := ENNReal.exists_pos_sum_of_countable (ENNReal.coe_ne_zero.2 hε.ne') ℕ
  choose g h hg hh hgh hlt using fun k ↦ exists_weakFactorization_lt
    (ne_top_of_tsum_ne_top hS k) (ENNReal.coe_ne_zero.2 (hδ k).ne')
  let e := Nat.pairEquiv.symm
  have hle : ∑' i : ℕ × ℕ, polyNorm 2 2 (g i.1 i.2) * polyNorm 2 2 (h i.1 i.2) ≤
      ∑' k, weakNorm (F k) + ε := by
    rw [CompleteLattice.summable.tsum_prod' fun _ ↦ CompleteLattice.summable]
    calc ∑' k, ∑' j, polyNorm 2 2 (g k j) * polyNorm 2 2 (h k j)
        ≤ ∑' k, (weakNorm (F k) + δ k) := tsum_le_tsum fun k ↦ (hlt k).le
      _ = ∑' k, weakNorm (F k) + ∑' k, (δ k : ℝ≥0∞) := CompleteLattice.summable.tsum_add
        CompleteLattice.summable
      _ ≤ _ := by gcongr
  have hfin : ∑' i : ℕ × ℕ, polyNorm 2 2 (g i.1 i.2) * polyNorm 2 2 (h i.1 i.2) ≠ ∞ :=
    (hle.trans_lt (ENNReal.add_lt_top.2 ⟨hS.lt_top, ENNReal.coe_lt_top⟩)).ne
  have hm (i : ℕ × ℕ) : AEStronglyMeasurable (g i.1 i.2 * h i.1 i.2) (polyMeasure ι 2) :=
    (aesm_of_memBergmanPoly (hg _ _)).mul (aesm_of_memBergmanPoly (hh _ _))
  have hae := ae_summable_of_tsum_polyNorm_ne_top hm (ne_top_of_le_ne_top hfin
    (tsum_le_tsum fun i ↦
      polyNorm_one_mul_le (aesm_of_memBergmanPoly (hg i.1 i.2))
        (aesm_of_memBergmanPoly (hh i.1 i.2))))
  refine (weakNorm_le_of (fun n ↦ g (e n).1 (e n).2) (fun n ↦ h (e n).1 (e n).2)
    (fun n ↦ hg _ _) (fun n ↦ hh _ _) ?_).trans
    ((e.tsum_eq fun i : ℕ × ℕ ↦ polyNorm 2 2 (g i.1 i.2) * polyNorm 2 2 (h i.1 i.2)).trans_le hle)
  filter_upwards [hf, hae, ae_all_iff.2 hgh] with z h1 h2 h3
  have h4 : Summable fun i : ℕ × ℕ ↦ g i.1 i.2 z * h i.1 i.2 z := h2
  have h5 := h4.hasSum.prod_fiberwise fun k ↦ h3 k
  rw [← h5.unique h1]
  exact (e.hasSum_iff (f := fun i : ℕ × ℕ ↦ g i.1 i.2 z * h i.1 i.2 z)).2 h4.hasSum

private theorem weakNorm_eq_zero_of_ae {f : (ι → ℂ) → ℂ} (hf : f =ᵐ[polyMeasure ι 2] 0) :
    weakNorm f = 0 := by
  have h := weakNorm_le_mul (f := f) (memBergmanPoly_zero 2) (memBergmanPoly_zero 2)
    (by rwa [mul_zero])
  simpa [polyNorm_zero] using h

private theorem weakNorm_zero : weakNorm (0 : (ι → ℂ) → ℂ) = 0 :=
  weakNorm_eq_zero_of_ae .rfl

private theorem weakNorm_add_le (f g : (ι → ℂ) → ℂ) :
    weakNorm (f + g) ≤ weakNorm f + weakNorm g := by
  let F : ℕ → (ι → ℂ) → ℂ := Pi.single 0 f + Pi.single 1 g
  have hF (k : ℕ) (hk : k ∉ Finset.range 2) : F k = 0 := by
    have := Finset.mem_range.not.1 hk
    simp only [F, Pi.add_apply, Pi.single_eq_of_ne (show k ≠ 0 by omega),
      Pi.single_eq_of_ne (show k ≠ 1 by omega), add_zero]
  refine (weakNorm_le_tsum (F := F) (.of_forall fun z ↦ ?_)).trans_eq ?_
  · have h : HasSum (fun k ↦ F k z) (∑ k ∈ Finset.range 2, F k z) :=
      hasSum_sum_of_ne_finset_zero fun k hk ↦ by rw [hF k hk]; rfl
    simpa [Finset.sum_range_succ, F] using h
  · rw [tsum_eq_sum (s := Finset.range 2) fun k hk ↦ by rw [hF k hk, weakNorm_zero]]
    simp [Finset.sum_range_succ, F]

private theorem weakNorm_const_smul_le {c : ℂ} (hc : c ≠ 0) (f : (ι → ℂ) → ℂ) :
    weakNorm (c • f) ≤ ‖c‖ₑ * weakNorm f := by
  have h0 : ‖c‖ₑ ≠ 0 := by rwa [Ne, eNorm_eq_zero]
  rw [← ENNReal.div_le_iff' h0 eNorm_ne_top]
  refine le_weakNorm fun g h hg hh hf ↦ ?_
  rw [ENNReal.div_le_iff' h0 eNorm_ne_top]
  refine (weakNorm_le_of (fun j ↦ c • g j) h (fun j ↦ memBergmanPoly_const_smul (hg j) c)
    hh ?_).trans_eq ?_
  · filter_upwards [hf] with z hz
    refine (hz.mul_left c).congr_fun fun j ↦ ?_
    rw [Pi.smul_apply, smul_eq_mul, mul_assoc]
  · simp_rw [polyNorm_smul, mul_assoc]
    rw [ENNReal.tsum_mul_left]

private theorem weakNorm_const_smul (c : ℂ) (f : (ι → ℂ) → ℂ) :
    weakNorm (c • f) = ‖c‖ₑ * weakNorm f := by
  rcases eq_or_ne c 0 with rfl | hc
  · rw [zero_smul, weakNorm_zero, eNorm_zero, zero_mul]
  refine le_antisymm (weakNorm_const_smul_le hc f) ?_
  have h := weakNorm_const_smul_le (inv_ne_zero hc) (c • f)
  rw [smul_smul, inv_mul_cancel₀ hc, one_smul] at h
  calc ‖c‖ₑ * weakNorm f ≤ ‖c‖ₑ * (‖c⁻¹‖ₑ * weakNorm (c • f)) := by gcongr
    _ = ‖c * c⁻¹‖ₑ * weakNorm (c • f) := by rw [eNorm_mul, mul_assoc]
    _ = weakNorm (c • f) := by rw [mul_inv_cancel₀ hc, eNorm_one, one_mul]

private noncomputable def weakSeminorm (ι : Type*) : Seminorm ℂ (MvPolynomial ι ℂ) :=
  Seminorm.of (fun q ↦ (weakNorm (polyFun q)).toReal)
    (fun f g ↦ by
      rw [polyFun_add, ← ENNReal.toReal_add (weakNorm_polyFun_ne_top f) (weakNorm_polyFun_ne_top g)]
      exact ENNReal.toReal_mono (ENNReal.add_ne_top.2
        ⟨weakNorm_polyFun_ne_top f, weakNorm_polyFun_ne_top g⟩) (weakNorm_add_le _ _))
    (fun c f ↦ by
      rw [polyFun_smul, weakNorm_const_smul, ENNReal.toReal_mul, toReal_eNorm])

/-- Hahn–Banach for a seminorm; copied from MR2993031
(`NehariPolydisc/WeakFactorization.lean`). -/
private theorem exists_linearMap_norm_le_seminorm {V : Type*} [AddCommGroup V] [Module ℂ V]
    (N : Seminorm ℂ V) (p : V) :
    ∃ L : V →ₗ[ℂ] ℂ, (∀ q, ‖L q‖ ≤ N q) ∧ L p = (N p : ℂ) := by
  rcases eq_or_ne p 0 with rfl | hp
  · exact ⟨0, fun q ↦ by simp, by simp⟩
  let e := LinearEquiv.toSpanNonzeroSingleton ℂ V p hp
  let f : Module.Dual ℂ (Submodule.span ℂ {p}) := (N p : ℂ) • e.symm.toLinearMap
  obtain ⟨g, hg, hgN⟩ := Module.Dual.exists_extension_of_le_seminorm
    (Submodule.span ℂ {p}) f (p := N) (by
      intro x
      obtain ⟨c, rfl⟩ := e.surjective x
      have : ((e c : Submodule.span ℂ {p}) : V) = c • p := rfl
      rw [this, map_smul_eq_mul]
      simp [f, abs_of_nonneg (apply_nonneg N p), mul_comm])
  refine ⟨g, hgN, ?_⟩
  have h1 := hg (e 1)
  have h2 : ((e 1 : Submodule.span ℂ {p}) : V) = p := by
    change (1 : ℂ) • p = p
    simp
  rw [h2] at h1
  rw [h1]
  simp [f]

/-- Every linear functional on the polynomials is the pairing with a symbol. -/
private theorem exists_symbol (L : MvPolynomial ι ℂ →ₗ[ℂ] ℂ) :
    ∃ ρ : (ι →₀ ℕ) → ℂ, ∀ P, symbolPairing 2 ρ P = L P := by
  refine ⟨fun κ ↦ multiCoeff 2 κ * L (MvPolynomial.monomial κ 1), fun P ↦ ?_⟩
  suffices h : pairingLin 2 (fun κ ↦ multiCoeff 2 κ * L (MvPolynomial.monomial κ 1)) = L from
    LinearMap.congr_fun h P
  refine MvPolynomial.linearMap_ext fun κ ↦ LinearMap.ext_ring ?_
  change symbolPairing 2 _ (MvPolynomial.monomial κ 1) = L (MvPolynomial.monomial κ 1)
  have : (multiCoeff 2 κ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (multiCoeff_pos two_pos κ).ne'
  rw [symbolPairing_monomial, one_mul, mul_div_cancel_left₀ _ this]

/-! ### Uniform boundedness, copied from MR2993031 -/

private theorem exists_forall_norm_apply_le_mul {F S : Type*} [NormedAddCommGroup F]
    [NormedSpace ℂ F] [CompleteSpace F] (Y : Submodule ℂ F) (hY : IsClosed (Y : Set F))
    (T : S → F →ₗ[ℂ] ℂ) (hT : ∀ s, Continuous (T s)) (h : ∀ x ∈ Y, ∃ C, ∀ s, ‖T s x‖ ≤ C) :
    ∃ K, 0 ≤ K ∧ ∀ s, ∀ x ∈ Y, ‖T s x‖ ≤ K * ‖x‖ := by
  have : CompleteSpace Y := hY.completeSpace_coe
  obtain ⟨K, hK⟩ := banach_steinhaus
    (g := fun s ↦ (⟨T s, hT s⟩ : F →L[ℂ] ℂ).comp Y.subtypeL) fun x ↦ h x x.property
  exact ⟨max K 0, le_max_right _ _, fun s x hx ↦
    ContinuousLinearMap.le_of_opNorm_le _ ((hK s).trans (le_max_left _ _)) (⟨x, hx⟩ : Y)⟩

private theorem exists_forall_norm_bilin_le_mul {H S I : Type*} [NormedAddCommGroup H]
    [NormedSpace ℂ H] (x y x' y' : I → H) (u v : S → H)
    (h : ∀ B : H →L[ℂ] H →L[ℂ] ℂ, (∀ i, B (x i) (y i) = B (x' i) (y' i)) →
      ∃ C, ∀ s, ‖B (u s) (v s)‖ ≤ C) :
    ∃ K, 0 ≤ K ∧ ∀ s, ∀ B : H →L[ℂ] H →L[ℂ] ℂ, (∀ i, B (x i) (y i) = B (x' i) (y' i)) →
      ‖B (u s) (v s)‖ ≤ K * ‖B‖ := by
  have hcont (x y : H) : Continuous fun B : H →L[ℂ] H →L[ℂ] ℂ ↦ B x y := by fun_prop
  let Y : Submodule ℂ (H →L[ℂ] H →L[ℂ] ℂ) :=
    { carrier := {B | ∀ i, B (x i) (y i) = B (x' i) (y' i)}
      zero_mem' := fun i ↦ rfl
      add_mem' := fun hA hB i ↦ by simpa using congrArg₂ (· + ·) (hA i) (hB i)
      smul_mem' := fun c B hB i ↦ by simpa using congrArg (c * ·) (hB i) }
  have hY : IsClosed (Y : Set (H →L[ℂ] H →L[ℂ] ℂ)) := by
    change IsClosed {B : H →L[ℂ] H →L[ℂ] ℂ | ∀ i, B (x i) (y i) = B (x' i) (y' i)}
    rw [Set.ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (hcont _ _) (hcont _ _)
  let T (s : S) : (H →L[ℂ] H →L[ℂ] ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun B ↦ B (u s) (v s)
      map_add' := fun A B ↦ rfl
      map_smul' := fun c B ↦ rfl }
  exact exists_forall_norm_apply_le_mul Y hY T (fun s ↦ hcont _ _) fun B hB ↦ h B hB

/-! ### From bounded functionals to a constant -/

private theorem memLp_polyFun (P : MvPolynomial ι ℂ) :
    MemLp (polyFun P) 2 (polyMeasure ι 2) := by
  have h := polyNorm_polyFun_lt_top 2 2 P
  rw [polyNorm, ENNReal.ofReal_ofNat] at h
  exact (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).2 h

/-- The polynomials in `L²(𝐦_2)`. -/
private noncomputable def polyLp (ι : Type*) :
    MvPolynomial ι ℂ →ₗ[ℂ] Lp ℂ 2 (polyMeasure ι 2) where
  toFun P := MemLp.toLp (polyFun P) (memLp_polyFun P)
  map_add' P Q := by
    rw [← MemLp.toLp_add]
    exact MemLp.toLp_congr _ _ (.of_eq (polyFun_add P Q))
  map_smul' c P := by
    rw [RingHom.id_apply, ← MemLp.toLp_const_smul]
    exact MemLp.toLp_congr _ _ (.of_eq (polyFun_smul c P))

private theorem enorm_polyLp (P : MvPolynomial ι ℂ) :
    ‖polyLp ι P‖ₑ = polyNorm 2 2 (polyFun P) := by
  rw [polyNorm, ENNReal.ofReal_ofNat]
  exact Lp.eNorm_toLp (memLp_polyFun P)

private theorem polyLp_injective : Function.Injective (polyLp ι) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro P hP
  refine eq_zero_of_polyNorm_two_eq_zero ?_
  rw [← enorm_polyLp, hP, eNorm_zero]

/-- If every bounded Hankel form defines a bounded functional on `A¹`, the values on the unit ball
of `A¹` of the forms are uniformly bounded. -/
private theorem exists_forall_enorm_symbolPairing_le
    (h : ∀ ρ : (ι →₀ ℕ) → ℂ, hankelNorm 2 ρ < ∞ → functionalNorm 1 ρ < ∞) :
    ∃ K : ℝ≥0∞, K ≠ ∞ ∧ ∀ ρ : (ι →₀ ℕ) → ℂ, hankelNorm 2 ρ ≤ 1 →
      ∀ P : MvPolynomial ι ℂ, polyNorm 2 1 (polyFun P) ≤ 1 → ‖symbolPairing 2 ρ P‖ₑ ≤ K := by
  let V := LinearMap.range (polyLp ι)
  let e := LinearEquiv.ofInjective (polyLp ι) polyLp_injective
  have hen (P : MvPolynomial ι ℂ) : ‖e P‖ₑ = polyNorm 2 2 (polyFun P) := enorm_polyLp P
  have he (P : MvPolynomial ι ℂ) : ENNReal.ofReal ‖e P‖ = polyNorm 2 2 (polyFun P) := by
    rw [ofReal_norm, hen]
  obtain ⟨K, hK0, hK⟩ := exists_forall_norm_bilin_le_mul (H := V)
    (fun i : MvPolynomial ι ℂ × MvPolynomial ι ℂ ↦ e i.1) (fun i ↦ e i.2)
    (fun i ↦ e (i.1 * i.2)) (fun _ ↦ e 1)
    (fun p : {p : MvPolynomial ι ℂ // polyNorm 2 1 (polyFun p) ≤ 1} ↦ e p.val) (fun _ ↦ e 1)
    fun B hB ↦ by
      obtain ⟨ρ, hρ⟩ := exists_symbol ((B.flip (e 1)).toLinearMap ∘ₗ e.toLinearMap)
      replace hρ (P) : symbolPairing 2 ρ P = B (e P) (e 1) := hρ P
      have hb : hankelNorm 2 ρ < ∞ := by
        refine lt_of_le_of_lt (iSup₂_le fun f g ↦ iSup₂_le fun hf hg ↦ ?_)
          (ENNReal.ofReal_lt_top (r := ‖B‖))
        change ‖symbolPairing 2 ρ (f * g)‖ₑ ≤ ENNReal.ofReal ‖B‖
        rw [hρ, ← hB (f, g), ← ofReal_norm]
        refine ENNReal.ofReal_le_ofReal ((B.le_opNorm₂ _ _).trans ?_)
        have h1 (P : MvPolynomial ι ℂ) (hP : polyNorm 2 2 (polyFun P) ≤ 1) : ‖e P‖ ≤ 1 := by
          rwa [← ENNReal.ofReal_le_one, he]
        calc ‖B‖ * ‖e f‖ * ‖e g‖ ≤ ‖B‖ * 1 * 1 := by
              gcongr
              exacts [h1 f hf, h1 g hg]
          _ = ‖B‖ := by rw [mul_one, mul_one]
      refine ⟨(functionalNorm 1 ρ).toReal, fun p ↦ ?_⟩
      rw [← hρ, ← toReal_eNorm]
      exact ENNReal.toReal_mono (h ρ hb).ne
        (le_iSup₂ (f := fun (P : MvPolynomial ι ℂ) (_ : polyNorm 2 1 (polyFun P) ≤ 1) ↦
          ‖symbolPairing 2 ρ P‖ₑ) p.val p.property)
  refine ⟨ENNReal.ofReal K, ENNReal.ofReal_ne_top, fun ρ hρ P hP ↦ ?_⟩
  let M : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] ℂ :=
    (LinearMap.mul ℂ (MvPolynomial ι ℂ)).compr₂ (pairingLin 2 ρ)
  have hM (x y : V) : ‖M.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap x y‖ ≤ 1 * ‖x‖ * ‖y‖ := by
    obtain ⟨f, rfl⟩ := e.surjective x
    obtain ⟨g, rfl⟩ := e.surjective y
    have e1 : M.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap (e f) (e g) =
        symbolPairing 2 ρ (f * g) := by
      change M (e.symm (e f)) (e.symm (e g)) = _
      rw [e.symm_apply_apply, e.symm_apply_apply]
      rfl
    rw [e1, one_mul, ← ENNReal.ofReal_le_ofReal_iff (by positivity), ofReal_norm,
      ENNReal.ofReal_mul (norm_nonneg _), he, he]
    exact (enorm_symbolPairing_mul_le ρ f g).trans (mul_le_of_le_one_left' hρ)
  let B := LinearMap.mkContinuous₂ (M.compl₁₂ e.symm.toLinearMap e.symm.toLinearMap) 1 hM
  have hB (f g : MvPolynomial ι ℂ) : B (e f) (e g) = symbolPairing 2 ρ (f * g) := by
    change M (e.symm (e f)) (e.symm (e g)) = _
    rw [e.symm_apply_apply, e.symm_apply_apply]
    rfl
  have h1 := (hK ⟨P, hP⟩ B fun i ↦ by rw [hB, hB, mul_one]).trans
    (mul_le_mul_of_nonneg_left (LinearMap.mkContinuous₂_norm_le _ zero_le_one hM) hK0)
  rw [hB, mul_one, mul_one] at h1
  rw [← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h1

/-- A bound for the weak norm on the unit ball of the polynomials gives it for all of them. -/
private theorem weakNorm_polyFun_le_mul {K : ℝ≥0∞}
    (h : ∀ P : MvPolynomial ι ℂ, polyNorm 2 1 (polyFun P) ≤ 1 → weakNorm (polyFun P) ≤ K)
    (P : MvPolynomial ι ℂ) : weakNorm (polyFun P) ≤ K * polyNorm 2 1 (polyFun P) := by
  set n := polyNorm 2 1 (polyFun P) with hn
  have hnt : n ≠ ∞ := (polyNorm_polyFun_lt_top 2 1 P).ne
  rcases eq_or_ne n 0 with h0 | h0
  · have : polyFun P =ᵐ[polyMeasure ι 2] 0 := by
      rw [hn, polyNorm, ENNReal.ofReal_one] at h0
      exact (eLpNorm_eq_zero_iff one_ne_zero).1 h0
    rw [weakNorm_eq_zero_of_ae this]
    exact zero_le
  have h3 : 0 < n.toReal := ENNReal.toReal_pos h0 hnt
  set c : ℂ := (n.toReal : ℂ)⁻¹
  have hc : ‖c‖ₑ = n⁻¹ := by
    rw [← ofReal_norm, norm_inv, Complex.norm_of_nonneg h3.le, ENNReal.ofReal_inv_of_pos h3,
      ENNReal.ofReal_toReal hnt]
  have h1 := h (c • P) (by
    rw [polyFun_smul, polyNorm_smul, hc, ← hn, ENNReal.inv_mul_cancel h0 hnt])
  rwa [polyFun_smul, weakNorm_const_smul, hc, mul_comm, ← div_eq_mul_inv,
    ENNReal.div_le_iff h0 hnt] at h1

/-- A bound for the weak norm of the polynomials gives a finite constant for all of `A¹`. -/
private theorem weakFactConst_lt_top_of_forall {K : ℝ≥0∞} (hK : K ≠ ∞)
    (h : ∀ P : MvPolynomial ι ℂ, weakNorm (polyFun P) ≤ K * polyNorm 2 1 (polyFun P)) :
    weakFactConst ι < ∞ := by
  refine lt_of_le_of_lt (sInf_le (a := K * 2) fun f hf ↦ ?_)
    (ENNReal.mul_lt_top hK.lt_top ENNReal.ofNat_lt_top)
  set n := polyNorm 2 1 f with hn
  have hnt : n ≠ ∞ := (polyNorm_lt_top_of_memBergmanPoly le_rfl hf).ne
  rcases eq_or_ne n 0 with h0 | h0
  · have : f =ᵐ[polyMeasure ι 2] 0 := by
      rw [hn, polyNorm, ENNReal.ofReal_one] at h0
      exact (eLpNorm_eq_zero_iff one_ne_zero).1 h0
    rw [weakNorm_eq_zero_of_ae this]
    exact zero_le
  obtain ⟨δ, hδ, hδn⟩ := ENNReal.exists_pos_sum_of_countable
    (ENNReal.div_ne_zero.2 ⟨h0, ENNReal.ofNat_ne_top (n := 2)⟩) ℕ
  choose P hP using fun k ↦ hf (δ k) (ENNReal.coe_pos.2 (hδ k))
  set Q : ℕ → MvPolynomial ι ℂ := fun k ↦ if k = 0 then P 0 else P k - P (k - 1) with hQ
  have hsumQ (m : ℕ) : ∑ k ∈ Finset.range (m + 1), Q k = P m := by
    induction m with
    | zero => simp [hQ]
    | succ m ih =>
      rw [Finset.sum_range_succ, ih]
      simp [hQ]
  have hPf (k : ℕ) : polyNorm 2 1 (polyFun (P k) - f) ≤ δ k := by
    rw [polyNorm_sub_comm]
    exact (hP k).le
  have hQ0 : polyNorm 2 1 (polyFun (Q 0)) ≤ n + δ 0 := by
    have := polyNorm_add_le (polyFun (P 0) - f) f le_rfl
    rw [sub_add_cancel, add_comm] at this
    simpa [hQ] using this.trans (add_le_add le_rfl (hPf 0))
  have hQs (k : ℕ) : polyNorm 2 1 (polyFun (Q (k + 1))) ≤ δ (k + 1) + δ k := by
    have e : polyFun (Q (k + 1)) = (polyFun (P (k + 1)) - f) + (f - polyFun (P k)) := by
      simp [hQ, polyFun_sub]
    rw [e]
    exact (polyNorm_add_le _ _ le_rfl).trans (add_le_add (hPf _) (hP k).le)
  have hsum : ∑' k, polyNorm 2 1 (polyFun (Q k)) ≤ n * 2 := by
    rw [tsum_eq_zero_add' CompleteLattice.summable]
    refine (add_le_add hQ0 (tsum_le_tsum hQs)).trans ?_
    rw [CompleteLattice.summable.tsum_add CompleteLattice.summable, mul_two, add_assoc,
      ← add_assoc (δ 0 : ℝ≥0∞),
      ← tsum_eq_zero_add' (f := fun k ↦ (δ k : ℝ≥0∞)) CompleteLattice.summable]
    refine add_le_add le_rfl ?_
    calc ∑' k, (δ k : ℝ≥0∞) + ∑' k, (δ k : ℝ≥0∞) ≤ n / 2 + n / 2 := add_le_add hδn.le hδn.le
      _ = n := ENNReal.add_halves n
  have hfin : ∑' k, polyNorm 2 1 (polyFun (Q k)) ≠ ∞ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top hnt ENNReal.ofNat_ne_top) hsum
  obtain ⟨F, hF, hFlim⟩ := exists_sum_polyFun Q hfin
  have hFf : f =ᵐ[polyMeasure ι 2] F := by
    have t1 : Tendsto (fun m ↦ polyNorm 2 1 (F - polyFun (P m))) atTop (𝓝 0) := by
      refine ((tendsto_add_atTop_iff_nat 1).2 hFlim).congr fun m ↦ ?_
      rw [hsumQ]
    have t2 : Tendsto (fun m ↦ (δ m : ℝ≥0∞)) atTop (𝓝 0) :=
      ENNReal.tendsto_atTop_zero_of_tsum_ne_top (ne_top_of_lt hδn)
    have t : Tendsto (fun m ↦ (δ m : ℝ≥0∞) + polyNorm 2 1 (F - polyFun (P m))) atTop (𝓝 0) := by
      simpa using t2.add t1
    have h1 : polyNorm 2 1 (f - F) = 0 := by
      refine le_antisymm (ge_of_tendsto' t fun m ↦ ?_) zero_le
      have e : f - F = (f - polyFun (P m)) + (polyFun (P m) - F) := by ring
      rw [e]
      refine (polyNorm_add_le _ _ le_rfl).trans (add_le_add (hP m).le ?_)
      rw [polyNorm_sub_comm]
    rw [polyNorm, ENNReal.ofReal_one, eLpNorm_eq_zero_iff one_ne_zero] at h1
    filter_upwards [h1] with z hz
    exact sub_eq_zero.1 hz
  have hFf' : ∀ᵐ z ∂polyMeasure ι 2, HasSum (fun k ↦ polyFun (Q k) z) (f z) := by
    filter_upwards [hF, hFf] with z h1 h2
    rwa [h2]
  calc weakNorm f ≤ ∑' k, weakNorm (polyFun (Q k)) := weakNorm_le_tsum hFf'
    _ ≤ ∑' k, K * polyNorm 2 1 (polyFun (Q k)) := tsum_le_tsum fun k ↦ h _
    _ ≤ K * (n * 2) := by
        rw [ENNReal.tsum_mul_left]
        exact mul_le_mul_right hsum _
    _ = K * 2 * n := by ring

/-- **Lemma 14**, second part. -/
theorem forall_functionalNorm_lt_top_iff :
    (∀ ρ : (ι →₀ ℕ) → ℂ, hankelNorm 2 ρ < ∞ → functionalNorm 1 ρ < ∞) ↔ weakFactConst ι < ∞ := by
  constructor
  · intro h
    obtain ⟨K, hK, hKb⟩ := exists_forall_enorm_symbolPairing_le h
    refine weakFactConst_lt_top_of_forall hK (weakNorm_polyFun_le_mul fun P hP ↦ ?_)
    obtain ⟨L, hL, hLP⟩ := exists_linearMap_norm_le_seminorm (weakSeminorm ι) P
    have hN (q : MvPolynomial ι ℂ) :
        ENNReal.ofReal (weakSeminorm ι q) = weakNorm (polyFun q) :=
      ENNReal.ofReal_toReal (weakNorm_polyFun_ne_top q)
    obtain ⟨ρ, hρ⟩ := exists_symbol L
    have hb : hankelNorm 2 ρ ≤ 1 := by
      refine iSup₂_le fun f g ↦ iSup₂_le fun hf hg ↦ ?_
      change ‖symbolPairing 2 ρ (f * g)‖ₑ ≤ 1
      rw [hρ, ← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal (hL _)).trans ?_
      rw [hN]
      exact (weakNorm_polyFun_mul_le f g).trans (mul_le_one hf hg)
    have := hKb ρ hb P hP
    rwa [hρ, hLP, ← ofReal_norm, Complex.norm_of_nonneg (apply_nonneg (weakSeminorm ι) P),
      hN] at this
  · intro h ρ hρ
    obtain ⟨C, hC, hCt⟩ := sInf_lt_iff.1 h
    refine lt_of_le_of_lt (iSup₂_le fun P hP ↦ ?_) (ENNReal.mul_lt_top hρ hCt)
    refine (enorm_symbolPairing_le_weakNorm hρ.ne P).trans (mul_le_mul_right ?_ _)
    exact (hC _ (memBergmanPoly_polyFun 1 P)).trans (mul_le_of_le_one_right' hP)

/-! ### The test function `∏ √2 z_i` -/

/-- The multi-index `1_s`. -/
private noncomputable def one (s : Finset ι) : ι →₀ ℕ := Finsupp.indicator s fun _ _ ↦ 1

private theorem one_apply_of_mem {s : Finset ι} {i : ι} (hi : i ∈ s) : one s i = 1 :=
  Finsupp.indicator_of_mem hi _

private theorem support_one (s : Finset ι) : (one s).support = s := by
  classical
  ext i
  simp [one, Finsupp.indicator_apply]

private theorem prod_one {M : Type*} [CommMonoid M] (s : Finset ι) (f : ι → ℕ → M) :
    (one s).prod f = ∏ i ∈ s, f i 1 := by
  rw [Finsupp.prod, support_one]
  exact Finset.prod_congr rfl fun i hi ↦ by rw [one_apply_of_mem hi]

private theorem multiCoeff_two_one (s : Finset ι) : multiCoeff 2 (one s) = 2 ^ s.card := by
  rw [multiCoeff, prod_one, Finset.prod_congr rfl (g := fun _ ↦ (2 : ℝ)), Finset.prod_const]
  simp [binomCoeff]

/-- `c_2(κ) c_2(λ) = 2^{|s|}` when `κ + λ = 1_s`. -/
private theorem multiCoeff_two_mul_of_add_eq_one {s : Finset ι} {x y : ι →₀ ℕ}
    (h : x + y = one s) : multiCoeff 2 x * multiCoeff 2 y = 2 ^ s.card := by
  have hsub : ∀ z : ι →₀ ℕ, (∀ i, z i ≤ one s i) → z.support ⊆ s := fun z hz i hi ↦ by
    rw [← support_one s, Finsupp.mem_support_iff]
    rw [Finsupp.mem_support_iff] at hi
    have := hz i
    omega
  have hx := hsub x fun i ↦ by rw [← h, Finsupp.add_apply]; omega
  have hy := hsub y fun i ↦ by rw [← h, Finsupp.add_apply]; omega
  rw [multiCoeff, multiCoeff,
    Finsupp.prod_of_support_subset _ hx _ fun i _ ↦ by simp [binomCoeff],
    Finsupp.prod_of_support_subset _ hy _ fun i _ ↦ by simp [binomCoeff],
    ← Finset.prod_mul_distrib, ← Finset.prod_const]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have h1 : x i + y i = 1 := by rw [← Finsupp.add_apply, h, one_apply_of_mem hi]
  rcases Nat.add_eq_one_iff.1 h1 with ⟨h2, h3⟩ | ⟨h2, h3⟩ <;> simp [h2, h3, binomCoeff]

/-- The polynomial `Q_s = ∏_{i ∈ s} √2 z_i`. -/
private noncomputable def testPoly (s : Finset ι) : MvPolynomial ι ℂ :=
  MvPolynomial.monomial (one s) ((√2 : ℂ) ^ s.card)

/-- The symbol of the form that norms `Q_s`. -/
private noncomputable def testSymbol (s : Finset ι) : (ι →₀ ℕ) →₀ ℂ :=
  Finsupp.single (one s) ((√2 : ℂ) ^ s.card)

private theorem sqrt_two_pow_mul_self (n : ℕ) : (√2 : ℂ) ^ n * (√2 : ℂ) ^ n = 2 ^ n := by
  rw [← mul_pow, ← Complex.ofReal_mul, Real.mul_self_sqrt zero_le_two, Complex.ofReal_ofNat]

private theorem pairing_testPoly (s : Finset ι) :
    symbolPairing 2 (fun κ ↦ testSymbol s κ) (testPoly s) = 1 := by
  rw [testPoly, symbolPairing_monomial, testSymbol, Finsupp.single_eq_same, multiCoeff_two_one,
    sqrt_two_pow_mul_self, Complex.ofReal_pow, Complex.ofReal_ofNat,
    div_self (pow_ne_zero _ two_ne_zero)]

private theorem sum_coeff_sq_div_le {f : MvPolynomial ι ℂ} (hf : polyNorm 2 2 (polyFun f) ≤ 1)
    (t : Finset (ι →₀ ℕ)) : ∑ κ ∈ t, ‖f.coeff κ‖ ^ 2 / multiCoeff 2 κ ≤ 1 := by
  classical
  have hn (κ : ι →₀ ℕ) : 0 ≤ ‖f.coeff κ‖ ^ 2 / multiCoeff 2 κ :=
    div_nonneg (sq_nonneg _) (multiCoeff_pos two_pos κ).le
  have h1 : ∑ κ ∈ f.support, ‖f.coeff κ‖ ^ 2 / multiCoeff 2 κ ≤ 1 := by
    rw [← ENNReal.ofReal_le_one, ENNReal.ofReal_sum_of_nonneg fun κ _ ↦ hn κ]
    have h : polyNorm 2 2 (polyFun f) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left hf 2
    rw [polyNorm_two_sq_polyFun one_le_two] at h
    refine le_trans (le_of_eq (Finset.sum_congr rfl fun κ _ ↦ ?_)) h
    rw [ENNReal.ofReal_div_of_pos (multiCoeff_pos two_pos κ),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
  refine le_trans ?_ h1
  refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_union_left (s₂ := f.support))
    fun κ _ _ ↦ hn κ).trans_eq ?_
  refine (Finset.sum_subset Finset.subset_union_right fun κ _ hκ ↦ ?_).symm
  rw [MvPolynomial.notMem_support_iff.1 hκ, norm_zero, zero_pow two_ne_zero, zero_div]

private theorem hankelNorm_testSymbol_le (s : Finset ι) :
    hankelNorm 2 (fun κ ↦ testSymbol s κ) ≤ 1 := by
  classical
  refine iSup₂_le fun f g ↦ iSup₂_le fun hf hg ↦ ?_
  change ‖symbolPairing 2 (fun κ ↦ testSymbol s κ) (f * g)‖ₑ ≤ 1
  have e : symbolPairing 2 (fun κ ↦ testSymbol s κ) (f * g) =
      (f * g).coeff (one s) * (√2 : ℂ) ^ s.card / 2 ^ s.card := by
    rw [symbolPairing_eq_sum 2 _ (Finset.subset_union_left (s₂ := {one s})),
      Finset.sum_eq_single (one s)]
    · rw [testSymbol, Finsupp.single_eq_same, multiCoeff_two_one, Complex.ofReal_pow,
        Complex.ofReal_ofNat]
    · intro κ _ hκ
      rw [testSymbol, Finsupp.single_eq_of_ne hκ, mul_zero, zero_div]
    · exact fun h ↦ absurd (Finset.mem_union_right _ (Finset.mem_singleton_self _)) h
  set A := Finset.HasAntidiagonal.antidiagonal (one s)
  have hA : ∑ x ∈ A, ‖f.coeff x.1‖ ^ 2 / multiCoeff 2 x.1 ≤ 1 := by
    rw [← Finset.sum_image (s := A) (g := Prod.fst)
      (f := fun κ ↦ ‖f.coeff κ‖ ^ 2 / multiCoeff 2 κ)]
    · exact sum_coeff_sq_div_le hf _
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      rw [← hy, hxy] at hx
      exact Prod.ext hxy (add_left_cancel hx)
  have hB : ∑ x ∈ A, ‖g.coeff x.2‖ ^ 2 / multiCoeff 2 x.2 ≤ 1 := by
    rw [← Finset.sum_image (s := A) (g := Prod.snd)
      (f := fun κ ↦ ‖g.coeff κ‖ ^ 2 / multiCoeff 2 κ)]
    · exact sum_coeff_sq_div_le hg _
    · intro x hx y hy hxy
      rw [Finset.mem_coe, Finset.HasAntidiagonal.mem_antidiagonal] at hx hy
      rw [← hy, hxy] at hx
      exact Prod.ext (add_right_cancel hx) hxy
  have hc : ‖(f * g).coeff (one s)‖ ^ 2 ≤ 2 ^ s.card := by
    rw [MvPolynomial.coeff_mul]
    have hCS : (∑ x ∈ A, ‖f.coeff x.1‖ * ‖g.coeff x.2‖) ^ 2 ≤
        (∑ x ∈ A, ‖f.coeff x.1‖ ^ 2 / multiCoeff 2 x.1) *
          ∑ x ∈ A, 2 ^ s.card * (‖g.coeff x.2‖ ^ 2 / multiCoeff 2 x.2) := by
      refine Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul _
        (fun x _ ↦ div_nonneg (sq_nonneg _) (multiCoeff_pos two_pos _).le)
        (fun x _ ↦ mul_nonneg (by positivity)
          (div_nonneg (sq_nonneg _) (multiCoeff_pos two_pos _).le)) fun x hx ↦ le_of_eq ?_
      rw [← multiCoeff_two_mul_of_add_eq_one (Finset.HasAntidiagonal.mem_antidiagonal.1 hx)]
      have := (multiCoeff_pos two_pos x.1).ne'
      have := (multiCoeff_pos two_pos x.2).ne'
      field_simp
    refine le_trans (pow_le_pow_left₀ (norm_nonneg _)
      ((norm_sum_le _ _).trans_eq (Finset.sum_congr rfl fun x _ ↦ norm_mul _ _)) 2)
      (hCS.trans ?_)
    rw [← Finset.mul_sum]
    refine (mul_le_mul hA (mul_le_mul_of_nonneg_left hB (by positivity : (0 : ℝ) ≤ 2 ^ s.card))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun x _ ↦
        div_nonneg (sq_nonneg _) (multiCoeff_pos two_pos _).le)) zero_le_one).trans_eq (by ring)
  rw [e, ← ofReal_norm, ENNReal.ofReal_le_one, norm_div, norm_mul, norm_pow, norm_pow,
    Complex.norm_of_nonneg (Real.sqrt_nonneg _), Complex.norm_two,
    div_le_one (by positivity)]
  refine (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).1 ?_
  rw [mul_pow, ← pow_mul (√2), mul_comm s.card, pow_mul (√2), Real.sq_sqrt zero_le_two]
  calc ‖(f * g).coeff (one s)‖ ^ 2 * 2 ^ s.card ≤ 2 ^ s.card * 2 ^ s.card :=
        mul_le_mul_of_nonneg_right hc (by positivity)
    _ = (2 ^ s.card) ^ 2 := (sq _).symm

private theorem lintegral_norm_bergmanMeasure_two :
    ∫⁻ w, ‖w‖ₑ ∂bergmanMeasure 2 = ENNReal.ofReal (2 / 3) := by
  have hc : ∀ᵐ ζ ∂circleMeasure, ‖ζ‖ = 1 := by
    refine (ae_map_iff ?_ (measurableSet_eq_fun measurable_norm measurable_const)).2
      (.of_forall fun θ ↦ Circle.norm_coe _)
    exact (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable.aemeasurable
  have : IsProbabilityMeasure circleMeasure := by
    have h : bergmanMeasure 1 = circleMeasure := ite_eq_left le_rfl
    rw [← h]
    infer_instance
  have hm : Measurable fun y : ℝ × ℂ ↦ (√(1 - y.1 ^ (1 / ((2 : ℝ) - 1))) : ℂ) * y.2 := by
    fun_prop
  rw [bergmanMeasure_eq_map one_lt_two, lintegral_map measurable_eNorm hm,
    lintegral_prod (fun y : ℝ × ℂ ↦ ‖(√(1 - y.1 ^ (1 / ((2 : ℝ) - 1))) : ℂ) * y.2‖ₑ)
      hm.eNorm.aemeasurable]
  have h1 (x : ℝ) : ∫⁻ ζ, ‖(√(1 - x ^ (1 / ((2 : ℝ) - 1))) : ℂ) * ζ‖ₑ ∂circleMeasure =
      ENNReal.ofReal (√(1 - x)) := by
    rw [show (2 : ℝ) - 1 = 1 by norm_num, div_one, Real.rpow_one]
    refine (lintegral_congr_ae (g := fun _ ↦ ENNReal.ofReal (√(1 - x)))
      (hc.mono fun ζ hζ ↦ ?_)).trans (by rw [lintegral_const, measure_univ, mul_one])
    rw [← ofReal_norm, norm_mul, hζ, mul_one, Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
  simp_rw [h1]
  have hcont : Continuous fun x : ℝ ↦ √(1 - x) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal hcont.integrableOn_Icc
    (.of_forall fun x ↦ Real.sqrt_nonneg _), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_comp_sub_left (fun x ↦ √x)]
  simp_rw [Real.sqrt_eq_rpow]
  rw [sub_self, sub_zero, integral_rpow (.inl (by norm_num))]
  norm_num

private theorem polyNorm_one_testPoly_le (s : Finset ι) :
    polyNorm 2 1 (polyFun (testPoly s)) ≤ ENNReal.ofReal (2 * √2 / 3) ^ s.card := by
  rw [polyNorm_one_eq (aesm_polyFun _)]
  have e (z : ι → ℂ) : ‖polyFun (testPoly s) z‖ₑ =
      ∏ i ∈ s, ENNReal.ofReal √2 * ‖z i‖ₑ := by
    have h : polyFun (testPoly s) z = ∏ i ∈ s, (√2 : ℂ) * z i := by
      rw [polyFun, testPoly, MvPolynomial.eval_monomial, prod_one, Finset.prod_mul_distrib,
        Finset.prod_const]
      simp only [pow_one]
    rw [h, ← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [norm_mul, Complex.norm_of_nonneg (Real.sqrt_nonneg _),
      ENNReal.ofReal_mul (Real.sqrt_nonneg _), ofReal_norm]
  have hm : Measurable fun w : ℂ ↦ ENNReal.ofReal √2 * ‖w‖ₑ := measurable_eNorm.const_mul _
  simp_rw [e]
  rw [polyMeasure, ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun s
    (fun i (z : ι → ℂ) ↦ ENNReal.ofReal √2 * ‖z i‖ₑ)
    (ProbabilityTheory.iIndepFun_infinitePi (X := fun _ (w : ℂ) ↦ ENNReal.ofReal √2 * ‖w‖ₑ)
      fun _ ↦ hm)
    fun i ↦ hm.comp (measurable_pi_apply i), ← Finset.prod_const]
  refine Finset.prod_le_prod fun i _ ↦ le_of_eq ?_
  rw [(measurePreserving_eval_infinitePi (fun _ : ι ↦ bergmanMeasure 2) i).lintegral_comp hm,
    lintegral_const_mul _ measurable_eNorm, lintegral_norm_bergmanMeasure_two,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  congr 1
  ring

private theorem one_le_weakNorm_testPoly (s : Finset ι) :
    1 ≤ weakNorm (polyFun (testPoly s)) := by
  have h := enorm_symbolPairing_le_weakNorm
    (hankelNorm_ne_top_of_finsupp (testSymbol s)) (testPoly s)
  rw [pairing_testPoly, eNorm_one] at h
  exact h.trans (mul_le_of_le_one_left' (hankelNorm_testSymbol_le s))

private theorem two_sqrt_two_div_three_mul :
    (2 * √2 / 3) * (9 / 8 : ℝ) ^ (1 / 2 : ℝ) = 1 := by
  have h : (2 * √2 / 3) = (8 / 9 : ℝ) ^ (1 / 2 : ℝ) := by
    rw [← Real.sqrt_eq_rpow, eq_comm, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
    have := Real.mul_self_sqrt (zero_le_two (α := ℝ))
    linear_combination (-4 / 9 : ℝ) * this
  rw [h, ← Real.mul_rpow (by norm_num) (by norm_num)]
  norm_num

/-- The bound of Theorem 15 for any finite set of variables. -/
private theorem rpow_le_weakFactConst (s : Finset ι) :
    ENNReal.ofReal ((9 / 8) ^ (s.card / 2 : ℝ)) ≤ weakFactConst ι := by
  refine le_sInf fun C hC ↦ ?_
  have h := (one_le_weakNorm_testPoly s).trans ((hC _ (memBergmanPoly_polyFun 1 _)).trans
    (mul_le_mul_right (polyNorm_one_testPoly_le s) _))
  have e : ENNReal.ofReal (2 * √2 / 3) ^ s.card *
      ENNReal.ofReal ((9 / 8) ^ (s.card / 2 : ℝ)) = 1 := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      show (s.card / 2 : ℝ) = (1 / 2) * s.card by ring, Real.rpow_mul (by norm_num),
      Real.rpow_natCast, ← mul_pow, two_sqrt_two_div_three_mul, one_pow, ENNReal.ofReal_one]
  calc ENNReal.ofReal ((9 / 8) ^ (s.card / 2 : ℝ))
      = 1 * ENNReal.ofReal ((9 / 8) ^ (s.card / 2 : ℝ)) := (one_mul _).symm
    _ ≤ C * ENNReal.ofReal (2 * √2 / 3) ^ s.card *
          ENNReal.ofReal ((9 / 8) ^ (s.card / 2 : ℝ)) := mul_le_mul_left h _
    _ = C := by rw [mul_assoc, e, mul_one]

private theorem four_pow_le_rpow (m : ℕ) :
    (4 : ℝ) ^ m ≤ (9 / 8) ^ (((24 * m : ℕ) : ℝ) / 2) := by
  rw [show (((24 * m : ℕ) : ℝ) / 2) = ((12 * m : ℕ) : ℝ) by push_cast; ring,
    Real.rpow_natCast, pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num) m

/-- **Theorem 15**: `C_d ≥ (9/8)^{d/2}`. -/
theorem le_weakFactConst (d : ℕ) :
    ENNReal.ofReal ((9 / 8) ^ (d / 2 : ℝ)) ≤ weakFactConst (Fin d) := by
  simpa using rpow_le_weakFactConst (Finset.univ : Finset (Fin d))

/-- **Theorem 15**: `C_∞ = ∞`. -/
theorem weakFactConst_nat : weakFactConst ℕ = ∞ := by
  refine ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (r : ℝ) (show (1 : ℝ) < 4 by norm_num)
  refine le_trans ?_ (rpow_le_weakFactConst (Finset.range (24 * m)))
  rw [Finset.card_range, ← ENNReal.ofReal_coe_nnreal]
  exact ENNReal.ofReal_le_ofReal (hm.le.trans (four_pow_le_rpow m))

/-- **Theorem 15**: the factorization `A¹(𝔻) = A²(𝔻) · A²(𝔻)` is not norm-preserving. -/
theorem factorization_not_norm_preserving :
    ∃ f : (Unit → ℂ) → ℂ, MemBergmanPoly 2 1 f ∧ ∀ g h : (Unit → ℂ) → ℂ, MemBergmanPoly 2 2 g →
      MemBergmanPoly 2 2 h → f =ᵐ[polyMeasure Unit 2] g * h →
        polyNorm 2 1 f < polyNorm 2 2 g * polyNorm 2 2 h := by
  set s : Finset Unit := Finset.univ
  set c : ℂ := (√2 : ℂ)⁻¹
  have hs : s.card = 1 := rfl
  have h2 : (0 : ℝ) < √2 := Real.sqrt_pos.2 two_pos
  have hc : ‖c‖ₑ = ENNReal.ofReal (√2)⁻¹ := by
    rw [← ofReal_norm, norm_inv, Complex.norm_of_nonneg h2.le]
  refine ⟨c • polyFun (testPoly s), ?_, fun g h hg hh hf ↦ ?_⟩
  · rw [← polyFun_smul]
    exact memBergmanPoly_polyFun 1 _
  have h1 : 1 ≤ ENNReal.ofReal √2 * (polyNorm 2 2 g * polyNorm 2 2 h) := by
    have e : polyFun (testPoly s) =ᵐ[polyMeasure Unit 2] ((√2 : ℂ) • g) * h := by
      filter_upwards [hf] with z hz
      have hz' : c * polyFun (testPoly s) z = g z * h z := hz
      rw [Pi.mul_apply, Pi.smul_apply, smul_eq_mul, mul_assoc, ← hz', mul_inv_cancel_left₀]
      exact Complex.ofReal_ne_zero.2 h2.ne'
    have := (one_le_weakNorm_testPoly s).trans
      (weakNorm_le_mul (memBergmanPoly_const_smul hg _) hh e)
    rwa [polyNorm_smul, ← ofReal_norm, Complex.norm_of_nonneg h2.le, mul_assoc] at this
  have h3 : polyNorm 2 1 (c • polyFun (testPoly s)) ≤ ENNReal.ofReal (2 / 3) := by
    rw [polyNorm_smul, hc]
    refine (mul_le_mul_right (polyNorm_one_testPoly_le s) _).trans_eq ?_
    rw [hs, pow_one, ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  refine h3.trans_lt (lt_of_not_ge fun hle ↦ ?_)
  have h4 := h1.trans (mul_le_mul_right hle (ENNReal.ofReal √2))
  rw [← ENNReal.ofReal_mul h2.le, ENNReal.one_le_ofReal] at h4
  have := Real.sq_sqrt (zero_le_two (α := ℝ))
  nlinarith

/-- **Theorem 15**: the weak factorization `A¹(𝔻^∞) = A²(𝔻^∞) ⊙ A²(𝔻^∞)` does not hold. -/
theorem exists_weakNorm_eq_top :
    ∃ f : (ℕ → ℂ) → ℂ, MemBergmanPoly 2 1 f ∧ weakNorm f = ∞ := by
  set s : ℕ → Finset ℕ := fun k ↦ Finset.range (24 * (k + 1))
  set τ : ℕ → ℝ := fun k ↦ (2⁻¹) ^ k * (9 / 8) ^ (((24 * (k + 1) : ℕ) : ℝ) / 2)
  have hτ (k : ℕ) : 0 ≤ τ k := by positivity
  set Q : ℕ → MvPolynomial ℕ ℂ := fun k ↦ (τ k : ℂ) • testPoly (s k)
  have hQn (k : ℕ) : polyNorm 2 1 (polyFun (Q k)) ≤ ENNReal.ofReal ((2⁻¹) ^ k) := by
    simp only [Q]
    rw [polyFun_smul, polyNorm_smul, ← ofReal_norm, Complex.norm_of_nonneg (hτ k)]
    refine (mul_le_mul_right (polyNorm_one_testPoly_le (s k)) _).trans_eq ?_
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (hτ k)]
    congr 1
    simp only [s, τ, Finset.card_range]
    rw [show (((24 * (k + 1) : ℕ) : ℝ) / 2) = (1 / 2) * (24 * (k + 1) : ℕ) by ring,
      Real.rpow_mul (by norm_num), Real.rpow_natCast, mul_assoc, ← mul_pow,
      mul_comm ((9 / 8 : ℝ) ^ (1 / 2 : ℝ)), two_sqrt_two_div_three_mul, one_pow, mul_one]
  have hsum : ∑' k, polyNorm 2 1 (polyFun (Q k)) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hQn)
    have hs : Summable fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k :=
      summable_geometric_of_lt_one (by norm_num) (by norm_num)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by positivity) hs]
    exact ENNReal.ofReal_ne_top
  obtain ⟨f, -, hlim⟩ := exists_sum_polyFun Q hsum
  set P : ℕ → MvPolynomial ℕ ℂ := fun n ↦ ∑ k ∈ Finset.range n, Q k
  have hmem : MemBergmanPoly 2 1 f := fun ε hε ↦ by
    obtain ⟨n, hn⟩ := (hlim.eventually_lt_const hε).exists
    exact ⟨P n, hn⟩
  set a : (ℕ →₀ ℕ) → ℂ := fun κ ↦ (P (κ.support.card + 1)).coeff κ
  have hQ0 (κ : ℕ →₀ ℕ) (k : ℕ) (hk : κ.support.card < k + 1) : (Q k).coeff κ = 0 := by
    have hne : one (s k) ≠ κ := fun h ↦ by
      rw [← h, support_one] at hk
      simp only [s, Finset.card_range] at hk
      omega
    simp only [Q, testPoly]
    rw [MvPolynomial.smul_monomial, MvPolynomial.coeff_monomial, ite_eq_right hne]
  have hcoeff (κ : ℕ →₀ ℕ) (n : ℕ) (hn : κ.support.card + 1 ≤ n) : (P n).coeff κ = a κ := by
    simp only [a, P, MvPolynomial.coeff_sum]
    refine (Finset.sum_subset (Finset.range_mono hn) fun k _ hk ↦ hQ0 κ k ?_).symm
    rw [Finset.mem_range] at hk
    omega
  have hps : IsPowerSeries 2 1 f a := ⟨P, hlim, fun κ ↦
    tendsto_atTop_of_eventually_const (i₀ := κ.support.card + 1) fun n hn ↦ hcoeff κ n hn⟩
  refine ⟨f, hmem, ENNReal.eq_top_of_forall_nnreal_le fun r ↦ ?_⟩
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (r : ℝ) (show (1 : ℝ) < 2 by norm_num)
  have hcard : (one (s m)).support.card = 24 * (m + 1) := by
    rw [support_one]
    exact Finset.card_range _
  have ha : a (one (s m)) = (τ m : ℂ) * (√2 : ℂ) ^ (s m).card := by
    rw [← hcoeff (one (s m)) (24 * (m + 1) + 1) (by rw [hcard])]
    simp only [P, MvPolynomial.coeff_sum]
    rw [Finset.sum_eq_single m]
    · simp only [Q, testPoly]
      rw [MvPolynomial.smul_monomial, MvPolynomial.coeff_monomial, ite_eq_left rfl, smul_eq_mul]
    · intro k _ hk
      have hne : one (s k) ≠ one (s m) := fun h ↦ hk (by
        have := congrArg (fun κ : ℕ →₀ ℕ ↦ κ.support.card) h
        simp only [support_one, s, Finset.card_range] at this
        omega)
      simp only [Q, testPoly]
      rw [MvPolynomial.smul_monomial, MvPolynomial.coeff_monomial, ite_eq_right hne]
    · exact fun h ↦ absurd (Finset.mem_range.2 (by omega)) h
  have h := enorm_sum_le_hankelNorm_mul_weakNorm hps (testSymbol (s m))
  have e : ∑ κ ∈ (testSymbol (s m)).support, a κ * testSymbol (s m) κ / multiCoeff 2 κ =
      (τ m : ℂ) := by
    rw [testSymbol, Finset.sum_subset Finsupp.support_single_subset fun κ _ hκ ↦ by
        rw [Finsupp.notMem_support_iff.1 hκ, mul_zero, zero_div], Finset.sum_singleton,
      Finsupp.single_eq_same, ha, multiCoeff_two_one, mul_assoc, sqrt_two_pow_mul_self,
      Complex.ofReal_pow, Complex.ofReal_ofNat,
      mul_div_cancel_right₀ _ (pow_ne_zero _ two_ne_zero)]
  rw [e, ← ofReal_norm, Complex.norm_of_nonneg (hτ m)] at h
  refine le_trans ?_ (h.trans (mul_le_of_le_one_left' (hankelNorm_testSymbol_le (s m))))
  rw [← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (hm.le.trans ?_)
  have h4 := four_pow_le_rpow (m + 1)
  calc (2 : ℝ) ^ m ≤ (2⁻¹) ^ m * 4 ^ (m + 1) := by
        rw [pow_succ, ← mul_assoc, ← mul_pow, show (2⁻¹ : ℝ) * 4 = 2 by norm_num]
        exact le_mul_of_one_le_right (by positivity) (by norm_num)
    _ ≤ τ m := mul_le_mul_of_nonneg_left h4 (by positivity)

end ContractiveBergman
