/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.DivisorFun

/-!
# Reindexing Dirichlet series by the exponents of the primes

The dictionary between Dirichlet series and power series on the infinite polydisc (the Bohr lift) of
Section 4 of Bayart, Brevig, Haimi, Ortega-Cerdà and Perfekt, *Contractive inequalities for Bergman
spaces and multiplicative Hankel forms*. The map `κ ↦ primeProd κ = ∏ p^{κ_p}` is a bijection of the
exponents onto the positive integers (`bijOn_primeProd`), and the monomial `z^κ` takes at the point
`(p^{-s})_p` the value `(primeProd κ)^{-s}`. The Euler product of `ζ` is also here.
-/

@[expose] public section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

/-- The integers `primeProd κ` are positive. -/
theorem primeProd_ne_zero (κ : Nat.Primes →₀ ℕ) : primeProd κ ≠ 0 :=
  bijOn_primeProd.mapsTo (mem_univ κ)

/-- `κ ↦ primeProd κ` turns sums into products. -/
theorem primeProd_add (κ l : Nat.Primes →₀ ℕ) : primeProd (κ + l) = primeProd κ * primeProd l :=
  Finsupp.prod_add_index' (fun _ ↦ pow_zero _) fun _ ↦ pow_add _

/-- The bijection `κ ↦ primeProd κ - 1` of the exponents onto `ℕ`. -/
noncomputable def primeProdEquiv : (Nat.Primes →₀ ℕ) ≃ ℕ :=
  Equiv.ofBijective (fun κ ↦ primeProd κ - 1) <| by
    refine ⟨fun κ l h ↦ ?_, fun n ↦ ?_⟩
    · have h1 := primeProd_ne_zero κ
      have h2 := primeProd_ne_zero l
      exact bijOn_primeProd.injOn (mem_univ κ) (mem_univ l) (by dsimp at h; omega)
    · obtain ⟨κ, -, hκ⟩ := bijOn_primeProd.surjOn (Nat.add_one_ne_zero n)
      exact ⟨κ, by simp [hκ]⟩

/-- `primeProdEquiv κ` is `primeProd κ - 1`. -/
theorem primeProdEquiv_add_one (κ : Nat.Primes →₀ ℕ) : primeProdEquiv κ + 1 = primeProd κ :=
  Nat.succ_pred_eq_of_ne_zero (primeProd_ne_zero κ)

/-- Sums over the exponents are sums over the positive integers. -/
theorem tsum_comp_primeProd {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (g : ℕ → M) :
    ∑' κ, g (primeProd κ) = ∑' n, g (n + 1) := by
  rw [← primeProdEquiv.tsum_eq fun n ↦ g (n + 1)]
  simp only [primeProdEquiv_add_one]

/-- Summability over the exponents is summability over the positive integers. -/
theorem summable_comp_primeProd {M : Type*} [AddCommMonoid M] [TopologicalSpace M] (g : ℕ → M) :
    Summable (fun κ ↦ g (primeProd κ)) ↔ Summable fun n ↦ g (n + 1) := by
  rw [← primeProdEquiv.summable_iff (f := fun n ↦ g (n + 1))]
  simp only [Function.comp_def, primeProdEquiv_add_one]

/-- Every family indexed by the exponents is a sequence indexed by the integers. -/
theorem exists_comp_primeProd {M : Type*} (c : (Nat.Primes →₀ ℕ) → M) :
    ∃ a : ℕ → M, ∀ κ, a (primeProd κ) = c κ := by
  refine ⟨fun n ↦ c (primeProdEquiv.symm (n - 1)), fun κ ↦ ?_⟩
  simp [← primeProdEquiv_add_one]

/-- `n ↦ n^{-s}` is completely multiplicative. -/
theorem prod_cpow_primeProd (s : ℂ) (κ : Nat.Primes →₀ ℕ) :
    (κ.prod fun p k ↦ (((p : ℕ) : ℂ) ^ (-s)) ^ k) = (primeProd κ : ℂ) ^ (-s) := by
  let f : ℕ →* ℂ :=
    { toFun := fun n ↦ (n : ℂ) ^ (-s)
      map_one' := by simp
      map_mul' := fun m n ↦ by
        rw [Nat.cast_mul, Complex.natCast_mul_cpow] }
  change (κ.prod fun p k ↦ f (p : ℕ) ^ k) = f (primeProd κ)
  rw [primeProd, map_finsuppProd]
  simp only [map_pow]

/-- The monomial `z^κ` at the point `(p^{-s})_p`. -/
theorem monomialFun_bohrPoint (κ : Nat.Primes →₀ ℕ) (s : ℂ) :
    monomialFun κ (bohrPoint s) = (primeProd κ : ℂ) ^ (-s) :=
  prod_cpow_primeProd s κ

/-- The modulus of the coordinates of the point `(p^{-s})_p`. -/
theorem norm_bohrPoint (s : ℂ) (q : Nat.Primes) : ‖bohrPoint s q‖ = (q : ℝ) ^ (-s.re) := by
  rw [bohrPoint, Complex.norm_natCast_cpow_of_pos q.prop.pos, Complex.neg_re]

/-- The point `(p^{-s})_p` is in the polydisc when `Re s > 0`. -/
theorem norm_bohrPoint_lt_one {s : ℂ} (hs : 0 < s.re) (q : Nat.Primes) : ‖bohrPoint s q‖ < 1 := by
  rw [norm_bohrPoint]
  exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast q.prop.one_lt) (neg_neg_of_pos hs)

/-- The Euler product of `ζ(r)`, `r > 1`, as a sum over the positive integers. -/
theorem hasProd_primes_rpow {r : ℝ} (hr : 1 < r) :
    HasProd (fun p : Nat.Primes ↦ (1 - (p : ℝ) ^ (-r))⁻¹)
      (∑' n : ℕ, ((n + 1 : ℕ) : ℝ) ^ (-r)) := by
  have h0 : -r ≠ 0 := by linarith
  let f : ℕ →*₀ ℝ :=
    { toFun := fun n ↦ (n : ℝ) ^ (-r)
      map_zero' := by rw [Nat.cast_zero, Real.zero_rpow h0]
      map_one' := by rw [Nat.cast_one, Real.one_rpow]
      map_mul' := fun m n ↦ by
        rw [Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)] }
  have hf : Summable f := Real.summable_nat_rpow.2 (by linarith)
  have h := EulerProduct.eulerProduct_completely_multiplicative_hasProd (f := f) hf.norm
  rw [hf.tsum_eq_zero_add, map_zero, zero_add] at h
  exact h

end ContractiveBergman
