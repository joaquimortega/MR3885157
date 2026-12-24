/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import ContractiveBergman.Diagonal
public import ContractiveBergman.Carleson.Beta
public import ContractiveBergman.Carleson.Segment

/-!
# Carleson measures on the infinite polydisc: Section 5

Section 5 of the paper (Bayart, Brevig, Haimi, Ortega-Cerdà and Perfekt, MR3885157).

* Trigonometric polynomials on the infinite torus: the Poisson extension is given by the product
  of Poisson kernels (`trigFun_eq_integral`), and the monomials are orthonormal
  (`polyNorm_trigFun_sq`).
* The diagonal operator from `H^p(𝔻²)` to `A^p(𝔻)` is a contraction when `p` is an even integer
  (`polyNorm_diagonal_even_le`) and is not for `0 < p < 2` (`lemma21`).  The composition with the
  Poisson extension is not a contraction from `L²(𝕋²)` (`lemma23`).
* The measure `μ_∞ = diagonalMeasure` is `H^p`-Carleson for even `p`, is not for `0 < p < 2`, and
  is not `L²`-Carleson (Theorem 22).  The proofs transport the statements on the diagonal operator
  to infinitely many variables, using products over disjoint pairs of variables.
* The measure `segmentMeasure` is `H²`-Carleson and not `L²`-Carleson (Theorem 24, from
  `ContractiveBergman.Carleson.Segment`).
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

variable {ι : Type*}

open WeakProduct Carleson

/-! ### Trigonometric monomials -/

/-- `z^k` for `k ≥ 0` and `conj z^{|k|}` for `k < 0`. -/
private def trigPow (k : ℤ) (x : ℂ) : ℂ := if 0 ≤ k then x ^ k.toNat else conj x ^ (-k).toNat

/-- The trigonometric monomial `z^κ`, `κ ∈ ℤ^ι`. -/
private def trigMono (κ : ι →₀ ℤ) (z : ι → ℂ) : ℂ := κ.prod fun i k ↦ trigPow k (z i)

private theorem trigPow_zero (x : ℂ) : trigPow 0 x = 1 := by simp [trigPow]

private theorem measurable_trigPow (k : ℤ) : Measurable (trigPow k) := by
  unfold trigPow
  split_ifs
  · fun_prop
  · exact (Complex.continuous_conj.pow _).measurable

private theorem norm_trigPow (k : ℤ) (x : ℂ) : ‖trigPow k x‖ = ‖x‖ ^ k.natAbs := by
  unfold trigPow
  split_ifs with h
  · rw [norm_pow, show k.toNat = k.natAbs by omega]
  · rw [norm_pow, RCLike.norm_conj, show (-k).toNat = k.natAbs by omega]

private theorem trigFun_eq_sum (c : (ι →₀ ℤ) →₀ ℂ) (z : ι → ℂ) :
    trigFun c z = ∑ κ ∈ c.support, c κ * trigMono κ z := rfl

private theorem trigFun_add (c d : (ι →₀ ℤ) →₀ ℂ) (z : ι → ℂ) :
    trigFun (c + d) z = trigFun c z + trigFun d z :=
  Finsupp.sum_add_index' (fun _ ↦ zero_mul _) fun _ _ _ ↦ add_mul _ _ _

private theorem trigFun_single (κ : ι →₀ ℤ) (a : ℂ) (z : ι → ℂ) :
    trigFun (Finsupp.single κ a) z = a * trigMono κ z :=
  Finsupp.sum_single_index (zero_mul _)

private theorem trigFun_sum {X : Type*} (s : Finset X) (c : X → (ι →₀ ℤ) →₀ ℂ) (z : ι → ℂ) :
    trigFun (∑ x ∈ s, c x) z = ∑ x ∈ s, trigFun (c x) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [trigFun]
  | insert x s hx ih => rw [Finset.sum_insert hx, Finset.sum_insert hx, trigFun_add, ih]

private theorem measurable_trigMono (κ : ι →₀ ℤ) : Measurable (trigMono κ) :=
  Finset.measurable_prod _ fun i _ ↦ (measurable_trigPow _).comp (measurable_pi_apply i)

private theorem measurable_trigFun (c : (ι →₀ ℤ) →₀ ℂ) : Measurable (trigFun c) :=
  Finset.measurable_sum _ fun κ _ ↦ (measurable_trigMono κ).const_mul _

/-! ### Product measures -/

/-- `eLpNorm` to the power `p` is the integral of the `p`-th power. -/
private theorem polyNorm_rpow {α p : ℝ} (hp : 0 < p) {F : (ι → ℂ) → ℂ} (hF : Measurable F) :
    polyNorm α p F ^ p = ∫⁻ z, ‖F z‖ₑ ^ p ∂polyMeasure ι α := by
  rw [polyNorm, eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.2 hp).ne'
    ENNReal.ofReal_ne_top hF.aestronglyMeasurable, ENNReal.toReal_ofReal hp.le,
    ← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one]

private theorem polyNorm_two_sq_eq {α : ℝ} {F : (ι → ℂ) → ℂ} (hF : Measurable F) :
    polyNorm α 2 F ^ 2 = ∫⁻ z, ‖F z‖ₑ ^ (2 : ℝ) ∂polyMeasure ι α := by
  rw [← polyNorm_rpow two_pos hF, ENNReal.rpow_two]

/-- The integral after a reindexing of the variables. -/
private theorem lintegral_comp_infinitePi {J K X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsProbabilityMeasure μ] {f : K → J} (hf : Function.Injective f) {g : (K → X) → ℝ≥0∞}
    (hg : Measurable g) :
    ∫⁻ z, g (fun k ↦ z (f k)) ∂Measure.infinitePi (fun _ : J ↦ μ) =
      ∫⁻ w, g w ∂Measure.infinitePi fun _ : K ↦ μ := by
  have hm : Measurable fun (z : J → X) (k : K) ↦ z (f k) := by fun_prop
  rw [← Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : J ↦ μ) hf, lintegral_map hg hm]

/-- The integral of a product of functions of different variables. -/
private theorem lintegral_prod_infinitePi {Y : Type*} [MeasurableSpace Y] (ν : Measure Y)
    [IsProbabilityMeasure ν] {h : Y → ℝ≥0∞} (hh : Measurable h) (N : ℕ) :
    ∫⁻ w, ∏ i ∈ Finset.range N, h (w i) ∂Measure.infinitePi (fun _ : ℕ ↦ ν) =
      (∫⁻ y, h y ∂ν) ^ N := by
  have hind : ProbabilityTheory.iIndepFun (fun (i : ℕ) (w : ℕ → Y) ↦ h (w i))
      (Measure.infinitePi fun _ : ℕ ↦ ν) :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν) (X := fun _ : ℕ ↦ h) fun _ ↦ hh
  rw [ProbabilityTheory.lintegral_prod_eq_prod_lintegral_of_indepFun (Finset.range N) _ hind
    fun i ↦ hh.comp (measurable_pi_apply i)]
  have h1 : ∀ i : ℕ, ∫⁻ w, h (w i) ∂Measure.infinitePi (fun _ : ℕ ↦ ν) = ∫⁻ y, h y ∂ν :=
    fun i ↦ (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ ν) i).lintegral_comp hh
  simp only [h1, Finset.prod_const, Finset.card_range]

/-- The integral of a product of functions of the blocks `(z_{2i}, z_{2i+1})`. -/
private theorem lintegral_prod_blocks (μ : Measure ℂ) [IsProbabilityMeasure μ]
    {h : (Fin 2 → ℂ) → ℝ≥0∞} (hh : Measurable h) (N : ℕ) :
    ∫⁻ z, ∏ i ∈ Finset.range N, h (fun j ↦ z (2 * i + j.val))
        ∂Measure.infinitePi (fun _ : ℕ ↦ μ) =
      (∫⁻ v, h v ∂Measure.infinitePi fun _ : Fin 2 ↦ μ) ^ N := by
  have hf : Function.Injective fun x : ℕ × Fin 2 ↦ 2 * x.1 + x.2.val := fun x y hxy ↦ by
    simp only at hxy
    have := x.2.isLt
    have := y.2.isLt
    exact Prod.ext (by omega) (Fin.ext (by omega))
  have hm : Measurable fun (z : ℕ → ℂ) (x : ℕ × Fin 2) ↦ z (2 * x.1 + x.2.val) := by fun_prop
  have hmap : (Measure.infinitePi fun _ : ℕ ↦ μ).map
      (fun z i (j : Fin 2) ↦ z (2 * i + j.val)) =
      Measure.infinitePi fun _ : ℕ ↦ Measure.infinitePi fun _ : Fin 2 ↦ μ := by
    rw [← Measure.infinitePi_map_curry (fun (_ : ℕ) (_ : Fin 2) ↦ μ),
      ← Measure.map_infinitePi_infinitePi_of_inj (P := fun _ : ℕ ↦ μ) hf,
      Measure.map_map (by fun_prop) hm]
    rfl
  have hm' : Measurable fun (z : ℕ → ℂ) (i : ℕ) (j : Fin 2) ↦ z (2 * i + j.val) := by fun_prop
  rw [← lintegral_prod_infinitePi _ hh N, ← hmap, lintegral_map _ hm']
  exact Finset.measurable_prod _ fun i _ ↦ hh.comp (measurable_pi_apply i)

/-- A geometric sequence with ratio `> 1` is not bounded by a multiple of the other. -/
private theorem false_of_forall_pow_le {A B : ℝ≥0∞} (hAB : A < B) (hB : B ≠ ∞) (C : ℝ≥0)
    (h : ∀ N : ℕ, B ^ N ≤ C * A ^ N) : False := by
  have hB0 : B ≠ 0 := (zero_le.trans_lt hAB).ne'
  have hr : A / B < 1 := by
    rwa [ENNReal.div_lt_iff (Or.inl hB0) (Or.inl hB), one_mul]
  have ht : Tendsto (fun N : ℕ ↦ (C : ℝ≥0∞) * (A / B) ^ N) atTop (𝓝 (C * 0)) :=
    ENNReal.Tendsto.const_mul (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
      (Or.inr ENNReal.coe_ne_top)
  rw [mul_zero] at ht
  obtain ⟨N, hN⟩ := (ht.eventually_lt_const zero_lt_one).exists
  have h1 : (C : ℝ≥0∞) * A ^ N = C * (A / B) ^ N * B ^ N := by
    rw [mul_assoc, ← mul_pow, ENNReal.div_mul_cancel hB0 hB]
  have h2 : C * (A / B) ^ N * B ^ N < 1 * B ^ N :=
    ENNReal.mul_lt_mul_left (pow_ne_zero _ hB0) (ENNReal.pow_ne_top hB) hN
  rw [one_mul, ← h1] at h2
  exact (h N).not_gt h2

/-- `‖P‖_{2k}^{2k} = ‖P^k‖_2^2`. -/
private theorem polyNorm_rpow_eq_sq {J : Type*} {α : ℝ} {k : ℕ} (hk : 1 ≤ k)
    (R : MvPolynomial J ℂ) :
    polyNorm α (2 * k) (polyFun R) ^ (2 * k : ℝ) = polyNorm α 2 (polyFun (R ^ k)) ^ 2 := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < 2 * k := by positivity
  rw [polyNorm_rpow hp (measurable_polyFun _), polyNorm_two_sq_eq (measurable_polyFun _)]
  refine lintegral_congr fun z ↦ ?_
  have h : polyFun (R ^ k) z = polyFun R z ^ k := by simp [polyFun]
  rw [h, eNorm_pow, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_comm]

/-! ### The circle and the disc -/

/-- Every coordinate of a point of the torus has modulus `1`. -/
private theorem ae_norm_eq_one (s : Finset ι) : ∀ᵐ z ∂polyMeasure ι 1, ∀ i ∈ s, ‖z i‖ = 1 := by
  refine (eventually_all_finset s).2 fun i _ ↦ ?_
  have h := measurePreserving_eval_infinitePi (fun _ : ι ↦ bergmanMeasure 1) i
  refine h.quasiMeasurePreserving.ae (p := fun ζ ↦ ‖ζ‖ = 1) ?_
  rw [bergmanMeasure_one]
  exact ae_norm_eq_one_circleMeasure

/-! ### Lemma 21 on the torus -/

/-- The circle measure is invariant under rotations. -/
private theorem measurePreserving_mul_circleMeasure {a : ℂ} (ha : ‖a‖ = 1) :
    MeasurePreserving (fun ζ ↦ a * ζ) circleMeasure circleMeasure := by
  have hm : Measurable fun θ : UnitAddCircle ↦ (AddCircle.toCircle θ : ℂ) :=
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable
  obtain ⟨θ0, hθ0⟩ : ∃ θ0 : UnitAddCircle, (AddCircle.toCircle θ0 : ℂ) = a := by
    obtain ⟨θ0, h⟩ := (AddCircle.homeomorphCircle (T := 1) one_ne_zero).surjective
      ⟨a, mem_sphere_zero_iff_norm.2 ha⟩
    rw [AddCircle.homeomorphCircle_apply] at h
    exact ⟨θ0, congrArg Subtype.val h⟩
  refine ⟨measurable_const_mul a, ?_⟩
  have hcomp : (fun ζ ↦ a * ζ) ∘ (fun θ : UnitAddCircle ↦ (AddCircle.toCircle θ : ℂ)) =
      (fun θ : UnitAddCircle ↦ (AddCircle.toCircle θ : ℂ)) ∘ fun θ ↦ θ0 + θ :=
    funext fun θ ↦ by simp [AddCircle.toCircle_add, hθ0]
  rw [circleMeasure, Measure.map_map (measurable_const_mul a) hm, hcomp,
    ← Measure.map_map hm (measurable_const_add θ0), map_add_left_eq_self]

/-- The norm `A` of `(z₁ + z₂) / 2` in `H^p(𝔻²)`, to the power `p`. -/
private theorem lintegral_torus_half {p : ℝ} :
    ∫⁻ v, ‖(v 0 + v 1) / 2‖ₑ ^ p ∂Measure.infinitePi (fun _ : Fin 2 ↦ bergmanMeasure 1) =
      ∫⁻ ζ, ‖(1 + ζ) / 2‖ₑ ^ p ∂circleMeasure := by
  have hg : Measurable fun y : ℂ × ℂ ↦ ‖(y.1 + y.2) / 2‖ₑ ^ p := by fun_prop
  have h2 := (measurePreserving_finTwoArrow (bergmanMeasure 1)).lintegral_comp hg
  rw [Measure.infinitePi_eq_pi]
  refine h2.trans ?_
  rw [bergmanMeasure_one, lintegral_prod_symm _ hg.aemeasurable]
  have h3 : ∀ᵐ b ∂circleMeasure, ∫⁻ a, ‖(a + b) / 2‖ₑ ^ p ∂circleMeasure =
      ∫⁻ ζ, ‖(1 + ζ) / 2‖ₑ ^ p ∂circleMeasure := by
    filter_upwards [ae_norm_eq_one_circleMeasure] with b hb1
    have hm : Measurable fun a : ℂ ↦ ‖(a + b) / 2‖ₑ ^ p := by fun_prop
    rw [← (measurePreserving_mul_circleMeasure hb1).lintegral_comp hm]
    refine lintegral_congr fun ζ ↦ ?_
    have he : (b * ζ + b) / 2 = b * ((1 + ζ) / 2) := by ring
    have hbe : ‖b‖ₑ = 1 := by rw [← ofReal_norm, hb1, ENNReal.ofReal_one]
    rw [he, eNorm_mul, hbe, one_mul]
  rw [lintegral_congr_ae h3, lintegral_const, measure_univ, mul_one]

/-- `‖(z₁ + z₂) / 2‖_{H^p} < ‖w‖_{A^p}` for `0 < p < 2`. -/
private theorem torus_half_lt {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    ∫⁻ v, ‖(v 0 + v 1) / 2‖ₑ ^ p ∂Measure.infinitePi (fun _ : Fin 2 ↦ bergmanMeasure 1) <
      ∫⁻ w, ‖w‖ₑ ^ p ∂bergmanMeasure 2 := by
  rw [lintegral_torus_half, lintegral_enorm_rpow_bergmanMeasure_two hp]
  exact lintegral_circle_half_lt hp hp2

/-! ### The measure of Theorem 22 -/

private theorem measurable_diagonalPoint : Measurable fun (z : ℕ → ℂ) j ↦ z (2 * (j / 2)) := by
  fun_prop

private theorem lintegral_diagonalMeasure {g : (ℕ → ℂ) → ℝ≥0∞} (hg : Measurable g) :
    ∫⁻ z, g z ∂diagonalMeasure = ∫⁻ z, g (fun j ↦ z (2 * (j / 2))) ∂polyMeasure ℕ 2 :=
  lintegral_map hg measurable_diagonalPoint

/-- The integrals of a polynomial against `μ_∞` and on the torus, in terms of the polynomial `Q`
in the variables indexed by `ℕ × Fin 2`. -/
private theorem exists_transport {p : ℝ} (P : MvPolynomial ℕ ℂ) :
    ∃ Q : MvPolynomial (ℕ × Fin 2) ℂ,
      ∫⁻ z, ‖polyFun P z‖ₑ ^ p ∂diagonalMeasure =
          ∫⁻ w, ‖polyFun (diagonal Q) w‖ₑ ^ p ∂polyMeasure ℕ 2 ∧
        ∫⁻ z, ‖polyFun P z‖ₑ ^ p ∂polyMeasure ℕ 1 =
          ∫⁻ u, ‖polyFun Q u‖ₑ ^ p ∂polyMeasure (ℕ × Fin 2) 1 := by
  refine ⟨MvPolynomial.rename (Nat.divModEquiv 2) P, ?_, ?_⟩
  all_goals
    have hQ : ∀ u : ℕ × Fin 2 → ℂ, polyFun (MvPolynomial.rename (Nat.divModEquiv 2) P) u =
        polyFun P (u ∘ Nat.divModEquiv 2) := fun u ↦ by
      rw [polyFun, polyFun, MvPolynomial.eval_rename]
  · have hm : ∀ {J : Type} (R : MvPolynomial J ℂ), Measurable fun z ↦ ‖polyFun R z‖ₑ ^ p :=
      fun R ↦ (measurable_polyFun R).eNorm.pow_const p
    rw [lintegral_diagonalMeasure (hm P), polyMeasure,
      ← lintegral_comp_infinitePi (bergmanMeasure 2) (f := fun i : ℕ ↦ 2 * i)
        (fun a b h ↦ by simpa using h) (hm _)]
    refine lintegral_congr fun z ↦ ?_
    rw [polyFun_diagonal, hQ]
    refine congrArg (fun y ↦ ‖polyFun P y‖ₑ ^ p) (funext fun j ↦ ?_)
    simp
  · have hm : Measurable fun u : ℕ × Fin 2 → ℂ ↦
        ‖polyFun (MvPolynomial.rename (Nat.divModEquiv 2) P) u‖ₑ ^ p :=
      (measurable_polyFun _).eNorm.pow_const p
    rw [polyMeasure, polyMeasure,
      ← lintegral_comp_infinitePi (bergmanMeasure 1) (f := (Nat.divModEquiv 2).symm)
        (Equiv.injective _) hm]
    refine lintegral_congr fun z ↦ ?_
    rw [hQ]
    refine congrArg (fun y ↦ ‖polyFun P y‖ₑ ^ p) (funext fun j ↦ ?_)
    simp only [Function.comp_apply, Equiv.symm_apply_apply]

/-! ### The Poisson extension -/

/-- The Poisson kernel of the disc at the point `a`, as a function on the circle. -/
private def circleKernel (a x : ℂ) : ℝ := (1 - ‖a‖ ^ 2) / ‖1 - conj x * a‖ ^ 2

private theorem measurable_circleKernel (a : ℂ) : Measurable fun x ↦ (circleKernel a x : ℂ) := by
  have h : Measurable fun x : ℂ ↦ conj x := Complex.continuous_conj.measurable
  exact Complex.measurable_ofReal.comp
    (measurable_const.div (((measurable_const.sub (h.mul_const a)).norm).pow_const 2))

/-- The integral against the circle measure is the circle average. -/
private theorem integral_circleMeasure_eq_circleAverage {g : ℂ → ℂ} (hg : Measurable g) :
    ∫ ζ, g ζ ∂circleMeasure = Real.circleAverage g 0 1 := by
  have hm : Measurable fun θ : UnitAddCircle ↦ (AddCircle.toCircle θ : ℂ) :=
    (continuous_subtypeVal.comp AddCircle.continuous_toCircle).measurable
  have hhaar : (AddCircle.haarAddCircle : Measure UnitAddCircle) = volume := by
    rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]
  have h : ∀ x : ℝ, (AddCircle.toCircle (x : UnitAddCircle) : ℂ) =
      circleMap 0 1 (2 * Real.pi * x) := fun x ↦ by
    rw [AddCircle.toCircle_apply_mk, Circle.coe_exp, circleMap_zero, Complex.ofReal_one, one_mul,
      div_one]
  rw [circleMeasure, integral_map hm.aemeasurable hg.aestronglyMeasurable, hhaar,
    ← UnitAddCircle.intervalIntegral_preimage 0, zero_add, Real.circleAverage_def]
  simp only [h]
  rw [intervalIntegral.integral_comp_mul_left (fun θ ↦ g (circleMap 0 1 θ))
    Real.two_pi_pos.ne', mul_zero, mul_one]

/-- The Poisson formula for the holomorphic monomials. -/
private theorem integral_pow_mul_circleKernel {a : ℂ} (ha : ‖a‖ < 1) (n : ℕ) :
    ∫ x, x ^ n * (circleKernel a x : ℂ) ∂circleMeasure = a ^ n := by
  have h := (differentiable_pow n (𝕜 := ℂ)).diffContOnCl.circleAverage_poissonKernel_smul
    (c := 0) (R := 1) (w := a) (mem_ball_zero_iff.2 ha)
  have hm : Measurable fun x : ℂ ↦ x ^ n * (circleKernel a x : ℂ) :=
    (measurable_id.pow_const n).mul (measurable_circleKernel a)
  rw [integral_circleMeasure_eq_circleAverage hm, ← h]
  refine Real.circleAverage_congr_sphere fun x hx ↦ ?_
  rw [abs_one, mem_sphere_zero_iff_norm] at hx
  have h1 : x - a = x * (1 - conj x * a) := by
    rw [mul_sub, mul_one, ← mul_assoc, Complex.mul_conj', hx]
    simp
  change _ = poissonKernel 0 a x • x ^ n
  rw [poissonKernel_def, sub_zero, sub_zero, h1, norm_mul, hx, one_mul, one_pow,
    Complex.real_smul, mul_comm]
  rfl

/-- The Poisson formula for the trigonometric monomials of one variable. -/
private theorem integral_trigPow_mul_circleKernel {a : ℂ} (ha : ‖a‖ < 1) (m : ℤ) :
    ∫ x, trigPow m x * (circleKernel a x : ℂ) ∂circleMeasure = trigPow m a := by
  unfold trigPow
  split_ifs with h
  · exact integral_pow_mul_circleKernel ha _
  · have hc : ∀ x : ℂ, conj x ^ (-m).toNat * (circleKernel a x : ℂ) =
        conj (x ^ (-m).toNat * (circleKernel a x : ℂ)) := fun x ↦ by
      rw [map_mul, map_pow, Complex.conj_ofReal]
    simp only [hc]
    rw [integral_conj, integral_pow_mul_circleKernel ha, map_pow]

/-- The trigonometric monomials are orthogonally reproduced by the product of Poisson kernels. -/
private theorem integral_trigMono_mul_prod_circleKernel {κ : ι →₀ ℤ} {s : Finset ι}
    (hκ : κ.support ⊆ s)
    {w : ι → ℂ} (hw : ∀ i ∈ s, ‖w i‖ < 1) :
    ∫ z, trigMono κ z * ((∏ i ∈ s, circleKernel (w i) (z i) : ℝ) : ℂ) ∂polyMeasure ι 1 =
      trigMono κ w := by
  have hmono : ∀ z : ι → ℂ, trigMono κ z = ∏ i ∈ s, trigPow (κ i) (z i) := fun z ↦
    Finsupp.prod_of_support_subset κ hκ _ fun _ _ ↦ trigPow_zero _
  set g : s → ℂ → ℂ := fun i x ↦ trigPow (κ i) x * (circleKernel (w i) x : ℂ)
  have he : ∀ z : ι → ℂ, trigMono κ z * ((∏ i ∈ s, circleKernel (w i) (z i) : ℝ) : ℂ) =
      ∏ i : s, g i (s.restrict z i) := fun z ↦ by
    rw [hmono, Complex.ofReal_prod, ← Finset.prod_mul_distrib, ← Finset.prod_coe_sort s]
    rfl
  have hgm : AEStronglyMeasurable (fun y : s → ℂ ↦ ∏ i : s, g i (y i))
      (Measure.pi fun _ : s ↦ bergmanMeasure 1) := by
    refine (Finset.measurable_prod _ fun i _ ↦ ?_).aestronglyMeasurable
    exact ((measurable_trigPow _).mul (measurable_circleKernel _)).comp (measurable_pi_apply i)
  simp only [he]
  rw [polyMeasure, integral_restrict_infinitePi (μ := fun _ : ι ↦ bergmanMeasure 1) hgm,
    integral_fintype_prod_eq_prod, hmono, ← Finset.prod_coe_sort s]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [bergmanMeasure_one]
  exact integral_trigPow_mul_circleKernel (hw _ i.property) _

/-- The integrand of `integral_trigMono_mul_prod_circleKernel` is bounded on the torus. -/
private theorem integrable_trigMono_mul_prod_circleKernel (κ : ι →₀ ℤ) {s : Finset ι} {w : ι → ℂ}
    (hw : ∀ i ∈ s, ‖w i‖ < 1) :
    Integrable (fun z ↦ trigMono κ z * ((∏ i ∈ s, circleKernel (w i) (z i) : ℝ) : ℂ))
      (polyMeasure ι 1) := by
  classical
  refine Integrable.of_bound ?_ (∏ i ∈ s, (1 - ‖w i‖ ^ 2) / (1 - ‖w i‖) ^ 2) ?_
  · refine (measurable_trigMono κ).aestronglyMeasurable.mul
      (Measurable.aestronglyMeasurable ?_)
    simp only [Complex.ofReal_prod]
    exact Finset.measurable_prod _ fun i _ ↦
      (measurable_circleKernel _).comp (measurable_pi_apply i)
  · filter_upwards [ae_norm_eq_one (κ.support ∪ s)] with z hz
    have h1 : ‖trigMono κ z‖ = 1 := by
      rw [trigMono, Finsupp.prod, norm_prod]
      refine Finset.prod_eq_one fun i hi ↦ ?_
      rw [norm_trigPow, hz i (Finset.mem_union_left _ hi), one_pow]
    rw [norm_mul, h1, one_mul, Complex.ofReal_prod, norm_prod]
    refine Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun i hi ↦ ?_
    have hwi := hw i hi
    have h0 : 0 ≤ 1 - ‖w i‖ ^ 2 := by nlinarith [norm_nonneg (w i)]
    have h2 : 1 - ‖w i‖ ≤ ‖1 - conj (z i) * w i‖ := by
      refine le_trans (le_of_eq ?_) (norm_sub_norm_le _ _)
      rw [norm_one, norm_mul, RCLike.norm_conj, hz i (Finset.mem_union_right _ hi), one_mul]
    rw [circleKernel, Complex.norm_of_nonneg (div_nonneg h0 (sq_nonneg _))]
    exact div_le_div_of_nonneg_left h0 (pow_pos (by linarith) 2)
      (pow_le_pow_left₀ (by linarith) h2 2)

/-- The Poisson extension is given by the Poisson kernel. -/
theorem trigFun_eq_integral (c : (ι →₀ ℤ) →₀ ℂ) (s : Finset ι) (hs : ∀ κ ∈ c.support, κ.support ⊆ s)
    {w : ι → ℂ} (hw : ∀ i ∈ s, ‖w i‖ < 1) :
    trigFun c w = ∫ z, trigFun c z *
      ((∏ i ∈ s, (1 - ‖w i‖ ^ 2) / ‖1 - conj (z i) * w i‖ ^ 2 : ℝ) : ℂ) ∂polyMeasure ι 1 := by
  change trigFun c w =
    ∫ z, trigFun c z * ((∏ i ∈ s, circleKernel (w i) (z i) : ℝ) : ℂ) ∂polyMeasure ι 1
  have hfun : ∀ z : ι → ℂ, trigFun c z * ((∏ i ∈ s, circleKernel (w i) (z i) : ℝ) : ℂ) =
      ∑ κ ∈ c.support,
        c κ * (trigMono κ z * ((∏ i ∈ s, circleKernel (w i) (z i) : ℝ) : ℂ)) := fun z ↦ by
    rw [trigFun_eq_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  simp only [hfun]
  rw [integral_finsetSum _ fun κ _ ↦
    (integrable_trigMono_mul_prod_circleKernel κ hw).const_mul _, trigFun_eq_sum]
  refine Finset.sum_congr rfl fun κ hκ ↦ ?_
  rw [integral_const_mul, integral_trigMono_mul_prod_circleKernel (hs κ hκ) hw]

/-- The monomials are orthonormal on the torus. -/
theorem polyNorm_trigFun_sq (c : (ι →₀ ℤ) →₀ ℂ) :
    polyNorm 1 2 (trigFun c) ^ 2 = ∑ κ ∈ c.support, ‖c κ‖ₑ ^ 2 := by
  classical
  set s : Finset ι := c.support.biUnion Finsupp.support
  set lam : ι →₀ ℕ := ∑ κ ∈ c.support, κ.mapRange Int.natAbs Int.natAbs_zero with hlam
  set shift : (ι →₀ ℤ) → ι →₀ ℕ :=
    fun κ ↦ (κ + lam.mapRange ((↑) : ℕ → ℤ) Nat.cast_zero).mapRange Int.toNat Int.toNat_zero
  have hshift : ∀ κ ∈ c.support, ∀ i, (shift κ i : ℤ) = κ i + lam i := by
    intro κ hκ i
    have h : (κ i).natAbs ≤ lam i := by
      rw [hlam, Finsupp.finsetSum_apply]
      exact Finset.single_le_sum (f := fun l : ι →₀ ℤ ↦ (l i).natAbs) (fun _ _ ↦ Nat.zero_le _) hκ
    simp only [shift, Finsupp.mapRange_apply, Finsupp.add_apply]
    omega
  have hinj : InjOn shift c.support := fun κ hκ l hl h ↦ Finsupp.ext fun i ↦ by
    have h1 := hshift κ hκ i
    rw [h, hshift l hl i] at h1
    omega
  have hsupp : ∀ κ ∈ c.support, κ.support ⊆ s := fun κ hκ ↦
    Finset.subset_biUnion_of_mem Finsupp.support hκ
  have hlams : lam.support ⊆ s := by
    refine Finsupp.support_finsetSum.trans (Finset.biUnion_subset.2 fun κ hκ ↦ ?_)
    exact Finsupp.support_mapRange.trans (hsupp κ hκ)
  set P : MvPolynomial ι ℂ := ∑ κ ∈ c.support, MvPolynomial.monomial (shift κ) (c κ) with hP
  have hcoeff : ∀ κ ∈ c.support, P.coeff (shift κ) = c κ := fun κ hκ ↦ by
    rw [hP, MvPolynomial.coeff_sum, Finset.sum_eq_single_of_mem κ hκ]
    · rw [MvPolynomial.coeff_monomial, ite_eq_left rfl]
    · intro l hl hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right fun h ↦ hne (hinj hl hκ h)]
  have hPsupp : P.support ⊆ c.support.image shift := by
    refine MvPolynomial.support_sum.trans (Finset.biUnion_subset.2 fun κ hκ ↦ ?_)
    exact MvPolynomial.support_monomial_subset.trans
      (Finset.singleton_subset_iff.2 (Finset.mem_image_of_mem _ hκ))
  have hae : ∀ᵐ z ∂polyMeasure ι 1, ‖trigFun c z‖ = ‖polyFun P z‖ := by
    filter_upwards [ae_norm_eq_one s] with z hz
    have hz0 : ∀ i ∈ s, z i ≠ 0 := fun i hi ↦
      norm_ne_zero_iff.1 (by rw [hz i hi]; exact one_ne_zero)
    have hmono : ∀ κ ∈ c.support,
        monomialFun (shift κ) z = (∏ i ∈ s, z i ^ lam i) * trigMono κ z := by
      intro κ hκ
      have h1 : (shift κ).support ⊆ s := by
        intro i hi
        by_contra hc
        have h2 : κ i = 0 := Finsupp.notMem_support_iff.1 fun h ↦ hc (hsupp κ hκ h)
        have h3 : lam i = 0 := Finsupp.notMem_support_iff.1 fun h ↦ hc (hlams h)
        have h4 := hshift κ hκ i
        rw [h2, h3] at h4
        exact Finsupp.mem_support_iff.1 hi (by exact_mod_cast h4)
      rw [monomialFun, Finsupp.prod_of_support_subset _ h1 _ fun _ _ ↦ pow_zero _, trigMono,
        Finsupp.prod_of_support_subset κ (hsupp κ hκ) _ fun _ _ ↦ trigPow_zero _,
        ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      have ht : trigPow (κ i) (z i) = z i ^ κ i := by
        unfold trigPow
        split_ifs with h
        · rw [← zpow_natCast, Int.toNat_of_nonneg h]
        · rw [← zpow_natCast, Int.toNat_of_nonneg (by omega),
            ← Complex.inv_eq_conj (hz i hi), inv_zpow', neg_neg]
      rw [ht, ← zpow_natCast, hshift κ hκ, zpow_add₀ (hz0 i hi), zpow_natCast, mul_comm]
    have heq : polyFun P z = (∏ i ∈ s, z i ^ lam i) * trigFun c z := by
      rw [trigFun_eq_sum, Finset.mul_sum, hP, polyFun, map_sum]
      refine Finset.sum_congr rfl fun κ hκ ↦ ?_
      have h : MvPolynomial.eval z (MvPolynomial.monomial (shift κ) (c κ)) =
          c κ * monomialFun (shift κ) z := MvPolynomial.eval_monomial
      rw [h, hmono κ hκ]
      ring
    have h1 : ‖∏ i ∈ s, z i ^ lam i‖ = 1 := by
      rw [norm_prod]
      exact Finset.prod_eq_one fun i hi ↦ by rw [norm_pow, hz i hi, one_pow]
    rw [heq, norm_mul, h1, one_mul]
  have h1 : polyNorm 1 2 (trigFun c) = polyNorm 1 2 (polyFun P) :=
    eLpNorm_congr_norm_ae (measurable_trigFun c).aestronglyMeasurable
      (measurable_polyFun P).aestronglyMeasurable hae
  rw [h1, (isPowerSeries_polyFun 1 2 P).polyNorm_two_sq le_rfl]
  simp only [multiCoeff_one, ENNReal.ofReal_one, div_one]
  rw [tsum_eq_sum (s := c.support.image shift) fun κ hκ ↦ by
    rw [MvPolynomial.notMem_support_iff.1 (mt (@hPsupp κ) hκ), eNorm_zero,
      zero_pow two_ne_zero], Finset.sum_image hinj]
  exact Finset.sum_congr rfl fun κ hκ ↦ by rw [hcoeff κ hκ]

/-! ### Lemma 23 -/

/-- The trigonometric polynomial `3^{-1/2} (z_i + z_j + z_i² conj z_j)`. -/
private def block (i j : ι) : (ι →₀ ℤ) →₀ ℂ :=
  Finsupp.single (Finsupp.single i 1) ((√3)⁻¹ : ℂ) +
    Finsupp.single (Finsupp.single j 1) ((√3)⁻¹ : ℂ) +
    Finsupp.single (Finsupp.single i 2 + Finsupp.single j (-1)) ((√3)⁻¹ : ℂ)

/-- The values of `block`. -/
private def blockVal (a b : ℂ) : ℂ := (√3)⁻¹ * (a + b + a ^ 2 * conj b)

private theorem trigMono_single (i : ι) (k : ℤ) (z : ι → ℂ) :
    trigMono (Finsupp.single i k) z = trigPow k (z i) :=
  Finsupp.prod_single_index (trigPow_zero _)

private theorem trigMono_add_of_disjoint {κ l : ι →₀ ℤ} (h : Disjoint κ.support l.support)
    (z : ι → ℂ) : trigMono (κ + l) z = trigMono κ z * trigMono l z := by
  classical exact Finsupp.prod_add_index_of_disjoint h _

private theorem trigFun_block {i j : ι} (hij : i ≠ j) (z : ι → ℂ) :
    trigFun (block i j) z = blockVal (z i) (z j) := by
  classical
  have hd : Disjoint (Finsupp.single i (2 : ℤ)).support (Finsupp.single j (-1 : ℤ)).support := by
    rw [Finsupp.support_single _ two_ne_zero, Finsupp.support_single _ (by decide),
      Finset.disjoint_singleton]
    exact hij
  rw [block, trigFun_add, trigFun_add, trigFun_single, trigFun_single, trigFun_single,
    trigMono_add_of_disjoint hd, trigMono_single, trigMono_single, trigMono_single,
    trigMono_single, blockVal]
  have h1 : ∀ x : ℂ, trigPow 1 x = x := fun x ↦ by simp [trigPow]
  have h2 : ∀ x : ℂ, trigPow 2 x = x ^ 2 := fun x ↦ by simp [trigPow]
  have h3 : ∀ x : ℂ, trigPow (-1) x = conj x := fun x ↦ by simp [trigPow]
  rw [h1, h1, h2, h3, Complex.ofReal_inv]
  ring

private theorem polyNorm_block {i j : ι} (hij : i ≠ j) :
    polyNorm 1 2 (trigFun (block i j)) ^ 2 = 1 := by
  classical
  set v1 : ι →₀ ℤ := Finsupp.single i 1 with hv1
  set v2 : ι →₀ ℤ := Finsupp.single j 1 with hv2
  set v3 : ι →₀ ℤ := Finsupp.single i 2 + Finsupp.single j (-1) with hv3
  have h12 : v1 ≠ v2 := fun h ↦ by
    have := DFunLike.congr_fun h i
    simp [hv1, hv2, hij] at this
  have h13 : v1 ≠ v3 := fun h ↦ by
    have := DFunLike.congr_fun h i
    simp [hv1, hv3, hij] at this
  have h23 : v2 ≠ v3 := fun h ↦ by
    have := DFunLike.congr_fun h i
    simp [hv2, hv3, hij] at this
  have hsub : (block i j).support ⊆ {v1, v2, v3} := by
    have m1 : {v1} ⊆ ({v1, v2, v3} : Finset _) := by simp
    have m2 : {v2} ⊆ ({v1, v2, v3} : Finset _) := by simp
    have m3 : {v3} ⊆ ({v1, v2, v3} : Finset _) := by simp
    exact Finsupp.support_add.trans (Finset.union_subset
      (Finsupp.support_add.trans (Finset.union_subset
        (Finsupp.support_single_subset.trans m1) (Finsupp.support_single_subset.trans m2)))
      (Finsupp.support_single_subset.trans m3))
  have he : ‖((√3)⁻¹ : ℂ)‖ₑ ^ 2 = 3⁻¹ := by
    have h : ‖((√3)⁻¹ : ℂ)‖ ^ 2 = 3⁻¹ := by
      rw [norm_inv, Complex.norm_of_nonneg (Real.sqrt_nonneg _), inv_pow,
        Real.sq_sqrt (by norm_num)]
    rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h,
      ENNReal.ofReal_inv_of_pos (by norm_num), ENNReal.ofReal_ofNat]
  have hval : ∀ v ∈ ({v1, v2, v3} : Finset _), block i j v = ((√3)⁻¹ : ℂ) := by
    intro v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv
    rw [block, ← hv1, ← hv2, ← hv3, Finsupp.add_apply, Finsupp.add_apply]
    rcases hv with rfl | rfl | rfl
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h12, Finsupp.single_eq_of_ne h13,
        add_zero, add_zero]
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h12.symm,
        Finsupp.single_eq_of_ne h23, add_zero, zero_add]
    · rw [Finsupp.single_eq_same, Finsupp.single_eq_of_ne h13.symm,
        Finsupp.single_eq_of_ne h23.symm, zero_add, zero_add]
  rw [polyNorm_trigFun_sq, Finset.sum_subset hsub fun v _ hv ↦ by
    rw [Finsupp.notMem_support_iff.1 hv, eNorm_zero, zero_pow two_ne_zero]]
  rw [Finset.sum_congr rfl fun v hv ↦ by rw [hval v hv, he], Finset.sum_const,
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simpa using h23), Finset.card_singleton, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)

private theorem measurable_blockVal :
    Measurable fun v : Fin 2 → ℂ ↦ ‖blockVal (v 0) (v 1)‖ₑ ^ (2 : ℝ) := by
  have h : Continuous fun v : Fin 2 → ℂ ↦ blockVal (v 0) (v 1) := by
    unfold blockVal
    fun_prop
  exact h.measurable.eNorm.pow_const _

/-- The `L²` norm of the block on the torus is `1`. -/
private theorem lintegral_blockVal_torus :
    ∫⁻ v, ‖blockVal (v 0) (v 1)‖ₑ ^ (2 : ℝ)
      ∂Measure.infinitePi (fun _ : Fin 2 ↦ bergmanMeasure 1) = 1 := by
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have h := polyNorm_block h01
  rw [polyNorm_two_sq_eq (measurable_trigFun _)] at h
  simp only [trigFun_block h01] at h
  exact h

/-- The `L²` norm of the block on the diagonal. -/
private theorem lintegral_blockVal_diagonal :
    ∫⁻ w, ‖blockVal w w‖ₑ ^ (2 : ℝ) ∂bergmanMeasure 2 = ENNReal.ofReal (43 / 36) := by
  have h : ∀ w : ℂ, ‖blockVal w w‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal (3⁻¹ * (‖w‖ ^ 2 * (2 + ‖w‖ ^ 2) ^ 2)) := fun w ↦ by
    have h1 : blockVal w w = (√3)⁻¹ * w * ((2 + ‖w‖ ^ 2 : ℝ) : ℂ) := by
      rw [blockVal]
      push_cast
      rw [← Complex.mul_conj']
      ring
    have h2 : ‖blockVal w w‖ ^ 2 = 3⁻¹ * (‖w‖ ^ 2 * (2 + ‖w‖ ^ 2) ^ 2) := by
      rw [h1, norm_mul, norm_mul, Complex.ofReal_inv, norm_inv,
        Complex.norm_of_nonneg (Real.sqrt_nonneg _),
        Complex.norm_of_nonneg (by positivity), mul_pow, mul_pow, inv_pow,
        Real.sq_sqrt (by norm_num)]
      ring
    rw [ENNReal.rpow_two, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), h2]
  simp only [h]
  have hc : Continuous fun t : ℝ ↦ 3⁻¹ * (t * (2 + t) ^ 2) := by fun_prop
  rw [lintegral_bergmanMeasure_two (g := fun t ↦ ENNReal.ofReal (3⁻¹ * (t * (2 + t) ^ 2)))
    hc.measurable.ennreal_ofReal, ← ofReal_integral_eq_lintegral_ofReal hc.integrableOn_Icc
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun t ht ↦ by
      have := ht.1
      positivity)), integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one]
  congr 1
  have he : (fun t : ℝ ↦ 3⁻¹ * (t * (2 + t) ^ 2)) =
      fun t ↦ 3⁻¹ * (4 * t + 4 * t ^ 2 + t ^ 3) := by
    funext t
    ring
  have hi : ∀ f : ℝ → ℝ, Continuous f → IntervalIntegrable f volume 0 1 :=
    fun f hf ↦ hf.intervalIntegrable _ _
  rw [he, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul, integral_id,
    integral_pow, integral_pow]
  norm_num

/-- The product of two trigonometric polynomials in different variables. -/
private theorem exists_trigFun_mul {X Y : Set ι} (hXY : Disjoint X Y) (c d : (ι →₀ ℤ) →₀ ℂ)
    (hc : ∀ κ ∈ c.support, ↑κ.support ⊆ X) (hd : ∀ κ ∈ d.support, ↑κ.support ⊆ Y) :
    ∃ e : (ι →₀ ℤ) →₀ ℂ, (∀ z, trigFun e z = trigFun c z * trigFun d z) ∧
      ∀ κ ∈ e.support, ↑κ.support ⊆ X ∪ Y := by
  classical
  refine ⟨∑ κ ∈ c.support, ∑ l ∈ d.support, Finsupp.single (κ + l) (c κ * d l), fun z ↦ ?_,
    fun m hm ↦ ?_⟩
  · rw [trigFun_sum, trigFun_eq_sum c, trigFun_eq_sum d, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun κ hκ ↦ ?_
    rw [trigFun_sum]
    refine Finset.sum_congr rfl fun l hl ↦ ?_
    have hdis : Disjoint κ.support l.support :=
      Finset.disjoint_coe.1 (hXY.mono (hc κ hκ) (hd l hl))
    rw [trigFun_single, trigMono_add_of_disjoint hdis]
    ring
  · obtain ⟨κ, hκ, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hm)
    obtain ⟨l, hl, h⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum h)
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
    intro i hi
    rcases Finset.mem_union.1 (Finsupp.support_add hi) with h | h
    · exact Or.inl (hc κ hκ h)
    · exact Or.inr (hd l hl h)

/-- The product of the blocks in the pairs of variables `(2i, 2i + 1)`, `i < N`. -/
private theorem exists_trigFun_blocks (N : ℕ) : ∃ c : (ℕ →₀ ℤ) →₀ ℂ,
    (∀ z, trigFun c z = ∏ i ∈ Finset.range N, blockVal (z (2 * i)) (z (2 * i + 1))) ∧
      ∀ κ ∈ c.support, ↑κ.support ⊆ Iio (2 * N) := by
  classical
  induction N with
  | zero =>
    refine ⟨Finsupp.single 0 1, fun z ↦ by simp [trigFun_single, trigMono], fun κ hκ ↦ ?_⟩
    rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hκ)]
    simp
  | succ N ih =>
    obtain ⟨c, hc, hs⟩ := ih
    have hne : 2 * N ≠ 2 * N + 1 := by omega
    have hb : ∀ κ ∈ (block (2 * N) (2 * N + 1)).support,
        ↑κ.support ⊆ ({2 * N, 2 * N + 1} : Set ℕ) := by
      have hone : ∀ (i : ℕ) (k : ℤ), i = 2 * N ∨ i = 2 * N + 1 →
          ((Finsupp.single i k).support : Set ℕ) ⊆ {2 * N, 2 * N + 1} := by
        intro i k hi x hx
        rw [Finset.mem_singleton.1 (Finsupp.support_single_subset hx)]
        exact hi
      intro κ hκ
      unfold block at hκ
      rcases Finset.mem_union.1 (Finsupp.support_add hκ) with h | h
      · rcases Finset.mem_union.1 (Finsupp.support_add h) with h | h
        · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
          exact hone _ _ (Or.inl rfl)
        · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
          exact hone _ _ (Or.inr rfl)
      · rw [Finset.mem_singleton.1 (Finsupp.support_single_subset h)]
        intro x hx
        rcases Finset.mem_union.1 (Finsupp.support_add hx) with h | h
        · exact hone _ _ (Or.inl rfl) h
        · exact hone _ _ (Or.inr rfl) h
    have hdis : Disjoint (Iio (2 * N)) ({2 * N, 2 * N + 1} : Set ℕ) := by
      refine disjoint_left.2 fun x hx h ↦ ?_
      simp only [mem_Iio, mem_insert_iff, mem_singleton_iff] at hx h
      omega
    obtain ⟨e, he, hes⟩ := exists_trigFun_mul hdis c _ hs hb
    refine ⟨e, fun z ↦ ?_, fun κ hκ x hx ↦ ?_⟩
    · rw [he, hc, trigFun_block hne, Finset.prod_range_succ]
    · have h := hes κ hκ hx
      simp only [mem_union, mem_Iio, mem_insert_iff, mem_singleton_iff] at h ⊢
      omega

/-! ### The theorems -/

/-- The measure of Theorem 22 is carried by the open polydisc. -/
theorem ae_norm_lt_one_diagonalMeasure : ∀ᵐ z ∂diagonalMeasure, ∀ j, ‖z j‖ < 1 := by
  have hms : MeasurableSet {z : ℕ → ℂ | ∀ j, ‖z j‖ < 1} := by
    rw [ofPred_forall]
    exact .iInter fun j ↦ measurableSet_lt (measurable_pi_apply j).norm measurable_const
  rw [diagonalMeasure, ae_map_iff measurable_diagonalPoint.aemeasurable hms, ae_all_iff]
  intro j
  have h := measurePreserving_eval_infinitePi (fun _ : ℕ ↦ bergmanMeasure 2) (2 * (j / 2))
  refine h.quasiMeasurePreserving.ae (p := fun ζ ↦ ‖ζ‖ < 1) ?_
  rw [bergmanMeasure, ite_eq_right (by norm_num), discMeasure]
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with ζ hζ
  exact mem_ball_zero_iff.1 hζ

private theorem measurable_bohrPoint_segment :
    Measurable fun σ : ℝ ↦ bohrPoint (1 / 2 + (σ : ℂ)) := by
  refine Measurable.of_eval fun p ↦ ?_
  have : (p : ℂ) ≠ 0 := by exact_mod_cast p.property.ne_zero
  exact (Continuous.const_cpow (by fun_prop) (Or.inl this)).measurable

/-- The measure of Theorem 24 is carried by the open polydisc. -/
theorem ae_norm_lt_one_segmentMeasure : ∀ᵐ z ∂segmentMeasure, ∀ p, ‖z p‖ < 1 := by
  have hms : MeasurableSet {z : Nat.Primes → ℂ | ∀ p, ‖z p‖ < 1} := by
    rw [ofPred_forall]
    exact .iInter fun p ↦ measurableSet_lt (measurable_pi_apply p).norm measurable_const
  rw [segmentMeasure, ae_map_iff measurable_bohrPoint_segment.aemeasurable hms]
  filter_upwards [ae_restrict_mem measurableSet_Icc] with σ hσ p
  have h : (1 / 2 + (σ : ℂ)) = ((1 / 2 + σ : ℝ) : ℂ) := by push_cast; rfl
  rw [h, bohrPoint_ofReal, Complex.norm_of_nonneg (by positivity)]
  have h1 : (1 : ℝ) < (p : ℕ) := by exact_mod_cast p.property.one_lt
  exact Real.rpow_lt_one_of_one_lt_of_neg h1 (by linarith [hσ.1])

/-- **Lemma 21**: `D` is not a contraction from `H^p(𝔻²)` to `A^p(𝔻)` for `0 < p < 2`. -/
theorem lemma21 {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    ∃ P : MvPolynomial (Unit × Fin 2) ℂ,
      polyNorm 1 p (polyFun P) < polyNorm 2 p (polyFun (diagonal P)) := by
  set e : Fin 2 → Unit × Fin 2 := fun j ↦ ((), j)
  have he : Function.Injective e := fun a b h ↦ (Prod.mk.inj h).2
  refine ⟨MvPolynomial.C (1 / 2) * (MvPolynomial.X (e 0) + MvPolynomial.X (e 1)), ?_⟩
  set P : MvPolynomial (Unit × Fin 2) ℂ :=
    MvPolynomial.C (1 / 2) * (MvPolynomial.X (e 0) + MvPolynomial.X (e 1))
  have hP : ∀ u, polyFun P u = (u (e 0) + u (e 1)) / 2 := fun u ↦ by
    simp only [polyFun, P, map_mul, map_add, MvPolynomial.eval_C, MvPolynomial.eval_X]
    ring
  refine (ENNReal.rpow_lt_rpow_iff hp).1 ?_
  rw [polyNorm_rpow hp (measurable_polyFun _), polyNorm_rpow hp (measurable_polyFun _)]
  have h1 : ∫⁻ u, ‖polyFun P u‖ₑ ^ p ∂polyMeasure (Unit × Fin 2) 1 =
      ∫⁻ v, ‖(v 0 + v 1) / 2‖ₑ ^ p
        ∂Measure.infinitePi (fun _ : Fin 2 ↦ bergmanMeasure 1) := by
    simp only [hP]
    exact lintegral_comp_infinitePi (bergmanMeasure 1) he
      (g := fun v ↦ ‖(v 0 + v 1) / 2‖ₑ ^ p) (by fun_prop)
  have h2 : ∫⁻ w, ‖polyFun (diagonal P) w‖ₑ ^ p ∂polyMeasure Unit 2 =
      ∫⁻ x, ‖x‖ₑ ^ p ∂bergmanMeasure 2 := by
    have h : ∀ w : Unit → ℂ, polyFun (diagonal P) w = w () := fun w ↦ by
      rw [polyFun_diagonal, hP]
      simp [e]
    simp only [h]
    exact (measurePreserving_eval_infinitePi (fun _ : Unit ↦ bergmanMeasure 2) ()).lintegral_comp
      (f := fun x ↦ ‖x‖ₑ ^ p) (by fun_prop)
  rw [h1, h2]
  exact torus_half_lt hp hp2

/-- The remark after Lemma 21: `D` is a contraction if `p` is an even integer. -/
theorem polyNorm_diagonal_even_le {k : ℕ} (hk : 1 ≤ k) (P : MvPolynomial (ι × Fin 2) ℂ) :
    polyNorm 2 (2 * k) (polyFun (diagonal P)) ≤ polyNorm 1 (2 * k) (polyFun P) := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < 2 * k := by positivity
  refine (ENNReal.rpow_le_rpow_iff hp).1 ?_
  rw [polyNorm_rpow_eq_sq hk, polyNorm_rpow_eq_sq hk]
  exact pow_le_pow_left (by rw [← map_pow]; exact polyNorm_diagonal_le _) 2

/-- **Theorem 22**: `μ_∞` is an `H^p`-Carleson measure if `p` is an even integer. -/
theorem isHardyCarleson_diagonalMeasure {k : ℕ} (hk : 1 ≤ k) :
    IsHardyCarleson (2 * k) diagonalMeasure := by
  have : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hp : (0 : ℝ) < 2 * k := by positivity
  refine ⟨1, fun P ↦ ?_⟩
  obtain ⟨Q, h1, h2⟩ := exists_transport (p := 2 * k) P
  rw [ENNReal.coe_one, one_mul, h1, h2, ← polyNorm_rpow hp (measurable_polyFun _),
    ← polyNorm_rpow hp (measurable_polyFun _)]
  exact ENNReal.rpow_le_rpow (polyNorm_diagonal_even_le hk Q) hp.le

/-- **Theorem 22**: `μ_∞` is not an `H^p`-Carleson measure if `0 < p < 2`. -/
theorem not_isHardyCarleson_diagonalMeasure {p : ℝ} (hp : 0 < p) (hp2 : p < 2) :
    ¬ IsHardyCarleson p diagonalMeasure := by
  rintro ⟨C, hC⟩
  refine false_of_forall_pow_le (torus_half_lt hp hp2)
    (by rw [lintegral_enorm_rpow_bergmanMeasure_two hp]; exact ENNReal.ofReal_ne_top) C fun N ↦ ?_
  set P : MvPolynomial ℕ ℂ := ∏ i ∈ Finset.range N,
    MvPolynomial.C (1 / 2) * (MvPolynomial.X (2 * i) + MvPolynomial.X (2 * i + 1))
  have hP : ∀ z, ‖polyFun P z‖ₑ ^ p =
      ∏ i ∈ Finset.range N, ‖(z (2 * i) + z (2 * i + 1)) / 2‖ₑ ^ p := fun z ↦ by
    have h : polyFun P z = ∏ i ∈ Finset.range N, (z (2 * i) + z (2 * i + 1)) / 2 := by
      simp only [polyFun, P, map_prod, map_mul, map_add, MvPolynomial.eval_C,
        MvPolynomial.eval_X]
      exact Finset.prod_congr rfl fun _ _ ↦ by ring
    rw [h, ← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _,
      ← ENNReal.prod_rpow_of_nonneg hp.le]
    simp only [ofReal_norm]
  have hmu : ∫⁻ z, ‖polyFun P z‖ₑ ^ p ∂diagonalMeasure =
      (∫⁻ x, ‖x‖ₑ ^ p ∂bergmanMeasure 2) ^ N := by
    have hm : Measurable fun w : ℕ → ℂ ↦ ∏ i ∈ Finset.range N, ‖w i‖ₑ ^ p :=
      Finset.measurable_prod _ fun i _ ↦ (measurable_pi_apply i).eNorm.pow_const p
    rw [lintegral_diagonalMeasure ((measurable_polyFun P).eNorm.pow_const p),
      ← lintegral_prod_infinitePi (bergmanMeasure 2) (h := fun x ↦ ‖x‖ₑ ^ p) (by fun_prop),
      ← lintegral_comp_infinitePi (bergmanMeasure 2) (f := fun i : ℕ ↦ 2 * i)
        (fun a b h ↦ by simpa using h) hm, polyMeasure]
    refine lintegral_congr fun z ↦ ?_
    rw [hP]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have e1 : 2 * (2 * i / 2) = 2 * i := by omega
    have e2 : 2 * ((2 * i + 1) / 2) = 2 * i := by omega
    rw [e1, e2, ← two_mul, mul_div_cancel_left₀ _ (two_ne_zero' ℂ)]
  have hm1 : ∫⁻ z, ‖polyFun P z‖ₑ ^ p ∂polyMeasure ℕ 1 =
      (∫⁻ v, ‖(v 0 + v 1) / 2‖ₑ ^ p
        ∂Measure.infinitePi (fun _ : Fin 2 ↦ bergmanMeasure 1)) ^ N := by
    rw [← lintegral_prod_blocks (bergmanMeasure 1) (h := fun v ↦ ‖(v 0 + v 1) / 2‖ₑ ^ p)
      (by fun_prop), polyMeasure]
    refine lintegral_congr fun z ↦ ?_
    rw [hP]
    rfl
  have h := hC P
  rwa [hmu, hm1] at h

/-- **Lemma 23**: `D ∘ 𝒫` is not a contraction from `L²(𝕋²)` to `L²(𝔻)`. -/
theorem lemma23 :
    ∃ c : (Unit × Fin 2 →₀ ℤ) →₀ ℂ, polyNorm 1 2 (trigFun c) = 1 ∧
      polyNorm 2 2 (fun w : Unit → ℂ ↦ trigFun c fun x ↦ w x.1) ^ 2 = 43 / 36 := by
  set e : Fin 2 → Unit × Fin 2 := fun j ↦ ((), j)
  have he : Function.Injective e := fun a b h ↦ (Prod.mk.inj h).2
  have h01 : e 0 ≠ e 1 := he.ne (by decide)
  refine ⟨block (e 0) (e 1), ?_, ?_⟩
  · exact (ENNReal.pow_right_strictMono two_ne_zero).injective
      ((polyNorm_block h01).trans (one_pow 2).symm)
  · have h : (fun w : Unit → ℂ ↦ trigFun (block (e 0) (e 1)) fun x ↦ w x.1) =
        fun w ↦ blockVal (w ()) (w ()) := funext fun w ↦ trigFun_block h01 _
    have hm : Measurable fun x : ℂ ↦ blockVal x x := by
      have hc : Continuous fun x : ℂ ↦ blockVal x x := by
        unfold blockVal
        fun_prop
      exact hc.measurable
    have hmu : Measurable fun w : Unit → ℂ ↦ blockVal (w ()) (w ()) :=
      hm.comp (measurable_pi_apply ())
    have h43 : (43 / 36 : ℝ≥0∞) = ENNReal.ofReal (43 / 36) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
    rw [h, polyNorm_two_sq_eq hmu, h43, ← lintegral_blockVal_diagonal]
    exact (measurePreserving_eval_infinitePi (fun _ : Unit ↦ bergmanMeasure 2) ()).lintegral_comp
      (f := fun x ↦ ‖blockVal x x‖ₑ ^ (2 : ℝ)) (hm.eNorm.pow_const _)

/-- The measure of Theorem 22 is not an `L²`-Carleson measure. -/
theorem not_isLebesgueCarleson_diagonalMeasure : ¬ IsLebesgueCarleson 2 diagonalMeasure := by
  rintro ⟨C, hC⟩
  refine false_of_forall_pow_le (A := 1) (B := ENNReal.ofReal (43 / 36))
    (ENNReal.one_lt_ofReal.2 (by norm_num)) ENNReal.ofReal_ne_top C fun N ↦ ?_
  obtain ⟨c, hc, -⟩ := exists_trigFun_blocks N
  have hP : ∀ z : ℕ → ℂ, ‖trigFun c z‖ₑ ^ (2 : ℝ) =
      ∏ i ∈ Finset.range N, ‖blockVal (z (2 * i)) (z (2 * i + 1))‖ₑ ^ (2 : ℝ) := fun z ↦ by
    rw [hc, ← ofReal_norm, norm_prod, ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ norm_nonneg _,
      ← ENNReal.prod_rpow_of_nonneg zero_le_two]
    simp only [ofReal_norm]
  have hmc : Measurable fun z : ℕ → ℂ ↦ ‖trigFun c z‖ₑ ^ (2 : ℝ) :=
    (measurable_trigFun c).eNorm.pow_const _
  have hg : Measurable fun x : ℂ ↦ ‖blockVal x x‖ₑ ^ (2 : ℝ) := by
    have h : Continuous fun x : ℂ ↦ blockVal x x := by
      unfold blockVal
      fun_prop
    exact h.measurable.eNorm.pow_const _
  have hmu : ∫⁻ z, ‖trigFun c z‖ₑ ^ (2 : ℝ) ∂diagonalMeasure =
      ENNReal.ofReal (43 / 36) ^ N := by
    have hm : Measurable fun w : ℕ → ℂ ↦
        ∏ i ∈ Finset.range N, ‖blockVal (w i) (w i)‖ₑ ^ (2 : ℝ) :=
      Finset.measurable_prod _ fun i _ ↦ hg.comp (measurable_pi_apply i)
    rw [lintegral_diagonalMeasure hmc, ← lintegral_blockVal_diagonal,
      ← lintegral_prod_infinitePi (bergmanMeasure 2) hg,
      ← lintegral_comp_infinitePi (bergmanMeasure 2) (f := fun i : ℕ ↦ 2 * i)
        (fun a b h ↦ by simpa using h) hm, polyMeasure]
    refine lintegral_congr fun z ↦ ?_
    rw [hP]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have e1 : 2 * (2 * i / 2) = 2 * i := by omega
    have e2 : 2 * ((2 * i + 1) / 2) = 2 * i := by omega
    rw [e1, e2]
  have hm1 : ∫⁻ z, ‖trigFun c z‖ₑ ^ (2 : ℝ) ∂polyMeasure ℕ 1 = 1 ^ N := by
    rw [← lintegral_blockVal_torus, ← lintegral_prod_blocks (bergmanMeasure 1)
      measurable_blockVal, polyMeasure]
    refine lintegral_congr fun z ↦ ?_
    rw [hP]
    rfl
  have h := hC c
  rwa [hmu, hm1] at h

/-- **Theorem 24**: `μ_∞` is an `H²`-Carleson measure. -/
theorem isHardyCarleson_segmentMeasure : IsHardyCarleson 2 segmentMeasure := by
  obtain ⟨C, hC⟩ := exists_segment_le
  refine ⟨C, fun P ↦ ?_⟩
  have h2 : ∫⁻ z, ‖polyFun P z‖ₑ ^ (2 : ℝ) ∂polyMeasure Nat.Primes 1 =
      ∑ κ ∈ P.support, ‖P.coeff κ‖ₑ ^ 2 := by
    rw [← polyNorm_two_sq_eq (measurable_polyFun _), polyNorm_two_sq_polyFun le_rfl]
    simp only [multiCoeff_one, ENNReal.ofReal_one, div_one]
  rw [segmentMeasure, lintegral_map ((measurable_polyFun P).eNorm.pow_const _)
    measurable_bohrPoint_segment, h2]
  exact hC P

/-- **Theorem 24**: `μ_∞` is not an `L²`-Carleson measure. -/
theorem not_isLebesgueCarleson_segmentMeasure : ¬ IsLebesgueCarleson 2 segmentMeasure := by
  rintro ⟨C, hC⟩
  obtain ⟨ε, T, h⟩ := exists_segment_lt C
  classical
  set a : (Nat.Primes →₀ ℤ) → ℂ := fun κ ↦ (((absProd κ : ℝ) ^ (-(1 / 2 + ε)) : ℝ) : ℂ) with ha
  set c : (Nat.Primes →₀ ℤ) →₀ ℂ := ∑ κ ∈ T, Finsupp.single κ (a κ) with hc
  have hcapp : ∀ κ, c κ = if κ ∈ T then a κ else 0 := fun κ ↦ by
    rw [hc, Finsupp.finsetSum_apply]
    simp only [Finsupp.single_apply, Finset.sum_ite_eq']
  have hsupp : c.support ⊆ T := fun κ hκ ↦ by
    by_contra hn
    rw [Finsupp.mem_support_iff, hcapp, ite_eq_right hn] at hκ
    exact hκ rfl
  have h1 : ∫⁻ z, ‖trigFun c z‖ₑ ^ (2 : ℝ) ∂polyMeasure Nat.Primes 1 =
      ∑ κ ∈ T, ENNReal.ofReal ((absProd κ : ℝ) ^ (-(1 + 2 * ε))) := by
    rw [← polyNorm_two_sq_eq (measurable_trigFun _), polyNorm_trigFun_sq,
      Finset.sum_subset hsupp fun κ _ hκ ↦ by
        rw [Finsupp.notMem_support_iff.1 hκ, eNorm_zero, zero_pow two_ne_zero]]
    refine Finset.sum_congr rfl fun κ hκ ↦ ?_
    rw [hcapp, ite_eq_left hκ, ← ofReal_norm, ha]
    dsimp only
    rw [Complex.norm_of_nonneg (by positivity), ← ENNReal.ofReal_pow (by positivity),
      ← Real.rpow_mul_natCast (absProd_pos κ).le]
    congr 2
    push_cast
    ring
  have h2 : ∀ σ : ℝ, ‖trigFun c (bohrPoint (1 / 2 + (σ : ℂ)))‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((∑ κ ∈ T, (absProd κ : ℝ) ^ (-(1 + ε + σ))) ^ 2) := by
    intro σ
    have hmono : ∀ κ : Nat.Primes →₀ ℤ, trigMono κ (bohrPoint (1 / 2 + (σ : ℂ))) =
        (((absProd κ : ℝ) ^ (-(1 / 2 + σ)) : ℝ) : ℂ) := by
      intro κ
      have he : (1 / 2 + (σ : ℂ)) = ((1 / 2 + σ : ℝ) : ℂ) := by push_cast; rfl
      have hsub : (κ.mapRange Int.natAbs Int.natAbs_zero).support = κ.support := by
        ext p
        simp
      rw [absProd, ← prod_rpow_eq, hsub, Complex.ofReal_prod, trigMono, Finsupp.prod]
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [he, bohrPoint_ofReal, Finsupp.mapRange_apply, Complex.ofReal_pow]
      unfold trigPow
      split_ifs with h
      · rw [show (κ p).toNat = (κ p).natAbs by omega]
      · rw [Complex.conj_ofReal, show (-κ p).toNat = (κ p).natAbs by omega]
    have hval : trigFun c (bohrPoint (1 / 2 + (σ : ℂ))) =
        ((∑ κ ∈ T, (absProd κ : ℝ) ^ (-(1 + ε + σ)) : ℝ) : ℂ) := by
      rw [hc, trigFun_sum, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun κ _ ↦ ?_
      rw [trigFun_single, hmono, ha]
      dsimp only
      rw [← Complex.ofReal_mul, ← Real.rpow_add (absProd_pos κ)]
      congr 2
      ring
    have h0 : 0 ≤ ∑ κ ∈ T, (absProd κ : ℝ) ^ (-(1 + ε + σ)) :=
      Finset.sum_nonneg fun _ _ ↦ by positivity
    rw [hval, ENNReal.rpow_two, ← ofReal_norm, Complex.norm_of_nonneg h0,
      ENNReal.ofReal_pow h0]
  have h3 := hC c
  rw [segmentMeasure, lintegral_map ((measurable_trigFun c).eNorm.pow_const _)
    measurable_bohrPoint_segment, h1] at h3
  simp only [h2] at h3
  exact h.not_ge h3

end ContractiveBergman
