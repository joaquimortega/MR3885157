/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib

/-!
# Contractive inequalities for Bergman spaces and multiplicative Hankel forms: definitions

F. Bayart, O. F. Brevig, A. Haimi, J. Ortega-Cerdà, K.-M. Perfekt, *Contractive inequalities for
Bergman spaces and multiplicative Hankel forms*, Trans. Amer. Math. Soc. 371 (2019), 681–707.

Norms have values in `[0, ∞]`. The polydisc is `ι → ℂ` with a product measure: `ι = Fin d` for
`𝔻^d` and `ι = ℕ` for `𝔻^∞`. For Dirichlet series the variables are indexed by the primes,
`ι = Nat.Primes`, so that `z_p = p^{-s}`. The measure `m_1` lives on the circle, thus the case
`α = 1` of every definition is the one of Hardy spaces.
-/

@[expose] public noncomputable section

open MeasureTheory Metric Set Filter
open scoped ENNReal NNReal ComplexConjugate Topology

namespace ContractiveBergman

/-! ### Bergman spaces of the disc -/

/-- The normalized Lebesgue measure `m₁` of the unit circle, as a measure on `ℂ`. -/
def circleMeasure : Measure ℂ :=
  (AddCircle.haarAddCircle (T := 1)).map fun θ : UnitAddCircle ↦ (AddCircle.toCircle θ : ℂ)

/-- The measure `dm_α(w) = (α - 1) (1 - |w|²)^(α - 2) dm(w)` on the unit disc, where `m` is the
Lebesgue measure with `m(𝔻) = 1`. -/
def discMeasure (α : ℝ) : Measure ℂ :=
  (volume.restrict (ball 0 1)).withDensity
    fun w ↦ ENNReal.ofReal ((α - 1) / Real.pi * (1 - ‖w‖ ^ 2) ^ (α - 2))

/-- The measure `m_α` for `α ≥ 1`: on the circle for `α = 1`, on the disc for `α > 1`. (Numbers
`α < 1` are not used; they give `m₁`.) -/
def bergmanMeasure (α : ℝ) : Measure ℂ :=
  if α ≤ 1 then circleMeasure else discMeasure α

/-- The norm of `A^p_α(𝔻)`, `α ≥ 1`, `0 < p < ∞`, as the supremum of the norms of the dilations
`w ↦ f(rw)`. For `α = 1` it is the norm of `H^p(𝔻)`; for `α > 1` it is the norm of `f` in
`L^p(m_α)`, see `bergmanNorm_eq_eLpNorm`. -/
def bergmanNorm (α p : ℝ) (f : ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ r ∈ Ioo (0 : ℝ) 1, eLpNorm (fun w ↦ f (r * w)) (ENNReal.ofReal p) (bergmanMeasure α)

/-- The Bergman space `A^p_α(𝔻)`, `α ≥ 1`; for `α = 1` it is the Hardy space `H^p(𝔻)`. -/
structure MemBergman (α p : ℝ) (f : ℂ → ℂ) : Prop where
  /-- `f` is analytic in the disc. -/
  differentiableOn : DifferentiableOn ℂ f (ball 0 1)
  /-- `f` has finite norm. -/
  norm_lt_top : bergmanNorm α p f < ∞

/-- The coefficient `c_α(j) = binom(j + α - 1, j)` of `(1 - w)^{-α}`, see (3). -/
def binomCoeff (α : ℝ) (j : ℕ) : ℝ := ∏ i ∈ Finset.range j, (α + i) / (i + 1)

/-- The number `α₀ = (1 + √17) / 4` of Theorem 1. -/
def alphaZero : ℝ := (1 + √17) / 4

/-! ### Hyperbolic geometry of the disc -/

/-- The Möbius invariant measure `dμ(w) = dm(w) / (1 - |w|²)²`. -/
def moebiusMeasure : Measure ℂ :=
  (volume.restrict (ball 0 1)).withDensity
    fun w ↦ ENNReal.ofReal (Real.pi * (1 - ‖w‖ ^ 2) ^ 2)⁻¹

/-- The length `|∇_H u(w)| = (1 - |w|²)/2 · |∇u(w)|` of the hyperbolic gradient. -/
def hypGradNorm (u : ℂ → ℝ) (w : ℂ) : ℝ := (1 - ‖w‖ ^ 2) / 2 * ‖fderiv ℝ u w‖

/-! ### The sphere -/

/-- The normalized surface measure `σ_n` of the unit sphere `𝕊^n` of `ℝ^(n+1)`. -/
def sphereMeasure (n : ℕ) : Measure (sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1) :=
  ((volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere univ)⁻¹ •
    (volume : Measure (EuclideanSpace ℝ (Fin (n + 1)))).toSphere

/-! ### Bergman spaces of the polydisc -/

section Polydisc

variable {ι : Type*}

/-- The product measure `𝐦_α = m_α × m_α × ⋯`. -/
def polyMeasure (ι : Type*) (α : ℝ) : Measure (ι → ℂ) :=
  Measure.infinitePi fun _ : ι ↦ bergmanMeasure α

/-- The function `z ↦ P(z)` of an analytic polynomial `P`. -/
def polyFun (P : MvPolynomial ι ℂ) (z : ι → ℂ) : ℂ := MvPolynomial.eval z P

/-- The norm of a function in `L^p(𝐦_α)`; on polynomials it is the norm of `A^p_α(𝔻^ι)`. -/
def polyNorm (α p : ℝ) (F : (ι → ℂ) → ℂ) : ℝ≥0∞ :=
  eLpNorm F (ENNReal.ofReal p) (polyMeasure ι α)

/-- `F` belongs to `A^p_α(𝔻^ι)`, the closure of the polynomials in `L^p(𝐦_α)`, and the
coefficients of its power series are `a_κ`: `F` is the limit in `L^p(𝐦_α)` of polynomials whose
coefficients converge to `a_κ`. Every `F` in the closure has exactly one such family, see
`exists_isPowerSeries` and `IsPowerSeries.unique`. -/
def IsPowerSeries (α p : ℝ) (F : (ι → ℂ) → ℂ) (a : (ι →₀ ℕ) → ℂ) : Prop :=
  ∃ P : ℕ → MvPolynomial ι ℂ, Tendsto (fun k ↦ polyNorm α p (F - polyFun (P k))) atTop (𝓝 0) ∧
    ∀ κ, Tendsto (fun k ↦ (P k).coeff κ) atTop (𝓝 (a κ))

/-- `F` belongs to `A^p_α(𝔻^ι)`. -/
def MemBergmanPoly (α p : ℝ) (F : (ι → ℂ) → ℂ) : Prop :=
  ∀ ε > (0 : ℝ≥0∞), ∃ P : MvPolynomial ι ℂ, polyNorm α p (F - polyFun P) < ε

/-- The coefficient `c_α(κ) = ∏ c_α(κ_j)` of (17). -/
def multiCoeff (α : ℝ) (κ : ι →₀ ℕ) : ℝ := κ.prod fun _ k ↦ binomCoeff α k

/-- The monomial `z^κ`. -/
def monomialFun (κ : ι →₀ ℕ) (z : ι → ℂ) : ℂ := κ.prod fun i k ↦ z i ^ k

/-- The dilation `P_𝐫 f(z) = f(r₁ z₁, r₂ z₂, …)`. -/
def dilate (r : ι → ℝ) (F : (ι → ℂ) → ℂ) (z : ι → ℂ) : ℂ := F fun i ↦ r i * z i

end Polydisc

/-! ### Dirichlet series -/

/-- The integer `∏ p^{κ_p}` with exponents `κ`; the inverse of `n ↦ κ(n)`. -/
def primeProd (κ : Nat.Primes →₀ ℕ) : ℕ := κ.prod fun p k ↦ (p : ℕ) ^ k

/-- The general divisor function `d_α(n)`: the multiplicative function with
`d_α(p^k) = c_α(k)`; see (19). -/
def divisorFun (α : ℝ) (n : ℕ) : ℝ := n.factorization.prod fun _ k ↦ binomCoeff α k

/-- The Dirichlet series `∑_{n ≥ 1} a_n n^{-s}` is in `𝒜^p` and `F` is its Bohr lift
`∑ a_n z^{κ(n)}`. The norm of the series in `𝒜^p` is `polyNorm 2 p F`. The value `a 0` plays no
role. -/
def IsBohrLift (p : ℝ) (a : ℕ → ℂ) (F : (Nat.Primes → ℂ) → ℂ) : Prop :=
  IsPowerSeries 2 p F fun κ ↦ a (primeProd κ)

/-- The point `(p^{-s})_p` of the inverse Bohr lift. -/
def bohrPoint (s : ℂ) (p : Nat.Primes) : ℂ := (p : ℂ) ^ (-s)

/-- The measure of the conformally invariant Bergman space `A^p_{α,i}(ℂ_{1/2})`. -/
def halfPlaneMeasure (α : ℝ) : Measure ℂ :=
  (volume.restrict {s | 1 / 2 < s.re}).withDensity fun s ↦ ENNReal.ofReal
    ((α - 1) / Real.pi * (s.re - 1 / 2) ^ (α - 2) * (4 ^ (α - 1) / ‖s + 1 / 2‖ ^ (2 * α)))

/-- The conformal map `𝒯(z) = 1/2 + (1 - z)/(1 + z)` of the disc onto `ℂ_{1/2}`. -/
def cayley (z : ℂ) : ℂ := 1 / 2 + (1 - z) / (1 + z)

/-! ### Hankel forms

A form with symbol `φ = ∑ conj(ρ_κ) z^κ`. For `α = 2` these are the forms (2) on `A²(𝔻^ι)`, for
`α = 1` the forms (1) on `H²(𝔻^ι)`, because `c_2(κ(n)) = d(n)` and `c_1 = 1`. -/

section Hankel

variable {ι : Type*}

/-- The functional `P ↦ ⟨P, φ⟩ = ∑ P_κ ρ_κ / c_α(κ)` of `A²_α(𝔻^ι)` on the polynomials. The
Hankel form of `φ` is `H_φ(f g) = ⟨f g, φ⟩`. -/
def symbolPairing (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) (P : MvPolynomial ι ℂ) : ℂ :=
  ∑ κ ∈ P.support, P.coeff κ * ρ κ / multiCoeff α κ

/-- The norm of a function `B(f, g)` of two polynomials for the norm of `A²_α(𝔻^ι)`: the supremum
of `|B(f, g)|` for `f`, `g` in the unit ball. -/
def formNorm (α : ℝ) (B : MvPolynomial ι ℂ → MvPolynomial ι ℂ → ℂ) : ℝ≥0∞ :=
  ⨆ (f : MvPolynomial ι ℂ) (g : MvPolynomial ι ℂ)
    (_ : polyNorm α 2 (polyFun f) ≤ 1) (_ : polyNorm α 2 (polyFun g) ≤ 1), ‖B f g‖ₑ

/-- The norm `‖H_φ‖` of the Hankel form of `φ` on `A²_α(𝔻^ι) × A²_α(𝔻^ι)`. -/
def hankelNorm (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) : ℝ≥0∞ :=
  formNorm α fun f g ↦ symbolPairing α ρ (f * g)

/-- The norm of the functional `f ↦ ⟨f, φ⟩` of `A²(𝔻^ι)` for the norm of `A^p(𝔻^ι)`. The symbol `φ`
defines a bounded functional on `A^p(𝔻^ι)` when it is finite. -/
def functionalNorm (p : ℝ) (ρ : (ι →₀ ℕ) → ℂ) : ℝ≥0∞ :=
  ⨆ (P : MvPolynomial ι ℂ) (_ : polyNorm 2 p (polyFun P) ≤ 1), ‖symbolPairing 2 ρ P‖ₑ

/-- The square `∑ |H_φ(e_κ e_λ)|²` of the Hilbert–Schmidt norm, for the orthonormal basis
`e_κ = √(c_α(κ)) z^κ` of `A²_α(𝔻^ι)`. The equality with `schattenPow 2`, recalled in the
paper, is not proved here. -/
def hilbertSchmidtSq (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) : ℝ≥0∞ :=
  ∑' (κ : ι →₀ ℕ) (l : ι →₀ ℕ),
    ‖symbolPairing α ρ (MvPolynomial.monomial κ (√(multiCoeff α κ) : ℂ) *
      MvPolynomial.monomial l (√(multiCoeff α l) : ℂ))‖ₑ ^ 2

/-- The singular number `s_n(H_φ)`: the distance of the form to the bilinear forms of rank at most
`n`, where the rank of `K` is the codimension of its kernel. -/
def singularNumber (n : ℕ) (α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) : ℝ≥0∞ :=
  ⨅ (K : MvPolynomial ι ℂ →ₗ[ℂ] MvPolynomial ι ℂ →ₗ[ℂ] ℂ) (_ : LinearMap.rank K ≤ n),
    formNorm α fun f g ↦ symbolPairing α ρ (f * g) - K f g

/-- The power `‖H_φ‖_{S_p}^p = ∑ s_n(H_φ)^p` of the Schatten norm, `0 < p < ∞`. -/
def schattenPow (p α : ℝ) (ρ : (ι →₀ ℕ) → ℂ) : ℝ≥0∞ := ∑' n, singularNumber n α ρ ^ p

/-- The norm of the weak product `A²(𝔻^ι) ⊙ A²(𝔻^ι)`: the infimum of `∑ ‖g_k‖ ‖h_k‖` over the
representations `f = ∑ g_k h_k` with `g_k`, `h_k` in `A²(𝔻^ι)`; it is `∞` if there is none with
finite sum. The paper takes finite sums and then the closure; with countable sums the closure is
included in the definition. -/
def weakNorm (f : (ι → ℂ) → ℂ) : ℝ≥0∞ :=
  ⨅ (g : ℕ → (ι → ℂ) → ℂ) (h : ℕ → (ι → ℂ) → ℂ)
    (_ : ∀ k, MemBergmanPoly 2 2 (g k)) (_ : ∀ k, MemBergmanPoly 2 2 (h k))
    (_ : ∀ᵐ z ∂polyMeasure ι 2, HasSum (fun k ↦ g k z * h k z) (f z)),
    ∑' k, polyNorm 2 2 (g k) * polyNorm 2 2 (h k)

/-- The best constant `C_d` of Theorem 15 for `ι = Fin d`, and `C_∞` for `ι = ℕ`: the smallest `C`
in `[0, ∞]` with `‖f‖_{A² ⊙ A²} ≤ C ‖f‖_{A¹}` for all `f` in `A¹(𝔻^ι)`. -/
def weakFactConst (ι : Type*) : ℝ≥0∞ :=
  sInf {C | ∀ f : (ι → ℂ) → ℂ, MemBergmanPoly 2 1 f → weakNorm f ≤ C * polyNorm 2 1 f}

/-- The coefficients `ρ_n = d(n) / (√n (log n)²)`, `n ≥ 2`, of the symbol of the Hilbert type form
of Theorem 13; the value for `n = 1` is `0`. -/
def hilbertSymbol (κ : Nat.Primes →₀ ℕ) : ℂ :=
  ((primeProd κ).divisors.card / (√(primeProd κ) * Real.log (primeProd κ) ^ 2) : ℝ)

/-- The diagonal operator `D f(w) = f(w, w)` in every pair of variables: the variables of `f` are
indexed by `ι × Fin 2` and `z_{(i, 0)}`, `z_{(i, 1)}` are replaced by `w_i`. For `ι` with one
element it is the operator `D` of Lemma 18. -/
def diagonal : MvPolynomial (ι × Fin 2) ℂ →ₐ[ℂ] MvPolynomial ι ℂ := MvPolynomial.rename Prod.fst

/-- The coefficients of the extension `ℰ f` of `f = ∑ a_κ z^κ`: the coefficient of `ξ^l` is
`a_κ / c_2(κ)` for `κ_i = l_{(i,0)} + l_{(i,1)}`. -/
def extendCoeff (a : (ι →₀ ℕ) → ℂ) (l : ι × Fin 2 →₀ ℕ) : ℂ :=
  a (l.mapDomain Prod.fst) / multiCoeff 2 (l.mapDomain Prod.fst)

end Hankel

/-! ### Carleson measures -/

section Carleson

variable {ι : Type*}

/-- `μ` is an `H^p`-Carleson measure on the polydisc. In the paper `μ` is a finite measure on
`𝔻^ι`; this is true for the two measures below (`ae_norm_lt_one_diagonalMeasure`,
`ae_norm_lt_one_segmentMeasure`). -/
def IsHardyCarleson (p : ℝ) (μ : Measure (ι → ℂ)) : Prop :=
  ∃ C : ℝ≥0, ∀ P : MvPolynomial ι ℂ,
    ∫⁻ z, ‖polyFun P z‖ₑ ^ p ∂μ ≤ C * ∫⁻ z, ‖polyFun P z‖ₑ ^ p ∂polyMeasure ι 1

/-- The Poisson extension of the trigonometric polynomial `∑ c_κ z^κ`, `κ ∈ ℤ^ι`: `z_j^k` is
replaced by `conj(z_j)^{|k|}` for `k < 0`. On the torus it is the trigonometric polynomial; that
it is given by the Poisson kernel is `trigFun_eq_integral`. -/
def trigFun (c : (ι →₀ ℤ) →₀ ℂ) (z : ι → ℂ) : ℂ :=
  c.sum fun κ a ↦ a * κ.prod fun i k ↦ if 0 ≤ k then z i ^ k.toNat else conj (z i) ^ (-k).toNat

/-- `μ` is an `L^p`-Carleson measure on the polydisc. -/
def IsLebesgueCarleson (p : ℝ) (μ : Measure (ι → ℂ)) : Prop :=
  ∃ C : ℝ≥0, ∀ c : (ι →₀ ℤ) →₀ ℂ,
    ∫⁻ z, ‖trigFun c z‖ₑ ^ p ∂μ ≤ C * ∫⁻ z, ‖trigFun c z‖ₑ ^ p ∂polyMeasure ι 1

/-- The measure `μ_∞` of Theorem 22: `∫ f dμ_∞ = ∫ f(z₁, z₁, z₃, z₃, …) d𝐦(z)`. The variables are
numbered from `0`. -/
def diagonalMeasure : Measure (ℕ → ℂ) :=
  (polyMeasure ℕ 2).map fun z j ↦ z (2 * (j / 2))

/-- The measure `μ_∞` of Theorem 24: `∫ f dμ_∞ = ∫₀¹ (ℬ⁻¹f)(1/2 + σ) dσ`. -/
def segmentMeasure : Measure (Nat.Primes → ℂ) :=
  (volume.restrict (Icc (0 : ℝ) 1)).map fun σ : ℝ ↦ bohrPoint (1 / 2 + (σ : ℂ))

end Carleson

end ContractiveBergman
