/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Mathlib
public import TauCeti.Geometry.Manifold.Morse.Basic

/-!
# Definitions

The notions of the paper: the isoperimetric inequality (1.1) on a Riemannian manifold, the
distribution function `μ(t) = |{u ≥ t}|`, the differential equation (1.3), integrals with values in
`[-∞, ∞]`, and the measures and functions of the three classical geometries.

## Main definitions

* `Monotonicity.volumeMeasure`: the Riemannian volume, as the `n`-dimensional Hausdorff measure.
* `Monotonicity.riemannianGradient`, `Monotonicity.laplacian`: the gradient and the Laplace–Beltrami
  operator.
* `Monotonicity.hypersurfaceMeasure`: the `(n - 1)`-dimensional Hausdorff measure of the Riemannian
  distance, normalized as in Euclidean space.
* `Monotonicity.HasSmoothBoundary`: open sets with smooth boundary.
* `Monotonicity.IsoperimetricInequality`: the inequality (1.1), with the conditions on `H`.
* `Monotonicity.IsSuperlevelAdmissible`: the assumptions on `u`, on an open set and above a level.
* `Monotonicity.superlevelVolume`: the distribution function.
* `Monotonicity.IsODESolution`: the solutions of (1.3).
* `Monotonicity.extIntegral`: the integral of a real function, with values in `[-∞, ∞]`.

The volume and the Laplacian are defined with notions of Mathlib only, so that the statements can be
read without other libraries. `Monotonicity.Geometry.Bridge` proves that they are the Riemannian
volume and the Laplace–Beltrami operator of Tau Ceti, which are used in the proofs.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

/-! ### Riemannian manifolds -/

section Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M]

/-- **The Riemannian volume** of a manifold of dimension `n`: the `n`-dimensional Hausdorff measure
of the Riemannian distance, normalized as in Euclidean space. -/
noncomputable def volumeMeasure [IsManifold I 1 M] [T3Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] : Measure M :=
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  μHE[finrank ℝ E]

/-- The `(n - 1)`-dimensional Hausdorff measure on a Riemannian manifold of dimension `n`, for the
Riemannian distance. It is normalized as in Euclidean space: on a smooth hypersurface it is the
Riemannian area. For `n = 1` it is the counting measure, and for `n = 2` the length. It is used only
for `n ≥ 1`. -/
noncomputable def hypersurfaceMeasure [IsManifold I 1 M] [T3Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] : Measure M :=
  letI : EMetricSpace M := EMetricSpace.ofRiemannianMetric I M
  μHE[finrank ℝ E - 1]

variable {M}

/-- **The gradient** of `u` at `x`: the tangent vector `∇u` with `⟪∇u, v⟫ = du(v)` for all `v`. -/
noncomputable def riemannianGradient [IsManifold I 1 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    (u : M → ℝ) (x : M) : TangentSpace I x :=
  letI : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  letI := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  (InnerProductSpace.toDual ℝ (TangentSpace I x)).symm (mvfderiv I u x)

/-- **The Laplace–Beltrami operator** `Δu = div ∇u`: the trace of the Levi-Civita covariant
derivative of the gradient of `u`. It is `0` where `∇u` is not differentiable. -/
noncomputable def laplacian [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (u : M → ℝ) (x : M) : ℝ :=
  LinearMap.trace ℝ (TangentSpace I x)
    (CovariantDerivative.leviCivitaConnection I M (riemannianGradient I u) x).toLinearMap

/-- The open set `A` has smooth boundary: near every point `p` of its boundary, `A` is the set where
`ρ < 0`, for a smooth function `ρ` with `ρ(p) = 0` and `dρ(p) ≠ 0`. -/
def HasSmoothBoundary (A : Set M) : Prop :=
  ∀ p ∈ frontier A, ∃ W : Set M, IsOpen W ∧ p ∈ W ∧ ∃ ρ : M → ℝ, ContMDiffOn I 𝓘(ℝ) ∞ ρ W ∧
    ρ p = 0 ∧ mfderiv I 𝓘(ℝ) ρ p ≠ 0 ∧ A ∩ W = {x ∈ W | ρ x < 0}

/-- The values `x` with `0 < x < V`, for a total volume `V ∈ [0, ∞]`. -/
def massInterval (V : ℝ≥0∞) : Set ℝ := {x | 0 < x ∧ ENNReal.ofReal x < V}

variable (M) in
/-- **The isoperimetric inequality (1.1).** The function `H` is positive and of class `C¹` on
`(0, |M|)`, it is `0` at `|M|` if `|M|` is finite, and `|∂A|² ≥ H(|A|)` for the open sets `A` with
compact closure and smooth boundary, `0 < |A| < |M|`. -/
structure IsoperimetricInequality [IsManifold I 1 M] [T3Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] (h : ℝ → ℝ) : Prop where
  contDiffOn : ContDiffOn ℝ 1 h (massInterval (volumeMeasure I M univ))
  pos : ∀ x ∈ massInterval (volumeMeasure I M univ), 0 < h x
  eq_zero : volumeMeasure I M univ ≠ ⊤ → h (volumeMeasure I M univ).toReal = 0
  le_sq : ∀ A : Set M, IsOpen A → IsCompact (closure A) → HasSmoothBoundary I A →
    (volumeMeasure I M A).toReal ∈ massInterval (volumeMeasure I M univ) →
    ENNReal.ofReal (h (volumeMeasure I M A).toReal) ≤ hypersurfaceMeasure I M (frontier A) ^ 2

/-- **The assumptions on `u`**, on an open set `U` and above a level `τ ∈ [-∞, ∞]`: `u` is of class
`C²` on `U`, the sets `{x ∈ U | u(x) ≥ t}` are compact for `t > τ`, and `Δu ≥ -c` where `u > τ`.
In Theorems 1.1, 1.2 and 1.3 of the paper `U = M` and `τ = -∞`. Remark 1.4 is the case
`U = {u > -∞}`, and Remark 2.1 the case of a finite `τ`. -/
structure IsSuperlevelAdmissible [IsManifold I 2 M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)]
    (u : M → ℝ) (U : Set M) (τ : EReal) (c : ℝ) : Prop where
  isOpen : IsOpen U
  contMDiffOn : ContMDiffOn I 𝓘(ℝ) 2 u U
  isCompact : ∀ t : ℝ, τ < t → IsCompact {x ∈ U | t ≤ u x}
  le_laplacian : ∀ x ∈ U, τ < u x → -c ≤ laplacian I u x

/-- `u` is a Morse function on `U`: its critical points in `U` are nondegenerate. The function is
only of class `C²`, as in the paper. -/
def IsMorseC2On (u : M → ℝ) (U : Set M) : Prop :=
  ∀ x ∈ U, mfderiv I 𝓘(ℝ) u x = 0 → IsManifoldNondegenerateCriticalPoint I u x

/-- **The distribution function** `μ(t) = |{x ∈ U | u(x) ≥ t}|`. -/
noncomputable def superlevelVolume [IsManifold I 1 M] [T3Space M]
    [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
    [IsContinuousRiemannianBundle E (fun x : M ↦ TangentSpace I x)]
    [MeasurableSpace M] [BorelSpace M] (u : M → ℝ) (U : Set M) (t : ℝ) : ℝ :=
  (volumeMeasure I M {x ∈ U | t ≤ u x}).toReal

end Manifold

/-- The standard metric of the plane is continuous. -/
theorem isContinuousRiemannianBundle_complex :
    IsContinuousRiemannianBundle ℂ (fun z : ℂ ↦ TangentSpace 𝓘(ℝ, ℂ) z) :=
  instIsContinuousRiemannianBundle (riemannianMetricVectorSpace ℂ).toContinuousRiemannianMetric

/-! ### The differential equation (1.3) -/

/-- `g` solves on `s` the differential equation (1.3), `g' = -h(g) / (c g)`. At the end points of an
interval the derivative is one-sided. -/
def IsODESolution (h : ℝ → ℝ) (c : ℝ) (g : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s, HasDerivWithinAt g (-(h (g t) / (c * g t))) s t

/-! ### Integrals with values in `[-∞, ∞]` -/

/-- The integral `∫ f⁺ - ∫ f⁻` of a real function, with values in `[-∞, ∞]`. In the theorems of this
project the first part is finite, see `SingleCrossing.extIntegral_ne_top` in
`Monotonicity/Crossing.lean`. (If both parts are infinite, the value is `-∞`.) -/
noncomputable def extIntegral {X : Type*} [MeasurableSpace X] (m : Measure X) (f : X → ℝ) :
    EReal :=
  ((∫⁻ x, ENNReal.ofReal (f x) ∂m : ℝ≥0∞) : EReal) -
    ((∫⁻ x, ENNReal.ofReal (-f x) ∂m : ℝ≥0∞) : EReal)

/-- `G` is linear on `[0, b]`. -/
def IsLinearOn (G : ℝ → ℝ) (b : ℝ) : Prop := ∃ a : ℝ, ∀ x ∈ Icc 0 b, G x = a * x

/-! ### The three geometries -/

/-- The spherical measure `dm = π⁻¹ (1 + |z|²)⁻² dx dy` on `ℂ`, of total mass `1`. -/
noncomputable def sphericalMeasure : Measure ℂ :=
  volume.withDensity fun z ↦ ENNReal.ofReal (Real.pi * (1 + ‖z‖ ^ 2) ^ 2)⁻¹

/-- The hyperbolic measure `dm = π⁻¹ (1 - |z|²)⁻² dx dy` on the unit disc `𝔻`. It is `0` outside
the disc. -/
noncomputable def discMeasure : Measure ℂ :=
  (volume.restrict (Metric.ball 0 1)).withDensity
    fun z ↦ ENNReal.ofReal (Real.pi * (1 - ‖z‖ ^ 2) ^ 2)⁻¹

/-- The function `|f(z)|ᵖ / (1 + |z|²)^(pj/2)`, for a polynomial `f` of degree at most `j`. -/
noncomputable def blochDensity (j : ℕ) (p : ℝ) (f : Polynomial ℂ) (z : ℂ) : ℝ :=
  (‖f.eval z‖ / (1 + ‖z‖ ^ 2) ^ ((j : ℝ) / 2)) ^ p

/-- The function `|f(z) e^(-α|z|²/2)|ᵖ`, for an entire function `f`. -/
noncomputable def glauberDensity (α p : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  (‖f z‖ * Real.exp (-α * ‖z‖ ^ 2 / 2)) ^ p

/-- The function `|f(z)|ᵖ (1 - |z|²)^α`, for a holomorphic function `f` in the disc. -/
noncomputable def discDensity (α p : ℝ) (f : ℂ → ℂ) (z : ℂ) : ℝ :=
  ‖f z‖ ^ p * (1 - ‖z‖ ^ 2) ^ α

/-- The coherent state `(βz + conj α)^j` of the space `𝒫ⱼ`. -/
noncomputable def blochState (j : ℕ) (α β : ℂ) : Polynomial ℂ :=
  (Polynomial.C β * Polynomial.X + Polynomial.C (starRingEnd ℂ α)) ^ j

/-- The coherent state `e^(α conj(a) z - α|a|²/2)` of the Bargmann–Fock space. -/
noncomputable def glauberState (α : ℝ) (a z : ℂ) : ℂ :=
  Complex.exp (α * starRingEnd ℂ a * z - α * ‖a‖ ^ 2 / 2)

/-- The coherent state `(1 - |a|²)^(α/p) / (1 - conj(a) z)^(2α/p)` of the Bergman space. The power
is the principal one: `Re (1 - conj(a) z) > 0` in the disc. -/
noncomputable def discState (α p : ℝ) (a z : ℂ) : ℂ :=
  ((1 - ‖a‖ ^ 2) ^ (α / p) : ℝ) / (1 - starRingEnd ℂ a * z) ^ ((2 * α / p : ℝ) : ℂ)

end Monotonicity
