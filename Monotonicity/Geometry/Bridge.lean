/-
Copyright (c) 2026 Joaquim Ortega-Cerdà. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joaquim Ortega-Cerdà
-/
module

public import Monotonicity.Geometry.Hausdorff
public import TauCeti.Geometry.Manifold.Riemannian.Laplacian
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Support
public import TauCeti.Geometry.Manifold.Riemannian.VolumeDensity.Volume

/-!
# The definitions of the statements and those of Tau Ceti

The volume and the Laplacian of `Monotonicity.Defs`, defined with notions of Mathlib only, are the
Riemannian volume and the Laplace–Beltrami operator of Tau Ceti. A Riemannian structure is
determined by its inner products, so the statements about the sphere and the hyperbolic plane can be
made for every structure with the given inner product.
-/

@[expose] public section

open MeasureTheory Module Set Filter Bundle TauCeti TauCeti.Manifold
open scoped ContDiff ENNReal Topology Manifold

namespace Monotonicity

attribute [local instance] IsContMDiffRiemannianBundle.toIsContinuousRiemannianBundleTangentOfInfty

section Laplacian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]

/-- The gradient of the statements is the gradient of Tau Ceti. -/
theorem riemannianGradient_eq_mgradient [IsManifold I 1 M] (u : M → ℝ) :
    riemannianGradient I u = mgradient I u := by
  funext x
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [inner_mgradient]
  let : FiniteDimensional ℝ (TangentSpace I x) :=
    VectorBundle.finiteDimensional ℝ E (TangentSpace I) x
  let := FiniteDimensional.completeSpace ℝ (TangentSpace I x)
  exact InnerProductSpace.toDual_symm_apply

/-- The Laplacian of the statements is the Laplace–Beltrami operator of Tau Ceti. -/
theorem laplacian_eq_laplaceBeltrami [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] (u : M → ℝ) (x : M) :
    laplacian I u x = laplaceBeltrami I u x := by
  rw [laplaceBeltrami_def, divergence_def, laplacian, riemannianGradient_eq_mgradient]

/-- The bound `Δu ≥ -c` of an admissible function, for the Laplace–Beltrami operator of Tau Ceti. -/
theorem IsSuperlevelAdmissible.le_laplaceBeltrami [IsManifold I 2 M]
    [IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x)] {u : M → ℝ} {U : Set M}
    {τ : EReal} {c : ℝ} (hu : IsSuperlevelAdmissible I u U τ c) :
    ∀ x ∈ U, τ < u x → -c ≤ laplaceBeltrami I u x := fun x hx h ↦
  laplacian_eq_laplaceBeltrami (I := I) u x ▸ hu.le_laplacian x hx h

end Laplacian

section Volume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [T3Space M] [SecondCountableTopology M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]
  [MeasurableSpace M] [BorelSpace M]

/-- The volume of the statements is the Riemannian volume of Tau Ceti. -/
theorem volumeMeasure_eq_riemannianVolume : volumeMeasure I M = riemannianVolume I M :=
  (riemannianVolume_eq_euclideanHausdorffMeasure I M).symm

/-- The distribution function in terms of the Riemannian volume of Tau Ceti. -/
theorem superlevelVolume_eq (u : M → ℝ) (U : Set M) (t : ℝ) :
    superlevelVolume I u U t = (riemannianVolume I M {x ∈ U | t ≤ u x}).toReal := by
  rw [superlevelVolume, volumeMeasure_eq_riemannianVolume]

/-- The volume is finite on compact sets. -/
instance : IsLocallyFiniteMeasure (volumeMeasure I M) :=
  volumeMeasure_eq_riemannianVolume I M ▸ inferInstance

/-- Nonempty open sets have positive volume. -/
instance : (volumeMeasure I M).IsOpenPosMeasure :=
  volumeMeasure_eq_riemannianVolume I M ▸ inferInstance

end Volume

/-- A Riemannian structure on a vector bundle is determined by its inner products. -/
theorem riemannianBundle_ext {B : Type*} {V : B → Type*} [∀ b, TopologicalSpace (V b)]
    [∀ b, AddCommGroup (V b)] [∀ b, Module ℝ (V b)] (g g' : RiemannianBundle V)
    (h : ∀ b (v w : V b), g.g.inner b v w = g'.g.inner b v w) : g = g' := by
  obtain ⟨⟨i, _, _, _⟩⟩ := g
  obtain ⟨⟨i', _, _, _⟩⟩ := g'
  obtain rfl : i = i' := by
    funext b
    ext v w
    exact h b v w
  rfl

end Monotonicity
