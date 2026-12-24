# rv1: Defs, OneVar (M01), Inclusion (M02), Carlen (M03), Sphere + SphereRemark (M04)

State reviewed: commit 5451ea7 (2026-12-24). At 07:49 the working tree had one later change in my files, the docstring of `hilbertSchmidtSq` in `Defs.lean` (read, correct); no statement and no line of M01-M04 had changed.
Sources: PDF pp. 681-691 read as images (all), pp. 692-705 for the later definitions.

## Verdicts
| Module | Statements | Written proof |
|---|---|---|
| Defs | accept (minor 1-4) | - |
| OneVar / M01 | accept (minor 5-7) | correct and complete |
| Inclusion / M02 | accept | correct and complete (minor 6) |
| Carlen / M03 | accept | correct and complete (minor 8) |
| Sphere / M04 | accept | correct and complete (minor 9, 10) |
| SphereRemark / M04 | accept | correct and complete |
| Monotonicity (black box) | says what M01/M02 claim | not reviewed (no `sorry`; standard axioms only) |

**Blockers: none. Majors: none.** All findings are minor; the statements of these files can be frozen.

## What was checked

**Elaboration.** `scratch/rv1_check.lean` prints the statements with numeric types and coercions. All the dangerous expressions are real divisions: `(m+2)/2`, `(n+1)/2`, `2/(1+n/2)`, `binomCoeff (n+2)`, `1/2` in `cayley`, `halfPlaneMeasure`, `segmentMeasure`; the exponents of (6), (5), `hilbertSymbol` are as intended.
Proved in Lean (`scratch/rv1_proposed.lean`): `bergmanMeasure ((0+2)/2) = circleMeasure` (Lemma 7 for `m = 0`), `hilbertSymbol 0 = 0`, `Monotonicity.discMeasure = moebiusMeasure` by `rfl`.

**Junk values.**
* `eLpNorm` is `∞` for functions which are not a.e. strongly measurable. In `bergmanNorm` only `f(r·)`, `r < 1`, occurs, continuous on the closed disc, so this never happens for `f` analytic in the disc, whatever `f` is outside. In `bergmanNorm_eq_eLpNorm` the measure is restricted to the open disc; in `bergmanNorm_eq_of_continuousOn` and (e) `f` is continuous on the closed disc, which carries the measure.
* `α = 1`: `bergmanMeasure` switches at `α ≤ 1`, right in every statement with `1 ≤ α`. `r = 0` in Theorem 6: `f(0·)` is constant and `0 ≤ √(p/q)`: consistent.
* `bergmanNorm = ∞`: the inequalities are trivial. In `bergmanNorm_add_one_eq_iff` the hypothesis `MemBergman` is needed (otherwise `∞ = ∞` may occur), and `f = 0` is covered by `C = 0`. In (6), `∞·0` does not occur: the factor `(1-|w|²)^{-α/p}` is positive.
* Base of `cpow`: `Re(1 - ξ̄w) > 0`, `Re(1-w) > 0`. Base of `rpow`: `1-|w|² > 0` in the disc.
* `binomCoeff_natCast` at `k = 0`: `1` for `j = 0`, `0` for `j ≥ 1`: correct. `sum_antidiagonal_binomCoeff` holds for all real `α, β`.
* Lemma 4: `fderiv` is junk only at the zeros of `f` (a null set), and `f = 0` gives `0 = 0`. `2β-2 > -1` and `|f|^{2p-2}|f'|² ~ ρ^{2kp-2}` give the integrability claims. The operator norm of `fderiv ℝ u w` is `|∇u|`.

**Vendored theorems.** `Monotonicity.discMeasure = dA/(π(1-|z|²)²)`, `discDensity α p f = |f|^p(1-|z|²)^α`, `IsDiscNormalized: (α-1)∫|f|^p(1-|z|²)^α dμ = 1`. Since `(α-1)/π·(1-t)^{α-2} = (α-1)(1-t)^α·(π(1-t)²)^{-1}`, this is exactly `‖f‖_{α,p} = 1`.
`theorem4_3`: hypotheses `ConvexOn`, `ContinuousOn` on `[0,1]`, `G 0 = 0`: satisfied by `x^s`, `s ≥ 1`. `extIntegral` is `∫⁺-∫⁻` in `EReal`; for `G ≥ 0` it is the lower integral, `∞` allowed, never `⊥`. The equality part needs `¬IsLinearOn G 1`: true exactly for `s > 1`. `discDensity_le_one` is (6) for norm `1`; `isDiscNormalized_discState` as claimed.
`discState` depends only on `α/p`, so `discState α p ξ = discState β (pβ/α) ξ`. The folder is identical to the one of MR4929479 (`diff -r`: only files missing, and the README). `#print axioms` of the three theorems: propext, Classical.choice, Quot.sound.

**Proofs verified by hand.**
* M01: the law of `√(1-x^{1/(α-1)})ζ`; `∫|w|^{2j}dm_α = 1/c_α(j)`; monotone in `α`; continuity at `α = 1⁺` (`x^{1/(α-1)} → 0`); (6) at `α = 1` by the limit; sharpness with the Poisson kernel.
* M02: `G(discDensity α p f) = discDensity β (ps) f`; `∫(1-|z|²)^β dμ = 1/(β-1)`; both directions of the equality; the Question: `β' = αq/p ≤ β`, and at `α = 1` the key lemma with `(γ,p) → (γq/p,q)`, `γ ↓ 1`, with continuity at `q/p ≥ 1` and at `1`.
* M03: `Δ(v²) = 4|∇v|²+2v²Δlog v`; `Δlog u_ε = 2pε|f'|²/F_ε² - 4β/(1-|w|²)²`; flux `O((1-R)^{2β-1}) → 0`; (E). `ε → 0`: `F_ε^{(p-1)/2}|f'|` is bounded for `p ≥ 1` and `≤ |f|^{p-1}|f'|` for `p < 1` (as `F_ε ≥ |f|²`); the latter, times `(1-|w|²)^β`, is in `L²` by Fatou and (E). There is no circularity: Fatou needs only the bound from (E). The error term is `(ε/F_ε)·(majorant)²`. Constant `¼·2β = β/2`; also checked exactly for `f = 1`.
* Lemma 7: `|w|²+s² = s²/(1-|u|²)`, `dA(w) = s²(1-|u|²)^{-2}dA(u)`, total exponent `1+m/2-2 = N/2-2 = α-2`. ✓.
* Entropy: `Δ(u log u) = |∇u|²/u`; `Δ(|∇u|²/u) = (2/u)∑(∂_{ij}u-∂_iu∂_ju/u)²` (also with sympy); `φ'(ρ) = ρ∫₀¹t^{N-1}M[w](ρt)dt`, so `φ'/ρ` and `(φ(ρ)-φ(0))/ρ² = ∫₀¹t·φ'(ρt)/(ρt)dt` are nondecreasing; continuity at `ρ = 1`.
* Duality: `(1/q)log Z = ∫h_rG - (1/q)Ent G ≤ ∫hg - (1/q)Ent G ≤ (1/p)log∫e^{ph} + (r²/p-1/q)Ent G`. The symmetry `|rξ-η| = |rη-ξ|` ✓, `∫g = u_G(0) = 1` ✓, `Ent g ≤ r²Ent G` ✓ (`φ(0) = 0`), `Ent G ≥ 0` ✓. This replaces Beckner's theorem completely.
* Necessity: `Φ_q'(0) = (q/2)²/c_α(1) = q²/(4α)`, `(Φ_q^{1/q})' = q/(4α)`, so `qr² ≤ p` ✓. Remark: `c_{α+1}(k)/c_α(k) = (α+k)/α` and Bernoulli ✓.

**Numerical tests** (`scratch/rv1_*.py`; no counterexample).
* Inclusions: about 8000 random polynomials with random `α` in `[1, 11]` and `p` from `0.1` to `5`, by quadrature. The largest ratios `‖f‖_{β,q}/‖f‖_{α,p}` on the coarse grid were `1+2·10⁻⁵`, all for `p < 0.3`. In the second run (2110 cases, `p < 0.5`) every ratio above `1-10⁻⁴` was recomputed on a finer grid: the largest is `1+1.3·10⁻⁷`, which I attribute to the quadrature (`|f|^p` is not smooth at the zeros for small `p`). With power series of `f^{p/2}` (30-40 digits, no quadrature), more than 1000 cases with `α-1` down to `10⁻³`, including perturbations of the extremals `(1-ξ̄w)^{-2α/p}`: the ratio never exceeds `1`.
* Theorem 6 for `n = 1..7`, `dilation_two_iff`: ratio `≤ 1` up to rounding.
* Lemma 4 for five `(p, β, f)` with zeros inside, outside and near the circle, `p < 1` and `p ≥ 1`: quotient `1` up to quadrature error. Lemma 7: three moments for `n = 1,2,3,5` (Monte Carlo). `Ent(P_rG) ≤ r²Ent(G)` on `𝕊²`, zonal `G`: largest quotient `0.99999987` with 400 nodes (a coarser run gave `1+1.6·10⁻⁶`, with entropies near the rounding error).

**Definitions of the later sections against the paper.** (17), (19) (`divisorFun`), Bohr lift, `𝒯` and the norm of `A^p_{α,i}` (p. 692, constant recomputed from `|𝒯'|`), (2), (23), `H_φ`, orthonormal basis (p. 699), `s_n` and the rank as codimension of the kernel (p. 700), `ℰ` (p. 701), `𝒫`, Carleson (p. 702), (28), Theorem 24: all agree. Restricting the suprema in `formNorm`, `functionalNorm` to polynomials is right, by density.
If the form is unbounded, `singularNumber n` may be finite for `n ≥ 1` (algebraic `K` of finite rank are allowed); this is harmless, since `s_0 = ∞` and for a bounded form `K` is automatically bounded.

## Findings (all minor)

1. **`moebiusMeasure`** (Defs). Duplicate of `Monotonicity.discMeasure` (`rfl`). Fix: keep it, since `Defs` should be readable without the vendored folder, and add to `Inclusion` the lemma `theorem moebiusMeasure_eq : moebiusMeasure = Monotonicity.discMeasure := rfl`. Also: `ContractiveBergman.discMeasure` and `Monotonicity.discMeasure` are different; never `open Monotonicity`.
2. **`weakNorm`** (Defs). The paper (p. 696) takes the infimum over *finite* representations and then the closure; the definition uses countable representations. This is the standard norm, and the right one for functions which are not finite sums; but the change is not mentioned. Fix: add to the docstring "The paper takes finite sums and then the closure; with countable sums the closure is included in the definition."
3. **`IsHardyCarleson`, `IsLebesgueCarleson`** (Defs). The paper assumes that `μ` is finite and lives on `𝔻^ι`. Fix: add to the docstring "In the paper `μ` is a finite measure on `𝔻^ι`; this is true for the two measures below"; (The working tree already has the new `ae_norm_lt_one_diagonalMeasure`, `ae_norm_lt_one_segmentMeasure`.)
4. **`schattenPow`** (Defs). Meaningful only for `0 < p`. Fix: say it in the docstring.
5. **`OneVar.lean`** imports only `Defs`, but M01 (b) and (h) use `Monotonicity.discDensity_le_one` and `isDiscNormalized_discState`. Fix: `public import Monotonicity.Applications.SU11` in `OneVar.lean`.
6. **Missing interface lemmas.** Two facts are used in several modules and are not in the scaffold. Fix: add to `OneVar` (both elaborate, `scratch/rv1_proposed.lean`):
   ```lean
   theorem bergmanNorm_dilate_le (hα : 1 ≤ α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1))
       (hr : r ∈ Icc (0 : ℝ) 1) : bergmanNorm α p (fun w ↦ f (r * w)) ≤ bergmanNorm α p f
   theorem bergmanNorm_rpow_eq_lintegral (hα : 1 < α) (hp : 0 < p) (hf : DifferentiableOn ℂ f (ball 0 1)) :
       bergmanNorm α p f ^ p = ∫⁻ z, ENNReal.ofReal ((α - 1) * Monotonicity.discDensity α p f z)
         ∂Monotonicity.discMeasure
   ```
   The first is used in M01 (h), M02, M04 and M06.8 (i) (`0 < r`: from the definition; `r = 0`: (6) at `w = 0`). The second is the bridge to the vendored theorems, used in M01 (h) and M02 (key lemma and both directions of the equality).
7. **M01 (a).** The monotonicity is `lemma6_monotoneOn` in `../MR2312468/MarcinkiewiczZygmund/Hardy.lean` (for `circlePow`, on `Ico 0 R`); in `MR3240999/…/Norm.lean` there is no such lemma. Fix: name it in the blueprint.
8. **M03, step 3.** `setIntegral_ball_trace_fderiv` gives the trace of `D(∇v)`, and step 2 uses `Δ = 4∂∂̄` of the toolkit. Fix: add "the trace of `D(∇v)` is `Δv`, for `v` of class `C²`; the same lemma is needed in M04, prove it once". (Hypothesis of the theorem: `C¹` at the points of the *closed* ball of radius `R < 1`: satisfied.)
9. **M04, Poisson extension.** `TauCeti.ballPoissonKernel` is for the unnormalized `volume.toSphere`, with the constant `1/(N|B|)`, while `sphereMeasure` is normalized. Fix: add "`ballPoissonIntegral G x = ∫ (1-|x|²)/|x-η|^N G(η) dσ(η)`, as `σ = toSphere/(N|B|)` (`toSphere_apply_univ`)". Positivity: `G ≥ δ > 0` gives `u ≥ δ` by `ballPoissonIntegral_mono` and `integral_ballPoissonKernel`; `ballPoissonIntegral_nonneg` alone is not enough for `log u`.
10. **M04, names.** "`Measure.lintegral…toSphere`" does not exist with such a name; use `Measure.measurePreserving_homeomorphUnitSphereProd`. The comparison with the harmonic extension is `ContDiffOn.subharmonicOn_of_laplacian_nonneg` and `SubharmonicOn.le_of_le_sphere` in `TauCeti/Analysis/InnerProductSpace/Harmonic/Subharmonic.lean`. `w = |∇u|²/u` is `C²` because `u` is `C³` (analytic).

## NOTEBOOK
I checked items 1-7 and 13 (page 690) for pp. 681-691: all right (item 5: with `Δ_H v = F` the factor of `K` is `1`; with the printed equation it would be `1/4`; in no case `1/(2π)`).
Proposed addition:
* **Page 685, (9), proof of Lemma 4.** `u` is not of class `C²` at the zeros of `f` (for small `p` it is not even differentiable), and the integration by parts does not mention them. The boundary terms on small circles around a zero of order `k` are `O(ρ^{2kp})`, so (9) is right. In Lean, `|f|²` is replaced by `|f|²+ε`.
