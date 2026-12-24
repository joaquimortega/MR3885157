# M04: Lemma 7, Theorem 6 (`Sphere`, `SphereRemark`)
`N = m+2 = n+1`, `S = 𝕊^n ⊂ ℝ^N`, `σ` = `sphereMeasure n`, `π(x) = x₀+ix₁`.

## Lemma 7
Both measures are probabilities, so it is enough: for measurable `h : ℂ → [0,∞]`, `∫h∘π dσ = C∫h dm_{N/2}` with `C ∈ (0,∞)` independent of `h` (take `h = 1`).
Let `χ = 1_{(0,1)}`. Polar coordinates in `ℝ^N` (`Measure.measurePreserving_homeomorphUnitSphereProd`): `∫_{ℝ^N} h(π(x)/|x|)χ(|x|²)dx = c∫h∘π dσ`, `0 < c < ∞`.
* `m = 0`: `ℝ² = ℂ` and polar coordinates in `ℂ` give `∫h(w/|w|)χ(|w|²)dw = c'∫h dm₁`.
* `m ≥ 1`: `ℝ^N = ℂ × ℝ^m`, `x = (w,y)` (measure preserving `MeasurableEquiv` that splits the coordinates). For `y ≠ 0`, `s = |y|`, the map `w = su/√(1-|u|²)` of `𝔻` onto `ℂ` satisfies `w/√(|w|²+s²) = u`, `|w|²+s² = s²/(1-|u|²)` and has Jacobian `s²/(1-|u|²)²`
  (polar coordinates in `ℂ`, `t = |w|²`, `τ = |u|² = t/(t+s²)`, `dt = s²dτ/(1-τ)²`). So the integral is `∫_𝔻 h(u)(1-|u|²)^{-2}∫_{ℝ^m}|y|²χ(|y|²/(1-|u|²))dy du`, and by the dilation `y = √(1-|u|²)v` the inner one is `(1-|u|²)^{1+m/2}∫|v|²χ(|v|²)dv`. The exponent is `m/2-1 = N/2-2`. ∎

## Entropy inequality
Let `G : S → ℝ` be continuous and positive, `u` its Poisson extension (`exists_harmonicOnNhd_ball_continuousOn_closedBall_eq`, `ballPoissonIntegral`), `u > 0` (`G ≥ δ > 0` gives `u ≥ δ` by `ballPoissonIntegral_mono` and `integral_ballPoissonKernel`). `TauCeti.ballPoissonKernel` is for the unnormalized `volume.toSphere`, with the constant `1/(N|B|)`; as `σ = toSphere/(N|B|)` (`toSphere_apply_univ`), `ballPoissonIntegral G x = ∫(1-|x|²)/|x-η|^N G(η)dσ(η)`. `M[v](ρ) = ∫_S v(ρξ)dσ(ξ)`, `φ = M[u log u]`, `E(G) = ∫G log G dσ - (∫G)log(∫G)`.
**Claim**: `φ(ρ) - φ(0) ≤ ρ²(φ(1)-φ(0)) = ρ²E(G)`, `0 ≤ ρ ≤ 1`; `φ(0) = (∫G)log ∫G` since `u(0) = ∫G`.
1. For `v ∈ C²(B)`: `M[v]` is `C¹` on `[0,1)` and `ρ^{N-1}M[v]'(ρ) = c∫_{B_ρ}Δv = ∫₀^ρ s^{N-1}M[Δv](s)ds` (`setIntegral_ball_trace_fderiv` with `V = ∇v`; derivative under the integral; polar coordinates).
2. `Δ(u log u) = |∇u|²/u =: w` (`u` harmonic). `Δw = (2/u)∑_{ij}(∂_{ij}u - ∂_iu∂_ju/u)² ≥ 0`. (Expand: `Δ|∇u|² = 2|D²u|²`, `Δ(1/u) = 2|∇u|²/u³`, `2∇|∇u|²·∇(1/u) = -4D²u(∇u,∇u)/u²`.) By 1 for `v = w`, `M[w]` is nondecreasing. (`u` is analytic: `Analytic.lean`.)
3. By 1 with `v = u log u`: `φ'(ρ)/ρ = ∫₀¹t^{N-1}M[w](ρt)dt` is nondecreasing in `ρ`, so is `(φ(ρ)-φ(0))/ρ² = ∫₀¹ t·φ'(ρt)/(ρt) dt`. Continuity of `φ` at `ρ = 1` (`u` is uniformly continuous and `≥ δ > 0` on the closed ball). ∎

## Subharmonic functions
**Claim**: for `q ≥ p > 0`, `r ∈ [0,1]`, `r² ≤ p/q`, and `h` continuous on the closed ball of `ℝ^N`, `C²` with `Δh ≥ 0` in the open ball: `(1/q)log∫e^{qh(rξ)}dσ ≤ (1/p)log∫e^{ph(ξ)}dσ`.
`r = 1` forces `p = q`: trivial. `r < 1`: `h(x) ≤ ∫P(x,η)h(η)dσ(η)` in the ball (maximum principle for `h` minus its harmonic extension; `ContDiffOn.subharmonicOn_of_laplacian_nonneg`, `SubharmonicOn.le_of_le_sphere` in `TauCeti/Analysis/InnerProductSpace/Harmonic/Subharmonic.lean`). Put `Z = ∫e^{qh(rξ)}dσ`, `G(ξ) = e^{qh(rξ)}/Z`, `∫G = 1`. Then
`∫h(rξ)G - (1/q)∫G log G = (1/q)log Z` (as `log G = qh(r·)-log Z`). The kernel is symmetric: `P(rξ,η) = P(rη,ξ)` since `|rξ-η| = |rη-ξ|` on the sphere; so `∫h(rξ)G(ξ) ≤ ∫h(η)g(η)dσ(η)`, `g(η) = u_G(rη)`, `∫g = 1`, `g > 0`.
Gibbs (Jensen for `log`): `∫(ph)g - ∫g log g ≤ log∫e^{ph}`. The entropy claim: `∫g log g ≤ r²∫G log G`. Together
`(1/q)log Z ≤ (1/p)log∫e^{ph} + (r²/p-1/q)∫G log G`, and `∫G log G ≥ 0` (Jensen), `r²/p ≤ 1/q`. ∎

## Theorem 6
(⇐) Let first `f` be analytic in a neighbourhood of the closed disc, `ε > 0`, `h(x) = ½log(|f(x₀+ix₁)|²+ε)`: `Δ_{ℝ^N}h = 2ε|f'|²/(|f|²+ε)² ≥ 0` (only two variables). The claim, exponentiated, and `ε → 0` (dominated convergence):
`(∫|f(rπ(ξ))|^q dσ)^{1/q} ≤ (∫|f(π(ξ))|^p dσ)^{1/p}`. With Lemma 7 (`N = n+1`, `α = N/2`) this is the inequality for `f`. General `f`: apply it to `f(s·)`, `s < 1`, and take the supremum.
(⇒) is `le_sqrt_of_contractive`.
**`le_sqrt_of_contractive`.** `P = 1+εw`, `0 < ε < 1`, on the closed disc `|1+εrw|^q = |(1+εrw)^{q/2}|²` and `(1+z)^{q/2} = ∑b_jz^j`, `b_0 = 1`, `b_1 = q/2`. By (5): `‖P(r·)‖^q_{α,q} = Φ_q(r²ε²)`, `Φ_q(t) = ∑|b_j(q)|²t^j/c_α(j)`, a power series with radius `≥ 1` (`c_α(j) ≥ 1`), `Φ_q(0) = 1`, `Φ_q'(0) = q²/(4α)`.
The hypothesis says `Φ_q(r²t)^{1/q} ≤ Φ_p(t)^{1/p}` for `0 < t < 1`, equality at `t = 0`; compare right derivatives at `0`: `qr²/(4α) ≤ p/(4α)`. So `r² ≤ p/q`.

## `dilation_two_iff`
(⇒) `f` polynomial and `le_sqrt_of_contractive` with `p = 2α/(α+1) ≤ q = 2`: `r² ≤ p/2 = α/(α+1)`. (⇐) `bergmanNorm_le_bergmanNorm` with `β = α+1`, `q = 2`: `‖f‖_{α+1,2} ≤ ‖f‖_{α,2α/(α+1)}`; by (5) it is enough that `r^{2k}/c_α(k) ≤ 1/c_{α+1}(k)`;
`c_{α+1}(k)/c_α(k) = (α+k)/α`, and `(α/(α+1))^k(1+k/α) ≤ 1` by Bernoulli. The paper has the ratio inverted (item 1.7 of `NOTEBOOK.md`).

## Implementation notes
* Files: `Sphere/Projection.lean` (Lemma 7), `Sphere/Entropy.lean` (spherical means, entropy inequality), `Sphere/Subharmonic.lean` (duality), `Sphere.lean` (Theorem 6 and necessity). `Sphere` imports `Carlen` for `Δ log(|f|² + ε)`.
* Lemma 7: the Jacobian of `w = su/√(1-|u|²)` is obtained from polar coordinates in `ℂ` and a change of variables in the radius; the case `m = 0` also uses polar coordinates in `ℂ`.
* Entropy, step 3: instead of `(φ(ρ)-φ(0))/ρ² = ∫₀¹ t·φ'(ρt)/(ρt) dt` the function `x ↦ φ(√x)` is shown to be convex on `[0,1)` (its derivative is `½∫₀¹t^{N-1}M[w](√x t)dt`, nondecreasing); it is compared with the chord, whose end tends to `1`. The claim is proved for `r < 1`, which is all that the duality argument uses.
* `∫g = 1` follows from the symmetry of the kernel and `∫P(x,·)dσ = 1`; the mean value property is not needed.
* Necessity: the coefficients of `(1+z)^{s/2}` are written as `binomCoeff (-(s/2)) j · (-1)^j`, so that `hasSum_binomCoeff` gives the expansion. The power series `Φ_s` is `Weissler.phiSeries`, its coefficients `Weissler.phiSeriesCoeff`.
