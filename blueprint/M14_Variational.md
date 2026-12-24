# M14: Lemma 5 (`Variational`)
**Lemma 5** (p. 688). The problem of minimising (11) under the constraint (12) in `W^{1,2}(𝔻)` has a minimiser of class `C²`. Here `α > 1`, `s = 2(α+1)/α` (`= 2q/p`), `μ` = `moebiusMeasure`, `A = (α-2)/(α-1)`, `B = 1/(α-1)`, `λ = α(α-2)/4`:
`A∫u²dμ + (4B/α)∫|∇_Hu|²dμ = (4/(α(α-1)))·E(u)`, `E(u) = ∫|∇_Hu|²dμ + λ∫u²dμ`.
The paper takes a minimising sequence, a compactness theorem that is false for functions that are not radial, and elliptic regularity. We follow the repaired reduction to radial functions, but we do not need compactness nor regularity: we prove that `u₀ = (1-|w|²)^{α/2}` (times a constant) is a minimiser. With Lemma 4 this gives a second proof of the inequality of Theorem 1, for every `α > 1`.

**Sharp inequality (S).** For `u ∈ C_c^∞(𝔻)` real: `E(u) ≥ (α/4)(α∫|u|^sdμ)^{2/s}`, with equality for `u₀`: `α∫u₀^sdμ = α∫(1-|w|²)^{α-1}dm = 1`, `E(u₀) = α/4`.

## Step 1: from (S) to the lemma
`W` is given by pairs `(u, G)` with `U_n ∈ C_c^∞(𝔻)`, `U_n → u` in `L²(μ)`, `∇U_n → G` in `L²(dm)`. Then `E(U_n) → E(u,G)`; a subsequence converges a.e.; Fatou gives `∫|u|^sdμ ≤ liminf∫|U_n|^sdμ`. So (S) holds for `(u,G)`, and under the constraint `E(u,G) ≥ α/4 = E(u₀)`.
`u₀ ∈ W`: `u₀² (1-|w|²)^{-2}` and `|∇u₀|²` are `≤ C(1-|w|²)^{α-2}`, integrable; take `U_n = χ_nu₀`, `χ_n = χ(n(1-|w|²))`, `χ` smooth, `0` on `(-∞,1]`, `1` on `[2,∞)`: `|∇χ_n| ≤ C/(1-|w|²)` on its support `1-|w|² ≤ 2/n`; dominated convergence.

## Step 2: transport to the upper half-plane
Let `u ∈ C_c^∞(𝔻)`, `ũ = u ∘ UpperHalfPlane.discCoordinate I` on `ℍ`. The area of `ℍ` is `4πμ` (`Monotonicity.map_riemannianVolume_upperHalfPlane_eq`). Conformal invariance: `‖mgradient ũ τ‖ = (1-|w|²)/2·‖fderiv ℝ u w‖`, `w = discCoordinate I τ`: `‖mgradient (g ∘ coe) τ‖ = τ.im·‖fderiv ℝ g τ‖` is proved in `scratch/rv4_grad.lean` (copy it);
then the chain rule for the Cayley map `C`: `|C'(τ)| = 2/|τ+i|²`, `1-|C(τ)|² = 4 Im τ/|τ+i|²` (private `one_sub_norm_sq_cayley` of `Monotonicity/Applications/SU11Model.lean`: copy).

## Step 3: rearrangement (band inequality of the referee rv4)
We work with `|ũ|` on the open set `{ũ ≠ 0}`, where it is smooth; `{|ũ| ≥ r}` is compact for `r > 0`. So no decomposition in positive and negative parts is needed. `m(t) = μ{|u| > t}`, `v = u*`, `u*(σ) = inf{t ≥ 0 : m(t) ≤ σ}` for `σ > 0`: nonincreasing, bounded, `0` for `σ ≥ M = μ{u ≠ 0}`, `∫|u|^kdμ = ∫₀^∞v^kdσ` for `k > 0`.
(`TauCeti.MeasureTheory.Function.DecreasingRearrangement` is not compiled in the store: copy the definition and the few lemmas needed, with a provenance line, or prove them for this case.) `p(σ) = σ(1+σ)`, `D(σ) = ∫_{|u| > v(σ)}|∇_Hu|²dμ`: nondecreasing, `≤ ∫|∇_Hu|²dμ`.

**Band inequality.** For `0 < σ₁ < σ₂`: `p(σ₁)(v(σ₁)-v(σ₂))² ≤ (D(σ₂)-D(σ₁))(σ₂-σ₁)`.
*Proof.* Let `t₁ = v(σ₁) > t₂ = v(σ₂)` (otherwise trivial), `S = {t₂ < |ũ| < t₁}`. For a.e. `t ∈ (t₂,t₁)`: `t` is a regular value of `u` and of `-u` (`ContDiff.ae_forall_surjective_fderiv`, `TauCeti.Analysis.Calculus.Sard.OutermostStratum`), so `{|ũ| > t}` has compact closure and smooth boundary (private `hasSmoothBoundary_superlevel`, `Monotonicity/Geometry/Morse.lean:706`: copy), and `σ₁ < m(t) < ∞`.
By `isoperimetricInequality_upperHalfPlane_poincare` the length of `{|ũ| = t}` is at least `4π√p(m(t)) ≥ 4π√p(σ₁)`. Coarea (`Monotonicity.lintegral_mul_enorm_mgradient_eq` on `{ũ ≠ 0, ∇ũ ≠ 0}`, weight `1_S`) and Cauchy-Schwarz: `4π√p(σ₁)(t₁-t₂) ≤ ∫_S|∇ũ| ≤ (∫_S|∇ũ|²)^{1/2}|S|^{1/2}`.
Finally `|S| = 4π(m(t₂) - μ{|u| ≥ t₁}) ≤ 4π(σ₂-σ₁)`, as `m(v(σ₂)) ≤ σ₂` and `μ{|u| ≥ t₁} = lim_{t↑t₁}m(t) ≥ σ₁`; and `∫_S|∇ũ|² ≤ 4π(D(σ₂)-D(σ₁))`. ∎
Consequences. (i) If `|∇_Hu| ≤ Λ`, then `√p(σ₁)(v(σ₁)-v(σ₂)) ≤ Λ(σ₂-σ₁)`: `v` is Lipschitz on `[ε,∞)`. (ii) `v`, `D` are monotone, so differentiable a.e., `p v'² ≤ D'` a.e., and `∫₀^∞p v'²dσ ≤ ∫|∇_Hu|²dμ`: theorem `band` in `scratch/rv4_check.lean`, proved, copy it.

So (S) follows from (R) = `radial_sobolev` in `Variational/Radial.lean`: for `v ≥ 0` nonincreasing and bounded on `(0,∞)`, Lipschitz on `[ε,∞)` for every `ε > 0`, `0` for `σ ≥ M`:
`∫₀^∞σ(1+σ)v'²dσ + λ∫v²dσ ≥ (α/4)(α∫v^sdσ)^{2/s}`, `2/s = α/(α+1)`.  (R)

## Step 4: ground state
`v = (1+σ)^{-α/2}φ`. As `(σ(1+σ)((1+σ)^b)')' = (b+b²)(1+σ)^b - b²(1+σ)^{b-1}` with `b = -α/2`, `b+b² = λ`, integration by parts on `[ε,M]`, where `v` is Lipschitz, and `ε → 0` (no boundary terms: `v = 0` for `σ ≥ M`; at `σ → 0` the factor `σ` and `v` bounded; `∫v² < ∞`) gives
`∫σ(1+σ)v'² + λ∫v² = ∫σ(1+σ)^{1-α}φ'²dσ + (α²/4)∫(1+σ)^{-α-1}φ²dσ`.
With `τ = 1/(1+σ) ∈ (0,1)` and the probability `dν = ατ^{α-1}dτ`: (R) is equivalent to
`(∫φ^sdν)^{2/s} - ∫φ²dν ≤ (4/α²)∫τ(1-τ)φ'(τ)²dν`.  (B)
With `y = τ^α` (`ν` becomes `dy` on `(0,1)`) the right side is `4∫₀¹b(y)φ_y²dy`, `b(y) = y²(y^{-1/α}-1)`.

## Step 5: comparison
Let `N = 2α+2`; then `s = 2N/(N-2)`. Let `h(x) = c x^α(1-x)^α` be the density of the Beta law with parameters `(N/2,N/2)` on `(0,1)`, `y = y(x) = ∫₀^xh`.
**Claim.** `x(1-x)h(x)² ≤ 4α(α+1)b(y(x))`, `0 < x < 1`.
Put `x = sin²ψ`, `y = sin^{2α}θ`, `ψ, θ ∈ (0,π/2)`. The claim is `θ'(ψ)² ≤ 4(1+1/α)`. From `2α sin^{2α-1}θ cosθ·θ' = 2c sin^{2α+1}ψcos^{2α+1}ψ`: `θ' > 0`, `θ' → 0` at both ends (`θ ~ ψ^{(α+1)/α}` at `0`; `π/2-θ ~ (π/2-ψ)^{α+1}` at `π/2`). So `θ'` has a maximum `K` at an interior point, where `θ'' = 0`, `θ''' ≤ 0`. The logarithmic derivative is
`((2α-1)cotθ - tanθ)θ' + θ''/θ' = (2α+1)(cotψ - tanψ)`; differentiate again, at the maximum: `K²((2α-1)csc²θ+sec²θ) ≤ (2α+1)(csc²ψ+sec²ψ) = (2α+1)((cotψ-tanψ)²+4) = K²((2α-1)cotθ-tanθ)²/(2α+1) + 4(2α+1)`.
The difference of the coefficients of `K²` is `2α + [2(2α-1) + 2(2α-1)cot²θ + 2α tan²θ]/(2α+1) ≥ 2α`. So `K² ≤ 4(2α+1)/(2α) = 4+2/α ≤ 4+4/α`. ∎
Behaviour at the ends: with `W(x) = x(1-x)h²/b(y(x)) = α²θ'²` and `τ = y^{1/α}`: `y ≥ c(1-x)^αx^{α+1}/(α+1)` gives `W ≤ Cx^{1/α}` near `0`; `1-τ ≥ (1-y)/α` and `1-y ≥ cx^α(1-x)^{α+1}/(α+1)` give `W ≤ C(1-x)^α` near `1`.
The same without trigonometric functions (better for Lean): `P = x(1-x)`, `q = (2α-1)/τ - 1/(1-τ)`, `ℓ = log W`: `ℓ' = (2α+1)(1-2x)/P - qτ'`, `τ'² = Wτ(1-τ)/(α²P)`. At an interior maximum `ℓ' = 0`, `ℓ'' ≤ 0` (this test is proved in `scratch/rv4_check.lean`), so
`Wτ(1-τ)[-q' - (1-α)q/τ - (1+α)q²/(2α+1)] ≤ 2α²(2α+1)` and `τ(1-τ)[…] = α + ((2α-1)(1+(1-τ)/τ) + ατ/(1-τ))/(2α+1) ≥ α`. So `W ≤ 2α(2α+1) ≤ 4α(α+1)`.
Hence with `φ` as a function of `x`, (B) follows from
`(∫φ^sh dx)^{2/s} - ∫φ²h dx ≤ (1/(α(α+1)))∫x(1-x)φ_x²h dx`,  (Bl)
because `4∫b(y)φ_y²dy = 4∫b(y(x))φ_x²h^{-1}dx`.

## Step 6: Bliss's inequality (Bl)
Substitute `x = 1/(1+r²)` (`σ ≥ M`, where `v = 0`, corresponds to `r` large). Let `V = (1+r²)^{-(N-2)/2} = x^α`, `f = φV`. Then `h dx = 2c·V^{s}r^{N-1}dr`, and the ground state identity for `V` (`-(r^{N-1}V')' = N(N-2)V^{s-1}r^{N-1}`) transforms (Bl) into the sharp radial Sobolev inequality
`∫₀^∞f'²r^{N-1}dr ≥ S(∫₀^∞f^sr^{N-1}dr)^{2/s}`, with equality for `V`,  (Bl')
for `f ≥ 0` bounded, locally Lipschitz on `(0,∞)`, positive exactly on `(0,R₀)`. (`N > 4` is real, not an integer.) Proof with one-dimensional transport (Cordero-Erausquin, Nazaret, Villani). Normalise `∫f^sr^{N-1} = 1`.
If `‖f'‖ = ∞` there is nothing to prove. Let `Z = ∫V^sr^{N-1}dr`, `g = V^s/Z`, and `T : (0,R₀) → (0,∞)` increasing with `∫₀^rf^sρ^{N-1}dρ = ∫₀^{T(r)}gρ^{N-1}dρ`: `C¹` as `f` is continuous, `f^sr^{N-1} = g(T)T^{N-1}T'`. For `L > 0` let `T_L = min(T,L)`. Then
`∫₀^Lg^{1-1/N}r^{N-1}dr = ∫_{T<L}f^sg(T)^{-1/N}r^{N-1}dr = ∫_{T<L}f^{s(1-1/N)}((T/r)^{N-1}T')^{1/N}r^{N-1}dr ≤ (1/N)∫₀^{R₀}f^{s(1-1/N)}(r^{N-1}T_L)'dr` (AM-GM: `T'+(N-1)T/r`).
Integrate by parts on `[ε,R₀]` (`f^{s(1-1/N)}` is locally Lipschitz, the exponent is `> 1`): at `ε` the boundary term is `≤ 0`; at `R₀` it is `0`, as `T_L ≤ L` and `f(R₀) = 0`. With `s(1-1/N)-1 = s/2`: `≤ (s(1-1/N)/N)∫f^{s/2}|f'|Tr^{N-1} ≤ (s(1-1/N)/N)‖f'‖(∫f^sT²r^{N-1})^{1/2} = (s(1-1/N)/N)‖f'‖(∫gr²r^{N-1})^{1/2}`. Let `L → ∞` (monotone convergence on the left).
The constant: `I₁ = ∫V^{s(1-1/N)}r^{N-1}`, `I₂ = ∫V^sr^{N+1}`; by parts `N I₁ = 2(N-1)I₂`, and the ground state identity gives `(N-2)²I₂ = N(N-2)Z`. So `‖f'‖² ≥ N(N-2)Z^{2/N} = S`; as `2cZ = 1`, `S = N(N-2)(2c)^{2/s-1}` is the constant that (Bl) needs. ∎

## Files
Part A (one variable, only Mathlib): `Variational/Bliss.lean` (Step 6), `Variational/Compare.lean` (Step 5), `Variational/Radial.lean` (Step 4 and `radial_sobolev`).
Part B: `Variational/Rearrangement.lean` (Steps 2, 3), `Variational.lean` (definitions, Step 1, `sobolev_inequality`, `lemma5`); it uses `radial_sobolev` as a black box.
Referee report: `reviews/rv4_variational.md` (table of library declarations).

## Implementation notes (Part B)
* The sharp inequality (S) is proved for `C_c^∞` functions (private `sobolev_smooth`) and passed to `IsSobolevPair` in the public `sobolev_inequality`.
* Step 1: measurability of `u` and `G` follows from the definition, as `eLpNorm` is `∞` for functions that are not a.e. strongly measurable. Only `U_n → u` a.e. along a subsequence and the convergence of the two squared norms are used.
* Step 3: the rearrangement is defined directly, `inf {t ≥ 0 | μ{t < f} ≤ σ}`, with its few lemmas; nothing is copied from Tau Ceti's `DecreasingRearrangement`.
* SIMPLIFICATION (Step 3): the Cauchy-Schwarz inequality is applied on the disc, `(∫_S|∇_Hu|dμ)² ≤ ∫_S|∇_Hu|²dμ · μ(S)`, after the coarea formula on `ℍ`. It gives the band inequality with `∫_S` in place of `D(σ₂)-D(σ₁)`, from which both consequences (i) and (ii) follow. This is needed for (i): `D(σ₂)-D(σ₁)` includes the level `|u| = v(σ₁)`.
* The coarea formula is applied on `{u ≠ 0, |∇_H u| > 0}` with `|ũ|`; regular values of `u` and of `-u` come from Sard on `ℂ`.
* Cut-off of Step 1: `χ_n(w) = Real.smoothTransition ((n+1)(1-|w|²) - 1)`.
## Implementation notes (Part A: `Variational/{Radial,Bliss,Compare}.lean`)
`radial_sobolev` is proved (standard axioms only). No step of the written proof of Part A was found wrong.
* SIMPLIFICATION (Steps 4-6). There is no separate (B) or (Bl). `Radial.lean` uses the single change of variables `σ = y(1/(1+r²))^{-1/α} - 1` and the single function `f(r) = v(σ) x^α τ^{-α/2}` (`x = 1/(1+r²)`, `τ = y^{1/α}`), and compares (R) with (Bl') directly. The integration by parts of Step 4 and the ground state identity of Step 6 become one total derivative `P = v² Q`, `Q = (α/2)σ - (αc/(4(α+1))) x^α (1-x)^{α+1}/y`, and
  `σ(1+σ)v_σ²σ' + λv²σ' + P' - K f'² r^{2α+1} = φ_r² (σ(1+σ)^{1-α}/σ' - K x^{2α} r^{2α+1}) ≥ 0`, `φ = v (1+σ)^{α/2}`, `K = c/(8(α+1))`,
  the last inequality being the claim of Step 5. `P → 0` at `0` and `P = 0` beyond the support, so there are no other boundary terms. `c` is `betaConst α`, and `2 c Z = 1`.
* Step 5 as in the remark "without trigonometric functions" (`betaDensity_sq_le`), with `W ≤ 2α(2α+1)`. Near `0` the bound is `y ≥ c(1-x)^α x^{α+1}/(α+1)`, near `1` Bernoulli's inequality `1 - y ≤ α(1 - τ)`.
* Step 6 (`bliss_sobolev`): stated with the factor `(∫₀^R f^s r^{N-1})^{(N-2)/N}` for all `N > 2`, normalised inside the proof. No minimum `T_L` is differentiated: integrate by parts on `[ε, T^{-1}(L)]` with `T` and on `[T^{-1}(L), R]` with the constant `L` (`parts_bound`), then `ε → 0` and `L → ∞` by monotone convergence of lower integrals.
* The case `v = 0` on `(0, ∞)` is separate. Otherwise the support is `(0, M₀]` with `M₀ = sSup {σ > 0 | v σ ≠ 0}`; the sign of `M` plays no role.
