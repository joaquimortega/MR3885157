# M14: Lemma 5 (`Variational`)
**Lemma 5** (p. 688). The problem of minimising (11) under the constraint (12) in `W^{1,2}(𝔻)` has a minimiser of class `C²`. Here `α > 1`, `s = 2(α+1)/α` (`= 2q/p`), `μ` = `moebiusMeasure`, `A = (α-2)/(α-1)`, `B = 1/(α-1)`, `λ = α(α-2)/4`:
`A∫u²dμ + (4B/α)∫|∇_Hu|²dμ = (4/(α(α-1)))·E(u)`, `E(u) = ∫|∇_Hu|²dμ + λ∫u²dμ`.
The paper takes a minimising sequence, a compactness theorem that is false for functions that are not radial, and elliptic regularity. We follow the repaired reduction to radial functions, but we do not need compactness nor regularity: we prove that `u₀ = (1-|w|²)^{α/2}` (times a constant) is a minimiser. With Lemma 4 this gives a second proof of the inequality of Theorem 1, for every `α > 1`.

**Sharp inequality (S).** For `u ∈ C_c^∞(𝔻)` real: `E(u) ≥ (α/4)(α∫|u|^sdμ)^{2/s}`, with equality for `u₀`: `α∫u₀^sdμ = α∫(1-|w|²)^{α-1}dm = 1`, `E(u₀) = α/4`.

## Step 1: from (S) to the lemma
`W` is given by pairs `(u, G)` with `U_n ∈ C_c^∞(𝔻)`, `U_n → u` in `L²(μ)`, `∇U_n → G` in `L²(dm)`. Then `E(U_n) → E(u,G)`; a subsequence converges a.e.; Fatou gives `∫|u|^sdμ ≤ liminf∫|U_n|^sdμ`. So (S) holds for `(u,G)`, and under the constraint `E(u,G) ≥ α/4 = E(u₀)`.
`u₀ ∈ W`: `u₀² (1-|w|²)^{-2}` and `|∇u₀|²` are `≤ C(1-|w|²)^{α-2}`, integrable; take `U_n = χ_nu₀`, `χ_n = χ(n(1-|w|²))`, `χ` smooth, `0` on `(-∞,1]`, `1` on `[2,∞)`: `|∇χ_n| ≤ C/(1-|w|²)` on its support `1-|w|² ≤ 2/n`; dominated convergence.

## Step 2: positive functions
`E` for `u` of any sign: only the sets `{u > t}` and `{-u > t}`, `t > 0`, are used, with `u^± = max(±u,0)`. `∫|∇u|² = ∫_{u>0}+∫_{u<0}` (`∇u = 0` a.e. on `{u = 0}`), and `(a+b)^{2/s} ≤ a^{2/s}+b^{2/s}` as `s > 2`. So it is enough to prove (S) for `u⁺`, `u ∈ C_c^∞(𝔻)`.

## Step 3: rearrangement
For `t > 0` let `m(t) = μ{u > t}`; the hyperbolic area is `4πμ`. For almost every `t ∈ (0, max u)`: `t` is a regular value (Sard), so `{u > t}` has smooth boundary and compact closure, and the isoperimetric inequality of the hyperbolic plane (`Monotonicity.isoperimetricInequality_upperHalfPlane_poincare`, transported to the disc as in `Monotonicity/Applications/SU11.lean`) gives `L(t)² ≥ 16π²m(t)(1+m(t))`.
Coarea (`Monotonicity/Geometry/Coarea.lean`, on the open set `∇u ≠ 0`): `∫_{∇u≠0,u>t}` of `1/|∇u|·|∇u|` gives `-4πm'(t) ≥ ∫_{u=t}|∇u|^{-1}` for a.e. `t` (`m` is monotone, so it has a derivative a.e.), and `∫|∇u|²dA = ∫dt∫_{u=t}|∇u|`; Cauchy-Schwarz `L(t)² ≤ ∫_{u=t}|∇u|·∫_{u=t}|∇u|^{-1}`. Therefore
`∫_{u>0}|∇_Hu|²dμ = (1/4π)∫_{u>0}|∇u|²dA ≥ ∫₀^{max u} m(1+m)/(-m'(t)) dt`.  (3.1)
Let `u*(σ) = inf{t ≥ 0 : m(t) ≤ σ}`, `σ > 0`: nonincreasing, bounded, `0` for `σ ≥ M = μ{u>0}`, with the same distribution, so `∫(u⁺)^kdμ = ∫₀^∞(u*)^kdσ` for `k = 2, s`.
`u*` is locally Lipschitz on `(0,∞)`: if `|∇u|_{hyp} ≤ Λ`, coarea and the isoperimetric inequality give `4π(m(t)-m(t+h)) ≥ Λ^{-1}∫_t^{t+h}L ≥ c(σ₀)h` as long as `m ≥ σ₀`. (So `u*` has no jumps.) For a.e. `t` with `-m'(t) > 0`: `|(u*)'(m(t))| ≤ 1/(-m'(t))` when `u*` is differentiable at `m(t)`; and by the area formula for a monotone locally Lipschitz function
`∫σ(1+σ)(u*)'²dσ = ∫₀^{max u}m(1+m)|(u*)'(m(t))|dt ≤` right side of (3.1). (The points `σ` with `(u*)'(σ) = 0` do not contribute; the levels `t` whose `σ` is a point where `u*` is not differentiable form a null set, because `u*` is locally Lipschitz.)

So (S) follows from: for `v = u*` (nonincreasing, bounded, locally Lipschitz on `(0,∞)`, `0` for `σ ≥ M`):
`∫₀^∞σ(1+σ)v'²dσ + λ∫v²dσ ≥ (α/4)(α∫v^sdσ)^{2/s}`.  (R)

## Step 4: ground state
`v = (1+σ)^{-α/2}φ`. As `(σ(1+σ)((1+σ)^b)')' = (b+b²)(1+σ)^b - b²(1+σ)^{b-1}` with `b = -α/2`, `b+b² = λ`, integration by parts (no boundary terms: `v = 0` for `σ ≥ M`; at `σ → 0` the factor `σ` and `v` bounded) gives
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
Hence with `φ` as a function of `x`, (B) follows from
`(∫φ^sh dx)^{2/s} - ∫φ²h dx ≤ (1/(α(α+1)))∫x(1-x)φ_x²h dx`,  (Bl)
because `4∫b(y)φ_y²dy = 4∫b(y(x))φ_x²h^{-1}dx`.

## Step 6: Bliss's inequality (Bl)
`x = r²/(1+r²)`... choose the orientation such that `v = 0`, i.e. `σ ≥ M`, `τ` small, `x` small, corresponds to `r` large: `x = 1/(1+r²)`. Let `V = (1+r²)^{-(N-2)/2} = x^α`, `f = φV`. Then `h dx = 2c·V^{s}r^{N-1}dr`, and the ground state identity for `V` (`-(r^{N-1}V')' = N(N-2)V^{s-1}r^{N-1}`) transforms (Bl) into the sharp radial Sobolev inequality
`∫₀^∞f'²r^{N-1}dr ≥ S(∫₀^∞f^sr^{N-1}dr)^{2/s}`, with equality for `V`,  (Bl')
for `f ≥ 0` bounded, locally Lipschitz on `(0,∞)`, positive exactly on `(0,R₀)`. (`N > 4` is real, not an integer.) Proof with one-dimensional transport (Cordero-Erausquin, Nazaret, Villani). Normalise `∫f^sr^{N-1} = 1`.
Let `g ≥ 0` be a probability density for `r^{N-1}dr`, continuous and positive on `[0,L)`, `0` after `L`. Let `T : (0,R₀) → (0,L)` be increasing with `∫₀^rf^sρ^{N-1}dρ = ∫₀^{T(r)}gρ^{N-1}dρ`: `C¹`, `f^sr^{N-1} = g(T)T^{N-1}T'`. Then
`∫g^{1-1/N}r^{N-1}dr = ∫f^sg(T)^{-1/N}r^{N-1}dr = ∫f^{s(1-1/N)}((T/r)^{N-1}T')^{1/N}r^{N-1}dr ≤ (1/N)∫f^{s(1-1/N)}(T'+(N-1)T/r)r^{N-1}dr = (1/N)∫f^{s(1-1/N)}(r^{N-1}T)'dr`.
Integrate by parts on `[ε,R₀-ε]`: at `ε` the boundary term is `≤ 0`; at `R₀` it tends to `0`, as `T ≤ L` and `f(R₀) = 0`. With `s(1-1/N)-1 = s/2`: `≤ (s(1-1/N)/N)∫f^{s/2}|f'|Tr^{N-1} ≤ (s(1-1/N)/N)‖f'‖(∫f^sT²r^{N-1})^{1/2} = (s(1-1/N)/N)‖f'‖(∫gr²r^{N-1})^{1/2}`.
Take `g = g_L` = `V^s` restricted to `[0,L)`, normalised, and `L → ∞`: `‖f'‖ ≥ κ := N∫g^{1-1/N}/(s(1-1/N)(∫gr²)^{1/2})`, `g = V^s/∫V^s`. For `f = V/(∫V^s)^{1/s}`, `T = id`, all the inequalities are equalities (`|V'| = (N-2)rV^{s/2}`, `r^{N-1}V^{s(1-1/N)}r → 0` at `∞`), so `κ² = S`. ∎

## Files
`Variational/Bliss.lean` (Step 6), `Variational/Compare.lean` (Step 5), `Variational/Radial.lean` (Step 4, (R)), `Variational/Rearrangement.lean` (Steps 2, 3), `Variational.lean` (definitions, Step 1, the lemma).
