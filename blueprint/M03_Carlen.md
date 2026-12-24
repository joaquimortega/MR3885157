# M03: Lemma 4 (`Carlen`)
`u = |f|^p(1-|w|²)^β`, `β > 1/2`. If `f = 0` all is `0`. Let `F_ε = |f|²+ε` (`ε > 0`), `u_ε = F_ε^{p/2}(1-|w|²)^β`: smooth and positive in the open disc.
1. For `v > 0` of class `C²`: `Δ(v²) = 4|∇v|² + 2v²Δ log v` (from `Δ(v²) = 2|∇v|²+2vΔv` and `v²Δ log v = vΔv-|∇v|²`).
2. `Δ log u_ε = (p/2)·4ε|f'|²/F_ε² - 4β/(1-|w|²)²` (toolkit: `ddbar_comp_of_analyticAt`, `ddbar_comp_norm_sq`; `Δ = 4∂∂̄`).
3. `∫_{|w|<R} Δ(u_ε²) dA → 0` as `R → 1`: by the divergence theorem (`TauCeti.setIntegral_ball_trace_fderiv`) with `V = ∇(u_ε²)`, the trace of `D(∇v)` being `Δv`, it is `R∮∂_r(u_ε²)`, and `|∇(u_ε²)| ≤ C(1-R)^{2β-1}` as `F_ε`, `∇F_ε` are bounded on the closed disc (`f` is analytic in a neighbourhood) and `2β > 1`.
4. So `4∫_{|w|<R}|∇u_ε|² + 4pε∫_{|w|<R}u_ε²|f'|²/F_ε² = 8β∫_{|w|<R}u_ε²(1-|w|²)^{-2} + o(1)`. All integrands are nonnegative, `u_ε²(1-|w|²)^{-2} ≤ C(1-|w|²)^{2β-2}` is integrable: monotone convergence `R → 1` gives
   `∫|∇u_ε|² + pε∫u_ε²|f'|²/F_ε² = 2β∫u_ε²(1-|w|²)^{-2}`.  (E)
5. `ε → 0`. Right side: dominated convergence. By (E) `∫|∇u_ε|²` is bounded, `∇u_ε → ∇u` off the zeros of `f` (a null set); by Fatou `∇u ∈ L²(𝔻)`. Since `∇u = (1-|w|²)^β∇|f|^p + |f|^p∇(1-|w|²)^β` and the second term is in `L²`, `h = |f|^{p-1}|f'|(1-|w|²)^β ∈ L²`
   (`|∇|f|^p| = p|f|^{p-1}|f'|`). Domination: `|∇F_ε^{p/2}| = pF_ε^{p/2-1}|f||f'| ≤ pF_ε^{(p-1)/2}|f'|`, which is `≤ C|f'|` (`p ≥ 1`, `ε ≤ 1`) or `≤ p|f|^{p-1}|f'|` (`p < 1`). So `|∇u_ε|² → |∇u|²` in `L¹`.
   Error: `εu_ε²|f'|²/F_ε² = (ε/F_ε)F_ε^{p-1}|f'|²(1-|w|²)^{2β}`: tends to `0` off the zeros and has the same majorant. Limit: `∫|∇u|² = 2β∫u²(1-|w|²)^{-2}`.
6. `|∇_H u|²dμ = ¼|∇u|²dA/π`, `u²dμ = u²(1-|w|²)^{-2}dA/π`: the factor is `β/2`. The junk values of `fderiv` at the zeros of `f` do not matter (finitely many zeros in the closed disc if `f ≠ 0`).
The operator norm of `fderiv ℝ u w : ℂ →L[ℝ] ℝ` is `|∇u|`.

## Implementation notes
How the Lean proof differs from the text above:
* The derivative of `u_ε` is `⟪G_ε, ·⟫` with an explicit vector `G_ε` (`Carlen.regGradient`); all pointwise limits and bounds are about `G_ε`, and `‖∇u_ε‖ = ‖G_ε‖` also for `ε = 0` off the zeros.
* Step 4 passes from the discs of radius `R` to `𝔻` with `MeasureTheory.AECover`.
* Step 5: `|∇u_ε|²` and the error term are passed to the limit together, in one dominated convergence. With `T_ε = F_ε^{(p-1)/2}|f'|(1-|w|²)^β` the two cases `p ≥ 1`, `p < 1` give the single bound `pT_ε ≤ K + p|f|^{p-1}|f'|(1-|w|²)^β` (`Carlen.mul_regDerivTerm_le`), and the error term is `(ε/F_ε)·pT_ε²`.
* The integrability of `(1-|w|²)^γ`, `γ > -1`, is taken from `isProbabilityMeasure_bergmanMeasure`.
* The chain and product rules for the Laplacian are in `ContractiveBergman/TraceGradient.lean`, which `Carlen` and `Sphere/Entropy` import. The facts on gradients and traces are those of Mathlib and Tau Ceti.
* Names: `Carlen.regNormSq` is `F_ε`, `regDensity` is `u_ε`, `regGradient` is `G_ε`, `regDerivTerm` is `T_ε`, `gradMajorant` is `p|f|^{p-1}|f'|(1-|w|²)^β`.
