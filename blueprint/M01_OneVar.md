# M01: one variable (`OneVar`)
Write `M(s) = M_p(f,s) = ∫ |f(sζ)|^p dm₁(ζ)` for `0 ≤ s < 1` (and `s = 1` if `f` is continuous in the closed disc).

**(a) Monotone means.** For `f` analytic in `𝔻`, `p > 0`, `M` is nondecreasing on `[0,1)`. This is `lemma6_monotoneOn` in `../MR2312468/MarcinkiewiczZygmund/Hardy.lean` (for `circlePow`, on `Ico 0 R`): copy it with a provenance line. If it is not there: for `s < t < 1` let `u` be the harmonic function in `ball 0 t`, continuous in the closed ball, with the values
`|f|^p` on the circle; `|f|^p ≤ u` because `|f|^p` is subharmonic (Tau Ceti `norm_rpow_le_circleAverage` gives the submean property); average on the circle of radius `s`. `M` is continuous on `[0,1)`, and on `[0,1]` if `f ∈ C(closedBall)`.

**(b) `isProbabilityMeasure_bergmanMeasure`.** `α ≤ 1`: image of a probability measure by a continuous map. `α > 1`: `discMeasure α` is `(α-1)(1-|w|²)^α` times `Monotonicity.discMeasure`; the total mass is computed in the private lemma of
`Monotonicity/Applications/SU11.lean`, lines 45-110 (copy it), or `IsDiscNormalized α p (discState α p 0)`. `ae_norm_le_one`: on the circle `‖ζ‖ = 1`; the disc measure lives in `ball 0 1`.

**(c) `bergmanMeasure_eq_map`.** Test with measurable `h : ℂ → ℝ≥0∞`. In polar coordinates (`AnalysisToolkit` : `setLIntegral_ball_eq_lintegral_circleMap`) and `t = s²`:
`∫ h dm_α = ∫₀¹ (α-1)(1-t)^{α-2} ∫ h(√t ζ) dm₁(ζ) dt`. Substitute `x = (1-t)^{α-1}`, i.e. `t = 1 - x^{1/(α-1)}`, `dx = -(α-1)(1-t)^{α-2}dt`: `= ∫₀¹ ∫ h(√(1-x^{1/(α-1)}) ζ) dm₁ dx`.
(`lintegral_image_eq_lintegral_abs_deriv_mul` on `Ioo 0 1`.) This proves also (b).
Consequence, for `f` analytic: `∫ |f(r·)|^p dm_α = ∫₀¹ M(r√(1-x^{1/(α-1)})) dx`.  (*)

**(d) `bergmanNorm_eq_eLpNorm`** (`α > 1`). `≤`: by (*) and (a), `∫|f(r·)|^p dm_α` is nondecreasing in `r ∈ (0,1]`. `≥`: for `r_k ↑ 1`, `f(r_k w) → f(w)` in the disc, Fatou.
**`bergmanNorm_eq_of_continuousOn`**: for `α > 1` it is (d) (`bergmanMeasure α = discMeasure α`). For `α = 1`: `sup_{r<1} M(r) = M(1)` because `M` is continuous on `[0,1]` and nondecreasing on `[0,1)`.
Remember `f` is only known on the closed disc: replace a.e. equal functions, use `ae_norm_le_one`.

**(e) `continuousOn_bergmanNorm`**. For continuous `f`, `‖f‖_{α,p}^p = ∫₀¹ M(ρ_α(x)) dx` with `ρ_α(x) = √(1-x^{1/(α-1)})` for `α > 1` and `ρ_1 = 1`. For `0 < x < 1`, `α ↦ ρ_α(x)` is continuous on `[1,∞)`
(at `α = 1⁺`: `1/(α-1) → ∞`, `x^{1/(α-1)} → 0`). `M` is continuous and bounded on `[0,1]`: dominated convergence. The power `1/p` is continuous on `[0,∞]`.
`tendsto_bergmanNorm_one` is the case of a polynomial at `α = 1`.
**`bergmanNorm_antitone`**. `ρ_α(x)` is nonincreasing in `α` (`x < 1`, `1/(α-1)` decreases, so `x^{1/(α-1)}` increases), and `ρ_1 = 1`. Then (*) and (a) for the dilation `f(r·)`, and take the supremum over `r`.

**(f) Binomial coefficients.** `c_α(j) = (-1)^j Ring.choose (-α) j` (induction on `j`); `hasSum_binomCoeff` is Mathlib's binomial series (`Mathlib/Analysis/Analytic/Binomial.lean`: `one_add_cpow_hasFPowerSeriesOnBall_zero` or similar) at `-w` with exponent `-α`.
(4): for `α, β` both real compare the coefficients of `(1-w)^{-α}(1-w)^{-β} = (1-w)^{-α-β}`, or use the Vandermonde identity `Ring.add_choose_eq`. `binomCoeff_pos`: product of positive factors.
`binomCoeff_natCast`: induction on `k` with (4) for `α = k`, `β = 1` (`c_1 = 1`), splitting off the last coordinate; for `k = 0`: `c_0(0) = 1`, `c_0(j) = 0` for `j ≥ 1` (the factor `i = 0` vanishes) and the set of the empty tuples has 1 or 0 elements.

**(g) (5).** For `r < 1`: `∫|f(rsζ)|²dm₁ = ∑ |a_j|² (rs)^{2j}` (Parseval; the series converges uniformly on circles; Mathlib: `hasSum_sq_fourierCoeff`, or Tau Ceti's Hardy files). By (*) and Tonelli
`‖f(r·)‖²_{α,2} = ∑ |a_j|² r^{2j} ∫|w|^{2j}dm_α`, `∫|w|^{2j}dm_α = (α-1)∫₀¹ t^j(1-t)^{α-2}dt = 1/c_α(j)`: by parts, `I_j = (α-1)B(j+1,α-1)`, `I_0 = 1`, `I_{j+1} = I_j (j+1)/(j+α)`; it is `1` for `α = 1`.
The supremum over `r < 1` of `∑ |a_j|² r^{2j}/c_α(j)` in `ℝ≥0∞` is `∑ |a_j|²/c_α(j)` (monotone convergence, `ENNReal.tsum` and `iSup` of monotone).

**(h) (6).** `α > 1`: if the norm is `∞` the right side is `∞` (the factor is positive). If it is `0`, `f = 0` in the disc (continuous, zero a.e.). Else `f/‖f‖` satisfies `IsDiscNormalized α p`
(`(α-1)∫|f|^p(1-|z|²)^α dμ = ‖f‖^p`, (d)) and `Monotonicity.discDensity_le_one` is the claim. `α = 1`: for `g = f(r·)`, continuous in the closed disc, apply the case `α > 1` and let `α → 1⁺` with (e):
`|f(rw)| ≤ (1-|w|²)^{-1/p} ‖f(r·)‖_{1,p} ≤ (1-|w|²)^{-1/p}‖f‖_{1,p}`; let `r → 1`.
Sharpness: `f(z) = (1-|w|²)^{α/p}(1 - w̄z)^{-2α/p}`: `|f(w)| = (1-|w|²)^{-α/p}` and `‖f‖ = 1` (`α > 1`: `Monotonicity.isDiscNormalized_discState`; `α = 1`: `|f|^p` is the Poisson kernel on the circle, or let `α → 1⁺` with (e)
replacing the exponent `2α/p` by a fixed function: simpler to use the Poisson kernel, Tau Ceti `circleAverage_inv_norm_sub_sq_of_mem_ball`).

**Interface lemmas.** `bergmanNorm_dilate_le`: `0 < r`: from the definition (`sup` over fewer dilations); `r = 0`: `enorm_apply_le_bergmanNorm` at `w = 0`. `bergmanNorm_rpow_eq_lintegral`: (d) and the density, `(α-1)/π(1-|w|²)^{α-2} = (α-1)(1-|w|²)^α/(π(1-|w|²)²)`. `Monotonicity.discMeasure` is `moebiusMeasure` (`rfl`), not `ContractiveBergman.discMeasure`: never `open Monotonicity`.

## Implementation notes
* SIMPLIFICATION (a). Monotonicity of the circle means is not copied from `MR2312468`: the mean `w ↦ ∫ |f(wζ)|^p dm₁(ζ)` satisfies the sub-mean-value inequality (from `AnalyticOnNhd.norm_rpow_le_circleAverage` and Fubini), is continuous and radial, so the maximum principle gives it in a few lines (`rotMean_monotoneOn`).
* SIMPLIFICATION (c)-(e). One formula for all `α`: `∫ F dm_α = ∫₀¹ ∫ F(ρ_α(x) ζ) dm₁ dx` with `ρ_α = 1` for `α ≤ 1` (`rad`, `lintegral_bergmanMeasure`). `≥` in (d) is Fatou on `m_α` itself.
* (g). `∫₀¹ (1 - x^{1/(α-1)})^j dx = 1/c_α(j)` by parts in the variable `x`; no Beta function.
* SIMPLIFICATION (h), `α = 1`. No limit of norms: for `β > 1`, `‖g‖_{β,p} ≤ ‖g‖_{1,p} ≤ ‖f‖_{1,p}` by `bergmanNorm_antitone`; only the factor `(1-|w|²)^{-β/p}` tends to its value at `β = 1`.
* Hypotheses `1 ≤ α` of `bergmanNorm_eq_of_continuousOn`, `bergmanNorm_dilate_le`, `bergmanNorm_antitone` are not necessary mathematically (for `α < 1` the definitions give `m₁`); they are used as in the written proof.
* Public helpers added: `bergmanNorm_congr`, `bergmanNorm_const_mul`, `isDiscNormalized_iff_bergmanNorm_eq_one`, `differentiableOn_of_hasSum`.
