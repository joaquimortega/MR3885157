# M06: the polydisc (`Polydisc`)
Polynomials `P : MvPolynomial ι ℂ`; `‖P‖_{α,p}` = `polyNorm α p (polyFun P)` is always finite (bounded function, probability measure).

1. **`exists_dilate_polyFun`**: `Q = ∑ monomial κ (P_κ r^κ)`.
2. **`polyNorm_le_polyNorm`**: `eLpNorm_dilate_le` with `r = 1`, `K = 1`, `s = ∅`; the one-variable inequality is `bergmanNorm_le_bergmanNorm` for a polynomial, with `bergmanNorm_eq_of_continuousOn`.
3. **`tendsto_polyNorm_one`**: by `bergmanMeasure_eq_map`, for `α > 1` `𝐦_α` is the law of `(√(1-x_i^{1/(α-1)})ζ_i)_i` under `Ω = infinitePi (dx × m₁)` (`infinitePi_map_pi` for a product of maps). For a.e. point all `x_i ∈ (0,1)` for `i ∈ P.vars` and the integrand
   `|P(…)|^p` tends to `|P(ζ)|^p` as `α → 1⁺`, bounded by a constant: dominated convergence. The law of `ζ` is `𝐦₁`.
4. **`polyNorm_two_sq_polyFun`**: the monomials are orthogonal and `∫|z^κ|²d𝐦_α = ∏∫|z|^{2κ_i}dm_α = 1/c_α(κ)`, `∫z^κ conj(z^λ) = 0` for `κ ≠ λ` (one variable: rotation invariance, `∫z^j z̄^k dm_α = 0`, `j ≠ k`). The integral of a finite product over `infinitePi`: `integral_infinitePi_prod`-type lemma, or restrict to finitely many
   variables as in M05. Expand the finite double sum.
5. **`exists_enorm_coeff_le`**. Let `β = α`, if `p ≥ 2`, and `β = 2α/p` if `p < 2`. By 2, `‖P‖_{β,2} ≤ ‖P‖_{α,p}` (`2/β ≤ p/α`; for `p ≥ 2` use `eLpNorm_le_eLpNorm_of_exponent_le`, probability measure). By 4, `|P_κ|² ≤ c_β(κ)‖P‖²_{β,2}`. **This `β` is used below.**
6. **`memBergmanPoly`** clear. **`exists_isPowerSeries`**: choose `P_k` with `‖F-P_k‖ < 1/(k+1)`; `P_k - P_l` is small in norm (quasi-triangle inequality), so by 5 the coefficients are Cauchy.
   **`isPowerSeries_polyFun`**: constant sequence. **`tendsto_polyNorm`**: for `p ≥ 1` triangle inequality; for `p < 1` use `|‖F‖^p - ‖P_k‖^p| ≤ ‖F-P_k‖^p` for `∫|·|^p`. (`F` has finite norm; it is a.e. strongly measurable because `F - P_k` is, for large `k`.)
7. **Uniqueness of the coefficients** (`unique`): `P_k - P'_k → 0` in norm, so by 5 `a = b`.
8. **`ae_eq`** (the coefficients determine the function). `R_k = P_k - P'_k`: `R_k → F-G` in norm, all the coefficients of `R_k` tend to `0`; to prove `‖R_k‖_{α,p} → 0`. For a finite `S ⊂ ι`, `r < 1` let `T_{S,r}P(z) = P((r z_i)_{i∈S},(0)_{i∉S})`: a dilation.
   (i) `‖T_{S,r}P‖_{α,p} ≤ ‖P‖_{α,p}`: `eLpNorm_dilate_le` with `p = q`, `K = 1`; one variable: `‖f(r·)‖_{α,p} ≤ ‖f‖_{α,p}` for `r ∈ [0,1]` from the definition of `bergmanNorm` (`r = 0`: `enorm_apply_le_bergmanNorm` at `w = 0`). This is `polyNorm_dilate_le`.
   (ii) for fixed `P`, `‖T_{S,r}P - P‖ → 0` along `S = P.vars`, `r → 1` (uniformly on the polydisc).
   (iii) for fixed `S`, `r < 1`: `‖T_{S,r}R_k‖_{α,p} → 0` as `k → ∞`: the norm is at most `∑_{κ∈ℕ^S}|R_{k,κ}|r^{|κ|}`, `|R_{k,κ}| ≤ B c_β(κ)^{1/2}` by 5 (`B` a bound of the norms), `∑_{κ∈ℕ^S}c_β(κ)^{1/2}r^{|κ|} < ∞` (`c^{1/2} ≤ c`, as `c_β ≥ 1`, and a product of `|S|` one-variable series, `hasSum_binomCoeff`), dominated convergence.
   Given `η`, fix `K` with `‖R_k-R_K‖ ≤ η` for `k ≥ K`, then `S`, `r` with `‖T R_K - R_K‖ ≤ η`; `‖R_k‖ ≲ ‖R_k-R_K‖+‖R_K-TR_K‖+‖T(R_K-R_k)‖+‖TR_k‖ ≲ 3η+‖TR_k‖`. So `‖F-G‖ = 0`. ∎
9. **`exists_map`**. `T(P_k)` is a Cauchy sequence in `L^q(𝐦_β)`: it converges to some `G` in `L^q` (complete also for `q < 1`: a subsequence with `∑∫|Q_{k+1}-Q_k|^q < ∞` converges a.e., because `(∑|x_j|)^q ≤ ∑|x_j|^q`, and Fatou; for `q ≥ 1` `Lp` is complete). The coefficients converge to `b`
   by `hb`. Norm: `tendsto_polyNorm`. (`P_k - P_l` is a polynomial and `T` is linear.)
   **`exists_inclusion`**: `T = id`, `C = 1`. **`lemma8`**: `(α,p,β,q) = (2,1,4,2)`. **`exists_dilate`**: `T` = dilation of 1.
10. **`enorm_polyFun_le`**. On finitely many variables, induction with Fubini: for fixed other variables (6) gives `|P(z₁,z')|^p ≤ (1-|z₁|²)^{-α}∫|P(ζ,z')|^p dm_α(ζ)`; integrate the inequality for `z'`. The product over `P.vars` is at most `∏'_i(1-|z_i|²)^{-1}`: multipliable since `∑|z_i|² < ∞`
    and all `|z_i| < 1` (only finitely many `|z_i|² > 1/2`), and all factors are `≥ 1`.
11. **`summable`**. `β` as in 5. `∑_κ|a_κ|²/c_β(κ) ≤ liminf‖P_k‖²_{β,2} ≤ ‖F‖²_{α,p}` (Fatou for sums), `∑_κc_β(κ)|z^κ|² = ∏_i(1-|z_i|²)^{-β} < ∞` (finite products and suprema over finite `S`; `hasSum_binomCoeff`). Cauchy-Schwarz: absolutely convergent. Moreover `P_k(z) → ∑a_κz^κ`: `P_k` is Cauchy in the norm
    `(β,2)`, so `∑_κ|P_{k,κ}-a_κ|²/c_β(κ) → 0` (Fatou again). Then 10 for `P_k` and `tendsto_polyNorm`.
12. **`ae_eq_tsum`**: a subsequence of `P_k` converges a.e. to `F`; for a.e. `z`, `|z_i| < 1` for all `i` (`α > 1`, finite `ι`), and `P_k(z) → ∑a_κz^κ` by 11.
13. **`polyNorm_two_sq`**: `‖P_k‖² → ‖F‖²`, and `∑|P_{k,κ}-a_κ|²/c_α(κ) → 0` gives `‖P_k‖² → ∑|a_κ|²/c_α(κ)`. **`exists_isPowerSeries_two`**: choose finite sets `s_1 ⊂ s_2 ⊂ …` of indices with tails `< 1/k²`; the partial sums `P_k` are Cauchy; limit as in 9; for `κ` with `a_κ ≠ 0` eventually `κ ∈ s_k` because the tail is `≥ |a_κ|²/c`, otherwise.
14. **Lemma 9.** (⇐) `eLpNorm_dilate_le` with `K = 1` and Theorem 6 (`n = 3`, `α = 2`). (⇒) for polynomials in the variable `i` the inequality is the one-variable one (the law of `z_i` is `m₂`): `le_sqrt_of_contractive`. **`dilate_bounded`**: for `i` in the exceptional set, `r_i < 1`, and (6) gives
    `|f(r_iw)| ≤ (1-r_i²)^{-2/p}‖f‖_{2,p}`, so `K_i = (1-r_i²)^{-2/p}`. **`not_dilate_bounded`**: `P = X_i^n`: `‖z^n‖_{2,p} = (2/(np+2))^{1/p}`; the quotient of the norms is `(2/(nq+2))^{1/q}((np+2)/2)^{1/p} → ∞` since `1/p > 1/q`.

## Implementation notes
Files: `Polydisc/Basic.lean` (polynomials, orthogonality, steps 1-5, sums of `c_α(κ)`), `Polydisc/Lp.lean` (`L^p` for all `0 < p < ∞`), `Polydisc.lean` (the public statements, steps 6-14).
`twoExp α p = max α (2α/p)` is the `β` of step 5.
* **4.** Orthogonality uses `infinitePi_map_restrict` and the one-variable moments; `∫ w^j w̄^k dm_α = 0` by rotation invariance of the circle measure, `= 1/c_α(j)` from `bergmanNorm_two_sq`.
* **6, 8.** One inequality for all `0 < p`: `‖f+g‖^{min p 1} ≤ ‖f‖^{min p 1} + ‖g‖^{min p 1}` (`eLpNorm_rpow_min_add_le`); no quasi-triangle constants.
* **9.** Completeness for all `0 < p` (`exists_tendsto_eLpNorm_of_cauchy`): Chebyshev and Borel-Cantelli give an a.e. convergent subsequence, then Fatou.
* **10.** No induction with Fubini. `eLpNorm_dilate_le` with `μ_i` the Dirac mass at `z_i` (at `0` outside `P.vars`), `ν_i = m_α`, `q = p`, `K_i = (1-|z_i|²)^{-α/p}`; `infinitePi` of Dirac masses is the Dirac mass.
* **11.** The convergence `P_k(z) → ∑ a_κ z^κ` is the bound of the series applied to `F - P_k`, whose coefficients are `a - P_k`; no second Fatou.
  Fatou over the indices is replaced by finite sets of indices.
* **13.** The upper bound uses Minkowski's inequality on the support of `P_k` (`ENNReal.Lp_add_le`). In the construction the sets `s_k` need not be increasing.
* **8.** The bound of the norms of `R_k` is obtained from the fact that `R_k` is a Cauchy sequence,
  not from its limit `F - G`; and `‖F - G‖ = 0` follows from `‖R_k‖ → ‖F - G‖`. The three steps are
  private lemmas: bounded, then the dilation argument, then the theorem.
* **3.** The points of the polydisc are written with radial and angular variables for every `α > 1`;
  the pointwise limit of the radius factor is computed factor by factor of each monomial.
* The inclusions, the contractivity of dilations and the norm (17) on polynomials have their public
  names (`polyNorm_le_polyNorm`, `polyNorm_dilate_le`, `polyNorm_two_sq_polyFun`) in
  `Polydisc/Basic`.
