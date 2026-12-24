# Referee rv2: modules M05–M09 (Tensor, Polydisc, DivisorFun, Dirichlet, HilbertForm)

Read: `Defs.lean` and the five Lean files in full, `blueprint/M02`, `M05`–`M12`, PDF pp. 689–700 as images, NOTEBOOK. M01, M02, M04 taken as true.

## Verdict

| Module | Statements | Written proof |
|---|---|---|
| M05 Tensor | true; two unused hypotheses to remove (T1) | correct and complete |
| M06 Polydisc | all true, faithful | correct; small completions P1–P4 |
| M07 DivisorFun | all true; two hypotheses to weaken (D1, D2) | correct |
| M08 Dirichlet | all true, faithful | correct, all constants checked |
| M09 HilbertForm | all true; stronger than the paper | correct; one boundary point to write (H1) |

**No blocker. No major.** Everything below is minor, but T1, D1, D2 change statements, so they should be done before freezing.

## Findings

### M05
* **T1, minor (do before freezing), `eLpNorm_dilate_le`.** `hμ`, `hν` are not used. The proof uses only Tonelli, Minkowski for `ℝ≥0∞`-valued functions and `h`; nothing needs finite norms, so the statement stays true for arbitrary probability measures. *Fix:* delete `(hμ : …) (hν : …)`.
* Checked: `K i = ∞` is harmless. `K i ≥ 1` for all `i` from `h` with `P = 1` (probability measures, `0 < p ≤ q`), so `∏_{V} K ≤ ∏_s K` also if some `K i = ∞`; with the convention `∞·0 = 0` each step is valid as written. For the constant use `lintegral_const_mul` (measurable function), not `lintegral_const_mul'` (finite constant).
* **T2, minor.** `Tensor.lean` imports `Sphere` and `Inclusion`, while README and M05 say it depends on nothing. *Fix:* import only Mathlib and the Minkowski file of Tau Ceti (`TauCeti.MeasureTheory.Integral.MinkowskiIntegral`), and move the two imports to `Polydisc.lean`. Name of the lemma confirmed: `lintegral_Lp_lintegral_le`, needs `AEMeasurable (uncurry f)`, `1 ≤ p`.

### M06
* **Step 8 (`ae_eq`) is correct.** (i) contraction by M05 with `p = q`, `K = 1`; (ii) uniform convergence, only the coordinates in `P.vars` matter, so uncountable `ι` is not a problem; (iii) dominated convergence with `|R_{k,κ}| ≤ B c_β(κ)^{1/2}`. The order of the choices (`K`, then `S`, `r`, then `k → ∞`) is right. For `p < 1` the constants of the quasi-triangle inequality are fixed, so it still closes.
  * **P1, minor.** The case `r = 0` in (i) (it is needed for every `i ∉ S`): "monotone means" is not in the library. *Fix:* use `enorm_apply_le_bergmanNorm` at `w = 0`: `‖f 0‖ₑ ≤ bergmanNorm α p f`, and the left side is the norm of the constant `f 0`.
  * **P2, minor.** In (iii), `c_β(j) ≥ 1` for `β ≥ 1`, so `c_β(κ)^{1/2} ≤ c_β(κ)` and `∑_{κ∈ℕ^S} c_β(κ) r^{|κ|} = (1-r)^{-β|S|}` by `hasSum_binomCoeff`. No growth estimate is needed.
* **Step 11 (`summable`) is correct.** `2/β = p/α` for `p ≤ 2`, and `β = α` for `p ≥ 2`; `β ≥ α ≥ 1`.
  * **P3, minor.** "Fatou for sums" over `ι →₀ ℕ` (perhaps uncountable) can be avoided: for each finite set `A` of indices `∑_A |a_κ|²/c_β(κ) = lim_k ∑_A |P_{k,κ}|²/c_β(κ) ≤ lim ‖P_k‖²_{α,p}`; then the supremum over `A`. The same for `P_{k,κ} - a_κ` (limit in `l` of `P_k - P_l`).
* **`exists_map` is true as stated**, and `hb` is satisfied in all the uses: `T = id` (`b = a`); dilations (`b_κ = a_κ r^κ`); `T = E` in M12 (`(E P)_l = P_{κ(l)}/c_2(κ(l))`). In each case a coefficient of `T P` is a multiple of one coefficient of `P`. `hb` over all sequences is stronger than what the proof needs (only the sequence of `hF`), but it is easy to check. No condition on `α`, `β` is missing: `bergmanMeasure` is a probability measure for all real `α`. `‖F‖ < ∞`, so `C·‖P_k‖ → C·‖F‖` is legitimate.
* **P4, minor, interfaces.** Facts proved inside M06 and used by M10–M12 have no statement, so they would be proved twice. *Fix:* add to `Polydisc.lean`
  * `theorem polyNorm_polyFun_lt_top (hp : 0 < p) (P : MvPolynomial ι ℂ) : polyNorm α p (polyFun P) < ∞`
  * `theorem polyNorm_dilate_le (hα : 1 ≤ α) (hp : 0 < p) {r : ι → ℝ} (hr : ∀ i, r i ∈ Icc (0 : ℝ) 1) (P : MvPolynomial ι ℂ) : polyNorm α p (dilate r (polyFun P)) ≤ polyNorm α p (polyFun P)` (M06.8(i); M10 quotes it as "the dilation of M06.8")
  * `theorem multiCoeff_pos (hα : 0 < α) (κ : ι →₀ ℕ) : 0 < multiCoeff α κ`
* Step 4 mentions "`integral_infinitePi_prod`-type lemma": there is none with this name. Use `infinitePi_map_restrict` and the product formula for `Measure.pi`, or `iIndepFun.integral_prod_eq_prod_integral`.
* The other statements, checked for junk values:
  * `enorm_polyFun_le`, `summable`: `hz2` is necessary (otherwise the `tprod` is the junk value `1`). With it the product is multipliable and all factors are `≥ 1`.
  * `polyNorm_le_polyNorm` at `α = β = 1` forces `p = q`. `ae_eq_tsum`: `α > 1` and `[Finite ι]` are both needed.
  * `dilate_contractive_iff`: true for `ι` empty (both sides hold). `dilate_bounded`: for `p = q` no exceptional index exists.
  * `not_dilate_bounded`: ratio `(2/(nq+2))^{1/q}((np+2)/2)^{1/p} ~ c·n^{1/p-1/q} → ∞` ✓.
  * `tendsto_polyNorm`: `eLpNorm` is `∞` for non-measurable functions in this Mathlib (definition read), so `F` is a.e. strongly measurable.
  * Quotients by `ENNReal.ofReal (multiCoeff α κ)`: always positive for `α ≥ 1`.

### M07
* **D1, minor (do before freezing), `sum_sum_mul_le_of_schur`.** `hg : ∀ i, 0 < g i` fails in the use in M09 if the index is `ℕ`: `g(n) = √(n/d(n))(1+log n)` is `0` at `n = 0`. *Fix:* put the hypotheses on `s` and drop `hx`, `hy`, which are not needed:
  `(hK : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ K i j) (hsymm : ∀ i ∈ s, ∀ j ∈ s, K i j = K j i) (g : κ → ℝ) (hg : ∀ i ∈ s, 0 < g i)`, no `hx`, `hy`. This version is **proved** in `scratch/rv2_schur.lean` (compiles, standard axioms); the proof can be copied.
* **D2, minor (do before freezing), `sum_divisorFun_div_le`, `sum_divisorFun_add_one_le`.** True for `1 ≤ x`: Rankin works for `x > 1`, and for `x = 1` the left sides are `1 ≤ e`. *Fix:* `(hx : 1 ≤ x)`. Then the separate case `m = 1` in M08 disappears.
* Rankin's bound for `x ≥ 2` is correct: `n^{-1} = n^{-s}n^{1/L}`, `n^{1/L} ≤ x^{1/log x} = e`, `ζ(1+1/L) ≤ 1+L`. Numerically (`n ≤ 2·10⁵`, `α ∈ {0, 0.5, 1, 2, 3, 3.9}`) the quotient of the two sides is at most `0.41`, for both lemmas.
* `sum_divisorFun_block_le`: `x = exp(2^{j+1}-1) ≥ e`, `1+log x = 2^{j+1}` ✓. `(19)`: the value at `0` is `d_α(0)·0^{-s} = 0`, as `eulerProduct_hasProd` requires ✓; `α = 0` ✓. `divisorFun_natCast`: `k = 0` ✓. `divisorFun_four_le`: `n = 0` gives `1 ≤ 1` ✓. `divisorFun_two` needs `n ≠ 0` ✓ (`d_2(0) = 1`, but `0` has no divisors in Lean).
* `hasSum_abs_moebius`: in Tau Ceti, `TauCeti/NumberTheory/LSeries/Moebius.lean`: `riemannZeta_eq_mul_LSeries_moebius_sq`, `LSeriesSummable_moebius_sq_iff`; use `|μ| = μ²` and `riemannZeta_ne_zero_of_one_lt_re`.

### M08
* **(21)** ✓: exponent `α/p = 2/p`, `∏(1-p^{-2σ})^{-1} = ζ(2σ)`.
* **Cayley map** ✓: `s+1/2 = 2/(1+z)`, `Re s-1/2 = (1-|z|²)/|1+z|²`, `|𝒯'|² = 4/|1+z|⁴`, so the density is `(α-1)/π·x^{α-2}4^{α-1}|s+1/2|^{-2α}`. The total mass is `1` numerically for `α = 1.5, 2, 3.3, 4`. The singular point `z = -1` is outside the open disc. `Measure.map` needs `Measurable cayley`: true, a quotient of measurable functions.
* **`lintegral_halfPlane_le`** ✓. All steps verified:
  * weight: `|s+1/2|^{-8} ≤ (1+x)^{-6}(1+t²)^{-1}`; `∫e^{-iut}dt/(1+t²) = πe^{-|u|}`;
  * `x`-integral: `min(1, 2/L³) ≤ 16(1+L)^{-3}`;
  * Schur weight: `K(m,n)g(m)/g(n) = d_4(n)(mn)^{-1/2}(min/max)(1+log mn)^{-3}`; `n ≤ m` gives `≤ e`; the block `k` gives `e·2·8·2^{-k/2} = 16e·2^{-k/2}`. Numerically the sums (`n ≤ 2·10⁵`) are `≤ 1.8`, the bound is `151`.
  * RHS `= ∞`: `C ≥ 1` ✓. RHS `< ∞`: the series converges absolutely for `Re s > 1/2`, so there is no junk `tsum` ✓.
  * Library: `TauCeti … charFun_cauchyMeasure` is the Fourier transform that is needed.
* **Theorem 11** ✓: `0 < p^{-ε} < 1`, finitely many exceptional primes since `p^{-ε} → 0`; the use of `ae_eq` in (⇒) is right (`α = 2`, exponent `q`). The base `0` of the `cpow` is never evaluated.
* **Theorem 12 without Möbius factor for all `0 < p ≤ 2`** ✓. It is the inclusion `(α,p) = (2,p) → (β,q) = (4/p, 2)`: `q/β = p/2 = p/α`, `β ≥ 2`. Numerical test in one variable: 1500 random polynomials for each `p ∈ {0.3, 0.7, 1, 1.3, 1.5, 1.8, 1.95}`; the largest quotient is `1 - 3·10⁻¹¹`.
* **S1, minor, faithfulness.** The paper calls (21) *sharp*; Lean has only the inequality. *Fix:* either add the extremal function (`F = ∏_p(1-p^{-s̄}z_p)^{-4/p}`, for which both sides are `ζ(2σ)^{4/p}`), or write in the docstring and in the README that the sharpness is stated only for one variable (`exists_enorm_apply_eq_bergmanNorm`).

### M09
* `symbolPairing_mul`, `symbolPairing_hilbertSymbol`, `integral_zeta_sq` ✓. Casts read as intended (checked with `pp.numericTypes`): `(n+2).divisors` in `ℕ`, `√(n+2)` and `log(n+2)` in `ℝ`. `ρ(1) = 1/0 = 0` ✓. `Re(s+σ) > 1` on the domain ✓.
* **Boundedness** ✓. `K g(m)/g(n) = (d(n)/n)(X/Y)log^{-2}(mn)`; `((2+log 2)/log 2)² = 15.1 ≤ 16`; block `≤ 64e·X2^j/(X+2^j)²`; `∑_j min(2^j/X, X/2^j) ≤ 4` for `X ≥ 1`. The numerical sums (`n ≤ 2·10⁵`) are `≤ 5.0`; the bound is `696`.
* **Theorem 16** ✓: `3 log n ≥ 1+log n` for `n ≥ 2`; `k(n)² = 1/(n log⁴n)`; block `81e·2^{(j+1)β-4j}`; `β = 4/p < 4` exactly when `p > 1`. Monotonicity in `p` has the right direction.
* **Non-compactness** ✓: `h_{kk} ≥ 64^{-k}·81·64^{2k}/(4·64·64^k) = 81/256`; `h_{kl} ≤ 4C²8^{-|k-l|}`, `C = 64e`; `s = 7` is enough. The choice `g = ∑c̄_jF_j` gives `∑|c_j|²h_{jj}` on the diagonal, and `∑_{i≠j}|c_i||c_j|h_{ij} ≤ (c₀/2)∑|c_j|²` by symmetry. `K` may be unbounded: only `K(f) = 0` is used, and `c ≠ 0` implies `f ≠ 0`, so one can normalise. The constant `c₀/(2C)` does not depend on `K`.
  * **H1, minor.** Lower bound of `S_k`, boundary: "taking `x` slightly smaller" is not a finished argument. *Fix:* at most one integer `n` satisfies `1+log n = 8^{k+1}`, and its term is `d(n)/n ≤ 1`; so `S_k ≥ ¼(8^{k+1}-1)² - e64^k - 1 ≥ (49/4-e)64^k - 1 ≥ 9·64^k`, because `49/4-e > 9.53` and `64^k ≥ 64`.
  * **H2, minor.** Delete the stale words "`A = 8^s` below".
  * **H3, minor.** `d(n)` is the number of pairs `(a,b)` with `ab = n`, and `∑_{a≤y}1/a ≥ log y` for real `y ≥ 1` with `a ≤ ⌊y⌋`: say it, since `√x` is not an integer.
* **S2, minor, faithfulness.** (24) is defined in the paper for `f, g ∈ 𝒜²₀`; the Lean identity is for polynomials, and the form on the whole space is the extension by density. Enough for the theorem; say it in the docstring of `symbolPairing_hilbertSymbol`.

## Paper
NOTEBOOK items 7–12 on these pages are right; I checked again (20), Lemma 9, `H¹`/`A¹` on p. 697 and `φ ∉ H²` on p. 698 (`∑_{n≤x}d(n)²/n ~ log⁴x/(4π²)`, so each block `log n ~ 2^j` contributes a constant to `∑d(n)²/(n log⁴n)`). No new mistake of the paper found on pp. 690–698.

## Checks run
`scratch/rv2_num.py` (Rankin, both Schur sums, `x`-integral, lower bound), `scratch/rv2_incl.py` (Theorem 12, mass of the half-plane measure, Lemma 9), `scratch/rv2_pp.lean` (casts), `scratch/rv2_schur.lean` (proof of D1). The numerical sums are truncated at `n = 2·10⁵`: they support the estimates, which I verified by hand; they do not prove them. T1 and D2 are checked by hand, not in Lean.
