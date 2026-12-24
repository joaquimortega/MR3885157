# M09: Theorems 13 and 16 (`HilbertForm`)
`ρ(n) = d(n)/(√n log²n)` for `n ≥ 2`; `hilbertSymbol 0 = 1/(1·0) = 0`. For `n ≥ 2`, `ρ(n)/d(n) = 1/(√n log²n) =: k(n)`, `k(1) = 0`.
* `symbolPairing_mul`: linearity; the coefficient of `f g` at `μ` is the sum over `κ+λ = μ`; `primeProd (κ+λ)` is the product; `c_2(κ) = d(primeProd κ)`.
* `symbolPairing_hilbertSymbol`: linear in `f`; for the monomial with `n = primeProd κ ≥ 2`, `polyFun f (bohrPoint σ) = n^{-σ}` and `∫_{1/2}^∞n^{-σ}(σ-1/2)dσ = n^{-1/2}/log²n` (Gamma integral `∫₀^∞xe^{-cx}dx = c^{-2}`).
* `integral_zeta_sq`: `ζ(s+σ)²-1 = ∑_{n≥2}d(n)n^{-s-σ}` (`Re(s+σ) > 1`; `d = 1*1`, Mathlib `LSeries` or (20)); `∑_n∫|…| = ∑d(n)n^{-Re s-1/2}/log²n < ∞`: `integral_tsum`/`hasSum_integral_of_summable_integral_norm`.
* **Bounded.** By `symbolPairing_mul` and `|a_m| = √d(m)x_m`, `‖f‖² = ∑x_m²`: `|H(fg)| ≤ ∑_{m,n}K(m,n)x_my_n`, `K = √(d(m)d(n))k(mn)`. Schur test: we need `sup_m∑_nK(m,n)g(m)/g(n) < ∞`. Take
  `g(n) = √(n/d(n))(1+log n)`: `K(m,n)g(m)/g(n) = √(d(m)d(n))(mn)^{-1/2}log^{-2}(mn)·√(m/d(m))√(d(n)/n)(1+log m)/(1+log n) = (d(n)/n)(1+log m)/(1+log n)log^{-2}(mn)` ✓.
  `X = 1+log m`, `Y = 1+log n`; for `mn ≥ 2`: `log mn ≥ (log 2/(2+log 2))(X+Y)`, so `log^{-2}(mn) ≤ 16(X+Y)^{-2}`. On the block `2^j ≤ Y < 2^{j+1}`: `∑d(n)/n ≤ e4^{j+1}`, contribution `≤ 64e·X2^{j}(X+2^j)^{-2} ≤ 64e·min(2^j/X, X/2^j)`; sum over `j ∈ ℕ` `≤ 4·64e`.
  So `hankelNorm 2 hilbertSymbol ≤ C`.
* **Theorem 16.** `functionalNorm` is nonincreasing in `p` (`‖P‖_{2,p'} ≤ ‖P‖_{2,p}` for `p' ≤ p`), so let `1 < p < 2`, `β = 4/p ∈ (2,4)`. `⟨P,φ⟩ = ∑_{n≥2}a_nk(n)`; Cauchy-Schwarz with `∑|a_n|²/d_β(n) ≤ ‖P‖²_{2,p}` (`polyNorm_le_polyNorm` to `(β,2)` and (17)): the norm is at most
  `(∑_{n≥2}d_β(n)/(n log⁴n))^{1/2}`. `log n ≥ (1+log n)/3` for `n ≥ 2`; block `j`: `≤ 81·e2^{(j+1)β}2^{-4j}`; `β < 4`: convergent.
* **Not compact.** `B_k = {n ≥ 2 : 8^k ≤ 1+log n < 8^{k+1}}`, `k ≥ 1`. `S_k = ∑_{B_k}d(n)/n` satisfies `c64^k ≤ S_k ≤ C64^k`: upper bound from `sum_divisorFun_div_le`; lower: `∑_{n≤x}d(n)/n ≥ (∑_{a≤√x}1/a)² ≥ ¼log²x`, so with `log x = 8^{k+1}-1` (use integers `≤ x`)
  `S_k ≥ ¼(8^{k+1}-1)² - e64^k ≥ (¼·49-e)64^k ≥ 9·64^k` (`8^{k+1}-1 ≥ 7·8^k`; at most one integer has `1+log n = 8^{k+1}` exactly and its term is `d(n)/n ≤ 1`; so `S_k ≥ (49/4-e)64^k-1 ≥ 9·64^k`; `∑_{a≤y}1/a ≥ log y` for real `y ≥ 1`, used with `y = √x`).
  `f_k = 8^{-k}∑_{n∈B_k}(d(n)/√n)z^{κ(n)}`: `‖f_k‖² = 64^{-k}S_k ≤ C`. `h_{kl} = H(f_kf_l) = 8^{-k-l}∑_{m∈B_k,n∈B_l}(d(m)d(n)/(mn))log^{-2}(mn)`: positive; `h_{kk} ≥ 64^{-k}S_k²(2·8^{k+1})^{-2} ≥ c₀ > 0`; for `k > l`: `log mn ≥ log m ≥ 8^k/2`, so `h_{kl} ≤ 8^{-k-l}C²64^{k+l}·4·64^{-k} = 4C²8^{l-k}`.
  Choose `s` with `∑_{j≠0}4C²8^{-s|j|} ≤ c₀/2` and use only `F_j = f_{sj}`, `j ≥ 1`. For complex `c_1,…,c_R`, `f = ∑c_jF_j`, `g = ∑c̄_jF_j`: `|H(fg)| ≥ ∑|c_j|²h_{jj} - ∑_{i≠j}|c_i||c_j|h_{ij} ≥ (c₀/2)∑|c_j|²`, `‖f‖² = ‖g‖² ≤ C∑|c_j|²` (disjoint supports).
  Given `K` of finite rank, take `R > rank K`: the vectors `K(F_1),…,K(F_R)` are linearly dependent, so there is `c ≠ 0` with `K(f) = 0`; then `|H(fg)-K(f,g)| = |H(fg)| ≥ (c₀/2C)‖f‖‖g‖`. Normalise `f`, `g`. The constant `c₀/(2C)` does not depend on `K`. ∎ (The paper uses the reproducing kernels `k_ε`; this needs no weak convergence.)

## Implementation notes
* Files: `HilbertForm/Basic` (the matrix of the form, blocks), `HilbertForm/Bounded` (boundedness, Theorem 16), `HilbertForm/NonCompact`.
* Schur test: `log mn ≥ (X+Y)/4` for `mn ≥ 2`; the sum of `min(2^j/X, X/2^j)` over `j` is at most `4`.
* Theorem 16 is proved with the exponent `min p (3/2)`.
* Non-compactness: the lower bound of `S_k` subtracts the sum up to `exp(8^k - 1)` from the sum up to `exp(8^{k+1} - 2)`, so the boundary point `1 + log n = 8^{k+1}` does not occur. The sparseness `t` of the subsequence `F_j = f_{tj}` is obtained from a limit, not computed. `f_k` is normalised as in the text, `h_{kk} ≥ 81/256`, constant `c = (81/512)/(64e)`.
* Boundedness and Theorem 16 are proved in `HilbertForm/Bounded`, non-compactness in
  `HilbertForm/NonCompact`, under the names of the theorems.
