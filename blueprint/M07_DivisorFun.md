# M07: divisor functions (`DivisorFun`)
* **File `MultiCoeff`** (general `ι`, used in M06, M07, M10-M12): `multiCoeff_pos` (product of `binomCoeff_pos`), `multiCoeff_one` (`c_1(k) = 1`), `sum_antidiagonal_multiCoeff` (the antidiagonal of `μ` is the product over `i ∈ μ.support` of the antidiagonals of `μ i`; `Finset.prod_sum`; or induction on `μ` with `Finsupp.induction`, adding a new variable), `multiCoeff_four_le` (`c_4(k) = (k+1)(k+2)(k+3)/6 ≤ (k+1)³`, product).
* `bijOn_primeProd`: `n ↦ n.factorization` with the primes as a subtype (`Nat.factorizationEquiv` or `Nat.eq_of_factorization_eq`). For `n = primeProd κ`, `n.factorization p = κ p`.
* `divisorFun_primeProd`: product over the same exponents. `divisorFun α 1 = 1`; also `divisorFun α 0 = 1` (junk).
* (19): `divisorFun α` is multiplicative on coprime integers, `d_α(p^k) = c_α(k) ≥ 0`; `EulerProduct.eulerProduct_hasProd` for `n ↦ d_α(n)n^{-s}`; local factor `∑_kc_α(k)p^{-ks} = (1-p^{-s})^{-α}`; `∏(1-p^{-s})^{-α} = (∏(1-p^{-s})^{-1})^α = ζ(s)^α`.
  Summability first: partial products over the primes `≤ N` bound the sums over `n ≤ N` (nonnegative terms), and the products are bounded by `ζ(s)^α` as `α ≥ 0`.
* (20): for `l = primeProd κ` the divisors `m | l` are `primeProd κ'`, `κ' ≤ κ` (`Finsupp.antidiagonal`); this is `sum_antidiagonal_multiCoeff`. Or multiplicativity: both sides are multiplicative and agree at prime powers (`Nat.divisorsAntidiagonal_prime_pow`).
* `divisorFun_two`: `c_2(k) = k+1`, `Nat.card_divisors`. `divisorFun_natCast`: induction on `k` with (20), `β = 1`, `d_1 = 1`; `k = 0`: `d_0(1) = 1`, `d_0(n) = 0` for `n > 1`; the empty product is `1`. `divisorFun_of_squarefree`: exponents `1`, `c_α(1) = α`, `Ω(n) = ω(n)`.
* `divisorFun_four_le`: `multiCoeff_four_le`.
* `sum_divisorFun_div_le` (Rankin): `x = 1`: `1 ≤ e`; else `L = log x > 0`, `s = 1+1/L`; for `1 ≤ n ≤ x`, `n^{-1} = n^{-s}n^{1/L} ≤ e·n^{-s}`. So the sum is at most `e∑d_α(n)n^{-s} = eζ(s)^α ≤ e(1+1/(s-1))^α = e(1+L)^α` (`ζ(s) ≤ 1+∫₁^∞t^{-s}dt`).
* `sum_divisorFun_add_one_le`: by (20) `d_{α+1}(n) = ∑_{m|n}d_α(m)`; `∑_{n≤x}d_{α+1}(n) = ∑_{m≤x}d_α(m)⌊x/m⌋ ≤ x∑_{m≤x}d_α(m)/m`.
* `sum_divisorFun_block_le`: `s ⊂ {1 ≤ n ≤ x}` with `1+log x = 2^{j+1}`, `x = exp(2^{j+1}-1) ≥ e ≥ 2`.
* `sum_sum_mul_le_of_schur`: Cauchy-Schwarz with `K x_iy_j = [K^{1/2}(g_i/g_j)^{1/2}x_i][K^{1/2}(g_j/g_i)^{1/2}y_j]`: `(∑∑)² ≤ (∑_ix_i²∑_jKg_i/g_j)(∑_jy_j²∑_iKg_j/g_i) ≤ C²∑x_i²∑y_j²`. (`C ≥ 0` if `s` is not empty; if `s = ∅` both sides are `0`.)
* `hasSum_abs_moebius`: `|μ|` is the indicator of the square-free integers; Euler product `∏(1+p^{-s}) = ∏(1-p^{-2s})/(1-p^{-s})` (look for it in `TauCeti/NumberTheory` first: `squarefree`, `riemannZeta (2 * s)`); or: every `n` is `k²m` with `m` square-free in one way, so `ζ(2s)∑|μ(m)|m^{-s} = ζ(s)`.

## Implementation notes
* `TauCeti.NumberTheory.LSeries.Moebius` is not compiled in the shared store (the build of its
  dependencies fails with "read-only file system"). `hasSum_abs_moebius` is therefore proved in
  `DivisorFun` with the Euler product of `|μ|` (private `hasProd_abs_moebius`, after
  `TauCeti.LSeries_moebius_sq_eulerProduct_hasProd`).
* `sum_antidiagonal_multiCoeff`: bijection of the antidiagonal of `μ` with the product over
  `μ.support` of the antidiagonals, then `Finset.prod_sum`.
* (19) and (20): partial sums are bounded with
  `EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_tsum`. (20), and with it
  `sum_divisorFun_add_one_le`, goes through `d_α` as a multiplicative `ArithmeticFunction`.
* `divisorFun_pos` (`d_α(n) > 0` for `α > 0`) is public and used by the modules M08 and M09.
