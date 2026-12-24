# M08: Dirichlet series (`Dirichlet`)
Reindexing: `n ↦ n+1` is a bijection of `ℕ` with the positive integers, `κ ↦ primeProd κ` too (M07); so `∑'_κ g(primeProd κ) = ∑'_n g(n+1)` (`Equiv.tsum_eq`, also `Summable`). `monomialFun κ (bohrPoint s) = (primeProd κ)^{-s}`.
* **(21)**: `IsPowerSeries.summable` with `α = 2` at `z = bohrPoint s`: `|p^{-s}| = p^{-σ} < 1`, `∑p^{-2σ} < ∞` as `2σ > 1`, `∏(1-p^{-2σ})^{-1} = ∑n^{-2σ}` (Euler product).
* **`exists_isBohrLift_lt_enorm_tsum`** (sharpness of (21)). For the primes `q ≤ N` let `f_q` be the extremal function of (6) at `w_q = q^{-s}`, `α = 2`: `f_q(z) = ((1-|w_q|²)/(1-w̄_qz)²)^{2/p}` (principal power, analytic near the closed disc), `‖f_q‖ = 1`, `|f_q(w_q)| = (1-|w_q|²)^{-2/p}`. `F = ∏_{q≤N}f_q(z_q)`: `‖F‖ = 1` (product measure), and `F` is a
  uniform limit on the closed polydisc of polynomials (Taylor polynomials of each factor), so it is in `A^p` with power series `a`, and `∑a_nn^{-s} = F(w) `(limit of the polynomials at the point, M06.11). `|F(w)| = ∏_{q≤N}(1-q^{-2σ})^{-2/p} → ζ(2σ)^{2/p} > c`. (One can also use the polynomials themselves, divided by their norm, for a degree large enough.)
* **`map_cayley_discMeasure`**: change of variables by the injective holomorphic map `𝒯` of `𝔻` onto `ℂ_{1/2}`, `|𝒯'(z)|² = 4/|1+z|⁴`. With `s = 𝒯(z)`: `s+1/2 = 2/(1+z)`, `Re s-1/2 = (1-|z|²)/|1+z|²`. So `(1-|z|²)^{α-2}dA(z) = x^{α-2}|1+z|^{2(α-2)}|1+z|⁴/4 dA(s)`, `|1+z| = 2/|s+1/2|`: `= x^{α-2}4^{α-1}|s+1/2|^{-2α}dA(s)`.
  Inverse: `z = (3/2-s)/(s+1/2)`. (`MeasureTheory.lintegral_image_eq_lintegral_abs_det_fderiv_mul`.)
* **`theorem10_coeff`**: `lemma8` and (17) with `c_4(κ(n)) = d_4(n)`; equality of the coefficients.
* **`lintegral_halfPlane_le`** (Olsen's embedding). If the right sum is `∞`, take `C ≥ 1`. By Fatou (partial sums converge pointwise for `σ > 1/2` by Cauchy-Schwarz and `∑d_4(n)n^{-2σ} < ∞`) it is enough to treat finite sums `n ≤ N` with `C` independent of `N`. Weight: `x = σ-1/2 > 0`, `|s+1/2|² = (1+x)²+t² ≥ max((1+x)²,1+t²)`, so `|s+1/2|^{-8} ≤ (1+x)^{-6}(1+t²)^{-1}`.
  `∫|∑b_nn^{-it}|²dt/(1+t²) = π∑b_mb̄_ne^{-|log(m/n)|} ≤ π∑|b_m||b_n|min(m,n)/max(m,n)` (`charFun_cauchyMeasure`). With `b_n = a_nn^{-1/2-x}` and `∫₀^∞x²(1+x)^{-6}(mn)^{-x}dx ≤ C(1+log(mn))^{-3}` (`≤ ∫x²(1+x)^{-6} ≤ 1`, and `≤ 2/(log mn)³` if `mn ≥ 2`)
  the integral is at most `C∑_{m,n≤N}|a_m||a_n|(mn)^{-1/2}(min/max)(1+log mn)^{-3}`. Put `|a_n| = √d_4(n)x_n`. Schur test (M07) with kernel `K(m,n) = √(d_4(m)d_4(n))(mn)^{-1/2}(min/max)(1+log mn)^{-3}` and weight `g(n) = 1/√d_4(n)`, i.e. to bound
  `Σ(m) = ∑_n d_4(n)(mn)^{-1/2}(min/max)(1+log mn)^{-3}`. With `D(x) = ∑_{n≤x}d_4(n) ≤ ex(1+log x)³` (`sum_divisorFun_add_one_le`, `α = 3`, `x ≥ 1`):
  `n ≤ m`: `m^{-3/2}(1+log m)^{-3}∑_{n≤m}d_4(n)n^{1/2} ≤ m^{-1}(1+log m)^{-3}D(m) ≤ e`. `n > m`: `m^{1/2}∑_{n>m}d_4(n)n^{-3/2}(1+log n)^{-3}`; on `2^km < n ≤ 2^{k+1}m` it is `≤ m^{1/2}(2^km)^{-3/2}(1+log 2^km)^{-3}D(2^{k+1}m) ≤ 16e·2^{-k/2}` (as `1+log 2y ≤ 2(1+log y)`); sum over `k`.
  Here `min/max·(mn)^{-1/2} = m^{1/2}n^{-3/2}` for `n > m`.
* **`theorem10_halfPlane`**: square root of the product of the two previous ones.
* **Theorem 11.** `P_r` with `r_p = p^{-ε}`: `κ.prod r_p^k = (primeProd κ)^{-ε}`. The case `n = 0` of `a n * n^{-ε}` never occurs. Bounded: `r_p < 1` for all `p`, and `r_p > √(p/q)` for finitely many: `dilate_bounded` + `exists_dilate`. Contractive (⇐): `r_p ≤ r_2 = 2^{-ε}`, `dilate_contractive_iff`.
  (⇒): for a polynomial `P`, `F = polyFun P` is the Bohr lift of `a n = P.coeff (κ(n))`; the `G` of the statement equals `dilate r (polyFun P)` a.e. by `IsPowerSeries.ae_eq`; so the contractive inequality holds for polynomials; `dilate_contractive_iff` at the prime `2`.
* **`theorem12`**: `exists_inclusion` with `(α,p,β,q) = (2,p,4/p,2)`: `β ≥ 2`, `2/β = p/2`; then (17), `c_{4/p}(κ(n)) = d_{4/p}(n)`. **`theorem12_moebius`**: `|μ| ≤ 1`.

## Implementation notes
* Files: `Dirichlet/Basic` (reindexing by `κ ↦ primeProd κ`, the Euler product), `Dirichlet/Cayley`, `Dirichlet/Olsen`, `Dirichlet/Sharp`.
* Sharpness of (21): the extremal function is not computed. For each prime in a finite set, `exists_enorm_apply_eq_bergmanNorm` (M01) gives an extremal function, a Taylor polynomial of a dilation of it is nearly extremal, and the polynomial used is the product of these.
* Schur test in Olsen's embedding: the block `n > m` is indexed by `Nat.log 2 ((n-1)/m)`. The `x`-integral is bounded for `log mn ≤ 1` by `∫₀^∞(1+x²)⁻¹ = π/2`.
* `map_cayley_discMeasure` holds for every real `α` and is stated without a hypothesis on `α`.
* `map_cayley_discMeasure`, `lintegral_halfPlane_le` and `exists_isBohrLift_lt_enorm_tsum` are proved
  in `Dirichlet/Cayley`, `Dirichlet/Olsen` and `Dirichlet/Sharp`.
* Olsen's embedding for finite sums is in three steps: the integral for `μ_4` is estimated on each
  vertical line, then each line, then the integral in `x`.
