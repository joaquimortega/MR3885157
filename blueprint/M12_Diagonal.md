# M12: diagonal operator, singular numbers (`Diagonal`)
For `κ : ι →₀ ℕ` the fibre `{l : ι×Fin 2 →₀ ℕ : l.mapDomain Prod.fst = κ}` is finite with `∏(κ_i+1) = c_2(κ)` elements (choose `l_{(i,0)} ∈ {0,…,κ_i}`). **(F)**
* **`polyNorm_diagonal_le`**: the coefficient of `D P` at `κ` is the sum of `P_l` over the fibre (no such lemma for a map that is not injective: prove `(rename f P).coeff κ = ∑_{l ∈ P.support, l.mapDomain f = κ} P.coeff l` from `rename_monomial` and `P = ∑ monomial`); `|∑|² ≤ c_2(κ)∑|P_l|²` by (F); divide by `c_2(κ)`, sum; `polyNorm_two_sq_polyFun` (`α = 2` and `α = 1`, `c_1 = 1`). `polyFun_diagonal`: `MvPolynomial.eval_rename`.
* **`E` on polynomials** (private): `E P = ∑_κ(P_κ/c_2(κ))∑_{l↦κ}ξ^l`, linear, `(E P)_l = extendCoeff P l`, `D(E P) = P` by (F), `‖E P‖_{1,2} = ‖P‖_{2,2}`: `∑_l|P_{κ(l)}|²/c_2² = ∑_κ|P_κ|²/c_2(κ)`.
* **`exists_extend`**: `IsPowerSeries.exists_map` with `T = E`; the norm equality from `polyNorm_two_sq` for both and (F), or from `tendsto_polyNorm`.
* **`integral_extensionKernel`**: with `|ξ_x| ≤ δ < 1` on `s × 2`, `K_ξ(z) = ∑_lξ^l conj(z)^{κ(l)}` converges uniformly for `|z_i| ≤ 1`; `∫F conj(z^κ)d𝐦_2 = a_κ/c_2(κ)` (true for polynomials, `L²`-limit; `F ∈ L²`). So the integral is `∑_lξ^la_{κ(l)}/c_2(κ(l))`; the terms with `l` not supported in `s × 2` vanish on both sides.
* **`symbolPairing_extendCoeff`**: `∑_lP_lρ_{κ(l)}/c_2(κ(l)) = ∑_κ(DP)_κρ_κ/c_2(κ)`; `multiCoeff 1 = 1`. Sums over `P.support` may be enlarged.
* **`singularNumber_zero`**: rank `≤ 0` means `K = 0`.
* **`singularNumber_extendCoeff`**. (≤) `K` on `MvPolynomial ι`, rank `≤ n`; `K'(f,g) = K(Df,Dg)`: `K' = (D^* ∘ K) ∘ D`, rank `≤ n` (`LinearMap.rank_comp_le_left/right`; cardinals: `LinearMap.lift_rank_comp_le…`). `D(fg) = D f·D g`, so `⟨fg,ℰφ⟩ - K'(f,g) = ⟨Df·Dg,φ⟩ - K(Df,Dg)`, and `‖Df‖ ≤ ‖f‖`: `formNorm` of the first is `≤` that of the second.
  (≥) `K` on `MvPolynomial (ι×2)`; `K'(f,g) = K(E f,E g)`; `⟨fg,φ⟩ = ⟨D(Ef)D(Eg),φ⟩ = ⟨Ef·Eg,ℰφ⟩`; `‖E f‖ = ‖f‖`. This is the proof of the paper for `ι` with one element; it works for all `ι`, no tensorization is needed.
  `singularNumber n 1 ρ` uses the norm `polyNorm 1 2`.
* `hankelNorm_extendCoeff`: `n = 0`. `schattenPow_extendCoeff`: termwise.

## Implementation notes
* Proofs follow the text. Helpers are in the namespace `ContractiveBergman.Diag` of `Diagonal.lean`; some (`measurable_polyFun`, `memLp_polyFun`, `ae_norm_le_one`) are general facts on `𝐦_α` used again in `Carleson`.
* The fibre over `κ` is the image of the antidiagonal of `κ`; its cardinality `c_2(κ)` is `sum_antidiagonal_multiCoeff` with `α = β = 1`.
* Orthogonality `∫P conj(z^κ)d𝐦_α = P_κ/c_α(κ)` is obtained by polarization from `polyNorm_two_sq_polyFun`.
* In `integral_extensionKernel` the index set of the series is not countable for general `ι`; the sum is restricted to the (countable) support of `l ↦ ξ^l` before exchanging sum and integral.
* The sections of `Diagonal.lean` are `noncomputable`.
