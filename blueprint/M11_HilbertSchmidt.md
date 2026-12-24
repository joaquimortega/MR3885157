# M11: Theorem 17 (`HilbertSchmidt`)
* `H(e_κe_λ) = √(c_α(κ)c_α(λ))ρ_{κ+λ}/c_α(κ+λ)`. Sum over `κ+λ = μ`: `∑c_α(κ)c_α(λ) = c_{2α}(μ)` (several variables version of (4): product; `Finsupp.antidiagonal`, by induction on the support). Regroup in `ℝ≥0∞` (`ENNReal.tsum` over the sigma type of antidiagonals). `α = 2`: `c_4/c_2²`; `α = 1`: `c_1 = 1`, `c_2`.
* `functionalNorm_sq_le_hilbertSchmidtSq`: `|⟨P,φ⟩|² = |∑P_κρ_κ/c_2(κ)|² ≤ ∑|P_κ|²/c_4(κ)·∑|ρ_κ|²c_4(κ)/c_2(κ)²`, and the first factor is `≤ ‖P‖²_{A¹}` (`polyNorm_le_polyNorm`, `(2,1) → (4,2)`, `polyNorm_two_sq_polyFun`).
* `hilbertSchmidtSq_two_le_one`: `c_4(κ)/c_2(κ)² ≤ c_2(κ)`: `(k+1)(k+2)(k+3)/6 ≤ (k+1)³` for each factor.
* `exists_hilbertSchmidt_two_not_one`: disjoint blocks `s_j ⊂ ℕ`, `|s_j| = j`, `κ_j = 1_{s_j}` (distinct for `j ≥ 1`), `ρ_{κ_j} = 1/j`, `j ≥ 1`, `ρ = 0` elsewhere. `c_4(κ_j)/c_2(κ_j)² = 4^j/4^j = 1`: `∑1/j² < ∞`. `c_2(κ_j) = 2^j`: `∑2^j/j² = ∞`. (These are the integers `2, 3·5, 7·11·13, …` of the paper.)

## Implementation notes
The proofs follow the text, with these differences.
* The regrouping by total degree is done once for every `α > 0` (`hilbertSchmidtSq_eq_tsum`).
* `exists_hilbertSchmidt_two_not_one`: the blocks need not be disjoint. `s_j = range (j+1)` suffices, since the multi-indices `1_{s_j}` are already distinct by their cardinality.
