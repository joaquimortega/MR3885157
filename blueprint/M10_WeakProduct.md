# M10: weak products (`WeakProduct`)
The properties of the weak norm are those of the weak norm on the torus, with functions in `A²` in place of elements of `Lp`. The proofs follow, and some lemmas are copied from, the file `NehariPolydisc/WeakFactorization.lean` of the formalization of MR2993031 (repository `joaquimortega/MR2993031`, Apache-2.0).
* `polyNorm_one_le_weakNorm`: `∫|f| ≤ ∑∫|g_kh_k| ≤ ∑‖g_k‖‖h_k‖`.
* `hankelNorm_le_functionalNorm`: `‖fg‖_{A¹} ≤ ‖f‖‖g‖ ≤ 1` for polynomials.
* **Common step (polynomials only).** Let `f ∈ A¹` with `weakNorm f < ∞`, a representation `f = ∑g_kh_k` and `W = ∑‖g_k‖‖h_k‖ < ∞`. For each `N` there are polynomials `G_k, H_k`, `k < N`, near `g_k, h_k` in `A²`, such that `R_N = ∑_{k<N}G_kH_k` satisfies `‖R_N - ∑_{k<N}g_kh_k‖_{A¹} ≤ 1/(N+1)` and `∑_{k<N}‖G_k‖‖H_k‖ ≤ W+1/(N+1)`.
  As `∑_{k<N}g_kh_k → f` in `A¹`, also `R_N → f` in `A¹`. And `|⟨R_N,φ⟩| ≤ ‖H_φ‖(W+1/(N+1))` by bilinearity.
* **`enorm_sum_le_hankelNorm_mul_weakNorm`** (`ρ` finitely supported, so `‖H_φ‖ < ∞`). The coefficients of `R_N` converge to `a`: `exists_enorm_coeff_le` for `R_N-P_N`, `P_N` from `hf`. So `⟨R_N,φ⟩ → ∑a_κρ_κ/c_2(κ)`, `|∑| ≤ ‖H_φ‖W`; infimum over the representations (`ENNReal.mul_iInf_of_ne`, `‖H_φ‖ ≠ 0, ∞`).
  If `‖H_φ‖ = 0`: `ρ_κ/c_2(κ) = H(1·z^κ) = 0`, so `ρ = 0` and the left side is `0`. If `weakNorm f = ∞` and `‖H_φ‖ ≠ 0`: trivial.
* **Lemma 14, first part.** (≥) `P` polynomial, `weakNorm P ≤ 1`, `‖H_φ‖ < ∞`, `ρ` arbitrary. `T = T_{S,r}`: dilation with `r < 1` for `i ∈ S = P.vars` and `0` for the others (`exists_dilate_polyFun`, `polyNorm_dilate_le`). With `R_N` for `f = P`: `|⟨TR_N,φ⟩| ≤ ‖H_φ‖(W+1/(N+1))`, as `T(GH) = TG·TH` and `‖TG‖ ≤ ‖G‖`.
  And `|⟨T(R_N-P),φ⟩| ≤ ‖H_φ‖(∑_{κ∈ℕ^S}c_4(κ)^{1/2}r^{|κ|})‖R_N-P‖_{A¹} → 0`: `|ρ_κ/c_2(κ)| = |H(1·z^κ)| ≤ ‖H_φ‖`, and `|a_κ| ≤ c_4(κ)^{1/2}‖Q‖_{A¹}` for a polynomial `Q` (`polyNorm_le_polyNorm`, `(2,1) → (4,2)`, and `polyNorm_two_sq_polyFun`). So `|⟨TP,φ⟩| ≤ ‖H_φ‖W`; infimum; let `r → 1` (finite sum). (≤) `weakNorm(fg) ≤ ‖f‖‖g‖`.
* **Second part.** (⇐) `|⟨P,φ⟩| ≤ ‖H_φ‖weakNorm P ≤ ‖H_φ‖C_∞‖P‖_{A¹}`. (⇒) Let `H` be the range of `P ↦ toLp (polyFun P)` in `Lp ℂ 2 (polyMeasure ι 2)` (not complete). `H →L[ℂ] H →L[ℂ] ℂ` is complete and the forms with `B(f,g) = B(fg,1)` are a closed subspace;
  such a `B` has the symbol `ρ_κ = c_2(κ)B(z^κ,1)` and `hankelNorm 2 ρ = ‖B‖`; conversely `LinearMap.mkContinuous₂`. No completeness of `H` is needed (`exists_forall_norm_bilin_le_mul`). So by uniform boundedness there is `K` with
  `functionalNorm 1 ρ ≤ K‖H_ρ‖` for all `ρ`; by Hahn-Banach for the seminorm `weakNorm` on the polynomials there is `ρ` with `‖H_ρ‖ ≤ 1` and `⟨P,φ⟩ = weakNorm P` (every linear functional `L` on polynomials is `⟨·,φ⟩` with `ρ_κ = c_2(κ)L(z^κ)`); so `weakNorm P ≤ K‖P‖_{A¹}`; for `f ∈ A¹` write `f = ∑P_k` with
  `∑‖P_k‖_{A¹} ≤ (1+ε)‖f‖` and use `weakNorm_le_tsum`.
* **Theorem 15.** General `ι` and finite `s ⊂ ι`, `d = |s|`: `(9/8)^{d/2} ≤ weakFactConst ι`. `Q = ∏_{i∈s}√2z_i`, `ρ = √2^d` at `1_s`, `0` elsewhere. `⟨Q,φ⟩ = 2^d/c_2(1_s) = 1`. `‖H_φ‖ ≤ 1`: `H(fg) = 2^{-d/2}∑_{A⊂s}f_Ag_{s∖A}`, `f_A = 2^{|A|/2}x_A`, `‖f‖² ≥ ∑x_A²`; so `|H(fg)| ≤ ∑|x_A||y_{s∖A}| ≤ ‖f‖‖g‖`.
  `‖Q‖_{A¹} = (√2∫|w|dm)^d = (2√2/3)^d`. Hence `1 ≤ weakNorm Q ≤ C‖Q‖_{A¹}` and `C ≥ (3/(2√2))^d = (9/8)^{d/2}`. `ι = ℕ`: all `d`, so `∞`.
* **`exists_weakNorm_eq_top`**. Disjoint blocks `s_k ⊂ ℕ`, `|s_k| = d_k` with `(9/8)^{d_k/2} ≥ 4^k`; `f = ∑_k2^{-k}Q_{s_k}/‖Q_{s_k}‖_{A¹}` converges in `A¹` (absolutely, so also a.e.); its coefficient at `1_{s_k}` is `2^{-k}‖Q_{s_k}‖^{-1}√2^{d_k}`. With `ρ` of the block `k`: `weakNorm f ≥ |Λ(f)| = 2^{-k}(9/8)^{d_k/2} ≥ 2^k` for all `k`.
* **`factorization_not_norm_preserving`**: `f = z`. `‖f‖_{A¹} = 2/3`. If `f = gh`, then `weakNorm(√2z) ≤ √2‖g‖‖h‖` (one term), and `weakNorm(√2z) ≥ 1` (proof of Theorem 15, `d = 1`), so `‖g‖‖h‖ ≥ 1/√2 > 2/3`.

## Implementation notes
The proofs follow the text, with these differences.
* General facts on polynomials, series in `A¹`, the pairing, the circle measure and `𝐦₂` are in `ContractiveBergman/WeakProduct/Polynomials.lean` (namespace `ContractiveBergman.WeakProduct`).
* The dilation in Lemma 14 is the algebra map `z_i ↦ t_i z_i`. Instead of `∑_{κ ∈ ℕ^S} c_4(κ)^{1/2} r^{|κ|}` the bound uses `c_4(κ)` (as `c_4 ≥ 1`), and `sum_multiCoeff_mul_le` gives `(1-r)^{-4|S|}`.
* The tail bound `‖f - ∑_{k<N} g_k h_k‖_{A¹}` is `polyNorm_one_le_tsum` applied to the shifted series.
* Lemma 14, second part, (⇒): no limit `ε → 0` is needed to get some finite constant; with `∑ δ_k < ‖f‖/2` one gets `C_∞ ≤ 2K`.
* Theorem 15: the blocks need not be disjoint (`s_k = range (24(k+1))`), and only the upper bound `‖Q_s‖_{A¹} ≤ (2√2/3)^{|s|}` is used, so `f = ∑ 2^{-k} (9/8)^{d_k/2} Q_{s_k}`. The norm `∫|w| d𝐦_2 = 2/3` is the case `p = 1` of `lintegral_enorm_rpow_bergmanMeasure_two`.
