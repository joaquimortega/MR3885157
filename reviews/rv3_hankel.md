# Referee report rv3: WeakProduct, HilbertSchmidt, Diagonal, Carleson (M10–M13)

Source: printed pages 694–706, read as images (Section 4 without Theorems 13, 16; Section 5). `Defs.lean` read in full; `Polydisc`, `DivisorFun`, `Dirichlet` taken as true.
Checks: `scratch/rv3_num.py` (numerics), `scratch/rv3_check.lean` (elaborates against the project, only the four proposed statements at its end have `sorry`).

## Verdicts

| Module | Statements | Written proof |
|---|---|---|
| M10 `WeakProduct` | all TRUE and faithful; `[Countable ι]` not needed (finding 1) | correct; two steps lean on facts that are not available as stated (findings 2, 3) |
| M11 `HilbertSchmidt` | all TRUE and faithful; ready to freeze | correct and complete; helper lemmas to share (finding 6) |
| M12 `Diagonal` | all TRUE and faithful; ready to freeze | correct and complete |
| M13 `Carleson` | all TRUE and faithful; one hypothesis too strong (finding 4) | correct; one fact used without proof (finding 5) |

**No blocker.** One major (finding 1: hypothesis to remove before the freeze). The rest is minor.

## Findings

1. **MAJOR (unused hypothesis; the statements are true).** `polyNorm_one_le_weakNorm`, `enorm_sum_le_hankelNorm_mul_weakNorm`, `hankelNorm_eq_iSup_weakNorm`, `forall_functionalNorm_lt_top_iff`: `[Countable ι]` is not needed.
   The representations are indexed by `ℕ`, the polynomials are measurable for every `ι`, `eLpNorm` is `∞` for functions that are not a.e. strongly measurable, no result of `Polydisc.lean` assumes countability, and the sibling has no such hypothesis.
   The first theorem is proved completely without it in `scratch/rv3_check.lean` (F1). For the other three this is a check of the written proof, not a Lean proof. `GUIDE_impl.md` tells the implementer to stop on an unused hypothesis, so it has to go now.
   *Fix:* delete `[Countable ι]` in these four theorems.

2. **minor (M10, `enorm_sum_le…` and Lemma 14, first part).** The proof extends `Λ` and `Λ_r` to `A¹` through "the power series of `f`" and then uses `Λ(f) = ∑Λ(g_k h_k)`. This needs sums and limits of `IsPowerSeries`, for which `Polydisc.lean` has no lemma, and the explicit bound `|a_κ| ≤ c_4(κ)^{1/2}‖f‖` (`exists_enorm_coeff_le` has no explicit constant).
   *Fix (replace both arguments by one with polynomials only):* let `W = ∑‖g_k‖‖h_k‖ < ∞`. For each `N` choose polynomials `G_k, H_k`, `k < N`, near `g_k, h_k` in `A²`, such that `R_N = ∑_{k<N}G_kH_k` satisfies `‖R_N - ∑_{k<N}g_kh_k‖_{A¹} ≤ 1/(N+1)` and `∑_{k<N}‖G_k‖‖H_k‖ ≤ W + 1/(N+1)`. Then `R_N → f` in `A¹`.
   (i) `ρ` finitely supported: the coefficients of `R_N` converge to `a` (`exists_enorm_coeff_le` for `R_N - P_N`, `P_N` from `hf`), and `|⟨R_N,φ⟩| ≤ ‖H_φ‖(W+1/(N+1))`.
   (ii) `f = P` polynomial, any `ρ` with `‖H_φ‖ < ∞`, `T = T_{S,r}`, `S = P.vars`: `|⟨T R_N,φ⟩| ≤ ‖H_φ‖(W+1/(N+1))`, and `|⟨T(R_N-P),φ⟩| ≤ ‖H_φ‖(∑_{κ∈ℕ^S}c_4(κ)^{1/2}r^{|κ|})‖R_N-P‖_{A¹} → 0`. Then `r → 1`.
   The bound of the coefficients is `polyNorm_le_polyNorm` `(2,1) → (4,2)` with `polyNorm_two_sq_polyFun`. `‖Tg‖_{2,2} ≤ ‖g‖_{2,2}` is `dilate_contractive_iff` with `p = q = 2` (M06.8 is a step inside a proof, not a statement).

3. **minor (M10, Lemma 14, second part, ⇒).** The sibling lemmas do not transfer literally: they use `polyLp`, `hardySpace` and symbols `ψ ∈ H²`; here `ρ` is an arbitrary family. *Fix (add to M10):* let `H` be the range of `P ↦ toLp (polyFun P)` in `Lp ℂ 2 (polyMeasure ι 2)`; it need not be complete.
   `H →L[ℂ] H →L[ℂ] ℂ` is complete, and the forms with `B(f,g) = B(fg,1)` are a closed subspace: this is `exists_forall_norm_bilin_le_mul`, which assumes no completeness of `H` (it is `private`: copy it). Such a `B` has the symbol `ρ_κ = c_2(κ)B(z^κ,1)`, with `hankelNorm 2 ρ = ‖B‖`; conversely `LinearMap.mkContinuous₂`. No projection and no extension to the closure is needed.

4. **minor (`trigFun_eq_integral`).** `hw : ∀ i, ‖w i‖ < 1` is stronger than needed: only `i ∈ s` occurs on both sides. *Fix:* `(hw : ∀ i ∈ s, ‖w i‖ < 1)` (typechecks in the scratch file).

5. **minor (M13, `lemma23`, both `L²` counterexamples).** `‖∑c_κz^κ‖²_{L²(𝕋^ι)} = ∑|c_κ|²` for `κ ∈ ℤ^ι` is used without proof, and `polyNorm_two_sq_polyFun` covers only analytic polynomials.
   *Fix:* helper `polyNorm 1 2 (trigFun c) ^ 2 = ∑ κ ∈ c.support, ‖c κ‖ₑ ^ 2` in `Carleson.lean`. Proof: choose `λ : ι →₀ ℕ` with `κ + λ ≥ 0` for all `κ ∈ c.support`; on the torus `|trigFun c| = |z^λ trigFun c| = |polyFun P|`, `P = ∑c_κz^{κ+λ}`; then `polyNorm_two_sq_polyFun` with `α = 1` and `multiCoeff 1 = 1`.
   For the `N`-fold product: `Finset.prod_univ_sum` and multiplicativity of `Finsupp.prod` for disjoint supports.

6. **minor (interfaces).** `multiCoeff_pos`, `multiCoeff_one`, `∑_{κ+λ=μ}c_α(κ)c_β(λ) = c_{α+β}(μ)` and `c_4(κ) ≤ c_2(κ)³` are needed in several of M06, M07, M10–M12, and are stated nowhere for general `ι` (`DivisorFun` has only the integer versions).
   *Fix:* four public lemmas on `multiCoeff`, once, in `DivisorFun.lean` or `Polydisc.lean`; (20) and `divisorFun_four_le` follow from them.

7. **minor (M13, `isHardyCarleson_segmentMeasure`).** `sum_sum_mul_le_of_schur` asks `0 < g i` for every `i`; `g(n) = √n(1+log n)^{1/2}` vanishes at `n = 0`. *Fix:* use the index type `Nat.Primes →₀ ℕ` and `n = primeProd κ ≥ 1` (this is also the index of the coefficients of `P`).

8. **minor (M13, Theorem 22, the laws).** Name the tools: `Nat.divModEquiv 2 : ℕ ≃ ℕ × Fin 2`, `Measure.infinitePi_map_piCongrLeft`, `infinitePi_map_curry`, then `infinitePi_map_pi` with `infinitePi_map_eval` for the law of `(z_{2i})_i`; for the `N`-th powers `iIndepFun_infinitePi` and `lintegral_prod_eq_prod_lintegral_of_indepFun`.
   M12, `polyNorm_diagonal_le`: there is no `MvPolynomial.coeff_rename` for a map that is not injective (`coeff_rename_mapDomain` needs injectivity). Prove `(rename f P).coeff κ = ∑_{l ∈ P.support, l.mapDomain f = κ} P.coeff l` from `rename_monomial` and `P = ∑ monomial`.

9. **minor (Theorem 15, omission).** The printed theorem also says that the factorization in the disc is not norm-preserving. This follows from `le_weakFactConst 1`, but it is not stated. *Proposed addition* (typechecks; proof: `f = z`, and `weakNorm f ≤ ‖g‖‖h‖`, `weakNorm(√2z) ≥ 1 > 2√2/3`):
   ```lean
   theorem factorization_not_norm_preserving :
       ∃ f : (Unit → ℂ) → ℂ, MemBergmanPoly 2 1 f ∧ ∀ g h : (Unit → ℂ) → ℂ, MemBergmanPoly 2 2 g →
         MemBergmanPoly 2 2 h → f =ᵐ[polyMeasure Unit 2] g * h →
           polyNorm 2 1 f < polyNorm 2 2 g * polyNorm 2 2 h
   ```

10. **minor (optional additions).** (a) Page 701 recalls `‖H‖²_{S_2} = ∑|H(e_j,e_k)|²`; `schattenPow 2 α ρ` and `hilbertSchmidtSq α ρ` are two definitions with no theorem that relates them. The equality is true for `α ≥ 1` but is background, and the paper does not prove it. Say in the docstring of `hilbertSchmidtSq` that the relation is not proved.
    (b) `D ∘ E = id` (page 700) and `E(w) = (z₁+z₂)/2` (Remark, page 702) are only inside the proofs.
    (c) `diagonalMeasure` and `segmentMeasure` are probability measures carried by the open polydisc, which is part of the paper's notion of a measure on `𝔻^∞`; `IsHardyCarleson` does not ask for it. It is true for both; mention it in the docstrings or add two short lemmas.

11. **minor (`integral_extensionKernel`).** Restricted to finitely supported `ξ`, while the paper writes `ξ ∈ 𝔻^∞ ∩ ℓ²`. This is a reasonable reading (see NOTEBOOK candidate A) and the docstring says it. For `ξ ∈ ℓ²` the function is given by the series, which converges by `IsPowerSeries.summable` applied to `G` of `exists_extend`. No change needed.

12. **remark, no change.** `hk : 1 ≤ k` in `polyNorm_diagonal_even_le` and `isHardyCarleson_diagonalMeasure`: the statements also hold for `k = 0` (both sides `0`, respectively `1 ≤ 1`), but the natural proofs use `hk` and the paper has `p > 0`. Keep.

## Truth of each statement as written

**Junk values in general.** In this Mathlib `eLpNorm` is `∞` for functions that are not a.e. strongly measurable (used in F1), so `MemBergmanPoly` and `IsPowerSeries` force measurability. `bergmanMeasure α` is a probability measure for every real `α`, so `infinitePi` is never the junk value `0`. Both `Measure.map` have measurable maps (F5). `multiCoeff α κ > 0` for `α ≥ 1`, so there is no division by `0`.

* `polyNorm_one_le_weakNorm`: true for every `f`; no representation gives `∞`. `hankelNorm_le_functionalNorm`: true (`‖fg‖₁ ≤ 1`).
* `enorm_sum_le_hankelNorm_mul_weakNorm`, the products `0·∞`: `ρ` has finite support, so `‖H_φ‖ < ∞` always. If `‖H_φ‖ = 0`, then `ρ_κ/c_2(κ) = H(1·z^κ) = 0` for all `κ` and the left side is `0`, also when `weakNorm f = ∞`. If `weakNorm f = 0`, then `f = 0` a.e. and `a = 0`. True in all cases. In the proof the infimum is taken with `‖H_φ‖ ≠ 0, ∞` (`ENNReal.mul_iInf_of_ne`).
* `hankelNorm_eq_iSup_weakNorm`: true, also with value `∞` (the direction `≤` needs no finiteness, because `weakNorm(fg) ≤ ‖f‖‖g‖`).
* `forall_functionalNorm_lt_top_iff`: true; both sides are false for infinite `ι`. In `weakFactConst` the set contains `∞`, and some finite `C` belongs to it when the infimum is finite.
* Weak product, fidelity: the paper takes finite sums and the completion. By Lemma 14 (whose proof is for infinite sums) both norms have the same dual norm `‖H_φ‖` on the polynomials, so they agree there, and the completion is the set of `f` with `weakNorm f < ∞`. The definition is faithful.
* `le_weakFactConst`: true, also for `d = 0` (`1 ≤ C`, test `f = 1`). `(d / 2 : ℝ)` is the real quotient. `⟨Q,φ⟩ = 1`, `‖H_φ‖ ≤ 1`, `‖Q‖_{A¹} = (2√2/3)^d` checked.
* `exists_weakNorm_eq_top`: true. The coefficient of `f` at `1_{s_k}` gives `|Λ_k(f)| = 2^{-k}(9/8)^{d_k/2} ≥ 2^k`, and `‖H‖ ≤ 1`. Take `d_k ≥ 1`, so that the indices `1_{s_k}` are distinct.
* `hilbertSchmidtSq_two`, `_one`, `functionalNorm_sq_le…`, `…two_le_one`, `exists…not_one`: true for every `ι`, with value `∞` allowed; `c_4(1_s)/c_2(1_s)² = 1`, `c_2(1_{s_j}) = 2^j`.
* Singular numbers: `LinearMap.rank K` is the dimension of the range, that is the codimension of `{f : K(f,g) = 0 ∀ g}`, as on page 700. `≤ (n : Cardinal)` forces finite rank; `n = 0` gives `K = 0` (F3, proved). All the types are in the same universe, and the ranks of `K(Df,Dg)` and `K(Ef,Eg)` are `≤ n` (F4, proved for both directions).
  On polynomials against the Hilbert space: if `H_φ` is bounded and `‖H_φ - K‖ < ∞`, then `K` is bounded and extends with the same rank, so `s_n` is that of the paper. If `H_φ` is unbounded, `s_0 = ∞` and `schattenPow = ∞` for `p > 0`. For `p ≤ 0` the equality of `schattenPow` holds termwise.
* `exists_extend`, `integral_extensionKernel`, `symbolPairing_extendCoeff`: true (numerically to `1e-14`; also `s = ∅`: both sides `a 0`). `ρ` against `conj ρ`: consistent, since `c_2` is real.
* `lemma21`: strict inequality true. The integral is `1/(xB(x,½))`, `x = p/2`; `B(x,½) - 1/x > 1` as `t^{x-1} > 1` for `x < 1`. Checked for `p` from `0.01` to `1.99` (`p = 1.99`: `0.500968 < 0.501253`), with equality at `p = 2`.
* `lemma23`: `⅓∫₀¹t(2+t)²dt = 43/36`, true; the division is in `[0,∞]`.
* Theorem 22: `2 * (j / 2)` is the natural-number quotient and gives `(z₀,z₀,z₂,z₂,…)`, the printed `(z₁,z₁,z₃,z₃,…)`. True.
* Theorem 24, `H²`: kernel bound `min(1,1/log mn) ≤ 4/(X+Y)` and the Schur sum checked (largest value `≈ 127`, bound `148.5`). True.
* Theorem 24, not `L²`: `‖f_T‖²` and `trigFun f_T` at the real points are right; `d(n) = ∑_{k²m=n}2^{ω(m)}` checked for `n < 400`. `∫₀¹W(1+ε+σ)²dσ / W(1+2ε)` is `10.3`, `83`, `812` for `ε = 0.1, 0.01, 0.001`: unbounded like `1/ε`. The written inequality `(ε^{-3}-(1+ε)^{-3})/12 ≤ C(1+1/(2ε))²` fails as `ε → 0`. Correct.

## NOTEBOOK candidates (not yet in `NOTEBOOK.md`)

A. **Page 701, the kernel of `ℰ`.** `K_ξ(z)` is defined for `z ∈ 𝔻^∞ ∩ ℓ²`, but this set has measure `0` for `𝐦`, so the integral formula for `ℰf` is not defined as printed. Fix: take `ξ` with finitely many nonzero coordinates, or define the product as a limit in `L²(𝐦)`.
B. **Lemma 14, "the weak product space is a Banach space".** One should also know that the completion is a space of functions, i.e. that it embeds in `A¹`. The dilation argument of M10 proves it.
C. **Simplifications.** Lemma 19 and Theorem 20 (b) are proved at once for all numbers of variables and without `φ ∈ A²`. In Theorem 24 one can avoid `2^{ω(n)}`: write a pair `(a,b)` of positive integers as `g·(a',b')`, `g = gcd`, `a'`, `b'` coprime; the coprime pairs are the `κ ∈ ℤ^{(ℙ)}`, so `ζ(s)² = ζ(2s)∑_κq_+(κ)^{-s}` directly.
