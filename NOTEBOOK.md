# Notebook: F. Bayart, O. F. Brevig, A. Haimi, J. Ortega-Cerdà, K.-M. Perfekt, *Contractive inequalities for Bergman spaces and multiplicative Hankel forms*

Pages are those of the printed version (Trans. Amer. Math. Soc. 371 (2019), 681–707), which is the authoritative source. The numbered results are correct, with one exception: the second part of Lemma 9 needs one more condition (item 8). The proof of Theorem 1 has a gap (item 4), but the theorem is true, and for more values of `α`.
The names in parentheses are those of the Lean declarations.

## 1. Mistakes, gaps and points that need a precision

1. **Page 683, the measure `m_α`.** The density is `(α-1)(1-|w|²)^{α-2}`; the square of `|w|` is missing.
2. **Page 686, proof of Lemma 4.** In `∂²u/∂w∂w̄` the term `(βp/2)|f|^{p-2} f' f̄ (1-|w|²)^{β-1}` lacks a factor `w`. The next formula is right.
3. **Page 686, the space `W^{1,2}(𝔻)`.** With the printed definition (finite Dirichlet integral) it contains the constants, and the inequality `∫|u|²dμ ≤ 4∫|∇_H u|²dμ` is false for them. One needs zero boundary values: the closure of the smooth functions with compact support.
4. **Pages 687 and 688, existence of a minimizer in Theorem 1.** The inclusion of `W^{1,2}(𝔻)` in `L^s(𝔻, dμ)` is not compact: the norms are invariant under Möbius transformations, so the translates of a fixed function tend weakly to zero with a constant norm. (For `s < 2` there is no inclusion.) The argument is right if one first
   reduces the problem to radial decreasing functions, because the inclusion is compact for radial functions and `s > 2`. This reduction is made on the next page, in the proof of Lemma 5, but there the minimizer is already used. The Pólya–Szegő inequality that is needed is the one of the hyperbolic plane, since `∫|u|²dμ` and `∫|u|^s dμ`
   must be preserved; the quoted theorem is for the Euclidean rearrangement. The corrected version has the repaired argument. In Lean we prove the theorem in another way (item 2.1).
5. **Page 688, proof of Lemma 5.** As `Δ_H = ((1-|w|²)/2)² Δ`, the Poisson equation is `Δv = 4F(u)/(1-|z|²)²`, and with the measure `dm` the factor of the kernel `K` is `1`, not `1/(2π)`. The constants have no influence on the regularity. (Also "the variational constrained variational problem".)
6. **Page 688, the Question.** The answer is positive (`bergmanNorm_le_bergmanNorm`), by a theorem of Kulikov, Nicola, Ortega-Cerdà and Tilli (Adv. Math. 479 (2025), 110423). So Theorem 1 holds for every `α > 1`, with the same cases of equality, and `α₀` has no special role.
7. **Page 690, the Remark after Theorem 6.** The condition is inverted. From (5), `‖P_r f‖² = ∑ r^{2k}|a_k|²/c_α(k)`, so one needs `r^{2k} ≤ c_α(k)/c_{α+1}(k) = α/(α+k)`, and the condition is `r² ≤ α/(α+1)`, in agreement with `r² ≤ p/q` (`dilation_two_iff`). The printed one, `r² ≤ (α+1)/α`, holds for every `r ≤ 1`.
8. **Page 691, Lemma 9, second part.** `P_𝐫` is bounded if `r_j ≤ √(p/q)` for all but finitely many `j` *and `r_j < 1` for these* (`dilate_bounded`). If `p < q` and some `r_j = 1`, it is not bounded (`not_dilate_bounded`): take `z_j^n`, `n → ∞`. In the application (Theorem 11) all the `r_j` are smaller than `1`.
9. **Page 692.** `d_α(n)` counts the products of `α` *positive* integers, and formula (20) is `∑_{mn=l} d_α(m)d_β(n) = d_{α+β}(l)`, not `d_{αβ}(l)` (`sum_divisorsAntidiagonal_divisorFun`). For `α = β = 2`, the case used in Theorem 17, both agree.
10. **Page 695, proof of Theorem 13.** `ζ(s)² = (s-1)^{-2} + O((s-1)^{-1})`, not `(s-1)^{-2} + O(1)`. The conclusion does not change, because `∫ε²(x+ε)^{-3}x dx → 0`.
11. **Page 697, before Theorem 16.** The space for the functional defined by (25) is `A¹(𝔻^∞)`, not `H¹(𝔻^∞)` (twice), and in the integral formula for `⟨f, φ⟩` the argument is `σ`, not `σ+it`.
12. **Page 698, proof of Theorem 16.** `φ ∉ H²(𝔻^∞)`, because `∑ d(n)²/(n log⁴n) = ∞`. What is needed for `p ≥ 2`, and is true, is `φ ∈ A²(𝔻^∞)`: `∑ d(n)/(n log⁴n) < ∞`.
13. **Misprints.** Page 698, (26): `O((log x)^{2α-2})`. Page 699: `φ(z)` instead of `φ(s)` (twice). Page 700: `dm(w)` instead of `dA(w)`; page 690: `dm_α` instead of `dA_α`. Page 702: `C(𝔻̄^∞)` instead of `C(𝔻̄^d)`. Page 703: a parenthesis in `B((p+1)/2, 1/2)`.
14. **Page 705, proof of Theorem 24.** The definition of an `L²`-Carleson measure is for trigonometric polynomials, and the kernels `f_d` are not polynomials. They are uniform limits of them, so the argument is right. In Lean we use partial sums.
