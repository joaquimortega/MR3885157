# Notebook: F. Bayart, O. F. Brevig, A. Haimi, J. Ortega-Cerdà, K.-M. Perfekt, *Contractive inequalities for Bergman spaces and multiplicative Hankel forms*

Pages are those of the printed version (Trans. Amer. Math. Soc. 371 (2019), 681–707), which is the authoritative source. The numbered results are correct, with one exception: the second part of Lemma 9 needs one more condition (item 8). The proof of Theorem 1 has a gap (item 4), but the theorem is true, and for more values of `α`.
The names in parentheses are those of the Lean declarations.

## 1. Mistakes, gaps and points that need a precision

1. **Page 683, the measure `m_α`.** The density is `(α-1)(1-|w|²)^{α-2}`; the square of `|w|` is missing.
2. **Page 686, proof of Lemma 4.** In `∂²u/∂w∂w̄` the term `(βp/2)|f|^{p-2} f' f̄ (1-|w|²)^{β-1}` lacks a factor `w`. The next formula is right.
3. **Page 686, the space `W^{1,2}(𝔻)`.** With the printed definition (finite Dirichlet integral) it contains the constants, and the inequality `∫|u|²dμ ≤ 4∫|∇_H u|²dμ` is false for them. One needs zero boundary values: the closure of the smooth functions with compact support. (The constraint (12) forces zero boundary values, so the minimization problem is the same with both spaces.)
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
15. **Page 701, the kernel of the extension operator `ℰ`.** `K_ξ(z)` is defined for `z ∈ 𝔻^∞ ∩ ℓ²`, a set of measure zero for `𝐦`, so the printed integral has no meaning. It has one for `ξ` with finitely many nonzero coordinates (`integral_extensionKernel`), or if the product is taken as a limit in `L²(𝐦)`.
16. **Page 685, (9), proof of Lemma 4.** `u` is not of class `C²` at the zeros of `f` (for small `p` it is not even differentiable), and the integration by parts does not mention them. The boundary terms on a small circle of radius `ρ` around a zero of order `k` are `O(ρ^{2kp})`, so (9) is right. In Lean `|f|²` is replaced by `|f|²+ε`.

## 2. What is proved in another way, and why

1. **Theorem 1** (`bergmanNorm_add_one_le`, `bergmanNorm_add_one_eq_iff`, `bergmanNorm_le_bergmanNorm`). The proof of the paper has the gap of item 1.4, and uses the uniqueness theorem of Mancini and Sandeep, which needs `α > α₀`. We use the comparison theorem for functions with `Δ log u ≥ -c` of Kulikov, Nicola, Ortega-Cerdà and Tilli, whose formalization is copied in the folder `Monotonicity/`. It gives every `α > 1`, the cases of equality, and the answer to the Question.
2. **Lemma 5** (`lemma5`). The paper takes a minimizing sequence and proves the regularity of its limit. We prove that `(1-|w|²)^{α/2}`, times a constant, is a minimizer (`sobolev_inequality`), so its regularity is clear. The reduction to radial functions is the one of the paper, repaired: the isoperimetric inequality of the hyperbolic plane and the coarea formula show that the decreasing rearrangement does not increase the Dirichlet integral.
   The radial inequality follows, by a comparison of two weights on `(0,1)`, from the sharp radial Sobolev inequality (Bliss) in the real dimension `2α+2`, which is proved with one-dimensional transport (`radial_sobolev`, `bliss_sobolev`). With Lemma 4 this is a second proof of the inequality of Theorem 1 for functions that are analytic in the closed disc, for every `α > 1`, in the line of the paper.
3. **Lemma 4** (`integral_hypGradNorm_sq`): with `|f|²+ε` instead of `|f|²`, because of the zeros of `f` (item 1.16).
4. **Theorem 6** (`weissler_iff`). The paper quotes Beckner's theorem on the sphere. We prove what is needed, for functions `log|f|`: if `u` is the harmonic extension of a positive function `G` on the sphere, the entropy of `u(r·)` is at most `r²` times the one of `G`, because `Δ(|∇u|²/u) ≥ 0`; then a duality argument with the symmetry of the Poisson kernel. The necessity of `r ≤ √(p/q)` is proved with `1+εw`.
5. **Theorem 10** (`theorem10_halfPlane`) **and Theorem 24** (`isHardyCarleson_segmentMeasure`). The embeddings quoted from Olsen, and Olsen and Saksman, are proved with Schur's test on dyadic blocks of `log n`, and Rankin's trick for the sums of divisor functions. The same tools give the boundedness in **Theorem 13**.
6. **Theorem 13**, the form is not compact (`hilbertSymbol_not_compact`). The paper takes a sequence that tends weakly to zero. We prove more: there is a constant `c > 0` such that the form is at distance at least `c` from every form of finite rank, with a sparse sequence of almost orthogonal functions.
7. **Theorem 16** (`theorem16`). The estimate (26) is quoted, with an asymptotic formula. We only need an upper bound, which is Rankin's trick.
8. **Lemma 14** (`forall_functionalNorm_lt_top_iff`): the equivalence is proved with the uniform boundedness principle on the space of polynomials with the norm of `A²`, which is not complete; as in the formalization of MR2993031.
9. **Theorem 15** (`exists_weakNorm_eq_top`): an explicit function of `A¹(𝔻^∞)` that is not in the weak product.
10. **Lemma 21** (`lemma21`): `B(x,1/2) - 1/x > 1` for `0 < x < 1`, from the integral, instead of a series for the Beta function.
11. **Theorem 24**, `μ_∞` is not an `L²`-Carleson measure: finite sums of the series of the Poisson kernels at the points `(p_j^{-1/2-ε})`, which are trigonometric polynomials (item 1.14).

Not proved, because the paper only mentions them: the weak factorization for a finite number of variables, the asymptotic formula (26), Beckner's theorem in general, the uniqueness theorem of Mancini and Sandeep, and `‖H‖²_{S_2} = ∑|H(e_j,e_k)|²`. In (15), `β` is best possible only as a consequence of (6); there is no separate statement.

## 3. Simplifications

1. **Theorem 1** holds for every `α > 1`; `α₀` is not needed.
2. **Theorem 12** (`theorem12`). The factor `|μ(n)|` is not needed: `∑|a_n|²/d_{4/p}(n) ≤ ‖f‖²_{𝒜^p}` for every `0 < p ≤ 2`, because it is the inclusion of `A^p_2` in `A²_{4/p}` with constant `1` (now known for all the parameters, item 1.6).
3. **Lemma 7** (`map_sphereMeasure`): both measures are probabilities, so only the density up to a constant must be computed.
4. **Lemma 19 and Theorem 20 (b)** are proved at once for any number of variables, and without `φ ∈ A²`.
5. **Theorem 15 and Theorem 17**: the blocks of variables need not be disjoint.
6. **Estimate (15)** (`enorm_polyFun_le`) follows from the Minkowski argument of Section 3 with Dirac masses in the place of the first measures.
7. **Entropy** (item 2.4): `x ↦ ∫(u log u)(√x ξ)dσ(ξ)` is convex.
