# Formalization of Bayart–Brevig–Haimi–Ortega-Cerdà–Perfekt, *Contractive inequalities for Bergman spaces and multiplicative Hankel forms* (2019)

A Lean 4 / Mathlib formalization of

> F. Bayart, O. F. Brevig, A. Haimi, J. Ortega-Cerdà, K.-M. Perfekt, *Contractive inequalities for Bergman spaces and multiplicative Hankel forms*, Trans. Amer. Math. Soc. 371 (2019), 681–707. MR3885157.

The formalization was directed by one of the authors (J. Ortega-Cerdà).

## What is proved

`A^p_α(𝔻)` is the Bergman space of the disc with the weight `(α-1)(1-|w|²)^{α-2}`, and `H^p(𝔻)` for `α = 1`. A contractive inequality between spaces of one variable gives, by Minkowski's inequality, one for infinitely many variables, and so for Dirichlet series.

> **Theorem 1.** `‖f‖_{A^{p(α+1)/α}_{α+1}} ≤ ‖f‖_{A^p_α}`, with equality only for `f(w) = C(1-ξ̄w)^{-2α/p}`.

In Lean this is proved for every `α > 1` (the paper has `α ≥ (1+√17)/4`), and also the general inclusion `‖f‖_{A^q_β} ≤ ‖f‖_{A^p_α}` for `p ≤ q`, `q/β ≤ p/α`, which the paper asks as a question.

| Paper | Lean (namespace `ContractiveBergman`) |
|---|---|
| (3)–(6): coefficients `c_α(j)`, the norm of `A²_α`, the pointwise estimate | `hasSum_binomCoeff`, `sum_antidiagonal_binomCoeff`, `bergmanNorm_two_sq`, `enorm_apply_le_bergmanNorm` |
| **Theorem 1**; the **Question** after it | `bergmanNorm_add_one_le`, `bergmanNorm_add_one_eq_iff`; `bergmanNorm_le_bergmanNorm` |
| (7), (8), **Corollaries 2, 3** | `carleman`, `burbea`, `corollary2`, `corollary3` |
| **Lemma 4**; **Lemma 5** | `integral_hypGradNorm_sq`; `lemma5`, `sobolev_inequality` |
| **Theorem 6**, Lemma 7, the Remark (corrected) | `weissler_iff`, `map_sphereMeasure`, `dilation_two_iff` |
| (15)–(17), **Lemmas 8, 9** | `enorm_polyFun_le`, `IsPowerSeries.exists_inclusion`, `lemma8`, `dilate_contractive_iff`, `dilate_bounded` |
| (18)–(20): the divisor functions `d_α(n)` | `hasSum_divisorFun`, `sum_divisorsAntidiagonal_divisorFun`, `divisorFun_natCast` |
| (21) and that it is sharp | `IsBohrLift.enorm_tsum_le`, `exists_isBohrLift_lt_enorm_tsum` |
| **Theorems 10, 11, 12** | `theorem10_coeff`, `theorem10_halfPlane`, `theorem11_bounded`, `theorem11_contractive_iff`, `theorem12`, `theorem12_moebius` |
| **Theorem 13**: the multiplicative Hilbert matrix is bounded and not compact | `symbolPairing_hilbertSymbol`, `hankelNorm_hilbertSymbol_lt_top`, `hilbertSymbol_not_compact` |
| **Lemma 14**, **Theorem 15**: `C_d ≥ (9/8)^{d/2}`, no weak factorization of `A¹(𝔻^∞)` | `hankelNorm_eq_iSup_weakNorm`, `forall_functionalNorm_lt_top_iff`, `le_weakFactConst`, `weakFactConst_nat`, `exists_weakNorm_eq_top`, `factorization_not_norm_preserving` |
| **Theorem 16**, **Theorem 17** | `theorem16`; `functionalNorm_sq_le_hilbertSchmidtSq`, `hilbertSchmidtSq_two_le_one`, `exists_hilbertSchmidt_two_not_one` |
| **Lemmas 18, 19**, **Theorem 20** | `polyNorm_diagonal_le`, `IsPowerSeries.exists_extend`, `symbolPairing_extendCoeff`; `singularNumber_extendCoeff`; `hankelNorm_extendCoeff`, `schattenPow_extendCoeff` |
| **Lemma 21**, **Theorem 22**, **Lemma 23**, **Theorem 24** | `lemma21`, `isHardyCarleson_diagonalMeasure`, `not_isHardyCarleson_diagonalMeasure`, `lemma23`, `isHardyCarleson_segmentMeasure`, `not_isLebesgueCarleson_segmentMeasure` |

No result of the literature is assumed. The results that the paper quotes and uses are proved: the embeddings of Olsen and Olsen–Saksman, the case of Beckner's theorem needed in Theorem 6, the integral representations. Not formalized, because the paper only mentions them: the weak factorization in finitely many variables, the asymptotic formula (26), and the equality of the Hilbert–Schmidt norm with the Schatten norm for `p = 2`.

## What the formalization found

The numbered results are correct, except for a missing condition in Lemma 9. [`NOTEBOOK.md`](NOTEBOOK.md) lists the points that need a correction or a precision; the main ones:

- **Proof of Theorem 1** (1.3–1.5): the inclusion of the Sobolev space in `L^s(dμ)` is not compact, so the existence of a minimizer needs another argument. The corrected version of the paper has one; in Lean the theorem and Lemma 5 have other proofs.
- **Lemma 9** (1.8): in the second part one needs `r_j < 1` for all `j`; otherwise `P_𝐫` is not bounded.
- **The Remark after Theorem 6** (1.7): the condition is `r² ≤ α/(α+1)`.
- **Theorem 16** (1.12): the symbol is in `A²(𝔻^∞)`, not in `H²(𝔻^∞)`.
- **Theorem 12** (3.2): the factor `|μ(n)|` is not needed.

A corrected version of the paper is [`fixed/contractive_bergman_fixed.pdf`](fixed/contractive_bergman_fixed.pdf).

## Status

**No `sorry`, no hypothesis from the literature.** The main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`. 103 theorems are accepted by [comparator](https://github.com/leanprover/comparator) against the self-contained file
[`ContractiveBergmanChallenge.lean`](ContractiveBergmanChallenge.lean) (see [`comparator/README.md`](comparator/README.md)). The library `ContractiveBergman` (18522 lines, 37 files) builds without warnings with the Mathlib standard linter set; see [`blueprint/QUALITY_PASS.md`](blueprint/QUALITY_PASS.md).

The folder [`Monotonicity/`](Monotonicity/README.md) is a copy of a part of another formalization, [`joaquimortega/MR4929479`](https://github.com/joaquimortega/MR4929479): the comparison theorem used for Theorem 1, and the isoperimetric inequality of the hyperbolic plane.

Some lemmas on weak products are adapted from [`joaquimortega/MR2993031`](https://github.com/joaquimortega/MR2993031), as said in `ContractiveBergman/WeakProduct.lean`.

## Building

Lean `v4.37.0-rc2`, Mathlib `a7bad5ae`, [Tau Ceti](https://github.com/TauCetiProject/TauCeti) `b1f62893` (Poisson integrals in balls, divergence theorem, the upper half-plane as a Riemannian manifold, Sard's theorem, Minkowski's integral inequality), and the library `AnalysisToolkit` `v0.3.0` ([`joaquimortega/AnalysisToolkit`](https://github.com/joaquimortega/AnalysisToolkit), which fixes the versions of the other two).

```sh
lake exe cache get
lake build ContractiveBergman
```

## Repository

| Path | Content |
|---|---|
| `ContractiveBergman/` | the formalization: `Defs.lean`; Section 2: `OneVar`, `Inclusion`, `Carlen`, `Variational`, `Sphere`, `SphereRemark`; Section 3: `Tensor`, `Polydisc`, `MultiCoeff`, `DivisorFun`, `Dirichlet`; Section 4: `HilbertForm`, `WeakProduct`, `HilbertSchmidt`, `Diagonal`; Section 5: `Carleson` |
| `Monotonicity/` | files of `MR4929479` |
| `ContractiveBergmanChallenge.lean`, `ContractiveBergmanSolution.lean`, `comparator/` | self-contained statements of the main results and the comparator check |
| `blueprint/` | one detailed proof document per module, guides, quality pass |
| `reviews/` | independent reviews of the statements and proofs before the implementation |
| `NOTEBOOK.md` | errors, gaps, choices and simplifications |
| `fixed/` | the corrected paper (the TeX and the version with changes in red are kept locally) |

Made with Claude Code: design by Claude Opus 5.6, independent reviews by agents, implementation by Claude Sonnet 5.6. License: Apache-2.0.
