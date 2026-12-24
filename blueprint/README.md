# Blueprint
One file per module; the Lean statements are in `ContractiveBergman/<Module>.lean`, the proofs are written here.

| File | Lean modules | Paper | Depends on |
|---|---|---|---|
| M01_OneVar | `OneVar` | 2.1: (3)-(6) | `Defs`, `Monotonicity` |
| M02_Inclusion | `Inclusion` | Theorem 1, Question, Corollaries 2, 3, (7), (8) | M01, `Monotonicity` |
| M03_Carlen | `Carlen` | Lemma 4 | M01 |
| M04_Sphere | `Sphere`, `SphereRemark` | Lemma 7, Theorem 6, Remark | M01, M02 (remark only) |
| M05_Tensor | `Tensor` | Minkowski argument of Section 3 | none (one-variable facts are hypotheses) |
| M06_Polydisc | `Polydisc` | (15)-(17), Lemmas 8, 9 | M01, M02, M04, M05 |
| M07_DivisorFun | `DivisorFun` | (18)-(20), tools for sums | M01 |
| M08_Dirichlet | `Dirichlet` | (21), Theorems 10-12 | M06, M07 |
| M09_HilbertForm | `HilbertForm` | Theorems 13, 16 | M08 |
| M10_WeakProduct | `WeakProduct` | Lemma 14, Theorem 15 | M06 |
| M11_HilbertSchmidt | `HilbertSchmidt` | Theorem 17 | M06, M07 |
| M12_Diagonal | `Diagonal` | Lemmas 18, 19, Theorem 20 | M06 |
| M13_Carleson | `Carleson` | Section 5 | M08, M12 |
| M14_Variational | `Variational` | Lemma 5 | M02, `Monotonicity` |

`Monotonicity` is the part of the formalization of MR4929479 that is used here (see `Monotonicity/README.md`). The result of the quality pass is in `QUALITY_PASS.md`.

Notation: `m_α` = `bergmanMeasure α`; `‖f‖_{α,p}` = `bergmanNorm α p f` (one variable) or `polyNorm α p` (several variables);
`c_α(j)` = `binomCoeff`, `c_α(κ)` = `multiCoeff`, `d_α(n)` = `divisorFun`; `⟨P,φ⟩` = `symbolPairing 2 ρ P` where `φ = ∑ conj(ρ_κ) z^κ`.
All the norms are in `[0,∞]` (`eLpNorm`), so a statement "bounded" is "finite". `eLpNorm` is `∞` for functions that are not a.e. strongly measurable.
Mathlib has no quasi-triangle inequality with constant 1 for `p < 1`: use `eLpNorm_add_le'` (constant `LpAddConst`) or `|x+y|^p ≤ |x|^p+|y|^p`.

## Changes with respect to the paper
* Theorem 1: the proof of the paper uses a compactness claim that is false (item 4 of `NOTEBOOK.md`); we use the comparison theorem of MR4929479, which gives every `α > 1`.
* Theorem 6: Beckner's theorem is replaced by an entropy inequality for Poisson extensions, proved here.
* Theorem 12 holds with no Möbius factor for every `0 < p ≤ 2`, as a consequence of the general inclusion.
* Theorem 16: Rankin's trick instead of the asymptotic formula (26).
* Theorems 10, 13, 24: the embeddings quoted from Olsen and Olsen-Saksman get elementary proofs with a Schur test.
