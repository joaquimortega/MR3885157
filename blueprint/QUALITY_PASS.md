# Quality pass (Tau Ceti filters)

Scope: all modules of `ContractiveBergman/` except `Defs.lean`. No statement of a theorem in `comparator/challenge.json` changed. The other differences are helper lemmas: made private, renamed, merged or replaced by library lemmas.

## Q1. Copies of library lemmas
* `TraceGradient`: the Laplacian as a sum of second derivatives and as the trace of the derivative of the gradient, the norm of a functional in an orthonormal basis and the differentiability of the gradient are now library lemmas (`TauCeti.laplacian_eq_sum_fderiv_fderiv_orthonormalBasis`, `TauCeti.laplacian_eq_trace_fderiv_gradient`, `OrthonormalBasis.norm_dual`, `ContDiffAt.gradient_right`).
* `Sphere/Projection`: polar coordinates are `AnalysisToolkit.lintegral_eq_lintegral_circleMap`.
* `Carlen`: the exhaustion of the disc is `MeasureTheory.AECover`.
* `WeakProduct`: the Poisson formula on the circle is the one of Mathlib. `Carleson`, `Diagonal`: Beta integrals and products of geometric series of Tau Ceti, the integral test and polarization of Mathlib.
* `Variational`: the second derivative test, Rademacher's theorem on an interval and the derivative of an inverse function are library lemmas.
* Kept after a search: a local decreasing rearrangement (the module `DecreasingRearrangement` of Tau Ceti is not compiled in our copy); the chain rule `laplacian_comp_real` (Tau Ceti has `ContDiffAt.laplacian_fun_comp`, in a module that is not compiled in our copy); completeness of `L^p` for `0 < p < 1` (Mathlib asks for `1 ≤ p`); `∑ n^{-s} ≤ 1 + 1/(s-1)`.
* `exact?` was used on a part of the general lemmas only, and stopped by timeout on seven of them; the others were searched by name.

## Q2. Lemmas proved twice
Merged, one public copy each in the lowest module: the circle measure (`isProbabilityMeasure_circleMeasure`, `ae_norm_eq_one_circleMeasure`, `bergmanMeasure_one`) and `one_le_binomCoeff` in `OneVar`; `measurable_polyFun` in `Tensor`; `memLp_polyFun`, the dilation lemmas, `one_le_multiCoeff` and the pairing with a symbol (`symbolPairing_eq_sum`, `symbolPairingₗ`) in `Polydisc/Basic`; `primeProd_add` in `Dirichlet/Basic`; the integrals of powers of `|w|`, used in `WeakProduct` and `Carleson`.
Left: `integral_circleMeasure_rotate` (`Polydisc/Basic`) and the private `measurePreserving_mul_circleMeasure` (`Carleson`) both say that rotations preserve the circle measure; `integrable_moebiusMeasure` and `integral_hypGrad_sq` (`Variational`) overlap with lemmas of `Carlen`, which `Variational` does not import.

## Q3. Hypotheses and imports
Removed: `1 < α` in `map_cayley_discMeasure`; a `SecondCountableTopology` instance in `Sphere`; the imports of `Dirichlet` in `Carleson` and `HilbertForm`, of `DivisorFun` in `HilbertSchmidt`, of `OneVar` in `WeakProduct`. The files import all of `Mathlib`; left.

## Q4. Long proofs
The long proofs (up to about 270 lines) are split into named private lemmas, along the steps of the argument. Three have between 80 and 90 lines: `exp_hypercontractive` (`Sphere/Subharmonic`), `eLpNorm_dilate_le_fin` (`Tensor`) and `parts_bound` (`Variational/Bliss`); not split further.

## Q5. Names and docstrings
Short names of the first version are replaced by descriptive ones, for example `Fe`, `ue`, `Ge` → `regNormSq`, `regDensity`, `regGradient` in `Carlen` and `Phi` → `phiSeries` in `Sphere`. The namespaces `Diag` and `Carl` are gone. Every public declaration has a docstring, and the module docstrings say what is proved and how.

## Q6. Blueprint
Every document ends with "Implementation notes": where the final proof differs from the text.

## Candidates for the library
| Name | File | Statement |
|---|---|---|
| `eLpNorm_rpow_min_add_le` | `Polydisc/Lp` | `‖f+g‖_p^{min(p,1)} ≤ ‖f‖_p^{min(p,1)} + ‖g‖_p^{min(p,1)}` for all `p > 0` |
| `exists_tendsto_eLpNorm_of_cauchy` | `Polydisc/Lp` | completeness of `L^p` for all `p > 0` |
| `eLpNorm_dilate_le` | `Tensor` | contractive dilation inequalities pass from the factors to a product, also infinite |
| `sum_sum_mul_le_of_schur` | `DivisorFun` | Schur test for finite sums |
| chain and product rules | `TraceGradient` | Laplacian of a composition and of a product |
| `exists_forall_norm_bilin_le_mul`, `exists_linearMap_norm_le_seminorm` | `WeakProduct` | uniform boundedness for bilinear forms with linear relations; Hahn–Banach for a seminorm (both from MR2993031) |
| `measurePreserving_mul_circleMeasure` | `Carleson` | rotations preserve the measure of the circle |
| `bliss_sobolev` | `Variational/Bliss` | sharp radial Sobolev inequality in real dimension `N > 2` |
| `exists_hypRearrangement` | `Variational/Rearrangement` | decreasing rearrangement for the hyperbolic area: it keeps the integrals of the powers and does not increase the Dirichlet integral |
