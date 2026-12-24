# rv4: `M14_Variational.md` and `ContractiveBergman/Variational.lean` (Lemma 5)

## Verdict
* **Statement: true as written and faithful.** It can be frozen. No blocker.
* **Written proof: correct.** I redid every computation by hand and found no wrong sign, constant or boundary term. The gaps are of detail (F4-F9).
* **Step 3 should be rewritten before anybody implements it** (F1). It needs facts that are private, only Euclidean, or not compiled in the package store. A shorter argument, the "band inequality", needs only Sard, coarea and the isoperimetric inequality. It removes `m'`, the area formula and the separate proof that `u*` is Lipschitz.

## 1. The Lean statement
Checked and right:
* `moebiusMeasure` has the factor `1/π`, so `dμ = dm/(1-|w|²)²` with `m(𝔻) = 1`. It is `Monotonicity.discMeasure` by `rfl` (checked in Lean).
* `sobolevEnergy`: `A = (α-2)/(α-1)`, `4B/α = 4/(α(α-1))`, as in (11). `((1-|w|²)/2·‖G‖)² dμ = ¼‖G‖² dm`. The operator norm of a real functional on `ℂ` is the Euclidean length of the gradient.
* `IsNormalizedSobolev`: exponent `2(α+1)/α = 2q/p`, read in `ℝ`; it is a `∫⁻`, so it has no junk value.
* Junk values: for an `IsSobolevPair`, `v ∈ L²(μ)` and `G ∈ L²(dm)`, so both Bochner integrals of `sobolevEnergy` are genuine. `G` is determined a.e. by `v`. Values outside the disc are irrelevant (both measures live on the ball).
* The minimiser `u₀ = (1-|w|²)^{α/2}` is in the class for every `α > 1`: `∫u₀²dμ = 1/(α-1)`, `∫|∇_H u₀|²dμ = α/(4(α-1))`, both finite exactly for `α > 1`; the cut-off of Step 1 works. `α∫u₀^s dμ = 1`, `E(u₀) = α/4`. The minimum of (11) is `1/(α-1)`.
* "`C²`" is strengthened to `C^∞`.

**The function space.** The printed `W^{1,2}` is only `∫|∇_H u|²dμ < ∞`. Under the constraint (12) it gives *the same* competitors as the Lean class. If `∫|∇u|²dm < ∞` and `∫|u|^s(1-|w|²)^{-2}dm < ∞`, the boundary trace is `0`; so `u ∈ W₀^{1,2}(𝔻)`, and Hardy's inequality gives `u ∈ L²(μ)` and approximation by `C_c^∞(𝔻)` in both norms. So Lean solves the printed problem, not a restricted one (paper argument, not formalised).

## 2. Findings
**F1 (major). Step 3: replace the derivative of `m`, the area formula and the Lipschitz argument by one inequality.**
As written, Step 3 is right, but it needs `-4πm'(t) ≥ ∫_{u=t}|∇u|^{-1}` for functions that are not Morse. The library has this on a manifold only for Morse functions and only as private lemmas of `Monotonicity/Geometry/Morse.lean`; Tau Ceti has it only for Euclidean space, in a module that is not compiled (F2).
*Fix.* Let `ũ = u ∘ discCoordinate I` on `ℍ`, `p(σ) = σ(1+σ)`, `v = u*`, and `D(σ) = ∫_{u > v(σ)}|∇_H u|²dμ`, which is nondecreasing and `≤ ∫_{u>0}|∇_H u|²dμ`. **Band inequality:** for `0 < σ₁ < σ₂`

  `p(σ₁)(v(σ₁)-v(σ₂))² ≤ (D(σ₂)-D(σ₁))(σ₂-σ₁)`.

  *Proof.* Let `t₁ = v(σ₁) > t₂ = v(σ₂)` (otherwise it is trivial) and `S = {t₂ < ũ < t₁}`. For a.e. `t ∈ (t₂,t₁)`: `t` is a regular value and `σ₁ < m(t) < ∞`, so the length of `{ũ=t}` is at least `4π√p(m(t)) ≥ 4π√p(σ₁)`. Coarea with the weight `1_S` gives `4π√p(σ₁)(t₁-t₂) ≤ ∫_S|∇ũ| ≤ (∫_S|∇ũ|²)^{1/2}·|S|^{1/2}`. Finally `|S| = 4π(m(t₂) - μ{u ≥ t₁}) ≤ 4π(σ₂-σ₁)`, because `m(v(σ₂)) ≤ σ₂` and `μ{u ≥ t₁} = lim_{t↑t₁} m(t) ≥ σ₁`; and `∫_S|∇ũ|² ≤ 4π(D(σ₂)-D(σ₁))`. ∎
  Consequences:
  1. With `|∇ũ| ≤ Λ`: `√p(σ₁)·(v(σ₁)-v(σ₂)) ≤ Λ(σ₂-σ₁)`, so `v` is locally Lipschitz on `(0,∞)`.
  2. `v` and `D` are monotone, so differentiable a.e., and `p v'² ≤ D'` a.e.; hence `∫p v'²dσ ≤ ∫_{u>0}|∇_H u|²dμ`. This step is **proved in Lean** (`band` in `scratch/rv4_check.lean`, 45 lines, standard axioms).

**F2 (major, practical). Two modules one would like to import have no `.olean` in the read-only store:** `TauCeti.MeasureTheory.Function.DecreasingRearrangement` and `TauCeti.Geometry.Manifold.Sard.Basic` (also `Coarea.DistributionFunction`, `Coarea.Critical`, `Gradient.Isometry`). Importing them fails.
*Fix.* For Sard use the normed-space version on `ℂ`, which is compiled; the critical points of `ũ` are the preimages of those of `u`. For `u*` copy with a provenance line the definition and the few lemmas needed (table below); all the imports of that file that I looked up are compiled.

**F3 (major, missing lemma). Conformal invariance of the Dirichlet integral between `ℍ` and the disc is used but nowhere stated:** `‖mgradient ũ τ‖ = (1-|w|²)/2·‖fderiv u w‖`, `w = discCoordinate I τ`.
*Fix.* `‖mgradient (g ∘ coe) τ‖ = τ.im·‖fderiv ℝ g τ‖` is **proved** in `scratch/rv4_grad.lean`. There remains the chain rule for the Cayley map `C`: `|C'(τ)| = 2/|τ+i|²` and `1-|C(τ)|² = 4 Im τ/|τ+i|²` (the last one is the private `one_sub_norm_sq_cayley` of `SU11Model.lean`). Then integrate with `map_riemannianVolume_upperHalfPlane_eq`.

**F4 (minor, simplification). Step 2 is not needed.** Apply Step 3 to `|ũ|` on the open set `{ũ ≠ 0}`, where it is smooth: `{|ũ| ≥ r}` is compact for `r > 0`, and a.e. `r` is regular for both `u` and `-u`. This also fits the lemma `hasSmoothBoundary_superlevel`, which has an open set `U`. If Step 2 is kept, `∇u = 0` a.e. on `{u = 0}` is not needed: `∫|∇u|² ≥ ∫_{u>0}+∫_{u<0}` is trivial and is the direction used.

**F5 (minor). Step 5, behaviour at the ends.** The asymptotics are right (`θ' ~ ψ^{1/α}` at `0`, `θ' ~ (π/2-ψ)^α` at `π/2`) but stated without proof. Write `W(x) = x(1-x)h²/b(y(x)) = α²θ'²`, `b(y) = τ^{2α-1}(1-τ)`, `τ = y^{1/α}`. Elementary bounds suffice:
  `y ≥ c(1-x)^α x^{α+1}/(α+1)` gives `W ≤ Cx^{1/α}` near `0`; `1-τ ≥ (1-y)/α` and `1-y ≥ c x^α(1-x)^{α+1}/(α+1)` give `W ≤ C(1-x)^α` near `1`.

**F6 (minor, simplification). Step 5 without trigonometric functions.** With `P = x(1-x)`, `q = (2α-1)/τ - 1/(1-τ)`, `ℓ = log W`: `ℓ' = (2α+1)(1-2x)/P - qτ'`, `τ'² = Wτ(1-τ)/(α²P)`. At an interior maximum (`ℓ' = 0`, `ℓ'' ≤ 0`)
  `W·τ(1-τ)[-q' - (1-α)q/τ - (1+α)q²/(2α+1)] ≤ 2α²(2α+1)`, and
  `τ(1-τ)[…] = α + ((2α-1)(1+(1-τ)/τ) + ατ/(1-τ))/(2α+1) ≥ α` (identity checked with sympy).
  So `W ≤ 2α(2α+1) ≤ 4α(α+1)`, the same bound as the blueprint. The fact "`ℓ'' ≤ 0` at a local maximum" is not in Mathlib under that form; a 10-line proof from `isLocalMin_of_deriv_deriv_pos` is in `scratch/rv4_check.lean`.

**F7 (minor, simplification). Step 6 without the limit of densities.** Take `g = V^s/∫V^s` on `(0,∞)`, so `T : (0,R₀) → (0,∞)`, and use `T_L = min(T,L)` in the integration by parts:
  `∫₀^L g^{1-1/N}ρ^{N-1}dρ ≤ (1/N)∫₀^{R₀} f^{s(1-1/N)}(r^{N-1}T_L)'dr ≤ (s(1-1/N)/N)‖f'‖(∫f^sT²r^{N-1})^{1/2}`,
  the boundary term at `R₀` vanishing because `T_L ≤ L` and `f(R₀) = 0`. Then `L → ∞` by monotone convergence on the left only; there is no renormalisation.

**F8 (minor). `κ² = S` should be a computation, not "all the inequalities are equalities".** With `Z = ∫V^sr^{N-1}`, `I₁ = ∫V^{s(1-1/N)}r^{N-1}`, `I₂ = ∫V^sr^{N+1}`: by parts `N I₁ = 2(N-1)I₂`, and the ground state identity gives `(N-2)²I₂ = N(N-2)Z`; hence `κ² = N(N-2)Z^{2/N} = S`, and `2cZ = 1`. State also that `S = N(N-2)(2c)^{2/s-1}`; the blueprint never gives the value.

**F9 (minor, precision).**
* Step 3: `∇` and `dA` are both Euclidean or both hyperbolic in `∫|∇u|²dA`; say which. In `-4πm' ≥ ∫|∇u|^{-1}` they are hyperbolic.
* Step 4: say that the integration by parts is on `[ε,M]`, with `v` Lipschitz there, and then `ε → 0`. For `α < 2`, `λ < 0`, so (R) needs `∫v² < ∞` (true: `v` is bounded with bounded support).
* Step 6: `f^{s(1-1/N)}` is locally Lipschitz because `s(1-1/N) > 1`; `T` is `C¹` because `f` is continuous. If `‖f'‖ = ∞` there is nothing to prove.
* Step 6: the phrase "`x = r²/(1+r²)`... choose the orientation" should be deleted; the substitution is `x = 1/(1+r²)`.

**F10 (minor). Notebook, item 3.** Add that the printed space and the constraint (12) together force zero boundary values (Section 1), so the printed minimisation problem is well posed; only the norm equivalence and the inequality for the bottom of the spectrum fail for constants.

**F11 (suggestion).** State the sharp inequality (S) for `IsSobolevPair` as a public theorem. It is stronger than Lemma 5, which does not say who the minimiser is. `lemma5` is not in `ContractiveBergmanChallenge.lean`; I do not know if this is intended.

## 3. Computations confirmed by hand
* Step 1: all constants. Step 2: `(a+b)^{2/s} ≤ a^{2/s}+b^{2/s}`, `s = 2+2/α > 2`.
* Step 3: hyperbolic area `= 4πμ`; `L² ≥ 4πA+A² = 16π²m(1+m)`; (3.1); the passage to `u*` as written is also valid (jumps of `m` are flat pieces of `u*`; the exceptional levels are a null set because `u*` is locally Lipschitz).
* Step 4: the identity `b+b² = λ`, both boundary terms, (R) ⇔ (B), and `y = τ^α`.
* Step 5: (Bl) ⇒ (B) given the claim; the two differentiations; the coefficient `2α + …`.
* Step 6: `h dx = 2cV^sr^{N-1}dr`; `-(r^{N-1}V')' = N(N-2)V^{s-1}r^{N-1}`; (Bl) ⇔ (Bl'); change of variables, AM-GM, `s(1-1/N)-1 = s/2`, signs of the boundary terms, convergence of the integrals (`N > 2` is enough).

## 4. Library declarations
"Compiled" = there is an `.olean` in the store.

| Need | Declaration | State |
|---|---|---|
| Isoperimetric inequality | `Monotonicity.isoperimetricInequality_upperHalfPlane_poincare`, field `le_sq` | ok; for open `A` with compact closure, `HasSmoothBoundary`, `\|A\| ∈ massInterval` |
| Area `= 4πμ` | `Monotonicity.map_riemannianVolume_upperHalfPlane_eq`; `volumeMeasure_eq_riemannianVolume` (`Geometry/Bridge`) | ok |
| Coarea on `ℍ` | `Monotonicity.lintegral_mul_enorm_mgradient_eq`, `aemeasurable_lintegral_level` | ok; needs an open set without critical points, `C¹`, measurable weight; instances on `ℍ` checked |
| Smooth boundary of `{u > r}` | `Monotonicity.hasSmoothBoundary_superlevel` (`Geometry/Morse.lean:706`) | **private**: copy it (25 lines) |
| Cauchy-Schwarz on a level, `levelInv`, `levelGrad`, `ae_hasDerivAt_superlevelVolume` | same file | **private**, the last one only for Morse functions; not needed with F1 |
| Sard on `ℂ` | `ContDiff.ae_forall_surjective_fderiv` (`TauCeti.Analysis.Calculus.Sard.OutermostStratum`) | compiled; application to `u : ℂ → ℝ` checked |
| Sard on a manifold | `ContMDiff.isNullSet_image_criticalPoints` (`TauCeti.Geometry.Manifold.Sard.Basic`) | **not compiled**; not needed |
| `-m' ≥ ∫\|∇u\|^{-1}` | `MeasureTheory.ae_setLIntegral_inv_enorm_fderiv_le_ofReal_neg_deriv` (`TauCeti…Coarea.DistributionFunction`) | Euclidean only, **not compiled**; not needed with F1 |
| `u*` | `MeasureTheory.Measure.decreasingRearrangement`, `lt_decreasingRearrangement_iff`, `antitone_decreasingRearrangement`, `measure_setOf_decreasingRearrangement_lt_le`, `volume_restrict_setOf_lt_decreasingRearrangement`, `lintegral_rpow_decreasingRearrangement` | **not compiled**: copy (values in `ℝ≥0∞`) |
| Pólya-Szegő | `LipschitzWith.lintegral_ofReal_comp_norm_fderiv_toReal_schwarzRearrangement_le` | Euclidean rearrangement only; useless here |
| Gradient on `ℍ` | `UpperHalfPlane.inner_tangentSpace`, `norm_tangentSpace`, `TauCeti.Manifold.inner_mgradient` | ok; F3 is missing |
| Disc coordinate | `UpperHalfPlane.discCoordinate`, `discCoordinateHomeomorph` | ok |
| `∫D' ≤ D(b)-D(a)` | `MonotoneOn.intervalIntegrable_deriv`, `MonotoneOn.intervalIntegral_deriv_mem_uIcc` | Mathlib, used in `band` |
| Integration by parts | `AbsolutelyContinuousOnInterval.integral_mul_deriv_eq_deriv_mul` | Mathlib |
| Change of variables | `MeasureTheory.lintegral_image_eq_lintegral_abs_deriv_mul` | Mathlib |
| AM-GM, Hölder | `Real.geom_mean_le_arith_mean2_weighted`, `integral_mul_le_Lp_mul_Lq_of_nonneg` | Mathlib |
| Fatou, a.e. subsequence | `lintegral_liminf_le'`, `tendstoInMeasure_of_tendsto_eLpNorm`, `TendstoInMeasure.exists_seq_tendsto_ae` | Mathlib |
| `SU11.lean`, `theorem4_3` | | not used by this proof; only the technique of transport to `ℍ` in `SU11Model.lean` is relevant |

Nothing found in Mathlib or Tau Ceti for: Bliss's inequality, the sharp Sobolev constant, a rearrangement inequality in the hyperbolic plane (text search for these names).

## 5. Numerical and Lean checks
* `scratch/rv4_num.py`: values for `u₀`; the claim of Step 5 for eight `α` between `1.0001` and `200` (`max θ'²` between `2.24` and `3.91`, always below `4+2/α`); (B), (Bl), (R) for 400 random functions for each of `α = 1.02, 1.2, 2, 5, 20`; `κ² = S` for three `α`. All consistent, except (R) for `α = 1.02`, where the output (`-0.77`) is a failure of the quadrature at a singularity `t^{α-2}`: with a better rule in `rv4_num2.py` (R) holds for `α = 1.06, 1.1, 1.5`. (R) for `α = 1.02` was not recomputed; (B), which is equivalent, holds there.
* `scratch/rv4_num2.py`: (S) and the band inequality for six random functions on the disc, not radial, signs of the bumps random: both hold (smallest ratio in the band inequality `1.21`).
* `scratch/rv4_check.lean`, `scratch/rv4_grad.lean`: compile without `sorry`; the two theorems with `#print axioms` use only the standard axioms.

## 6. Not verified
* The band inequality itself, the claim of Step 5 and Step 6 are checked on paper and numerically, not in Lean.
* The equality of the two function spaces under (12) is a paper argument.
* I did not check that the copied part of `DecreasingRearrangement` compiles on its own.
* The remark that (S) and Lemma 4 give a second proof of Theorem 1 is right for `f` analytic in the closed disc (`β = α/2 > 1/2`, then `u ∈ W`); I did not check the density argument for general `f`.
