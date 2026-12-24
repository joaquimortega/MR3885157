# M05: tensorization (`Tensor`)
`P ↦ P(r·)`, one-variable constants `K_i` (with `P = 1`: `K_i ≥ 1`), `p ≤ q`.
1. *Reduction to finitely many variables.* `P` depends on the finite set `V = P.vars`; write `P = rename Subtype.val Q`, `Q : MvPolynomial V ℂ` (`MvPolynomial.exists_finset_rename`). The map `z ↦ z|_V` sends `infinitePi μ` to `Measure.pi` over `V` (`Measure.infinitePi_map_restrict`);
   and `V ≃ Fin n`. The product over `V` of `K_i` is at most the product over `s`, because `K_i = 1` off `s` and `K_i ≥ 1`.
2. *Induction on `n`* for `Measure.pi` over `Fin n`. `n = 0`: constants. Step: `Fin (n+1)`, `z = (x,y)`, `x = z 0`, `y : Fin n → ℂ` (`MeasurableEquiv.piFinSuccAbove`, `measurePreserving_piFinSuccAbove`). For fixed `x` (or `y`) `P(x,y)` is a polynomial in `y` (or `x`): `MvPolynomial.finSuccEquiv`. With `F(x,y) = P(r₀x, r'y)`:
   `‖F‖_{L^q(μ₀×μ')} = ‖‖P(r₀x, r'·)‖_{L^q(μ'(dy))}‖_{L^q(μ₀(dx))} ≤ K'‖‖P(r₀x,y)‖_{L^p(ν'(dy))}‖_{L^q(μ₀(dx))}` (induction) `≤ K'‖‖P(r₀x,y)‖_{L^q(μ₀(dx))}‖_{L^p(ν'(dy))}` (Minkowski, `q ≥ p`)
   `≤ K'K₀‖‖P(x,y)‖_{L^p(ν₀(dx))}‖_{L^p(ν'(dy))} = K'K₀‖P‖_{L^p(ν₀×ν')}`.
   Minkowski: `TauCeti…MinkowskiIntegral.lintegral_Lp_lintegral_le` with exponent `q/p ≥ 1` for `g = |P(r₀x,y)|^p`: `(∫(∫g dy)^{q/p}dx)^{p/q} ≤ ∫(∫g^{q/p}dx)^{p/q}dy`; then the power `1/p`.
Work with `∫⁻ ‖·‖ₑ^p` (`eLpNorm_eq_lintegral_rpow_enorm`); all functions are continuous, so measurable. (If a norm on the right is infinite there is nothing to prove; no bound for the supports of the measures is needed.)

## Implementation notes
How the Lean proof differs from the text above:
* Step 1 uses `MvPolynomial.exists_fin_rename`, which gives `Fin n` directly, without the finite set `P.vars`. The image of `infinitePi μ` under `z ↦ z ∘ f` is computed with `Measure.pi_eq` and `Measure.infinitePi_pi`.
* The measurability that `eLpNorm_eq_lintegral_rpow_eNorm_toReal` requires comes from the continuity of polynomials (`eLpNorm_ofReal_eq_lintegral` of `OneVar`).
