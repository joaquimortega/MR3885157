# M02: contractive inclusions (`Inclusion`)
The paper proves Theorem 1 with a variational problem. Its existence proof is wrong (W^{1,2} is not compactly embedded in L^s(dμ)). We use `Monotonicity.theorem4_3` (the comparison theorem of the folder `Monotonicity`).

**Key lemma.** `1 < α ≤ β`, `p > 0`, `f` analytic: `‖f‖_{β,pβ/α} ≤ ‖f‖_{α,p}`. Trivial if the right side is `∞` or `f = 0`. By homogeneity `‖f‖_{α,p} = 1`, i.e. `IsDiscNormalized α p f`. Let `s = β/α ≥ 1`, `G(x) = x^s`:
convex and continuous on `[0,1]`, `G(0) = 0`. `G(discDensity α p f) = |f|^{ps}(1-|z|²)^{β} = discDensity β (ps) f` on the disc. For `f₀ = discState α p 0`: `discDensity α p f₀ = (1-|z|²)^α`, so the right side of the theorem is
`∫(1-|z|²)^β dμ = 1/(β-1)`. Hence `(β-1)∫|f|^{ps}(1-|z|²)^β dμ ≤ 1`. (`extIntegral` of a nonnegative function is its integral, `∞` allowed: see its definition; the right side is finite.)

**`bergmanNorm_add_one_le`**: `β = α+1`.
**`bergmanNorm_add_one_eq_iff`**. If `f = 0` on the disc: both sides hold (`C = 0`). Else normalise. (⇒) equality in the key lemma, `G` is not linear on `[0,1]` as `s > 1` (`G(1/2) ≠ G(1)/2`), the value is finite, so the second part of `theorem4_3` gives
`f = w · discState α p a` in the disc, `|w| = 1`; `ξ = a`, `C = w(1-|a|²)^{α/p}` times the norm. (⇐) `f = C(1-ξ̄z)^{-2α/p}`, `C ≠ 0`, is a multiple of `discState α p ξ = discState β (pβ/α) ξ` (same exponents, because `β/(pβ/α) = α/p`); by `isDiscNormalized_discState`
both have norm `1`; so both sides equal `|C|(1-|ξ|²)^{-α/p}`.

**`bergmanNorm_le_bergmanNorm`** (Question). Let `β' = αq/p ≥ α`; the hypothesis says `β' ≤ β`. By `bergmanNorm_antitone`, `‖f‖_{β,q} ≤ ‖f‖_{β',q}`. It remains `‖f‖_{β',q} ≤ ‖f‖_{α,p}`, `q = pβ'/α`.
`α > 1`: key lemma. `α = 1`: for `r < 1`, `g = f(r·)` is continuous in the closed disc; for `γ ↓ 1` the key lemma gives `‖g‖_{γq/p,q} ≤ ‖g‖_{γ,p}`; `continuousOn_bergmanNorm` at `γ = 1` (left side at the point `q/p ≥ 1`) gives `‖g‖_{q/p,q} ≤ ‖g‖_{1,p} ≤ ‖f‖_{1,p}`. Take the supremum over `r`.

**Rest.** `carleman`: `(α,β,p,q) = (1,2,1,2)`. `burbea`: `(1,1+n,p,p(1+n))`. `corollary2`: `(k+1,l+1,k+1,l+1)`, `k ≤ l`: `q/β = p/α = 1`. `corollary3`: first part (5); second `(2,n+2,2/(1+n/2),2)`: `q/β = 2/(n+2) = p/α`. `one_lt_alphaZero`: `√17 > 3`.

## Implementation notes
The proof above is followed. The key lemma with its case of equality, for a function of norm `1`, is `key_normalized`; equality is used only for `α < β`. The two integrals of the comparison theorem are computed by one lemma, because `discState α p 0 = discState β (pβ/α) 0 = 1`.
