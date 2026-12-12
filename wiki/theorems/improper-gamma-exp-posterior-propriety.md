# Theorem: Posterior propriety of the improper (a = 0) Laplace–Gamma–Exponential hierarchy

**Stable ID:** `thm:improper-gamma-exp-posterior-propriety`  
**Lean:** `LeanWikiLib.Statistics.ImproperGammaExpPropriety`  
**Audit:** `LeanWikiLib/AxiomAuditImproperGammaExpPropriety.lean` (22 declarations; only `propext`, `Classical.choice`, `Quot.sound`)  
**Analytic source:** glm-oracle issue #15  
**Issue:** lean-wiki #17  
**Related:** [thm:gamma-exp-joint-em-highdim-oracle](gamma-exp-joint-em-highdim-oracle.md), whose EM results hold for `a = 0`

## Model

- `y | β ~ N(Xβ, I_n)` with any design `X ∈ ℝ^{n×p}`.
- `β_j | λ_j ~ Laplace(λ_j)`, with density `(λ_j/2) e^{−λ_j|β_j|}`.
- `π(dλ_j | H) = λ_j⁻¹ e^{−λ_j/H} dλ_j` on `(0, ∞)`. This is the `a = 0` limit of `Gamma(a, rate 1/H)`, and it has infinite mass for every `H`.
- `H ~ Exp(c)`, with `c > 0`.

Integrating out `λ_j` gives (`integral_laplace_improper`):

`∫_0^∞ (λ/2)e^{−λ|t|} · λ⁻¹e^{−λ/H} dλ = H/(2(1+H|t|))`.

This marginal is not integrable in `t` (`lintegral_lapMarg_eq_top`), so each coefficient has an improper marginal prior.

## Results

| Declaration | Content |
|---|---|
| `evidence_lt_top_iff` | **The posterior is proper iff every column of `X` is nonzero.** `∫_{(0,∞)} ∫_{ℝ^p} exp(−‖y−Xβ‖²/2) ∏_j H/(2(1+H|β_j|)) · c e^{−cH} dβ dH < ∞ ⟺ ∀ j, X_j ≠ 0`. No condition on `n`, `p` or the rank of `X` is needed, so it covers `p ≫ n`. |
| `evidence_pos` | The evidence is always `> 0` |
| `evidence_lt_top` | Sufficiency |
| `evidence_eq_top_of_zero_col` | Necessity: a zero column gives infinite evidence |
| `lintegral_margLik_mul_eq_top` | **The proper hyperprior cannot be dropped.** The marginal likelihood `m(y | H)` is nondecreasing in `H` and `m(y | 1) > 0`. Hence any hyperprior density with infinite mass on `(1, ∞)` gives infinite evidence, for every `X` and `y`. |
| `flat_hyperprior_evidence_eq_top`, `scaleInvariant_hyperprior_evidence_eq_top` | The flat prior `dH` and the scale-invariant prior `dH/H` both give an improper posterior |

### Reusable lemmas

| Declaration | Content |
|---|---|
| `prod_le_sum_prod_succAbove_rpow` | AM-GM: `∏_j u_j ≤ Σ_j ∏_{k≠j} u_k^{(m+1)/m}` for `u ∈ (0,1]^{m+1}` |
| `sum_sq_ge_line` | `Σ(a_i − b_i t)² ≥ ‖b‖²(t − t₀)²` (Cauchy–Schwarz) |
| `lintegral_gaussKernel_line_le` | The line integral of the Gaussian likelihood along a nonzero column `j` is at most `√(2π/‖X_j‖²)`, uniformly in the other coordinates |
| `lintegral_slice_le` | Slicing on `ℝ^{m+1}` along coordinate `j` (via `MeasurableEquiv.piFinSuccAbove`) |
| `lintegral_prod_one_add_abs_lt_top` | `∫_{ℝ^m} ∏_k (1+|r_k|)^{−q} dr < ∞` for `q > 1` |
| `lintegral_H_lt_top` | `∫_0^∞ (1+H)^p c e^{−cH} dH < ∞` |

## Proof

1. Use `H/(1+H|t|) ≤ (1+H)/(1+|t|)`. The evidence is then at most `∫(1+H)^p c e^{−cH} dH · ∫ e^{−‖y−Xβ‖²/2} ∏(1+|β_j|)⁻¹ dβ`.
2. By AM-GM with `q = p/(p−1)`, the β-factor is at most a sum of `p` terms. In term `j`, integrate `β_j` first. The Gaussian contributes at most `√(2π)/‖X_j‖`, whatever the other coordinates are, because `X_j ≠ 0`. The remaining integral `∏_{k≠j} ∫(1+|t|)^{−q} dt` is finite because `q > 1`.
3. **Necessity.** If `X_j = 0`, the likelihood does not depend on `β_j`, and `∫ H/(2(1+H|t|)) dt = ∞`.

## Scope and limitations

- **How the evidence is defined.** The evidence is the iterated integral over `H ∈ (0,∞)` and then over `β ∈ ℝ^p` of the λ-marginalized kernel. The λ-integration is proved coordinate-wise (`integral_laplace_improper`). The full composition over `(β, λ, H)` follows by Tonelli but is not formalized as one statement.
- **Unit dispersion.** The Gaussian likelihood has unit variance. An unknown dispersion with its own (improper) prior is not covered.
- **GLMs.** For non-Gaussian likelihoods (e.g. logistic), integrating `β_j` against the likelihood is no longer bounded uniformly. The analogue is open.
- **Hyperprior decay.** The necessity result only shows that the hyperprior must have finite mass on `(1, ∞)`. The sharp tail condition is not formalized. Analytically, `m(y | H)` is at most `C·H` and at least of order `(log H)^p`.

## Status

**Proved in Lean** (local compile, no errors or warnings; local axiom audit, 2026-12-12). Remote CI is pending.
