# Theorem: Joint MAP learning of the Gamma–Exponential hyperparameters `(a, c)` does not exist

**Stable ID:** `thm:gamma-exp-hyperparameter-nonexistence`  
**Lean:** `LeanWikiLib.Shrinkage.GammaExpHyper` (file `LeanWikiLib/Shrinkage/GammaExpHyperNonexistence.lean`)  
**Audit:** `LeanWikiLib/AxiomAuditGammaExpHyper.lean` (10 declarations; only `propext`, `Classical.choice`, `Quot.sound`)  
**Related:** [thm:gamma-exp-joint-em-oracle](gamma-exp-joint-em-oracle.md), which treats `(a, c)` as fixed  
**Issue:** lean-wiki #9

## Model

The hierarchy is:

- `β_j | λ_j ~ Laplace(λ_j)`;
- `λ_j | H ~ Gamma(a, rate 1/H)`;
- `H ~ Exp(c)`.

Integrating `λ_j` gives `p(β_j | H, a) = (aH/2)(1 + H|β_j|)^{-(a+1)}`. Keeping every factor that depends on `a` or `c`, the joint log posterior of `(β, H, a, c)` is

```
fullJoint ℓ a c β H = ℓ(β) + p log(a/2) + p log H + log c − cH − (a+1) Σ_j log(1 + H|β_j|).
```

Here `ℓ` is an arbitrary log-likelihood, so the results hold for every GLM.

## Statements

| Declaration | Statement |
|---|---|
| `log_sub_mul_le`, `log_sub_mul_eq` | `log c − cH ≤ −log H − 1`, with equality at `c = 1/H`. |
| `fullJoint_profile_c`, `fullJoint_le_profile` | At `β = 0`, the profile over `c` is attained at `c = 1/H` and equals `ℓ(0) + p log(a/2) + (p−1) log H − 1`. |
| `freeC_unbounded`, `freeC_noMax` | Take `p ≥ 2` and any fixed `a`. Then `sup_{β,H,c>0} fullJoint = +∞`, and no maximizer exists. The path is `β = 0`, `H → ∞`, `c = 1/H → 0`. |
| `freeA_unbounded`, `freeA_noMax` | Take `p ≥ 1` and any fixed `H, c`. Then `sup_{β,a>0} fullJoint = +∞`, and no maximizer exists. The path is `β = 0`, `a → ∞`. |
| `hyperC_unbounded` | Add a `Gamma(α, r)` log hyperprior on `c`, i.e. `(α−1) log c − rc` with `r ≥ 0`. If `α < p`, the objective is still unbounded. |
| `mul_log_sub_le` | `k log a − ra ≤ k log(k/r) − k` for `k, r, a > 0`. |
| `hyperA_bounded` | Assume `ℓ ≤ L` (true for a Gaussian likelihood with known variance), `c > 0` fixed, and a `Gamma(α, r)` hyperprior on `a` with `r > 0` and `p + α − 1 > 0`. Then the objective is bounded above in `(β, H, a)`. |

## Interpretation and scope

- **The degeneracy is a collapse.** Under joint MAP, the free hyperparameters drive the prior to a point mass at `β = 0`. With free `c`, the scale `H → ∞`, so every weight `(a+1)/(1/H + |β_j|)` on a null coefficient diverges. With free `a`, every weight diverges as well. This is not hyperparameter learning.
- **A hyperprior on `c` only helps if it is dimension-dependent.** The obstruction comes from the term `(p−1) log H`. A proper prior on `c` can cancel it only if its shape is at least `p`. Such a prior would be chosen to force the result, which the research directive excludes.
- **A hyperprior on `a` makes the problem bounded, but that is all `hyperA_bounded` shows.** It does not prove that a maximizer exists, nor that it lies in the interior, nor that it has any rate. An analytic heuristic gives `â ≈ (p + α − 1)/(r + Σ_{k∈S} log(1 + H|β_k|))`, which is of order `p/(s log p)`. That size of `â` would create an active-coefficient bias of order `p/(n log p)`. See glm-oracle `research/joint-em-nonorthogonal-proof.md`.
- **Type-II estimation is not covered and is a different problem.** These results concern the joint MAP objective only. Marginal (type-II) estimation of `(a, c)` and EM fixed points over hyperparameters are not formalized.
  - The type-II marginal likelihood `m(y | a, c) = ∫ L(y | β) p(β | a, c) dβ` is bounded by `sup_β L`. The collapse above therefore does not transfer to it.
  - The prior density of `β` at zero, `(a/2)^p p! c^{−p}`, diverges as `c → 0`. Since `m(y | a, c) → L(y | 0)` as `c → 0`, that divergence is not a type-II degeneracy.
  - Whether the type-II maximizer in `c` is interior and informative, given that `c` acts on a single latent `H`, is open.

## Status

Proved in Lean locally (`lake env lean`, pinned Lean `v4.37.0-rc1` and Mathlib `31ce06ea`). The local axiom audit passes for all 10 declarations. Remote CI ("Lean proof verification") passed on PR #11, run 48875874913.
