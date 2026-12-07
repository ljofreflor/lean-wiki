# Formalization frontier: Griffin NEG / BaLasso / Johnson PEF (audited)

**Stable ID:** `frontier:griffin-balasso-johnson-2026-12`

## Semantic corrections (2026-12-07 audit)

1. **Johnson C.2(b)** uses `√n · inf q → ∞` (not `n · inf`). Full C.2 includes
   active `q' → 0`. Documented bridge `q_n = w_n / n`.
2. **NEG ≠ GDP.** Armagan Prop. 1: GDP mixes Gamma on Laplace rate `λ`.
   Griffin mixes on `λ²`; marginal has no simple closed form. Lean no longer
   identifies the hierarchies.

## Verified Lean

| Result | Status |
| --- | --- |
| `OraclePenaltyCondition` (a₁+a₂+b, √n sparsity) | defs + algebraic theorems |
| `q = w/n` active-rate bridge | proved |
| `logPenalty_oracleSparse_of_lower` (√n) | proved |
| `logPenalty_oracleActiveDeriv_of_gamma_tendsto` | proved |
| `GdpRateMixer` vs `NegLambdaSqMixer` | separated |
| `InversePrior` Bernstein existence + Johnson bridge | proved |
| Gamma EM weight closed form | unchanged benchmark |

## Remaining

* Johnson PDF (appendix proofs)
* Measure-theoretic properness (`μ{0}=0`, moment bounds)
* Sparse-rate bridge `OracleSparse ↔ WeightOracleSparse` (scaling of `sInf`)
* Inverse design: concrete non-Gamma `(π_θ, T)` with proved weight oracle rates
