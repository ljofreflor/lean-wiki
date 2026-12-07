# Formalization frontier: Griffin NEG / BaLasso / Johnson PEF

**Stable ID:** `frontier:griffin-balasso-johnson-2026-12`  
**Sources:** [src:griffinbrown2007neg](../sources/griffinbrown2007neg.md), [src:lengtrannot2010balasso](../sources/lengtrannot2010balasso.md), [src:johnsonlinzeng2008pef](../sources/johnsonlinzeng2008pef.md)

## Completed this session

| Result | Lean | Status |
| --- | --- | --- |
| Gamma EM weight closed form `(α+1)/(η+t)` | `gammaEmWeight_eq` | proved |
| Identity with log-penalty weight | `gammaEmWeight_eq_logPenaltyWeight` | proved |
| Large-signal vanishing | `gammaEmWeight_lt_of_large` | proved |
| NEG ≡ GDP (Laplace–Gamma view) | `neg_marginal_eq_gdp` | proved (reuse) |
| Johnson C.2 predicates + log-penalty sparsity lower bound | `OraclePenaltyConditions` | defs + algebraic half |
| BaLasso hierarchy markers / contrast | `BaLasso.lean` | structural |

## Remaining blockers

1. Johnson PDF (appendix proofs of Thm. 1; C.1 details).
2. Measure-theoretic posterior mean `E[λ\|t]` = `w(t)` for general `π` (beyond Gamma closed form).
3. Parabolic-cylinder NEG density (Griffin eq. (3)) — optional; GDP form preferred.
4. GLM score C.1 linearization for logistic/Poisson (uses `ExpFamilyCumulant`).
5. Knight–Fu / Geyer PDFs still pending for argmin asymptotics.

## glm-oracle application

Project Lake package `GlmOracle` now imports LeanWiki and proves:
* `gammaOracleWeight_eq`
* `gammaPenalty_oracleSparse_of_rates` (C.2(b) criterion)
* originality reassessment module
