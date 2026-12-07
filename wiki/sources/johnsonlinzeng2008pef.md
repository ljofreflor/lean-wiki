# Source: Johnson–Lin–Zeng (2008) — Penalized Estimating Functions

**Stable ID:** `src:johnsonlinzeng2008pef`  
**Citation:** [johnsonlinzeng2008pef](../../sources/bibliography.bib)  
**Status:** Digested from PMC HTML (PDF acquisition blocked / placeholder). Partial Lean formalization of Condition C.2.  
**PMC:** https://pmc.ncbi.nlm.nih.gov/articles/PMC2850080/  
**DOI:** 10.1198/016214508000000184

## Scope

Variable selection by penalizing general estimating functions `U(β)` (not necessarily scores / gradients of an objective). Covers Buckley–James (censored AFT) and missing-data weighted estimating equations. Establishes abstract oracle asymptotics (root-`n` consistency, sparsity, normality) under Conditions C.1–C.2.

## Condition C.2 (oracle penalty rates)

For penalty derivative factors `q_{λ_n}`:

1. **Unbiasedness.** For fixed `θ ≠ 0`: `√n q_{λ_n}(|θ|) → 0` and `q'_{λ_n}(|θ|) → 0`.
2. **Sparsity.** For every `M > 0`: `n · inf_{|θ|≤M/√n} q_{λ_n}(|θ|) → ∞`.

Satisfied by hard / SCAD / ALASSO / **log-penalty** `q(θ)=λ/|θ|` under suitable `λ_n` rates; **not** by LASSO / EN.

## Theorem 1 (informal)

Under C.1–C.2: existence of a root-`n` approximate zero-crossing; sparsity of inactive coordinates; asymptotic normality of active coordinates with sandwich covariance involving `A+Σ`.

## Relation to glm-oracle

Supplies the **target asymptotic conditions** that EM / one-step weights `w_n` should satisfy for GLM estimating equations. Does not construct hierarchical priors or prove which `π_n` induce oracle `w_n`. PDF still needed for appendix proofs and exact constant statements.

## Lean

* `LeanWikiLib.Statistics.OracleUnbiased` / `OracleSparse` / `OraclePenaltyCondition`
* `logPenalty_sInf_lower_bound`, `logPenalty_oracleSparse_of_lower`
* `logPenaltyRateCondition`
