# Source: Johnson–Lin–Zeng (2008) — Penalized Estimating Functions

**Stable ID:** `src:johnsonlinzeng2008pef`  
**Citation:** [johnsonlinzeng2008pef](../../sources/bibliography.bib)  
**Status:** Digested from PMC HTML (PDF pending). Lean C.2 corrected.  
**PMC:** https://pmc.ncbi.nlm.nih.gov/articles/PMC2850080/

## Condition C.2 (corrected reading)

With `U_P = U − n q sgn` and `U = ∇ℓ_n` of order `√n`:

1. **C.2(a₁)** For fixed `θ ≠ 0`: `√n · q_n(|θ|) → 0`
2. **C.2(a₂)** For fixed `θ ≠ 0`: `q'_n(|θ|) → 0`
3. **C.2(b)** For every `M > 0`: `√n · inf_{|θ|≤M/√n} q_n(|θ|) → ∞`

(Previous LeanWiki draft incorrectly used `n · inf` in C.2(b). Remark 3's
log-penalty identity matches the `√n` factor.)

## `q_n` versus total-likelihood EM weights `w_n`

In `-ℓ_n + ∑ w_j |β_j|` one has `∂ℓ_n = w sgn`. Johnson's `n q` term is the
same contribution, so **`q_n = w_n / n`**. Equivalently:
* `w/√n → 0` ⟺ `√n q → 0`
* `(inf w)/√n → ∞` ⟺ `√n · inf q → ∞`

## Lean

* `OracleUnbiased` / `OracleActiveDeriv` / `OracleSparse` / `OraclePenaltyCondition`
* `EmWeightSeq`, `normalizedPenaltyOfWeight`, active-rate bridge theorems
* `logPenalty_oracleSparse_of_lower` (√n factor)
* `logPenalty_oracleActiveDeriv_of_gamma_tendsto`
