# Source: Griffin–Brown (2007) — Bayesian adaptive lassos / NEG

**Stable ID:** `src:griffinbrown2007neg`  
**Citation:** [griffinbrown2007neg](../../sources/bibliography.bib)  
**Status:** Digested from WRAP PDF. Partial Lean formalization via GDP Laplace–Gamma identity.  
**URL:** https://wrap.warwick.ac.uk/id/eprint/35537/

## Scope

Normal–Exponential–Gamma (NEG) prior for regression coefficients: Normal scale mixture with Exp–Gamma mixer on the variance. MAP estimation via EM treating variances `ψ_j` as missing data; nonconvex penalties; multimodality when `k > n`. Oracle property discussed through Fan–Li penalty-derivative criteria. Gaussian linear models; exponential-family extension asserted but not proved.

## Key mathematical objects

| ID | Kind | Content |
| --- | --- | --- |
| `def:neg-hierarchy` | definition | `β\|ψ ~ N(0,ψ)`, Exp–Gamma mixer on `ψ` |
| `prop:neg-eq-gdp` | proposition | After Normal–Exp integration: Laplace–Gamma = GDP |
| `tech:neg-em` | technique | EM with `E[1/ψ\|β]`; SVD M-step |
| `prop:neg-oracle-deriv` | proposition | Fan–Li: `p'(|β|)→0` as `\|β\|→∞` implies oracle form |

## Relation to glm-oracle

NEG (variance hierarchy) and GDP / glm-oracle (Laplace-rate hierarchy) describe the **same marginal prior family**. The project's `w_n(t)` is the Laplace-rate EM weight; for Gamma mixers it equals `(α+1)/(η+t)`. Griffin does not characterize general `π_n` for GLM EM oracle weights.

## Lean

* `LeanWikiLib.Shrinkage.NEG.neg_marginal_eq_gdp`
* `LeanWikiLib.Shrinkage.NEG.neg_emWeight_eq_logPenalty`
* Shared backend: `EmWeight`, `GDP.ScaleMixture`
