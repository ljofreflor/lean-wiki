# Source: Leng–Tran–Nott (2010) — Bayesian Adaptive Lasso

**Stable ID:** `src:lengtrannot2010balasso`  
**Citation:** [lengtrannot2010balasso](../../sources/bibliography.bib)  
**Status:** Digested from native arXiv LaTeX (`balasso_arxiv.tex`). Partial Lean markers.  
**arXiv:** https://arxiv.org/abs/1009.2300

## Scope

Coefficient-specific Laplace rates `λ_j` in a Bayesian adaptive Lasso:
- Normal scale-mixture representation with Exp mixer on `τ_j²`
- Hierarchical prior `λ_j² ~ Gamma(r, δ)` (or EB-EM updates for `λ_j` / `δ`)
- Gibbs sampling; model averaging over sampled `λ`
- GLM extension via least-squares approximation (LSA; Wang–Leng)

## Key mathematical objects

| ID | Kind | Content |
| --- | --- | --- |
| `def:balasso-rate-sq` | definition | `λ_j² ~ Gamma(r,δ)` |
| `tech:balasso-eb-em` | technique | `λ_j ← √(2/E[τ_j²\|y])`; `δ ← pr/∑ E[λ_j²]` |
| `tech:balasso-lsa` | technique | LSA bridges linear BaLasso to GLM losses |

## Relation to glm-oracle

Related motivation (coefficient-specific rates, EM), but:
- Gamma is on `λ_j²`, not on the Laplace rate `λ_j` used by GDP / `w_n`
- Focus is Bayesian computation / EB, not Fan–Li / Johnson C.2 asymptotics for GLM EM weights
- GLM results are LSA heuristics, not proved oracle theorems

## Lean

* `LeanWikiLib.Shrinkage.BaLasso.RateSquareGammaPrior`
* `ebDeltaUpdate_pos`
* Explicit contrast theorem `gammaOnRate_emWeight`
