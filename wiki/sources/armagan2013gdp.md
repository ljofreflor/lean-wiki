# Source: Armagan–Dunson–Lee (2013) — Generalized double Pareto shrinkage

**Stable ID:** `src:armagan2013gdp`  
**Citation:** [armagan2013gdp](../../sources/bibliography.bib)  
**Status:** Digested from native arXiv LaTeX (`gdp_final.tex`). Partial Lean formalization in `LeanWikiLib` (density + Fan–Li Prop. 3–4 calculus).  
**Authority:** Prefer `sources/papers/armagan2013gdp/gdp_final.tex` over PMC HTML (formula OCR errors).  
**PMC:** https://pmc.ncbi.nlm.nih.gov/articles/PMC3903426/

## Scope

Bayesian shrinkage prior for linear regression coefficients with:
- analytic density (folded generalized Pareto),
- normal and Laplace scale-mixture representations,
- Gibbs sampling for fully Bayesian inference,
- MAP / EM and one-step estimators with Fan–Li penalty properties and Zou-style oracle asymptotics.

Setting is Gaussian linear models with fixed $p$ asymptotics in the oracle theorems. Discussion mentions possible GLM use but does not prove GLM oracle results.

## Extracted objects

| ID | Kind | Title |
| --- | --- | --- |
| [def:gdp](../definitions/gdp.md) | definition | Generalized double Pareto density |
| [def:gdp-penalty](../definitions/gdp-penalty.md) | definition | Induced log-penalty and MAP objective |
| [prop:gdp-scale-mixture](../theorems/gdp-scale-mixture.md) | proposition | Normal–Exp–Gamma hierarchy (Prop. 1) |
| [prop:gdp-limits](../theorems/gdp-limits.md) | proposition | Bridge to Normal–Jeffreys and Laplace (Prop. 2) |
| [prop:gdp-thresholding](../theorems/gdp-thresholding.md) | proposition | Thresholding rule (Prop. 3) |
| [prop:gdp-continuity](../theorems/gdp-continuity.md) | proposition | Continuity subfamily (Prop. 4) |
| [thm:gdp-map-oracle](../theorems/gdp-map-oracle.md) | theorem | GDP(MAP) oracle properties (Thm. 1) |
| [thm:gdp-os-oracle](../theorems/gdp-os-oracle.md) | theorem | GDP(OS) oracle properties (Thm. 2) |
| [tech:gdp-em-weights](../techniques/gdp-em-weights.md) | technique | Laplace-mixture EM weights / one-step adaptive LASSO |

## Project links

- **glm-oracle:** explicit literature antecedent. GDP Gamma mixing on Laplace rates yields EM weights of the form $(\alpha+1)/(\lvert\beta_j^{(k)}\rvert/\sigma+\eta)$, matching the project's candidate weight class. Oracle theorems here are for Gaussian linear models and one-step / MAP estimators, not general GLMs.
- Frontier: [frontier:armagan2013gdp](../frontiers/armagan2013gdp.md)

## Provenance corrections vs PMC HTML

| Topic | Correct (native TeX) | Incorrect PMC rendering |
| --- | --- | --- |
| Prop. 3 thresholding | $\eta < 2\sqrt{\alpha+1}$ | $\eta < 2\alpha+1$ |
| Prop. 4 continuity | $\eta = \sqrt{\alpha+1}$ | $\eta = \alpha+1$ |
| Continuous threshold | $\lvert\hat\beta_j\rvert \le \sigma\sqrt{\alpha+1}$ | $\lvert\hat\beta_j\rvert \le \sigma(\alpha+1)$ |
| Thm. 1 rates | $\alpha'_n/\sqrt n\to 0$, $\eta'_n\sqrt n\to c$ | $\alpha'_n/n\to 0$, $\eta'_n n\to c$ |
