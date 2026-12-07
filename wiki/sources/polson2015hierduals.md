# Source: Polson–Scott (2015) — Mixtures, envelopes, and hierarchical duality

**Stable ID:** `src:polson2015hierduals`  
**Citation:** [polson2015hierduals](../../sources/bibliography.bib)  
**Status:** Digested from native arXiv LaTeX (`mixtures-envelopes-sub2.tex`, v2). Partial Lean formalization.  
**Authority:** Prefer `sources/papers/polson2015hierduals/mixtures-envelopes-sub2.tex`.

## Scope

Theory connecting:
- **mixture** representations $p(x)=\int p(x,\lambda)\,d\lambda$ (marginalization),
- **envelope** representations $p(x)=\sup_\lambda p(x,\lambda)$ (profiling),

for statistical objective functions $l(x)+\phi(x)$. Duality links Fenchel–Moreau (convex conjugates) with Bernstein–Widder (completely monotone Laplace transforms). Applications: robust fused lasso, quantile trend filtering, binomial fused double Pareto.

Does **not** prove oracle/frequentist asymptotics; focuses on representation and algorithms (MM / EM / proximal gradient).

## Extracted objects

| ID | Kind | Title |
| --- | --- | --- |
| [def:soft-threshold](../definitions/soft-threshold.md) | definition | Soft-thresholding / prox of $\lambda\lvert\cdot\rvert$ |
| [def:completely-monotone](../definitions/completely-monotone.md) | definition | Completely monotone function |
| [def:log-penalty](../definitions/log-penalty.md) | definition | Double-Pareto / log penalty and dual |
| [tech:exp-mixture-em-weight](../techniques/exp-mixture-em-weight.md) | technique | $\mathbb{E}[\lambda\mid x]=\phi'(\lvert x\rvert)$ for Exp mixtures |
| [thm:exp-mixture-envelope-duality](../theorems/exp-mixture-envelope-duality.md) | theorem | Duality for exponential mixtures (Thm. 2) |
| [thm:gaussian-scale-mixture-duality](../theorems/gaussian-scale-mixture-duality.md) | theorem | Duality for Gaussian scale mixtures (Thm. 3) |

## Project links

- **glm-oracle:** exponential-mixture EM weight $\phi'(t)$ is exactly the Laplace-transform weight class $w_n(t)$; log-penalty / Gamma mixer recovers $(\gamma)/(a+t)$. Soft-thresholding is the scalar M-step.
- **src:armagan2013gdp:** double-Pareto / GDP log penalty is Example 1 here (citing Dunson–Armagan–Lee); hierarchy matches Prop. 1 of Armagan et al.
- Frontier: [frontier:polson2015hierduals](../frontiers/polson2015hierduals.md)
