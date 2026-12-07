# Source: Zou (2006) — The Adaptive Lasso and Its Oracle Properties

**Stable ID:** `src:zou2006adaptive`  
**Citation:** Zou, H. (2006). The adaptive lasso and its oracle properties. *JASA* 101(476):1418–1429.  
**Authority:** `sources/papers/zou2006adaptive/zou2006adaptive.pdf`

## Digestion status

Started from publisher PDF text extraction (12 pages). Native LaTeX not available.

## Core mathematical content

### Oracle procedure (Fan–Li language)

A procedure $\delta$ producing $\hat\beta(\delta)$ is an **oracle procedure** if asymptotically:

1. **Selection consistency:** $\{j:\hat\beta_j\neq 0\}=A$ where $A=\{j:\beta^*_j\neq 0\}$.
2. **Estimation rate:** $\sqrt n(\hat\beta(\delta)_A-\beta^*_A)\to_d N(0,\Sigma^*)$ with $\Sigma^*$ the covariance as if $A$ were known.

### Adaptive lasso

Weights $\hat w_j=1/|\hat\beta_j|^\gamma$ (typically from OLS/root-$n$ pilot) and
$$
\hat\beta^{(ada)}=\arg\min_\beta\Big\|y-X\beta\Big\|_2^2+\lambda\sum_j \hat w_j|\beta_j|.
$$
Under suitable $\lambda_n$ rates, the adaptive lasso has the oracle properties in linear models and (under mild conditions) in GLMs.

### Relation to GDP(OS)

Armagan–Dunson–Lee GDP(OS) is a one-step weighted LASSO with weights of the form $1/(|\beta_j^{(0)}|+\eta^\dagger)$, i.e. an adaptive-lasso-type scheme with a ridge floor. Zou’s oracle theory is the linear-model template that GDP(OS) specializes; glm-oracle seeks the GLM extension.

## Formalization targets (project-neutral)

1. Abstract weighted-$\ell_1$ oracle schema (selection + asymptotic normality hypotheses).
2. Soft-thresholding characterization already in LeanWiki (`SoftThreshold`).
3. Do **not** import glm-oracle-specific likelihood normalizations into LeanWiki.

## Links

- [frontier:armagan2013gdp](../frontiers/armagan2013gdp.md)
- [thm:gdp-os-oracle](../theorems/gdp-os-oracle.md)
