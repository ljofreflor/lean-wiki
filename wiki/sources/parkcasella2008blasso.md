# Source: Park & Casella (2008) — The Bayesian Lasso

**Stable ID:** `src:parkcasella2008blasso`  
**Citation:** Park, T. and Casella, G. (2008). The Bayesian Lasso. *JASA* 103(482):681–686.  
**Authority:** `sources/papers/parkcasella2008blasso/parkcasella2008blasso.pdf` (PDF text extraction; native LaTeX unavailable)

## Digestion status

Digested from publisher PDF extract (6 pages). Mathpix not used.

## Core mathematical content

### Laplace prior / Lasso MAP

Independent Laplace priors $\pi(\beta_j\mid\sigma^2) \propto \sigma^{-1}\exp(-\lambda|\beta_j|/\sigma)$ yield the Lasso penalty as a MAP objective (conditioning on $\sigma^2$ for unimodality).

### Normal–Exp hierarchy

Laplace as a scale mixture of normals:
$$
\beta_j\mid\tau_j^2,\sigma^2\sim N(0,\sigma^2\tau_j^2),\qquad
\tau_j^2\sim\mathrm{Exp}(\lambda^2/2),
$$
enabling Gibbs sampling with inverse-Gaussian full conditionals.

### Connection to GDP / West / Polson

GDP’s Laplace–Gamma hierarchy (Prop. 1) is the same Normal–scale-mixture philosophy with a Gamma mixer producing double-Pareto tails rather than Laplace. Park–Casella is the Bayesian Lasso special case; West (1987) supplies the general NSM theory already digested.

## Formalization targets

1. Laplace as Normal–Exp mixture (algebraic identity) — overlaps GDP `ScaleMixture` / West.
2. Gibbs full conditionals — optional; not required for glm-oracle oracles.
3. Prefer promoting the mixture identity over MCMC algorithms into LeanWiki.

## Links

- [frontier:armagan2013gdp](../frontiers/armagan2013gdp.md)
- [src:west1987scalemixtures](west1987scalemixtures.md)
