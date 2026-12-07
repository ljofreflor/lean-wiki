# Proposition: GDP as Normal–Exp–Gamma scale mixture

**Stable ID:** `prop:gdp-scale-mixture`  
**Source:** [src:armagan2013gdp](../sources/armagan2013gdp.md) Proposition 1  
**Verification:** τ-integrated Laplace–Gamma form proved (`density_eq_laplaceGammaMixture`); full three-level Normal–Exp–Gamma hierarchy optional  
**Lean:** `LeanWikiLib.Shrinkage.GDP.ScaleMixture`

## Statement

Let $\theta \sim \mathrm{N}(0,\tau)$, $\tau \sim \mathrm{Exp}(\lambda^{2}/2)$, and $\lambda \sim \mathrm{Ga}(\alpha,\eta)$ with $\alpha>0$, $\eta>0$.  
Then the marginal density of $\theta$ is $\mathrm{GDP}(\xi=\eta/\alpha,\alpha)$.

## Hierarchy consequences used elsewhere

Integrating out $\tau$ yields a Laplace mixture representation with mixing measure induced by $\mathrm{Ga}(\alpha,\eta)$ on the Laplace rate $\lambda$. This is the source of the EM weight
$$
\mathbb{E}[\lambda_j \mid \beta_j,\sigma^{2}]
=
\frac{\alpha+1}{\lvert\beta_j\rvert/\sigma+\eta}
$$
used in [tech:gdp-em-weights](../techniques/gdp-em-weights.md).

## Assumptions / parameterization

- Gamma shape–rate convention as in the paper: mean $\alpha/\eta$.
- Exponential rate parameterization $\tau\sim\mathrm{Exp}(\lambda^{2}/2)$ as written in Prop. 1.

## Formalization notes

High-value reusable lemma: marginalization of the three-level hierarchy. Proof strategy in paper deferred to integrating the hierarchy; recover from Laplace mixture after integrating $\tau$.
