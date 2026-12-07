# Proposition: GDP bridges Normal–Jeffreys and Laplace

**Stable ID:** `prop:gdp-limits`  
**Source:** [src:armagan2013gdp](../sources/armagan2013gdp.md) Proposition 2  
**Verification:** cited; Lean status `unformalized`

## Statement

Under the hierarchy of [prop:gdp-scale-mixture](gdp-scale-mixture.md), $\theta\sim\mathrm{GDP}(\xi=\eta/\alpha,\alpha)$ implies:

1. $f(\theta)\propto 1/\lvert\theta\rvert$ when $\alpha=0$ and $\eta=0$ (Normal–Jeffreys limit);
2. $f(\theta\mid\lambda')=(\lambda'/2)\exp(-\lambda'\lvert\theta\rvert)$ when $\alpha\to\infty$ with $\alpha/\eta=\lambda'\in(0,\infty)$ (Laplace limit).

## Proof idea (paper)

1. $\alpha=\eta=0$ places Jeffreys prior $\pi(\lambda)\propto 1/\lambda$, yielding $\pi(\tau)\propto 1/\tau$.
2. The Gamma concentrates at $\lambda'$ in the stated double limit, so the Laplace mixture collapses to a fixed-rate Laplace.

## Formalization notes

Limits require careful topology on improper priors / Dirac measures. Treat as asymptotic statements about finite-$(\alpha,\eta)$ families rather than literal improper objects when formalizing.
