# Theorem: Quadratic weighted Lasso ≡ soft-threshold

**Stable ID:** `thm:weighted-lasso-quadratic-soft-threshold`  
**Source:** [src:huangzhang2012apcm](../sources/huangzhang2012apcm.md), Eq. (2) specialized to $\psi(\beta)=\beta^2/2$

## Statement

In one dimension, for $w\ge 0$, $\lambda\ge 0$,
$$
\arg\min_{\beta\in\mathbb R}\Bigl\{\tfrac12\beta^2-\beta z+\lambda w|\beta|\Bigr\}
=\mathrm{softThreshold}(\lambda w;\,z).
$$
Equivalently, `softThreshold (λ·w) z` is a global minimizer of `weightedLassoObj1D quadraticPotential z w λ`.

## Lean

`LeanWikiLib.Optimization.isMinOn_weightedLasso_quadratic` (**proved**; no `sorry`).

## Notes

Completing the square reduces the Huang–Zhang least-squares objective to Polson–Scott / soft-threshold proximal form already in LeanWiki.
