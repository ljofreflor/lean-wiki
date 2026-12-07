# Definition: Weighted absolute-penalized convex loss

**Stable ID:** `def:weighted-lasso-convex-loss`  
**Source:** [src:huangzhang2012apcm](../sources/huangzhang2012apcm.md), Eq. (1)–(2)

## Statement

For a convex potential $\psi:\mathbb R^p\to\mathbb R$ and observation $z\in\mathbb R^p$,
$$
\ell(\beta)=\psi(\beta)-\langle\beta,z\rangle.
$$
Given nonnegative weights $\widehat w\in\mathbb R^p$ and $\lambda\ge 0$, the weighted Lasso objective is
$$
\beta\mapsto \ell(\beta)+\lambda\sum_{j=1}^p \widehat w_j|\beta_j|.
$$

## Lean

- `LeanWikiLib.Optimization.convexLoss1D`
- `LeanWikiLib.Optimization.weightedLassoObj1D`
- `LeanWikiLib.Optimization.quadraticPotential`
- `LeanWikiLib.Optimization.weightedCone`, `QuadraticGIF`

(1D case + finite-type cone; finite-$p$ oracle packaging pending.)

## Status

Defined (scalar). Related theorems: [thm:weighted-lasso-quadratic-soft-threshold](../theorems/weighted-lasso-quadratic-soft-threshold.md), [thm:huang-zhang-kkt-minimizer](../theorems/huang-zhang-kkt-minimizer.md), [thm:huang-zhang-bregman-nonneg](../theorems/huang-zhang-bregman-nonneg.md).
