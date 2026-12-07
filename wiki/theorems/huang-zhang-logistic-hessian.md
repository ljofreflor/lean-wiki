# Theorem: Scalar logistic GLM potential Hessian

**Stable ID:** `thm:huang-zhang-logistic-hessian`  
**Source:** [src:huangzhang2012apcm](../sources/huangzhang2012apcm.md), §2 logistic example

## Statement

For $\psi(\beta)=\log(1+e^\beta)$,
$$
\psi'(\beta)=\frac{e^\beta}{1+e^\beta},\qquad
\psi''(\beta)=\frac{e^\beta}{(1+e^\beta)^2}\in\bigl(0,\tfrac14\bigr],
$$
and $\psi$ is convex on $\mathbb R$.

## Lean

- `LeanWikiLib.Optimization.logisticPotential`, `logisticMean`, `logisticHessian`
- `hasDerivAt_logisticPotential`, `hasDerivAt_logisticMean`
- `logisticHessian_pos`, `logisticHessian_le_one_div_four`
- `convexOn_logisticPotential` (**proved**)

## Blocked

Vector GLM design Hessians $X^\top W(\beta)X$ (matrix calculus packaging).
