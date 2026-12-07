# Theorem: Scalar Poisson / log-linear potential

**Stable ID:** `thm:huang-zhang-poisson-hessian`  
**Source:** [src:huangzhang2012apcm](../sources/huangzhang2012apcm.md), §2 log-linear example

## Statement

For $\psi(\beta)=e^\beta$, one has $\psi'=\psi''=e^\beta>0$, and $\psi$ is convex on $\mathbb R$.

## Lean

`LeanWikiLib.Optimization.poissonPotential`, `convexOn_poissonPotential` (**proved**).
