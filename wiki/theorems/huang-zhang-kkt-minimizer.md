# Theorem: Weighted Lasso KKT ⇒ global minimizer (1D)

**Stable ID:** `thm:huang-zhang-kkt-minimizer`  
**Source:** [src:huangzhang2012apcm](../sources/huangzhang2012apcm.md), Eq. (3)

## Statement

Let $\psi$ be convex and differentiable with derivative $\psi'$. Fix $z\in\mathbb R$, $w\ge 0$, $\lambda\ge 0$. If $\widehat\beta$ satisfies the scalar KKT conditions for $g=z-\psi'(\widehat\beta)$:
$$
|g|\le w\lambda,\qquad
(\widehat\beta>0\Rightarrow g=w\lambda),\qquad
(\widehat\beta<0\Rightarrow g=-w\lambda),
$$
then $\widehat\beta$ is a global minimizer of $\beta\mapsto\psi(\beta)-\beta z+\lambda w|\beta|$.

## Lean

`LeanWikiLib.Optimization.isMinOn_of_weightedLassoKKT1D` (**proved**). Supporting: `WeightedLassoKKT1D`, `abs_subgradient_ineq`.
