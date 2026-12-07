# Definition: Generalized double Pareto (GDP)

**Stable ID:** `def:gdp`  
**Source:** [src:armagan2013gdp](../sources/armagan2013gdp.md) Eq. (2.1)  
**Verification:** density definition and positivity formalized in Lean; integrability / moments not yet proved.  
**Lean:** `LeanWikiLib.Shrinkage.GDP.density` in `LeanWikiLib/Shrinkage/GDP/Basic.lean`  
**Axioms:** `propext`, `Classical.choice`, `Quot.sound` (`#print axioms density_pos`)

## Statement

For scale $\xi > 0$ and shape $\alpha > 0$, the generalized double Pareto density on $\theta \in \mathbb{R}$ is
$$
f(\theta \mid \xi,\alpha)
=
\frac{1}{2\xi}
\left(1 + \frac{\lvert\theta\rvert}{\alpha\xi}\right)^{-(\alpha+1)}.
$$
Write $\theta \sim \mathrm{GDP}(\xi,\alpha)$.

## Derived facts (paper)

- Obtained by reflecting Pickands’ generalized Pareto about the origin with location $0$.
- $\mathbb{E}(\theta)=0$ for $\alpha>1$.
- $\mathbb{V}(\theta)=2\xi^{2}\alpha^{2}(\alpha-1)^{-1}(\alpha-2)^{-1}$ for $\alpha>2$.
- Standard double Pareto: $\xi=\alpha=1$, so $f(\theta)=1/\bigl(2(1+\lvert\theta\rvert)^{2}\bigr)$ (Cauchy-like tails).
- Default hyper-parameter suggestion in regression: $\alpha=\eta=1$ with $\xi=\eta/\alpha$ under the mixture parameterization of Prop. 1.

## Dependencies

- Generalized Pareto distribution (Pickands 1975).
- Scale mixtures of normals (West 1987).

## Formalization notes

Done: analytic density function, nonnegativity/positivity, evenness, standard double Pareto specialization.

Remaining: promote to a `MeasureTheory` PDF (integrates to 1); moments for $\alpha>1,2$; relation to folded generalized Pareto. Mathlib search before coding: Pareto, Student-t, Laplace, InverseGaussian.
