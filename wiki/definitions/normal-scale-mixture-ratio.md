# Definition: Normal scale mixture via ratio $Z/V$

**Stable ID:** `def:normal-scale-mixture-ratio`  
**Source:** [src:andrewsmallows1974](../sources/andrewsmallows1974.md) §2, Eq. (2.1)  
**Verification:** density formula recorded as definition in Lean  
**Lean:** `LeanWikiLib.Probability.normalScaleMixtureKernel` (alias `normalScaleMixtureDensity`)

## Statement

Let $Z\sim\mathrm{N}(0,1)$ and $V>0$ be independent with distribution function $G$. Set $X=Z/V$. Then for $x\neq 0$, $X$ has density
$$
f_X(x)
=
(2\pi)^{-1/2}
\int_{0}^{\infty}
v\,\exp\bigl(-\tfrac12 v^{2} x^{2}\bigr)\,dG(v).
$$
Moreover $f_X(0)$ exists iff $\mathbb{E}(V)<\infty$.

## Equivalent Laplace-transform view

With $h(y)=f_X(\sqrt y)$, $h$ is the Laplace transform of a measure $H$ related to $G$ by
$$
H(t)=\int (u/\pi)^{1/2}\,dG\bigl((2u)^{1/2}\bigr)
$$
(Lemma, §2).

## Note on parameterization

Polson–Scott write mixtures as $\int \mathcal{N}(x\mid 0,\lambda^{-1})\,p(d\lambda)$ (precision mixer). Andrews–Mallows use the ratio $Z/V$ (so variance $1/V^{2}$). The two are equivalent under $\lambda=V^{2}$.
