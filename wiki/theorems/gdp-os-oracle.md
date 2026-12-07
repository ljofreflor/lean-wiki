# Theorem: Oracle properties of GDP(OS)

**Stable ID:** `thm:gdp-os-oracle`  
**Source:** [src:armagan2013gdp](../sources/armagan2013gdp.md) Theorem 2, §8  
**Verification:** cited; Lean status `unformalized`

## Assumptions

Same (A1)–(A2) as [thm:gdp-map-oracle](gdp-map-oracle.md). Initializer $\boldsymbol\beta^{(0)}_n$ is the least-squares estimator in the paper’s proof.

## Statement

Let $\boldsymbol\beta^{(1)}_n$ be the one-step estimator
$$
\boldsymbol\beta^{(1)}
=
\arg\min_{\boldsymbol\beta}
\left\{
\lVert\mathbf{y}-\mathbf{X}\boldsymbol\beta\rVert^{2}
+
\alpha^{\dagger}\sum_{j=1}^{p}
\frac{\lvert\beta_j\rvert}{\lvert\beta_j^{(0)}\rvert+\eta^{\dagger}}
\right\}
$$
with sequences $\alpha^{\dagger}_n\to\infty$, $\alpha^{\dagger}_n/\sqrt n\to 0$, $\eta^{\dagger}_n\sqrt n\to c<\infty$.

Then $\boldsymbol\beta^{(1)}_n$ is selection-consistent and
$$
\sqrt n\bigl(\boldsymbol\beta^{(1)}_{n\mathcal{A}}-\boldsymbol\beta^{*}_{\mathcal{A}}\bigr)
\xrightarrow{d}
\mathrm{N}(\mathbf{0},\sigma^{2}\mathbf{C}_{\mathcal{A}}^{-1}).
$$

## Connection to adaptive LASSO

- Remark 1: $\eta^{\dagger}=0$ recovers Zou (2006) adaptive LASSO with $\gamma=1$.
- Remark 2: $\eta^{\dagger}\to\infty$ with $\alpha^{\dagger}/\eta^{\dagger}\to\lambda^{\dagger}$ recovers ordinary LASSO.

## Scope limits (for glm-oracle)

One-step weighted $\ell_1$ under least squares; proof uses $\sqrt n$-consistent least-squares initializer. Does not establish that full EM iterates inherit the same oracle property, nor GLM score equations.
