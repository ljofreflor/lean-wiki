# Theorem: Oracle properties of GDP(MAP)

**Stable ID:** `thm:gdp-map-oracle`  
**Source:** [src:armagan2013gdp](../sources/armagan2013gdp.md) Theorem 1, Remark 3, §8  
**Verification:** cited; Lean status `unformalized`  
**Formula authority:** native TeX rates with $\sqrt n$

## Assumptions

- (A1) $y_i=\mathbf{x}_i\boldsymbol\beta^{*}+\epsilon_i$ with i.i.d. mean-$0$ variance-$\sigma^{2}$ errors (normality not required for this theorem).
- (A2) $n^{-1}\mathbf{X}'\mathbf{X}\to\mathbf{C}$ positive definite.
- Fixed $p$; active set $\mathcal{A}=\{j:\beta^{*}_j\neq 0\}$.

## Statement

Let
$$
\boldsymbol\beta^{(\infty)}_n
=
\arg\min_{\boldsymbol\beta}
\left\{
\lVert\mathbf{y}-\mathbf{X}\boldsymbol\beta\rVert^{2}
+
\alpha'_n\sum_{j=1}^{p}\log(\lvert\beta_j\rvert+\eta'_n)
\right\}
$$
with $\alpha'_n=2\sigma^{2}(\alpha_n+1)$ and $\eta'_n=\sigma\eta_n$. Write $\mathcal{A}_n=\{j:\beta^{(\infty)}_{nj}\neq 0\}$.

If $\alpha'_n\to\infty$, $\alpha'_n/\sqrt n\to 0$, and $\eta'_n\sqrt n\to c<\infty$, then:

1. selection consistency: $\lim_{n\to\infty}\mathbb{P}(\mathcal{A}_n=\mathcal{A})=1$;
2. asymptotic normality: $\sqrt n\bigl(\boldsymbol\beta^{(\infty)}_{n\mathcal{A}}-\boldsymbol\beta^{*}_{\mathcal{A}}\bigr)\xrightarrow{d}\mathrm{N}(\mathbf{0},\sigma^{2}\mathbf{C}_{\mathcal{A}}^{-1})$.

**Remark 3.** The same conclusions hold under the weaker pair $\alpha'_n/(\sqrt n\,\eta'_n)\to\infty$ and $\alpha'_n/\sqrt n\to 0$.

## Proof strategy (paper §8)

Epiconvergence argument following Zou (2006) Thm. 2: reparameterize $\boldsymbol\beta=\boldsymbol\beta^{*}+\mathbf{u}/\sqrt n$, analyze $V_n(\mathbf{u})-V_n(\mathbf{0})$, show inactive coordinates are driven to infinity in the objective unless $u_j=0$, then use KKT conditions for selection consistency.

## Scope limits (for glm-oracle)

Gaussian / linear least-squares objective; sample-size-dependent $(\alpha_n,\eta_n)$; not a general GLM result; does not address EM convergence to the global MAP.
