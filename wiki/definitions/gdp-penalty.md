# Definition: GDP-induced penalty and MAP estimator

**Stable ID:** `def:gdp-penalty`  
**Source:** [src:armagan2013gdp](../sources/armagan2013gdp.md) §4, Eqs. (4.1)–(4.2)  
**Verification:** scalar penalty / Fan–Li diagnostic formalized; full MAP objective not yet.  
**Lean:** `penalty`, `penaltyDeriv`, `fanLi` in `LeanWikiLib/Shrinkage/GDP/FanLi.lean`

## Statement

Under $\beta_j \mid \sigma \sim \mathrm{GDP}(\xi=\sigma\eta/\alpha,\alpha)$ independently, the MAP / penalized least-squares objective (Gaussian likelihood) is
$$
\tilde{\boldsymbol\beta}
=
\arg\min_{\boldsymbol\beta}
\left\{
\frac{1}{2\sigma^{2}}\lVert\mathbf{y}-\mathbf{X}\boldsymbol\beta\rVert^{2}
+
\sum_{j=1}^{p} p(\lvert\beta_j\rvert)
\right\},
$$
with penalty (up to $\beta$-free terms)
$$
p(\lvert\beta_j\rvert)=(\alpha+1)\log(\sigma\eta+\lvert\beta_j\rvert).
$$
In the orthonormal design case, the scalar problem reduces to
$$
\tilde\beta_j
=
\arg\min_{\beta_j}
\left\{
\frac12(\hat\beta_j-\beta_j)^{2}+\sigma^{2}p(\lvert\beta_j\rvert)
\right\},
\quad
\hat{\boldsymbol\beta}=\mathbf{X}'\mathbf{y}.
$$

## Bias term

$$
p'(\lvert\beta_j\rvert)=\frac{\alpha+1}{\sigma\eta+\lvert\beta_j\rvert},
\qquad
\lim_{\lvert\beta_j\rvert\to\infty}
\frac{p'(\lvert\beta_j\rvert)}{1/\lvert\beta_j\rvert}=\alpha+1.
$$

## Related estimators

- **GDP(MAP):** EM mode under normal or Laplace mixture (see [tech:gdp-em-weights](../techniques/gdp-em-weights.md)).
- **GDP(OS):** one-step weighted LASSO with weights $1/(\lvert\beta_j^{(0)}\rvert+\eta^{\dagger})$.

## Formalization notes

Scalar penalty, derivative, and Fan–Li diagnostic are in Lean. Still requires clear separation of: fixed-$(\alpha,\eta)$ prior vs sample-size-dependent $(\alpha_n,\eta_n)$ used in oracle theorems; $\sigma$ known vs estimated; non-orthogonal MAP objective.
