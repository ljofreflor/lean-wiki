# Technique: GDP Laplace-mixture EM weights

**Stable ID:** `tech:gdp-em-weights`  
**Source:** [src:armagan2013gdp](../sources/armagan2013gdp.md) §4.4.2, Prop. 1  
**Verification:** cited construction; Lean status `unformalized`

## Construction

From the Laplace mixture representation of GDP, the EM M-step for $\boldsymbol\beta$ (Gaussian model) is a weighted LASSO with component weights
$$
w_j^{(k)}
=
\frac{\alpha+1}{\lvert\beta_j^{(k)}\rvert/\sigma^{(k)}+\eta}
=
\mathbb{E}\bigl[\lambda_j \mid \beta_j^{(k)},\sigma^{2(k)}\bigr].
$$
Explicitly,
$$
\boldsymbol\beta^{(k+1)}
=
\arg\max_{\boldsymbol\beta}
\left\{
-\frac{1}{2\sigma^{2(k)}}\lVert\mathbf{y}-\mathbf{X}\boldsymbol\beta\rVert^{2}
-
\frac{1}{\sigma^{(k)}}
\sum_{j=1}^{p}
\lvert\beta_j\rvert\, w_j^{(k)}
\right\}.
$$

The one-step estimator freezes the weight at a pilot $\boldsymbol\beta^{(0)}$:
$$
w_j
=
\frac{1}{\lvert\beta_j^{(0)}\rvert+\eta^{\dagger}},
\qquad
\alpha^{\dagger}=2\sigma^{2(0)}(\alpha+1),\quad
\eta^{\dagger}=\sigma^{(0)}\eta.
$$

## Relation to glm-oracle candidate weight

glm-oracle studies priors $\pi_n$ on positive rates $\lambda_j$ with
$$
w_n(t)
=
\frac{\int \lambda^{2} e^{-t\lambda}\,d\pi_n(\lambda)}{\int \lambda e^{-t\lambda}\,d\pi_n(\lambda)}.
$$
For a Gamma$(\alpha,\eta)$ prior (shape–rate), the posterior mean of $\lambda$ given a Laplace observation of absolute coefficient $t$ is of GDP form $(\alpha+1)/(t+\eta)$ (up to the paper’s $\sigma$-scaling). Thus GDP is a concrete instance of the Laplace-mixture prior class under investigation, already known to yield adaptive-LASSO-like one-step oracle behavior in Gaussian linear models when hyperparameters scale with $n$.

## Distinction to preserve

| Object | What is proved here | What remains open for glm-oracle |
| --- | --- | --- |
| GDP(OS) | Oracle under (A1)–(A2), LS pilot | GLM extension; general $\pi_n$ |
| GDP(MAP) EM | Computational procedure + MAP oracle under scaled $(\alpha_n,\eta_n)$ | EM limit points vs global MAP; fixed prior vs $n$-dependent prior |
| Fixed $\alpha,\eta$ | Default Bayes prior / finite-sample sims | Fixed-prior impossibility / necessity of $n$-scaling |
