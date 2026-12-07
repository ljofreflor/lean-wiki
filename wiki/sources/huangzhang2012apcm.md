# Source: Huang & Zhang (2012) — Absolute Penalized Convex Minimization

**Stable ID:** `src:huangzhang2012apcm`  
**Citation:** Huang, J. and Zhang, C.-H. (2012). Estimation and selection via absolute penalized convex minimization and its multistage adaptive applications. *JMLR* 13(58):1839–1864.  
**arXiv:** [1112.6363](https://arxiv.org/abs/1112.6363)  
**Authority:** native arXiv LaTeX `JMLR-rev.tex` (+ `JMLR-rev.bbl`); Mathpix not used.

## Digestion status

Bibliographic metadata registered; native LaTeX acquired and digested. Scalar convex-analysis core formalized in Lean (`WeightedLasso.lean`).

## Core mathematical content

### Convex loss and weighted Lasso (Eq. (1)–(2))

$$
\ell(\beta)=\psi(\beta)-\langle\beta,z\rangle,\qquad
\widehat\beta=\arg\min_\beta\bigl\{\ell(\beta)+\lambda|\widehat W\beta|_1\bigr\}
$$
with $\psi$ convex, $\widehat W=\mathrm{diag}(\widehat w)$, $\widehat w_j\ge 0$. Includes ordinary Lasso ($\widehat w\equiv 1$), adaptive Lasso, and semi-penalized estimators ($\widehat w_j=0$ on a protected set).

### KKT conditions (Eq. (3))

$\widehat\beta$ is a global minimizer iff $g=z-\dot\psi(\widehat\beta)$ satisfies
$$
g_j=\widehat w_j\lambda\,\mathrm{sgn}(\widehat\beta_j)\ \text{when }\widehat\beta_j\neq 0,
\qquad |g_j|\le\widehat w_j\lambda\ \text{for all }j.
$$

### Symmetrized Bregman divergence (Eq. (4))

$$
\Delta(\beta,\beta^*)=\bigl\langle\beta-\beta^*,\dot\psi(\beta)-\dot\psi(\beta^*)\bigr\rangle\ge 0.
$$
Lemma 1 gives slow-rate and cone basic inequalities controlling $\Delta(\widehat\beta,\beta^*)$.

### Oracle inequalities (Thm. `th-est`)

Under a noise event and a general invertibility factor (GIF) over the weighted cone
$\mathcal C(\xi,S)=\{b:|W_{S^c}b_{S^c}|_1\le\xi|b_S|_1\neq 0\}$, the paper proves $\ell_q$-type bounds on $\widehat\beta-\beta^*$ and on $\Delta$. Specializes to linear / logistic / log-linear GLMs.

### Multistage adaptive Lasso (Sec. 4)

Recursive reweighting $\widehat w_j=\dot\rho_\lambda(|\widehat\beta_j|)$ sharpens bounds relative to unweighted Lasso; connects to Zou–Li LLA / concave penalties.

### Selection consistency and sparsity (Sec. 5–6)

General selection-consistency theorem under an adaptive irrepresentable-type condition; upper bound on $\|\widehat\beta\|_0$.

## LeanWiki formalization

| Wiki ID | Lean | Status |
| --- | --- | --- |
| `def:weighted-lasso-convex-loss` | `convexLoss1D`, `weightedLassoObj1D`, `quadraticPotential` | defined |
| `thm:weighted-lasso-quadratic-soft-threshold` | `isMinOn_weightedLasso_quadratic` | **proved** |
| `thm:huang-zhang-bregman-nonneg` | `bregmanD_nonneg`, `symmetrizedBregman_nonneg` | **proved** |
| `thm:huang-zhang-kkt-minimizer` | `isMinOn_of_weightedLassoKKT1D` | **proved** |
| `thm:huang-zhang-lemma1-slow-rate` | `symmetrizedBregman_le_two_lam_weight_abs` | **proved** |
| `thm:huang-zhang-quadratic-gif-error` | `QuadraticGIF`, `abs_error_bound_of_quadraticGIF`, `weightedCone` | **proved** / defined |
| `thm:huang-zhang-logistic-hessian` | `logisticPotential`, `convexOn_logisticPotential`, … | **proved** |
| `thm:huang-zhang-poisson-hessian` | `poissonPotential`, `convexOn_poissonPotential` | **proved** |
| `thm:huang-zhang-separable-finite` | `isMinOn_of_weightedLassoKKTSep`, … | **proved** |
| Non-separable Thm. `th-est` / selection | — | open (vector subdifferential + HD probability) |

## Links to existing LeanWiki / projects

- [src:zou2006adaptive](zou2006adaptive.md), [src:zouli2008onestep](zouli2008onestep.md): adaptive / LLA weight schemes recovered as special cases.
- [src:armagan2013gdp](armagan2013gdp.md): GDP(OS) is a one-step weighted Lasso; Huang–Zhang supplies the convex-loss GLM envelope for extending beyond least squares.
- glm-oracle: primary literature for weighted-$\ell_1$ oracle inequalities under general convex losses.

## Formalization frontier

See [frontier:huangzhang2012apcm](../frontiers/huangzhang2012apcm.md).
