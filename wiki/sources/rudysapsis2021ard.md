# Source: Rudy–Sapsis (2021) — Sparse methods for automatic relevance determination

**Stable ID:** `src:rudysapsis2021ard`
**Citation:** Rudy, S. H. and Sapsis, T. P. (2021). Sparse methods for automatic relevance determination. *Physica D: Nonlinear Phenomena* 418, 132843. DOI [10.1016/j.physd.2021.132843](https://doi.org/10.1016/j.physd.2021.132843). arXiv [2005.08741](https://arxiv.org/abs/2005.08741). BibTeX: `sources/new_bib_35b.bib`.
**Version digested:** arXiv **v1** (18 May 2020), native LaTeX `sources/papers/rudysapsis2021ard/latex/SparseARD.tex`. The published Physica D version was not acquired and may differ.
**Status:** Digested. No Lean formalization.

## Numbering caveat

v1 has **no theorem environments**. Every result is a numbered display equation. The equation numbers below were computed from the LaTeX source (article class, one counter, `equation` environments) and were **not** checked against a compiled PDF. Labels are given so they can be located in the source.

## Setting (Sec. 2)

- Model (1) `eq:sparse_reg`: $y=\theta(x)\xi+\nu$ with $\nu\sim\mathcal N(0,\sigma^2)$. Prior (2) `eq:xi_prior`: $\xi_i\sim\mathcal N(0,\gamma_i)$.
- ARD chooses $\gamma$ by maximizing the evidence (3) `eq:gamma_posterior`, $p(\mathcal D\mid\gamma)\propto|\Sigma_y|^{-1/2}\exp(-\tfrac12 y^T\Sigma_y^{-1}y)$, where $\Sigma_y=\sigma^2 I_m+\Theta\Gamma\Theta^T$. This is type-II maximum likelihood, i.e. **marginal** maximization over $\gamma$ with $\xi$ integrated out.
- Posterior (4): $\mu_\xi=\sigma^{-2}\Sigma_\xi\Theta^Ty$ and $\Sigma_\xi=(\sigma^{-2}\Theta^T\Theta+\Gamma^{-1})^{-1}$.
- (6) `eq:convex_loss_equiv`, proved in Appendix A via Woodbury: $y^T\Sigma_y^{-1}y=\min_\xi \sigma^{-2}\|y-\Theta\xi\|_2^2+\xi^T\Gamma^{-1}\xi$.
- (7) `eq:aux_neg_log_likelihood`: $L(\gamma)=\min_\xi\big(\log|\Sigma_y|+\sigma^{-2}\|y-\Theta\xi\|_2^2+\xi^T\Gamma^{-1}\xi\big)$.
- Alg. 1 (ARD, Wipf–Nagarajan) iterates: $c=\mathrm{diag}(\Theta^T\Sigma_y^{-1}\Theta)$; then a weighted lasso with weights $\eta_i=2\sigma^2\sqrt{c_i}$; then $\gamma_i=c_i^{-1/2}|\xi_i|$.
- *Source typo:* Alg. 1–2 print $\Sigma_y^{(k)}=\sigma^2I+\Theta\Gamma^{(k)}\Theta$ without the transpose.

### Joint versus marginal maximization

- The paper has **no theorem** comparing joint and marginal maximization.
- Sec. 3.2 says: "A fully Bayesian approach would estimate $\theta$ through the joint posterior likelihood of pairs $\theta,\gamma$, but this would be computationally expensive. Instead, we approximate $\gamma$ by its maximum-a-posteriori estimate … type-II MAP." All methods (ARD, ARDvi, ARDr) are therefore **marginal** in $\gamma$.
- *Observation (derived here, not in the source):* (7) is a joint minimization in $(\xi,\gamma)$, but its $\gamma$-term is $\log|\Sigma_y|$, which comes from integrating out $\xi$. It is not the joint posterior log-density $-\log p(\xi,\gamma\mid y)$, which would instead carry $\tfrac12\sum_i\log\gamma_i$. The paper does not analyze joint MAP in $(\xi,\gamma)$.
- MAP-STSBL (Sec. 4.3) is a joint MAP in $\xi$, at fixed $\hat\gamma$, under a modified prior.

## Orthogonal-design results (all assume $\Theta^T\Theta=\mathrm{diag}(\rho)$, a fixed point of the algorithm, and Gaussian noise)

Notation: $\rho_i=\|\Theta_i\|^2$ and $\rho_i^{-1}\Theta_i^T\nu\sim\mathcal N(0,\sigma^2/\rho_i)$. "False positive" means $\xi_i^*\ne0$ when the true $\xi_i=0$.

### ARD with variance inflation (ARDvi, Sec. 3.1.1; $\alpha=1$ is plain ARD)

- **(10)** `eq:root_c*`: at a fixed point,
  $$c_i^*=\frac{1}{\alpha\sigma^2\rho_i^{-1}+\gamma_i^*},\qquad \sqrt{c_i^*}=\frac{-|\xi_i^*|+\sqrt{\xi_i^{*2}+4\alpha\sigma^2\rho_i^{-1}}}{2\alpha\sigma^2\rho_i^{-1}}.$$
- **KKT (11)–(14), with $\xi_i=0$:**
  - If $\xi_i^*=0$ then $|\rho_i^{-1}\Theta_i^T\nu|\le\sqrt{\alpha\sigma^2\rho_i^{-1}}$.
  - If $\xi_i^*\ne0$ then $|\rho_i^{-1}\Theta_i^T\nu|=\tfrac12\big(|\xi_i^*|+\sqrt{\xi_i^{*2}+4\alpha\sigma^2\rho_i^{-1}}\big)>\sqrt{\alpha\sigma^2\rho_i^{-1}}$.
- **(15)** `eq:VI_FP_rate`:
  $$FP_{VI}(\alpha)=p(\xi_i^*\ne0\mid\xi_i=0)=1-\mathrm{erf}\big(\sqrt{\alpha/2}\big).$$
  In the authors' words: "the number of false positives is independent from the variance of the linear model's error term… While the mean predictor learned from ARD does converge in any norm to the true solution for $\sigma^2\to0$, the expected number of nonzero terms in the learned predictor stays constant." The convergence in norm is cited from Yuan et al. (2019), not proved here.
- **(17)** `eq:VI_FN_rate`:
  $$FN_{VI}=\tfrac12\Big[\mathrm{erf}\Big(\tfrac{\xi_i+\sqrt{\alpha\sigma^2\rho_i^{-1}}}{\sigma\sqrt{2\rho_i^{-1}}}\Big)-\mathrm{erf}\Big(\tfrac{\xi_i-\sqrt{\alpha\sigma^2\rho_i^{-1}}}{\sigma\sqrt{2\rho_i^{-1}}}\Big)\Big].$$
- *Check (derived):* in t-statistic units, ARDvi selects $i$ iff $|\hat\xi_i^{OLS}|/(\sigma\rho_i^{-1/2})>\sqrt\alpha$. Plain ARD ($\alpha=1$) gives $FP=1-\mathrm{erf}(1/\sqrt2)\approx0.317$.

### ARD with hierarchical prior (ARDr, Sec. 3.2.1)

- Setup: $f$ is constant and $g(\gamma)=\lambda\gamma$, so $p(\gamma_i)\propto e^{-\lambda\gamma_i/2}$. This is an exponential hyperprior on the variance, i.e. a Laplace prior on $\xi$ (Babacan et al.).
- **(22)** `eq:ARDr_root_c*`: $0=\rho_i^{-1}\sigma^2c^{3/2}+|\xi^*|c-(\lambda\rho_i^{-1}\sigma^2+1)c^{1/2}-\lambda|\xi^*|$.
- **(24)** `eq:ARDr_xi0_cond`: $\xi_i^*=0\Rightarrow \xi_i-\rho_i^{-1}\Theta_i^T\nu\in[-\sqrt{\rho_i^{-1}\sigma^2+\lambda\rho_i^{-2}\sigma^4},\ \sqrt{\cdots}]$. The converse is proved in Appendix B by a cubic-root argument (the cubic (68) `eq:psi_cubic` and the bound (69) `eq:omega_plus`).
- **(25)** `eq:ARDr_FP_rate`:
  $$FP_r(\lambda)=1-\mathrm{erf}\Big(\sqrt{\tfrac{1+\lambda\rho_i^{-1}\sigma^2}{2}}\Big).$$
  (26) gives the matching FN.
- Authors' comment: for fixed $\lambda$, FN $\to0$ as $\sigma\to0$ but FP increases. With $\lambda\sigma^2$ fixed, FP is constant.

### Magnitude thresholding (M-STSBL, Sec. 4.1.1)

- **(30)** `eq:phi_transform`: $|\xi_i-\rho_i^{-1}\Theta_i^T\nu|>\phi_{\sigma,\rho}(\tau)\iff|\xi_i^*|>\tau$, where $\phi_{\sigma,\rho}(\xi^*)=\tfrac{\xi^*}{2}\big(1+\sqrt{1+4\rho_i^{-1}\sigma^2\xi^{*-2}}\big)$.
  - *Source typo:* the first line of the display defining $\phi$ has $\xi_i^2$ where $\xi_i^{*2}$ is meant.
- **(31)** `eq:M_STSBL_FP_rate`: $FP_M(\tau)=1-\mathrm{erf}\big(\phi_{\sigma,\rho}(\tau)/(\sigma\sqrt{2\rho_i^{-1}})\big)$. This tends to 0 as $\sigma\to0$.
- (32) gives FN, which tends to a positive constant as $\sigma\to0$.
- The authors note that M-STSBL "is not independent from the units of measurement used for each feature".

### Likelihood thresholding (L-STSBL, Sec. 4.2.1)

- (36) `eq:diagonal_post_var`: $\Sigma^{*-1}_{\xi,ii}=\big(\sqrt{1+4\rho_i^{-1}\sigma^2|\xi_i^*|^{-2}}+1\big)/(2\rho_i^{-1}\sigma^2)$.
- (40)–(41) give FP and FN through the bisection-computed inverse $\tilde h_L^{-1}$.

### MAP thresholding with an $\ell_0$ bonus (MAP-STSBL, Secs. 4.3–4.4)

- Prior (42): $p(\xi_i)=\mathcal N(\xi_i\mid0,\gamma_i)e^{\tau\delta_{\xi_i,0}}$. This is a modification on a null set: the evidence is unchanged and only the MAP changes.
  - *Caveat (ours):* a MAP defined through a density modified on a null set depends on the version of the density chosen.
  - *Source typo:* (43) has normalizer $|\Sigma_\xi|$ where $|\Sigma_\xi|^{1/2}$ is meant.
- (45) `eq:multi_thresh_criteria`: removing set $S$ increases the posterior iff $\tfrac12\mu_{\xi,S}^T(\Sigma_\xi^{-1})_S\mu_{\xi,S}<q\tau$.
- (47): the diagonal approximation gives $\xi_i=0$ if $\tfrac12\mu_{\xi,i}^2\Sigma_{\xi,ii}^{-1}<\tau$.
- Orthogonal case: $\tilde h^{-1}_{MAP}(\tau)=2\sqrt{\rho_i^{-1}\sigma^2\tau^2/(1+2\tau)}$ and $\phi(\tilde h^{-1}_{MAP}(\tau))=\sigma\sqrt{\rho_i^{-1}(2\tau+1)}$. We re-derived both identities and they check out.
- **(52)** `eq:MAP_STSBL_FP_rate`: $FP_{MAP}(\tau)=1-\mathrm{erf}\big(\sqrt{(2\tau+1)/2}\big)$. (53) gives FN.
- For orthogonal features ARDvi and MAP-STSBL give the same sparsity pattern under $\alpha=2\tau+1$. The authors report empirically that this fails for correlated columns.

### Comparison (Sec. 5)

- Unified form: $FP_\bullet=1-\mathrm{erf}\big(\psi_\bullet/(\sigma\sqrt{2\rho^{-1}})\big)$, with
  - $\psi_{ARDvi}=\sigma\sqrt{\alpha\rho_i^{-1}}$;
  - $\psi_{ARDr}=\sqrt{\rho_i^{-1}\sigma^2+\lambda\rho_i^{-2}\sigma^4}$;
  - $\psi_{M}=\phi_{\sigma,\rho}(\tau)$;
  - $\psi_{MAP}=\sigma\sqrt{(2\tau+1)\rho_i^{-1}}$.
  - *Source typo:* the FN display has $\sigma\psi_\bullet$ where $\psi_\bullet$ is meant.
- **(56)** `eq:large_rho` gives orders as $\rho\to\infty$: $\psi_{vi/MAP}=O(\rho^{-1/2})$, $\psi_{ARDr}=O(\rho^{-1})$, $\psi_M=O(1)$, and $\psi_L=O(\rho^q)$ with $q\in(-1/2,0)$. The last is "inferred from Fig.", not proved.

### What the paper does **not** prove

- Existence or uniqueness of the fixed points.
- Anything for non-orthogonal designs.
- Consistency in $n$ in the oracle sense. $\rho_i$ is equated with sample size only heuristically.

## Relevance to glm-oracle RQ10b

RQ10b: a design-independent rate law $\lambda_j\mid H\sim G_H$, $\beta_j\mid\lambda_j\sim\mathrm{Laplace}(\lambda_j)$, with $H$ learned by EM. Can the selected support be invariant under coordinatewise rescaling of predictors and still be oracle?

1. **Same failure mode as our individual-rate result.**
   - Under orthogonal design, ARD and ARDvi select by a **fixed-level test** on the t-statistic: $|t_i|>\sqrt\alpha$ (derived restatement of (11)–(15)).
   - This is scale invariant, because it depends on $\Theta_i$ only through $t_i$. But the false-positive probability $1-\mathrm{erf}(\sqrt{\alpha/2})$ does not depend on $\sigma$, $\rho_i$ or $n$, so the rule is **not selection consistent**.
   - This is the Gaussian-scale analogue of our earlier result that the individual-rate EM limit selector is $|Z_j|>2\sigma/\sqrt n$, i.e. a fixed-level test with $\sqrt\alpha=2$ in t-units. Rudy–Sapsis is independent literature evidence that coordinate-wise empirical-Bayes learning of scales yields scale-invariant but non-consistent selection.
2. **Fixed Laplace hyperprior (ARDr) breaks scale invariance and does not repair consistency.** In t-units the threshold is $\sqrt{1+\lambda\sigma^2/\rho_i}$.
   - It depends on the column scale through $\rho_i$, so it is not invariant.
   - For fixed $\lambda$ and $\rho_i\propto n\to\infty$ it tends to 1, so FP tends to $\approx0.317$.
3. **An $\ell_0$ bonus is scale invariant and tunable.** The MAP-STSBL threshold $\sqrt{2\tau+1}$ in t-units is invariant under column rescaling, consistent with the $L_0$/log characterization in [src:carterrossellsmith2024pcglasso](carterrossellsmith2024pcglasso.md).
   - *Derived, not in source:* selection consistency would need $\tau=\tau_n\to\infty$ together with $\tau_n=o\big(\min_{j:\xi_j\ne0}\rho_j\xi_j^2/\sigma^2\big)$. The second condition is what makes FN vanish in (53).
   - This is the mechanism a proper two-point rate law approximating $L_0$ should reproduce. See [src:bairockovageorge2021ssl](bairockovageorge2021ssl.md): there the $L_0$ cost is $\log[1/p^\star_\theta(0)]$.
4. **Joint vs marginal.** No result here. The paper's methods are type-II (marginal) in $\gamma$, so it gives no evidence about joint MAP over $(\beta,\lambda)$.

## Formalization targets (not started)

Scalar algebra only, no probability:

- the root formula (10);
- the zero/nonzero dichotomy (11)–(14) as a statement about the scalar map $\xi^*\mapsto\xi^*+\tfrac12(\sqrt{\xi^{*2}+4a}-|\xi^*|)\,\mathrm{sgn}\,\xi^*$;
- the inverse $\tilde h_{MAP}^{-1}$ and the identity $\phi(\tilde h^{-1}_{MAP}(\tau))=\sqrt{a(2\tau+1)}$.
