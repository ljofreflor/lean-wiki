# Figueiredo (2001): Adaptive sparseness using Jeffreys prior

- *Advances in Neural Information Processing Systems 14* (NIPS 2001). Eds. Dietterich, Becker and Ghahramani; MIT Press, 2002; pp. 697–704. DOI [10.7551/mitpress/1120.003.0094](https://doi.org/10.7551/mitpress/1120.003.0094).
- Proceedings page: <https://papers.nips.cc/paper_files/paper/2001/hash/dd055f53a45702fe05e449c30ac80df9-Abstract.html>.
- Local copy: `sources/papers/figueiredo2001jeffreys/figueiredo2001jeffreys.pdf` (8 pages). pdftotext garbles the math, so formulas were read from the rendered pages.
- Status: acquired and digested. The journal version [figueiredo2003adaptive](figueiredo2003adaptive.md) carries the full digest and the derived facts. This entry records the conference numbering and wording.

## Statements (NIPS numbering)

- **Abstract.** The paper introduces
  > a new sparseness inducing prior which does not involve any (hyper)parameters that need to be adjusted or estimated.
- **Introduction.** The key steps are:
  > (i) a hierarchical Bayes interpretation of the Laplacian prior as a *normal/independent* distribution …; (ii) a Jeffreys' non-informative second-level hyper-prior … which expresses scale-invariance and, more importantly, is parameter-free [18]; (iii) a simple *expectation-maximization* (EM) algorithm which yields a *maximum a posteriori* (MAP) estimate of $\beta$ (and of the observation noise variance, in the case of regression).

  > our modelling assumptions lead to a marginal *a posteriori* probability function on $\beta$ whose mode is located by a very simple EM algorithm.
- **LASSO.** Eq. (1): $\hat\beta=\arg\min\{\|H\beta-y\|_2^2+2\sigma^2\alpha\|\beta\|_1\}$.
- **Hierarchy.**
  - Laplace version: $p(\beta_i\mid\tau_i)=\mathcal N(\beta_i\mid0,\tau_i)$ and $p(\tau_i\mid\gamma)=(\gamma/2)\exp\{-\gamma\tau_i/2\}$, which gives $p(\beta_i\mid\gamma)=\frac{\sqrt\gamma}2\exp\{-\sqrt\gamma|\beta_i|\}$.
  - Jeffreys version: $p(\tau_i)\propto\tau_i^{-1}$.
- **Complete log-posterior.** Eq. (2): $\log p(\beta,\sigma^2\mid y,\tau)\propto-n\log\sigma^2-\|y-H\beta\|_2^2/\sigma^2-\beta^T\Upsilon(\tau)\beta$, where $\Upsilon(\tau)=\mathrm{diag}(\tau_1^{-1},\dots)$.
- **E-step.**
  - Laplace: $V_{(t)}=\gamma\,\mathrm{diag}(|\hat\beta_{1,(t)}|^{-1},\dots)$.
  - Jeffreys: $V_{(t)}=\mathrm{diag}(|\hat\beta_{1,(t)}|^{-2},\dots,|\hat\beta_{k,(t)}|^{-2})$.
- **M-step.**
  - (3): $\hat\sigma^2_{(t+1)}=\frac1n\|y-H\hat\beta_{(t)}\|_2^2$.
  - (4): $\hat\beta_{(t+1)}=(\hat\sigma^2_{(t+1)}V_{(t)}+H^TH)^{-1}H^Ty$.
  - Rewritten form: $\hat\beta_{(t+1)}=U_{(t)}(\hat\sigma^2_{(t+1)}I+U_{(t)}H^THU_{(t)})^{-1}U_{(t)}H^Ty$ with $U_{(t)}=\mathrm{diag}(|\hat\beta_{1,(t)}|,\dots)$. The paper explains:
    > Since several of the $\hat\beta_i$s may go to zero, it is not convenient to deal with $V_{(t)}$ … whose dimension is only the number of non-zero elements in $U_{(t)}$.
- **Jeffreys prior.**
  > This prior expresses ignorance with respect to scale (see [17], [18]) and, most importantly, it is parameter-free. Of course this is no longer equivalent to a Laplacian prior on $\beta$, but to some other prior.

  No marginal density or penalty is stated, and there is no remark on impropriety. (The TPAMI version adds "not normalizable … improper prior".)
- **Probit classification.** Eqs. (5)–(7) give the same hierarchy with latent $z$. The truncated-normal E-step is (7).
- There is no statement on posterior propriety, MAP existence, convergence, or zero absorption.

## Relevance to glm-oracle RQ10b

The relevance is the same as for [figueiredo2003adaptive](figueiredo2003adaptive.md#relevance-to-glm-oracle-rq10b), with one addition. The conference version is the earliest source for the claim that the Jeffreys hyperprior "expresses scale-invariance". That invariance is of the hyperprior in $\tau$. Column-scale equivariance of the EM estimator is our derivation, not the author's.
