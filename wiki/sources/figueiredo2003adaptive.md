# Figueiredo (2003): Adaptive sparseness for supervised learning

- *IEEE Trans. Pattern Analysis and Machine Intelligence* 25(9), 1150–1159, Sept. 2003. DOI [10.1109/TPAMI.2003.1227989](https://doi.org/10.1109/TPAMI.2003.1227989).
- Local: `sources/papers/figueiredo2003adaptive/figueiredo2003adaptive.pdf`. This is the author-hosted copy with journal pagination, from <https://www.lx.it.pt/~mtf/IEEE_TPAMI_2003.pdf>.
- Conference version: [figueiredo2001jeffreys](figueiredo2001jeffreys.md) (NIPS 14). The method and formulas are the same, with different equation numbers.
- No LaTeX is available. Formulas were transcribed from the rendered PDF pages (journal pp. 1152–1155), not from OCR text.
- Status: acquired and digested. Formalization not started.

Notation: $y\in\mathbb R^n$, design $H$ ($n\times k$), and $\beta\in\mathbb R^k$.

## Hierarchy (Sections 3.3, 3.4, 3.6)

- Likelihood: $p(y\mid\beta,\sigma^2)=\mathcal N(y\mid H\beta,\sigma^2I)$, with $p(\sigma^2)\propto$ "constant".
- §3.3 (Laplace, for reference): $p(\beta_i\mid\tau_i)=\mathcal N(\beta_i\mid0,\tau_i)$ and $p(\tau_i\mid\gamma)=\frac\gamma2\exp\{-\frac\gamma2\tau_i\}$, $\tau_i\ge0$ (eq. 5). This gives $p(\beta_i\mid\gamma)=\frac{\sqrt\gamma}2\exp\{-\sqrt\gamma|\beta_i|\}$.
- §3.6 (Jeffreys) replaces the exponential hyperprior on each $\tau_i$ by (eq. 14)
$$p(\tau)\propto\frac1\tau .$$

## Claims, verbatim

- **Invariance (§3.6):**
  > This prior expresses ignorance with respect to scale (see [20], [19]) and, most importantly, it is parameter-free. To see why this prior is scale-invariant, suppose we change the measurement units (scale) in which $\tau$ is expressed; this defines a new variable $\tau'=K\tau$, where $K$ is the constant expressing the change of units/scale. Then, by applying the rule for the change of variable in a probability density function to $p(\tau)=1/\tau$, we retain the same prior, $p(\tau')\propto1/\tau'$.

  The invariance claimed is that of the *hyperprior* under rescaling of $\tau$. No claim is made about invariance of the *estimator* under rescaling of columns of $H$.
- **Impropriety and the marginal prior (§3.6):**
  > Notice that this prior is not normalizable (its integral is not finite); it is a so-called improper prior [20]. Of course, this prior no longer leads to a Laplacian prior on $\beta$, but to some other prior (see [19] for details).

  [19] is Figueiredo & Nowak, IEEE Trans. Image Processing 10(9), 2001. **The paper does not state the induced marginal $p(\beta_i)$ or the penalty.**
- **"Hyperparameter-free":**
  > our approach does not involve any (hyper)parameters to be adjusted or estimated. (Abstract)

  > Its key feature is the absence of hyperparameters to be adjusted or estimated, achieved through the use of a (parameter-free) Jeffreys' prior. (§6)

  The claim covers the sparseness-controlling parameter ($\gamma$ in the Laplace case). The noise variance $\sigma^2$ *is* estimated in the M-step. §6 concedes that kernel parameters, such as the Gaussian width $h$, must still be adjusted:
  > the results of our method strongly depend on an adequate choice of these parameters, and our formulation does not contribute to the solution of this problem.
- **Convergence (§3.4, stated for the Laplace hierarchy):**
  > The EM algorithm converges to a local maximum of the a posteriori probability density function $p(\beta,\sigma^2\mid y)\propto p(y\mid\beta,\sigma^2)\,p(\beta\mid\gamma)$, without explicitly using the marginal prior $p(\beta\mid\gamma)$, which is not Gaussian, but simply using the conditional Gaussian prior $p(\beta\mid\tau)$ in each iteration.

  There is **no statement** on posterior propriety, on existence of the MAP, or on convergence for the Jeffreys version.

## EM formulas (regression)

Complete log-posterior (7):
$$\log p(\beta,\sigma^2\mid y,\tau)\propto-n\log\sigma^2-\frac{\|y-H\beta\|_2^2}{\sigma^2}-\beta^T\Upsilon(\tau)\beta,\qquad \Upsilon(\tau)=\mathrm{diag}(\tau_1^{-1},\dots,\tau_k^{-1}).$$

**E-step.** $V_{(t)}=E[\Upsilon(\tau)\mid y,\hat\sigma^2_{(t)},\hat\beta_{(t)}]$ (eq. 8). In the Laplace case (9)–(10) this is $E[\tau_i^{-1}\mid\cdot]=\gamma/|\hat\beta_{i,(t)}|$, so $V_{(t)}=\gamma\,\mathrm{diag}\{|\hat\beta_{1,(t)}|^{-1},\dots\}$. In the Jeffreys case (15):
$$V_{(t)}=\mathrm{diag}(|\hat\beta_{1,(t)}|^{-2},\dots,|\hat\beta_{k,(t)}|^{-2}).$$
The paper adds:
> notice the absence of any free parameter in this E-step.

**M-step.**
- (12): $\hat\sigma^2_{(t+1)}=\|y-H\hat\beta_{(t)}\|_2^2/n$.
- (13): $\hat\beta_{(t+1)}=(\hat\sigma^2_{(t+1)}V_{(t)}+H^TH)^{-1}H^Ty$.
- §3.7, eq. (16), the rewritten form:
$$\hat\beta_{(t+1)}=U_{(t)}(\hat\sigma^2_{(t+1)}I+U_{(t)}H^THU_{(t)})^{-1}U_{(t)}H^Ty,\qquad U_{(t)}=\mathrm{diag}(|\hat\beta_{1,(t)}|,\dots,|\hat\beta_{k,(t)}|).$$

The paper's comment on (16):
> Since several elements of $\hat\beta$ are expected to go to zero, it is not convenient to deal with $V_{(t)}$ … thus avoiding the inversion of the elements of $\hat\beta_{(t)}$. Moreover, it is not necessary to obtain the inverse matrix, but simply to solve the corresponding linear system, whose dimension is only the number of nonzero elements in $U_{(t)}$.

**Classification (probit GLM, §4).** The probit model is $P(y=1\mid x)=\Phi(\beta^Th(x))$, with latent $z=\beta^Th(x)+w$ and $w\sim\mathcal N(0,1)$. The same Jeffreys hierarchy is used.
- Complete log-posterior (19): $\propto-\beta^TH^TH\beta-2\beta^TH^Tz-\beta^T\Upsilon(\tau)\beta$. (The middle term is as printed; for Gaussian $z\mid\beta$ one expects $+2\beta^TH^Tz$, an apparent sign typo.)
- E-step (20): truncated-normal means $s_{i,(t)}=E[z_i\mid\hat\beta_{(t)},y]$.
- M-step (21): $\hat\beta_{(t+1)}=U_{(t)}(I+U_{(t)}H^THU_{(t)})^{-1}U_{(t)}H^Ts_{(t)}$.

**Orthogonal case (§3.6, Fig. 1).** For $H^TH=I$ the coordinates decouple. With the EM initialised at $\hat\beta_{i,(0)}=(H^Ty)_i$, the rule lies between hard and soft thresholding:
> when $(H^Ty)_i$ is below a threshold, the estimate is exactly zero … this being the reason why sparseness is achieved.

## Derived facts (LeanWiki analysis, not stated in the paper)

1. **Induced marginal and penalty.** Substituting $u=\beta^2/(2\tau)$ gives
$$\int_0^\infty\mathcal N(\beta\mid0,\tau)\,\tau^{-1}\,d\tau=\frac{\Gamma(1/2)}{\sqrt\pi\,|\beta|}=\frac1{|\beta|}.$$
   So $p(\beta_i)\propto1/|\beta_i|$, which is non-integrable at both 0 and ∞, and the penalty is $\log|\beta_i|$. The marginal objective, in the (7) convention of twice the log-posterior, is
$$\mathcal L(\beta,\sigma^2)=-n\log\sigma^2-\|y-H\beta\|^2/\sigma^2-2\sum_i\log|\beta_i|.$$
2. **The EM is an MM scheme for $\mathcal L$.**
   - The conditional law $p(\tau_i\mid\beta_i)\propto\tau_i^{-3/2}e^{-\beta_i^2/(2\tau_i)}$ is Inv-Gamma$(1/2,\beta_i^2/2)$. So $E[\tau_i^{-1}\mid\beta_i]=1/\beta_i^2$, which matches (15).
   - The tangent bound $\log\beta^2\le\log\beta_t^2+(\beta^2-\beta_t^2)/\beta_t^2$ gives the quadratic surrogate $\beta^T V_{(t)}\beta$.
3. **No MAP exists.** $\mathcal L\to+\infty$ as any $\beta_i\to0$ with the others fixed (residual bounded). The marginal posterior density is unbounded, and its supremum is not attained at a finite-valued density point. The "MAP" produced is an EM fixed point or local mode, not a global maximiser. The posterior itself is improper in each $\beta_i$ near 0 for fixed $\sigma^2$, since $\int_{-\epsilon}^{\epsilon}|\beta|^{-1}d\beta=\infty$ and the likelihood is bounded away from 0 there.
4. **Zero absorption.** In (16), $\hat\beta_{j,(t)}=0$ makes row $j$ of $U_{(t)}$ zero, so $\hat\beta_{j,(t+1)}=0$. Once a coordinate is zero, it stays zero for all later iterations. The paper's remark that the linear system has the dimension of the nonzero elements of $U_{(t)}$ implicitly uses this.
   - In the orthogonal case, with $z=(H^Ty)_i$ and $\sigma^2$ held fixed, $\beta_{t+1}=\beta_t^2z/(\sigma^2+\beta_t^2)$.
   - Fixed points: $0$, and the roots of $\beta^2-z\beta+\sigma^2=0$, which are real iff $|z|\ge2\sigma$.
   - $0$ is attracting, since $|\beta_{t+1}|\le\beta_t^2|z|/\sigma^2$.
5. **Equivariance under column rescaling.** Let $H'=HD$ ($D$ diagonal, nonzero entries, $S=\mathrm{sign}(D)$) and $\hat\beta'_{(t)}=D^{-1}\hat\beta_{(t)}$. Then $U'_{(t)}=|D|^{-1}U_{(t)}$ and $H'\hat\beta'=H\hat\beta$, so $\hat\sigma^2$ is unchanged. Using $U'H'^T=SUH^T$ and $S^2=I$, (16) gives $\hat\beta'_{(t+1)}=D^{-1}\hat\beta_{(t+1)}$.
   - The Jeffreys EM trajectory is therefore exactly equivariant, and its support invariant, provided the initialisation is equivariant. Least squares is equivariant. The orthogonal-case start $(H^Ty)_i$ is not, since $(HD)^Ty=DH^Ty$.
   - With the exponential hyperprior at fixed $\gamma$, $V_{(t)}=\gamma\,\mathrm{diag}(|\hat\beta_i|^{-1})$ and equivariance fails.

## Relevance to glm-oracle RQ10b

- The Jeffreys hierarchy is a Gaussian-scale analogue of the improper Laplace-rate mixture $G(d\lambda)\propto\lambda^{-1}d\lambda$. Both give marginal $\propto1/|\beta|$, since $\int_0^\infty\frac\lambda2e^{-\lambda|\beta|}\lambda^{-1}d\lambda=1/(2|\beta|)$.
  - It is design-independent and has no learned $H$.
  - It is exactly the logarithmic penalty that Carter et al. (Prop. 1) single out as the scale-invariant regular penalty.
  - Its EM is column-scale equivariant (item 5), hence selection-invariant along the trajectory.
- The price is ill-posedness: the global MAP does not exist and the posterior is improper. In addition, absorbing zeros make the selected support depend on the initialisation and the path, not on a well-defined optimiser.
- For RQ10b this is the boundary case. A design-independent family $\{G_H\}$ that is *proper*, with $H$ learned by EM, does not reproduce the log penalty for any fixed $H$. Invariance would have to come from the learning rule. With one shared $H$, that cannot absorb distinct per-column scales (see `carterrossellsmith2024pcglasso`, "Relevance").
- RQ10 (issue #30) instead obtains equivariance from design-dependent rates $\lambda_j=s_j(X)r_j$.
- Open formal targets:
  - the marginal identity in item 1;
  - unboundedness of $\mathcal L$ (item 3);
  - zero absorption (item 4);
  - the equivariance of the EM map (item 5).

  All are elementary and suitable for LeanWiki.
