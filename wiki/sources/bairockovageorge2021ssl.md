# Source: Bai–Ročková–George (2021) — Spike-and-Slab Meets LASSO: A Review of the Spike-and-Slab LASSO

**Stable ID:** `src:bairockovageorge2021ssl`
**Citation:** Bai, R., Ročková, V. and George, E. I. (2021). Spike-and-Slab Meets LASSO: A Review of the Spike-and-Slab LASSO. In *Handbook of Bayesian Variable Selection*, Chapman and Hall/CRC, pp. 81–108. DOI [10.1201/9781003089018-4](https://doi.org/10.1201/9781003089018-4). arXiv [2010.06451](https://arxiv.org/abs/2010.06451). BibTeX: `sources/new_bib_35b.bib`.
**Version digested:** arXiv **v4** (8 May 2021), native LaTeX `sources/papers/bairockovageorge2021ssl/latex/SSLReview-final.tex`. The book chapter was not acquired.
**Originals checked:**
- Ročková & George (2018, JASA), **submitted version** dated 7 Aug 2015, from the UPenn repository (`originals/rockovageorge2018ssl/`).
- Moran, Ročková & George (2019, Bayesian Analysis), arXiv **1801.03019v2** LaTeX (`originals/moranrockovageorge2019variance/`).

**Status:** Digested. No Lean formalization.

## Numbering caveat

The review has **no theorem environments**. Its results are equations, numbered by section (`\numberwithin{equation}{section}`) and cited below by label. Every mathematical statement in it is restated from an original. The attribution table at the end records where each one comes from.

## Original papers (full bibliographic data)

| Key | Reference | Acquired? |
| --- | --- | --- |
| `rockovageorge2018ssl` | Ročková, V. and George, E. I. (2018). The Spike-and-Slab LASSO. *JASA* 113(521):431–444. DOI 10.1080/01621459.2016.1260469 | Submitted version (2015) only |
| `moranrockovageorge2019variance` | Moran, G. E., Ročková, V. and George, E. I. (2019). Variance prior forms for high-dimensional Bayesian variable selection. *Bayesian Analysis* 14(4):1091–1119. DOI 10.1214/19-BA1149. arXiv 1801.03019 | arXiv v2 LaTeX |
| `rockova2018aos` | Ročková, V. (2018). Bayesian estimation of sparse signals with a continuous spike-and-slab prior. *Ann. Statist.* 46(1):401–437. DOI 10.1214/17-AOS1554 | No (closed; no arXiv version found) |
| `rockovageorge2016abel` | Ročková, V. and George, E. I. (2016). Bayesian penalty mixing: the case of a non-separable penalty. In *Statistical Analysis for High-Dimensional Data – The Abel Symposium 2014*, Springer, 233–254. DOI 10.1007/978-3-319-27099-9_11 | No (closed) |
| `zhangzhang2012concave` | Zhang, C.-H. and Zhang, T. (2012). A general theory of concave regularization for high-dimensional sparse estimation problems. *Statist. Sci.* 27(4):576–593. DOI 10.1214/12-STS399 | No |

## Extracted statements (review numbering, with the original source)

Throughout:
- $y$ is centered;
- $X$ is centered and **standardized** so that $\|x_j\|_2^2=n$, an explicit standing assumption of Secs. 3–4;
- $\psi(\beta\mid\lambda)=\tfrac\lambda2e^{-\lambda|\beta|}$;
- $\lambda_0\gg\lambda_1$.

1. **Prior (3.1)** `SSLprior`.
   - $p(\beta\mid\gamma)=\prod_j[(1-\gamma_j)\psi(\beta_j\mid\lambda_0)+\gamma_j\psi(\beta_j\mid\lambda_1)]$.
   - $\gamma_j\mid\theta\sim\mathrm{Bern}(\theta)$ and $\theta\sim\mathrm{Beta}(a,b)$.
   - Marginalizing $\gamma$ (4.1) `SSLconditionalontheta`: $p(\beta\mid\theta)=\prod_j[(1-\theta)\psi(\beta_j\mid\lambda_0)+\theta\psi(\beta_j\mid\lambda_1)]$. So given $\theta$, each $\beta_j$ is a **Laplace-rate mixture with the two-point rate law** $G_\theta=(1-\theta)\delta_{\lambda_0}+\theta\delta_{\lambda_1}$.
   - Unknown variance: Jeffreys prior $p(\sigma^2)\propto\sigma^{-2}$. The Laplace components are **not** scaled by $\sigma$ (MRG2019 Sec. 5).
2. **Limits (Sec. 3.1, stated without proof).**
   - $\lambda_1=\lambda_0$ gives the LASSO $\ell_1$ penalty.
   - $\lambda_0\to\infty$ gives the point-mass spike-and-slab "as a limiting case".
   - The mode of convergence is not specified.
3. **Penalty (3.2)–(3.4)** `SSLpenalty`, `logposteriorSSL`, `singletonpenalty`.
   - $\mathrm{pen}(\beta)=\log[p(\beta)/p(0_p)]$.
   - $L(\beta,\sigma^2)=-\tfrac1{2\sigma^2}\|y-X\beta\|^2-(n+2)\log\sigma+\sum_j\mathrm{pen}(\beta_j\mid\theta_j)$.
   - Singleton penalty: $\mathrm{pen}(\beta_j\mid\theta_j)=-\lambda_1|\beta_j|+\log[p^\star_{\theta_j}(0)/p^\star_{\theta_j}(\beta_j)]$.
   - Source: RG2018 preprint Def. 2.1, (2.2)–(2.4); MRG2019 eqs. `ssl_obj`, `ssl_pen`.
4. **Inclusion weight (3.5)/(3.10)** `conditionalinclusionprob`, `pstarexpanded`:
   $$p^\star_\theta(\beta)=\frac{\theta\psi(\beta\mid\lambda_1)}{\theta\psi(\beta\mid\lambda_1)+(1-\theta)\psi(\beta\mid\lambda_0)}=\Big[1+\frac{1-\theta}{\theta}\frac{\lambda_0}{\lambda_1}e^{-|\beta|(\lambda_0-\lambda_1)}\Big]^{-1}=P(\gamma_j=1\mid\beta_j,\theta).$$
   Source: RG2018 preprint (2.4), (2.6).
5. **Coupling via shared $\theta$ (3.6)** `thetaj`.
   - $\theta_j=E[\theta\mid\beta_{\setminus j}]$. In practice $\theta_j$ is replaced by $\hat\theta=E[\theta\mid\beta]$ "when $p$ is large", heuristically.
   - Source: RG2018 preprint **Lemma 3.2**: $p^\star(\beta_j;\beta_{\setminus j})=p^\star_{\theta_j}(\beta_j)$ with $\theta_j=E[\theta\mid\beta_{\setminus j}]$. This is exact and makes the penalty **non-separable**.
6. **Adaptive weight (3.7)–(3.8)** `penaltyderivative`, `lambdastar`:
   $$\partial\,\mathrm{pen}(\beta_j\mid\hat\theta)/\partial|\beta_j|=-\lambda^\star_{\hat\theta}(\beta_j),\qquad \lambda^\star_\theta(\beta)=\lambda_1p^\star_\theta(\beta)+\lambda_0[1-p^\star_\theta(\beta)].$$
   Source: RG2018 preprint **Lemma 2.1** (separable) and **Lemma 3.1** (non-separable).
   - *Observation (ours):* $\lambda^\star_\theta(\beta)=E[\lambda\mid\beta]$, the posterior mean of the rate under $G_\theta$ with the Laplace kernel $\tfrac\lambda2e^{-\lambda|\beta|}$. This is the two-point case of $M_2/M_1$ in [tech:exp-mixture-em-weight](../techniques/exp-mixture-em-weight.md).
7. **KKT necessary condition (3.9)** `necessarycond`: $\hat\beta_j=\tfrac1n[|z_j|-\sigma^2\lambda^\star_{\hat\theta}(\hat\beta_j)]_+\mathrm{sign}(z_j)$, with $z_j=x_j^T(y-\sum_{k\ne j}x_k\hat\beta_k)$. Source: RG2018 preprint (2.10); MRG2019 eq. `KKT`.
8. **Global mode characterization (4.2)** `globalmode`.
   - $\hat\beta_j=\tfrac1n[|z_j|-\sigma^2\lambda^\star_{\hat\theta}(\hat\beta_j)]_+\mathrm{sign}(z_j)\,\mathbb I(|z_j|>\Delta)$, with
     $$\Delta\equiv\inf_{t>0}\,[nt/2-\sigma^2\mathrm{pen}(t\mid\hat\theta)/t].$$
   - Review attribution: "Theorems 3–4 in RG2018 and Propositions 4–5 in MRG2019".
   - Checked sources:
     - RG2018 preprint **Theorem 2.1** (separable, $\sigma=1$, threshold (2.12)) and **Theorem 3.1** (non-separable, $\theta_j=E[\theta\mid\hat\beta_{\setminus j}]$, coordinate thresholds $\Delta_j$ (3.13)). The only argument given is "using arguments of Zhang and Zhang (2012)".
     - MRG2019 v2 **Proposition 4** (`global_mode`): the unknown-$\sigma$ version with $\theta_\beta=E[\theta\mid\beta]$, $\Delta=\inf_{t>0}[nt/2-\sigma^2pen(t\mid\theta_\beta)/t]$. No proof is printed beyond "follows the arguments of ZZ12".
9. **Threshold approximation (Sec. 4.1, unnumbered display)**, verbatim:
   $$\Delta=\begin{cases}\sqrt{2n\sigma^2\log[1/p^\star_{\hat\theta}(0)]}+\sigma^2\lambda_1&\text{if }g_{\hat\theta}(0)>0,\\ \sigma^2\lambda^\star_{\hat\theta}(0)&\text{otherwise},\end{cases}$$
   with $g_\theta(x)=[\lambda^\star_\theta(x)-\lambda_1]^2+(2n/\sigma^2)\log p^\star_\theta(x)$. This is an **approximation**, $\Delta\approx\Delta^U$, from the following bounds.
   - **RG2018 preprint Theorem 2.2** ($\sigma=1$): "When $g_\theta(0)>0$ and $(\lambda_0-\lambda_1)>\sqrt n/2$", then $\Delta^L<\Delta<\Delta^U$ with
     $$\Delta^L=\sqrt{2n\log[1/p^\star_\theta(0)]-d}+\lambda_1,\qquad \Delta^U=\sqrt{2n\log[1/p^\star_\theta(0)]}+\lambda_1,$$
     where $0<d=-g(\delta_{c+})<2n-\big(\tfrac1{\lambda_0-\lambda_1}-\sqrt{2n}\big)^2$. Here $c_+=\tfrac12(1+\sqrt{1-4n/(\lambda_0-\lambda_1)^2})$ and $\delta_{c+}=\tfrac1{\lambda_0-\lambda_1}\log\big[\tfrac{1-\theta}\theta\tfrac{\lambda_0}{\lambda_1}\tfrac{c_+}{1-c_+}\big]$.
     - The proof is "a trivial modification of Lemma 4.1 of Rockova (2015)", i.e. `rockova2018aos` (not acquired).
     - **Theorem 3.2** is the non-separable analogue with $\theta_j$, $d_j$.
     - Also stated: $\Delta\le\lambda^\star_\theta(0)$ (ZZ12), and the "zero gap" $|\hat\beta_j|>\delta_{c+}$ when $\hat\beta_j\ne0$.
   - **MRG2019 v2 Proposition 5** (`delta_bounds`): "When $\sigma(\lambda_0-\lambda_1)>2\sqrt n$ and $g(0;\theta_\beta)>0$", then $\Delta^L<\Delta<\Delta^U$ with
     $$\Delta^L=\sqrt{2n\sigma^2\log[1/p^*(0;\theta_\beta)]-\sigma^4d_j}+\sigma^2\lambda_1,\qquad \Delta^U=\sqrt{2n\sigma^2\log[1/p^*(0;\theta_\beta)]}+\sigma^2\lambda_1,$$
     where $0<d_j<\tfrac{2n}{\sigma^2}-\big(\tfrac{n}{\sigma^2(\lambda_0-\lambda_1)}-\tfrac{\sqrt{2n}}{\sigma}\big)^2$.
   - **Discrepancies (flagged):**
     - The separation condition is printed as $(\lambda_0-\lambda_1)>\sqrt n/2$ in the RG preprint and as $\sigma(\lambda_0-\lambda_1)>2\sqrt n$ in MRG. The latter is what makes $c_+$ real, since that needs $(\lambda_0-\lambda_1)^2\ge4n$. The preprint form is probably a typo; the published JASA form was not checked.
     - The $d$-bounds differ: the preprint has $\tfrac1{\lambda_0-\lambda_1}$, MRG has $\tfrac{n}{\sigma^2(\lambda_0-\lambda_1)}$.
     - MRG calls its Prop. 5 "the analogue of Proposition 3.2 of RG18" and cites "Lemma 3.1 of RG18" for the derivative. That matches neither the preprint numbering (Thm 3.2, Lemma 2.1/3.1) nor the review's "Theorems 3–4".
10. **Approximation of $\theta$.**
    - Review: "By Lemma 4 of RG2018, $a=1,b=p$ ensures $E[\theta\mid\hat\beta]\sim\hat p_\gamma/p$". The update is $\hat\theta\leftarrow(a+\hat p_\gamma)/(a+b+p)$.
    - Source: RG2018 preprint **Lemma 3.3**: with $\hat q=\|\hat\beta\|_0$, $C_n\frac{\hat q+a}{b+a+p}<E[\theta\mid\hat\beta]<\frac{\hat q+a}{b+a+\hat q}$ with $0<C_n<1$, and $C_n\to1$ when $\lambda_0b/\hat q^2\to\infty$.
    - The proof is deferred to `rockovageorge2016abel` (not acquired).
11. **EM implementation (Sec. 4.3).**
    - E-step: $E[\gamma_j\mid\cdot]=p^\star_{\theta}(\beta_j)$. The source writes $E[\tau_j\mid\cdot]$, a notation slip.
    - M-step: an adaptive LASSO with weights $\sigma^2\lambda^\star_\theta(\beta_j^{(t-1)})$; $\theta^{(t)}=\frac{\sum_jp^\star+a-1}{a+b+p-2}$; $\sigma^{2(t)}=\|y-X\beta\|^2/(n+2)$.
12. **Convexity / MAP behaviour (Sec. 4.2).**
    - Review: "when $(\lambda_1-\lambda_0)^2<4$ and $\sigma^2$ is fixed, the objective (3.3) is convex." The RG preprint (p. 8–9) instead says the log-posterior is unimodal when $(\lambda_0-\lambda_1)^2<4\lambda_{\min}(X^TX)$, with maximal non-concavity $\kappa=\tfrac14(\lambda_0-\lambda_1)^2$. The review's constant omits $\lambda_{\min}$ (and $\sigma^2$), so treat it as imprecise.
    - **No MAP existence theorem** is given in the review or in the checked originals.
    - MRG warns of a degenerate "suboptimal mode at $\sigma^2=0$" when $p>n$ and $\lambda_0\approx\lambda_1$.
13. **Theory (Sec. 8).** This section only cites the literature:
    - minimax-rate global mode: Ročková 2018 AoS, RG2016 Abel, RG2018, Gan et al.;
    - posterior contraction: Bai et al., Nie–Ročková, etc.
    - No statements are reproduced.

## Relevance to glm-oracle RQ10b

1. **SSL is exactly a proper two-point Laplace-rate law.** Given $\theta$, the rate law is $G_\theta=(1-\theta)\delta_{\lambda_0}+\theta\delta_{\lambda_1}$ and does not depend on $X$.
   - Its EM weight is $\lambda^\star_\theta(\beta)=E[\lambda\mid\beta]$.
   - Its selection threshold is $\Delta\approx\Delta^U=\sigma\sqrt{2n\log[1/p^\star_\theta(0)]}+\sigma^2\lambda_1$, where $\log[1/p^\star_\theta(0)]=\log[1+\tfrac{\lambda_0}{\lambda_1}\tfrac{1-\theta}{\theta}]$.
   - In t-units ($z_j/(\sigma\sqrt n)$ with $\|x_j\|^2=n$) the threshold is $\sqrt{2\log[1/p^\star_\theta(0)]}+\sigma\lambda_1/\sqrt n$. It diverges, which gives selection consistency, iff $\log(\lambda_0(1-\theta)/(\lambda_1\theta))\to\infty$. Compare our fixed-level $|Z_j|>2\sigma/\sqrt n$.
   - With $\theta\sim q/p$ (Lemma 3.3) and $\lambda_0\asymp p^{d}$ (RG2018 Sec. 6), this is a $\sqrt{2(1+d)\log p}$-type threshold, comparable to the universal threshold of [src:butucea2018hamming](butucea2018hamming.md).
2. **Scale invariance (derived here, not in source; to be verified).**
   - Rescaling the column $x_j\mapsto cx_j$ under a fixed design-independent rate law is equivalent to replacing $(\lambda_0,\lambda_1)$ by $(\lambda_0/c,\lambda_1/c)$, because $\psi(u/c\mid\lambda)=c\,\psi(u\mid\lambda/c)$ and the penalty is a log-ratio.
   - $p^\star_\theta(0)$ depends only on $\lambda_0/\lambda_1$ and $\theta$, so the leading $L_0$-cost term $\sqrt{2\log[1/p^\star_\theta(0)]}$ of the threshold is **exactly invariant**.
   - Only the $\sigma\lambda_1/(c\sqrt n)$ term and the validity conditions of Theorem 2.2/Prop. 5 ($\sigma(\lambda_0-\lambda_1)/c>2\sqrt n$, $g(0)>0$) depend on $c$.
   - Hence a two-point law with $\lambda_1/\sqrt n\to0$ and $\lambda_0/\sqrt n\to\infty$ gives selection that is **asymptotically invariant**, uniformly over compact sets of rescalings $c$. When the conditions fail (small $c$), the soft-threshold regime $\Delta=\sigma^2\lambda^\star(0)/c$ applies, and that regime is **not** invariant.
   - This matches the $L_0$/log characterization in [src:carterrossellsmith2024pcglasso](carterrossellsmith2024pcglasso.md). Note that the review's standing assumption $\|x_j\|^2=n$ **standardizes $X$**, which is a design-dependent normalization.
3. **What is learned.** SSL learns the mixing weight $\theta$ (a shared, scale-free hyperparameter coupling coordinates), not a global rate scale $H$. Learning a global scale $H$ of $G_H$ would shift $\lambda_0/c$ and $\lambda_1/c$ jointly and leave $\lambda_0/\lambda_1$ fixed.
   - *Derived:* in a two-point family, EM learning of a pure scale $H$ cannot change the $L_0$ cost $\log[1/p^\star(0)]$. The consistency-driving quantity is the spike/slab **ratio** together with $\theta$.
4. **Missing for a proof.**
   - The global-mode characterization ($\Delta$ as an infimum) is only sketched ("arguments of ZZ12").
   - The $\Delta$ bounds rely on Lemma 4.1 of the unacquired AoS paper.
   - Both are short one-dimensional calculus statements and are good formalization targets: the coordinatewise problem $\arg\max_\beta[-\tfrac12(z-n\beta)^2+n\rho(\beta\mid\theta)]$.

## Formalization targets (not started)

- (T1) The closed form of $p^\star_\theta$ and the identity $\partial_{|\beta|}\mathrm{pen}=-\lambda^\star_\theta$ (calculus).
- (T2) The one-dimensional hard/soft-threshold characterization: $\hat\beta=0\iff|z|\le\inf_{t>0}[nt/2-\rho(t)/t]$ for a penalty $\rho\le0$, nonincreasing on $[0,\infty)$, with $\rho(0)=0$.
- (T3) $\Delta\le\lambda^\star_\theta(0)$ and $\Delta<\Delta^U$ under $g_\theta(0)>0$.
- (T4) The scale identity $\rho(u/c\mid\lambda_0,\lambda_1,\theta)=\rho(u\mid\lambda_0/c,\lambda_1/c,\theta)$ and the invariance of $p^\star_\theta(0)$.
