# Source: Ghosh–Chakrabarti (2017) — Asymptotic optimality of one-group shrinkage priors

**Stable ID:** `src:ghoshchakrabarti2017onegroup`  
**Citation:** [ghoshchakrabarti2017onegroup](../../sources/bibliography.bib)  
**Status:** Digested from native arXiv LaTeX (`Minimaxity_ABOS_2015Nov10.tex`, arXiv:1510.01307v4). No Lean formalization yet.  
**Authority:** Prefer `sources/papers/ghoshchakrabarti2017onegroup/Minimaxity_ABOS_2015Nov10.tex`.  
**Version caveat:** arXiv v4 has a different title ("Asymptotic Minimaxity, Optimal Posterior Concentration and Asymptotic Bayes Optimality of Horseshoe-type Priors Under Sparsity"). The journal version (Bayesian Analysis 12(4), 1133–1161, DOI 10.1214/16-BA1029, CC-BY) was **not** acquired: Project Euclid blocks automated clients. The numbers below are worked out from the LaTeX counters of v4 (`\newtheorem{thm}{Theorem}[section]`, and likewise for the other environments). TeX was not run, so the printed numbers were not checked against a compiled PDF or the journal version. The published abstract (via OpenAlex) also claims an **empirical-Bayes minimax-rate estimation result**. arXiv v4 mentions this result only in Remark 3.1 and leaves out the proof.

## Scope

Normal means model $X_i=\theta_i+\epsilon_i$, $\epsilon\sim N_n(0,I_n)$, $\theta_0\in l_0[q_n]$, $q_n=o(n)$. The prior is a one-group **Gaussian** scale mixture with a global parameter $\tau$. The paper gives:
- (§3) the minimax $\ell_2$ risk of the posterior mean $T_\tau(X)=E(\theta\mid X,\tau)$, and posterior contraction rates;
- (§4) the Bayes risk of the induced multiple tests under a two-groups data-generating model, and ABOS.

**Notions of optimality used (none is the Fan–Li oracle property):**
- Thm 3.1 (with the consequences in eqs. `BAYES_ESTIMATE_MINIMAXITY` and `EXACT_ASYMP_MINIMAXITY`): **minimax estimation** of the posterior mean under squared $\ell_2$ loss.
- Thms 3.2–3.4: **posterior spread and posterior contraction** at the minimax $\ell_2$ rate.
- Thms 4.1–4.6: **multiple-testing optimality**, i.e. Bayes risk under additive 0–1 loss relative to the "Bayes Oracle" of Bogdan et al. (2011).

The "Oracle" in §4 is the **Bayes Oracle**: the optimal two-groups Bayes rule (`BAYES_RULE`), which depends on the unknown $(p,\psi^2)$. It is not the Fan–Li (2001) oracle property, which requires $P(\hat\beta_{A^c}=0)\to1$ and $\sqrt n(\hat\beta_A-\beta_A)\Rightarrow N(0,I_A^{-1})$. The paper's estimator is the posterior **mean**, which is never exactly zero, so it never gives exact support recovery. The paper does not mention the Fan–Li oracle property.

## Prior class (source §2)

Hierarchy (`ONE_GRP_PRIOR`):
$$X_i\mid\theta_i\sim N(\theta_i,1),\quad \theta_i\mid(\lambda_i^2,\tau^2)\sim N(0,\lambda_i^2\tau^2),\quad \lambda_i^2\sim\pi(\lambda_i^2),$$
with (`LAMBDA_PRIOR`)
$$\pi(\lambda_i^2)=K(\lambda_i^2)^{-a-1}L(\lambda_i^2),$$
"where $K\in(0,\infty)$ is the constant of proportionality, $a$ is a positive real number and $L:(0,\infty)\to(0,\infty)$ is a measurable, non-constant slowly varying function".

- **Definition 1.1** (`DEFN_SVF`): $L$ positive measurable on $(A,\infty)$ is slowly varying if for each fixed $\alpha>0$, $L(\alpha x)\sim L(x)$ as $x\to\infty$.
- **Assumption 2.1** (`ASSUMPTION_LAMBDA_PRIOR`):
  1. $\lim_{t\to\infty}L(t)\in(0,\infty)$, i.e. there exists $c_0>0$ with $L(t)\ge c_0$ for all $t\ge t_0$.
  2. There exists $0<M<\infty$ with $\sup_{t\in(0,\infty)}L(t)\le M$.

  *Reading:* together these force $L$ to be **asymptotically constant**, which is much stronger than slow variation, and to be bounded on all of $(0,\infty)$. The tail is therefore a pure power, $\pi(t)\asymp t^{-a-1}$ as $t\to\infty$, and $\pi(t)\le KM\,t^{-a-1}$ globally. The source requires $L$ to be "non-constant" without justifying it.
- **Horseshoe-type priors:** the case $a=0.5$. Examples given: TPB with $a=0.5,b>0$ (horseshoe, Strawderman–Berger), GDP with shape $\alpha=1$ (standard double Pareto), inverse-gamma with shape $0.5$. For the GDP prior the source says "$a=\alpha/2$" (citing GTGC2015).
- **Tail robustness:** the source calls this class "tail-robust" by citing "Theorem 1 of \citet{PS2011}" (Polson–Scott 2011, *Shrink globally, act locally*, Bayesian Statistics 9; not acquired). Its own self-contained version is Remark A.1, eq. `SIGNALS_UNSHRUNK`: for each fixed $\tau\in(0,1)$, $\lim_{|x|\to\infty}|T_\tau(x)-x|=0$.
- **Posterior mean** (`POST_MEAN_OG2`): $E(\theta_i\mid X_i,\tau)=(1-E(\kappa_i\mid X_i,\tau))X_i$, $\kappa_i=1/(1+\lambda_i^2\tau^2)$.

## Results (arXiv v4 numbering)

| Source # | Label | Hypotheses | Conclusion |
| --- | --- | --- | --- |
| Thm 3.1 | `THM_3.1` | $X\sim N_n(\theta_0,I_n)$, $\theta_0\in l_0[q_n]$; `LAMBDA_PRIOR` with $0.5\le a<1$; Assumption 2.1 | $\sup_{\theta_0\in l_0[q_n]}E_{\theta_0}\lVert T_\tau(X)-\theta_0\rVert^2\lesssim q_n\log(\frac{1}{\tau^{2a}})+(n-q_n)\tau^{2a}\sqrt{\log(\frac{1}{\tau^{2a}})}$ if $\tau\to0$ as $n\to\infty$, $q_n\to\infty$, $q_n=o(n)$ |
| (consequence) | `BAYES_ESTIMATE_MINIMAXITY` | $\tau=(q_n/n)^\alpha$, $\alpha\ge1$, or $\tau=(q_n/n)\sqrt{\log(n/q_n)}$ | $\sup E\lVert T_\tau-\theta_0\rVert^2\asymp q_n\log(n/q_n)$ |
| (consequence) | `EXACT_ASYMP_MINIMAXITY` | $a=0.5$; $\tau=q_n/n$ or $(q_n/n)\sqrt{\log(n/q_n)}$ (or asymptotically of that order) | $\sup E\lVert T_\tau-\theta_0\rVert^2\sim\inf_{\hat\theta}\sup E\lVert\hat\theta-\theta_0\rVert^2$ (exact asymptotic minimaxity) |
| Remark 3.1 | — | $q_n\propto n^\beta$, $0<\beta<1$; EB $\hat\tau$ of PKV2014 | The authors claim "a partly independent argument" for minimaxity with EB $\tau$; **proof omitted** in v4 |
| Thm 3.2 | `THM_3.2` | As Thm 3.1 | $\sup_{\theta_0}E_{\theta_0}\sum_i Var(\theta_{0i}\mid X_i)\lesssim q_n\log(\frac{1}{\tau^{2a}})+(n-q_n)\tau^{2a}\sqrt{\log(\frac{1}{\tau^{2a}})}$ |
| Thm 3.3 | `THM_3.3` | Thm 3.2 assumptions; $\tau=(q_n/n)^\alpha$, $\alpha\ge1$, or $\tau=\frac{q_n}{n}\sqrt{\log(n/q_n)}$ | For every $M_n\to\infty$: $\sup_{\theta_0}E_{\theta_0}\Pi(\theta:\lVert\theta-\theta_0\rVert^2>M_nq_n\log(n/q_n)\mid X)\to0$, and the same with $\theta_0$ replaced by $T_\tau(X)$ (proof by Markov's inequality) |
| Thm 3.4 | `THM_3.4` | $a=0.5$; Assumption 2.1; $L$ **non-decreasing** on $(0,\infty)$ | $\sum_i E_{\theta_0}Var(\theta_{0i}\mid X_i)\gtrsim(n-q_n)\tau\sqrt{\log(1/\tau)}$ |
| Assumption 4.1 | `ASSUMPTION_ASYMP` | Two-groups model `TWO_GROUP_X`: $X_i\sim(1-p)N(0,1)+pN(0,1+\psi^2)$; $u_n=\psi_n^2$, $v_n=\psi_n^2(\frac{1-p_n}{p_n})^2$ | $p_n\to0$; $u_n\to\infty$; $\frac{\log v_n}{u_n}\to C\in(0,\infty)$ |
| Def. 4.1 | (ABOS) | Assumption 4.1 | ABOS iff $R/R^{BO}_{Opt}\to1$, where $R^{BO}_{Opt}=np(2\Phi(\sqrt C)-1)(1+o(1))$ (`OPT_BAYES_RISK`) |
| Thm 4.1 | `THM_T1_UB_LB` | Assumption 4.1; rule `INDUCED_DECISION` (reject if $1-E(\kappa_i\mid X_i,\tau)>0.5$); $a\in(0,1)$; Assumption 2.1; $\tau=\tau_n\to0$; fixed $\eta,\delta\in(0,1)$ | $G_1(a,\eta,\delta)\frac{(\tau^{2a})^{\zeta/2}}{\sqrt{\log(1/\tau^2)}}(1+o(1))\le t_{1i}\le H_1(a,\eta,\delta)\frac{\tau^{2a}}{\sqrt{\log(1/\tau^2)}}(1+o(1))$ for any fixed $\zeta>\frac{2}{\eta(1-\delta)}$ |
| Thm 4.2 | `THM_T2_UB_LB` | Thm 4.1 setup; $\lim\tau/p^\alpha\in(0,\infty)$, $\alpha>0$ | $[2\Phi(\sqrt{2a\alpha}\sqrt C)-1](1+o(1))\le t_{2i}\le[2\Phi(\sqrt{\zeta a\alpha}\sqrt C)-1](1+o(1))$, any fixed $\zeta>\frac{2}{\eta(1-\delta)}$ |
| Thm 4.3 | `THM_T1_EB_UB` | Assumption 4.1 with $p\propto n^{-\beta}$, $0<\beta<1$; EB rule `INDUCED_DECISION_EB`; $a\in(0,1)$; Assumption 2.1 | $\tilde t_{1i}\le\frac{B_1^*\alpha_n^{2a}}{\sqrt{\log(1/\alpha_n^2)}}(1+o(1))+\frac{1/\sqrt\pi}{n^{c_1/2}\sqrt{\log n}}+e^{-2(2\log2-1)\beta_0np(1+o(1))}$, $\alpha_n=\Pr(\lvert X_1\rvert>\sqrt{c_1\log n})$ (proof omitted) |
| Thm 4.4 | `THM_T2_EB_UB` | Thm 4.3 setup | $\tilde t_{2i}\le[2\Phi(\sqrt{\zeta a}\sqrt C)-1](1+o(1))$, any fixed $\zeta>\frac{2}{\eta(1-\delta)}$ (proof omitted) |
| Thm 4.5 | `THM_BAYES_RISK_EXACT_ASYMP_ORDER` | Assumption 4.1; `INDUCED_DECISION`; $a\in[0.5,1)$; Assumption 2.1; $\tau\to0$ with $\lim\tau/p^\alpha\in(0,\infty)$, $\alpha\ge1$ | $\lim_n\frac{R_{OG}}{R^{BO}_{Opt}}=\frac{2\Phi(\sqrt{2a\alpha}\sqrt C)-1}{2\Phi(\sqrt C)-1}$. "In particular, for $a=0.5$ and $\alpha=1$", the limit is $1$ (ABOS). Within $a\ge0.5$, $\alpha\ge1$ this is the only case where the limit equals $1$ (because $2a\alpha=1$ there) |
| Remark 4.1 | `OPT_CHOICE_TAU` | $a=0.5$, $\tau\asymp p^\alpha$ | For $0<\alpha<1$: $R_{OG}/R^{BO}_{Opt}\to\infty$ (not ABOS). The optimal testing choice is $\tau\asymp p$. The optimal estimation choice $\tau=(q_n/n)\sqrt{\log(n/q_n)}$ differs from it by a log factor |
| Thm 4.6 | `THM_ABOS_EBAYES_HSTYPE` | Assumption 4.1 with $p\propto n^{-\beta}$; EB rule; $a=0.5$; Assumption 2.1 | $\lim_n R^{EB}_{OG}/R^{BO}_{Opt}=1$ (EB decisions are ABOS; proof omitted) |

### Key technical lemmas (Appendix; printed numbers not verified, cited by label)

- `LEM_MOMENT_INEQ` (cited from GTGC2015): for $0<a<1$, $E(1-\kappa\mid x,\tau)\le\frac{KM}{a(1-a)}e^{x^2/2}\tau^{2a}(1+o(1))$ for each fixed $x$.
- `LEM_CONCENTRATION_INEQ` (cited from GTGC2015): $\Pr(\kappa>\eta\mid x,\tau)\le\frac{H(a,\eta,\delta)e^{-\eta(1-\delta)x^2/2}}{\tau^{2a}\Delta(\tau^2,\eta,\delta)}$ uniformly in $x$. Here $\Delta=\xi\cdot L(\frac{1}{\tau^2}(\frac{1}{\eta\delta}-1))$, and $\xi$ is the ratio $\int_{s}^\infty t^{-(a+3/2)}L(t)\,dt\,/\,[(a+\tfrac12)^{-1}s^{-(a+1/2)}L(s)]$ with $s=\frac{1}{\tau^2}(\frac{1}{\eta\delta}-1)$. $\lim_{\tau\to0}\Delta$ is finite and positive. **This is the step that uses Karamata's theorem** (direct half, $\xi\to1$); under Assumption 2.1, dominated convergence suffices.
- `LEMMA_MOST_IMP`: for $a>0$, fixed $\tau\in(0,1)$ and any $c>2$, $|T_\tau(x)-x|\le h(x,\tau)$, where $\lim_{\tau\downarrow0}\sup_{|x|>\sqrt{\rho\log(1/\tau^{2a})}}h(x,\tau)=0$ for every $\rho>c$. Remark A.1 then gives $\lim_{|x|\to\infty}h(x,\tau)=0$ for each fixed $\tau$ (`SIGNALS_UNSHRUNK`).
- `MOST_IMP_LEMMA_ABOS`: $E(\kappa\mid x,\tau)\le g(x,\tau)$ with $\lim_{\tau\downarrow0}\sup_{|x|>\sqrt{\zeta\log(1/\tau^{2a})}}g(x,\tau)=0$ for any $\zeta>\frac{2}{\eta(1-\delta)}$.
- `POST_VAR_IDENTITY`: $Var(\theta\mid x)=E[1-\kappa\mid x,\tau]+x^2Var[\kappa\mid x,\tau]\le1+x^2$.
- `LEMMA_IMPORTANT_INTEGRAL`: for $a\in[0.5,1)$, $J(x,\tau)\le2KMe^{x^2/2}\tau^{2a}(1+o(1))$, with the $o(1)$ uniform in $x$.

### Global parameter $\tau$

- §3: $\tau$ is a **tuning parameter chosen from the known sparsity** $q_n/n$. Recommended choice: $\tau=(q_n/n)\sqrt{\log(n/q_n)}$ (discussion after Thm 3.4).
- §4: $\tau\asymp p$ is optimal for testing (Remark 4.1).
- **Empirical Bayes** (`TAU_HAT_EMPB`, from van der Pas–Kleijn–van der Vaart 2014): $\hat\tau=\max\{\frac1n,\frac{1}{c_2n}\sum_{j=1}^n1\{|X_j|>\sqrt{c_1\log n}\}\}$ with $c_1\ge2$, $c_2\ge1$. It is used in Thms 4.3, 4.4 and 4.6, which require $p\propto n^{-\beta}$.
- A full Bayes hyperprior on $\tau$ is stated to be an **open problem** (Discussion).

### Source anomalies (recorded, not corrected)

- Thm 4.1 says the constants are "independent of both $i$ and $m$"; $m$ is undefined (presumably $n$). Remark 4.1 writes $R_{OG}=mp(\cdots)$ in the same way.
- In the proof of `LEMMA_MOST_IMP`, the limit of $h_2$ is written with prefactor $\sqrt\rho/\alpha$, where the preceding line has $1/\beta$. This looks like a typo. It does not affect the conclusion.

## Relevance to glm-oracle issue #28

Our hierarchy is $\beta_j\mid\lambda_j\sim\mathrm{Laplace}(\text{rate }\lambda_j)$, $\lambda_j=HU_j$, $U_j\stackrel{iid}{\sim}G$, $g(u)\sim Cu^{a-1}L(1/u)$ as $u\to0$.

- **The kernels differ, but they are nested.** The source mixes a **Gaussian** kernel over the variance $\lambda^2\tau^2$ and imposes a polynomial **tail at $\infty$** on $\pi(\lambda^2)$. We mix a **Laplace** kernel over the **rate**, and our hypothesis concerns $g$ near $0$. Because $\mathrm{Laplace}(\text{rate }\lambda)=\int N(0,V)\,\mathrm{Exp}(V;\text{rate }\lambda^2/2)\,dV$, our prior is also a Gaussian variance mixture, with variance density $f_V(v)=\int\frac{\lambda^2}{2}e^{-\lambda^2v/2}\,dG_\lambda(\lambda)$.
- **Exponent translation (derived here, not in the source).** If $g(u)=Cu^{a-1}(1+o(1))$ as $u\to0$ and $g(u)\le C'u^{a-1}$ near $0$, then dominated convergence gives $f_V(v)\sim C\,2^{a/2-1}\Gamma(\tfrac a2+1)\,v^{-a/2-1}$ as $v\to\infty$. Also $f_V(v)\le1/(ev)$, so the global bound of Assumption 2.1 holds. Hence **$a_{GC}=a/2$**, and $\tau\leftrightarrow1/H$ because $V$ scales as $H^{-2}$. This matches the source's GDP remark, "$a=\alpha/2$" for a $\mathrm{Gamma}(\alpha,\cdot)$ rate. The horseshoe-type case $a_{GC}=1/2$ corresponds to $a=1$, i.e. $g(0+)\in(0,\infty)$. The minimax range $a_{GC}\in[1/2,1)$ corresponds to $a\in[1,2)$. τ→0 corresponds to $H\to\infty$, with $H\asymp n/q_n$ up to log factors.
- **Genuinely slowly varying $L$ is not covered.** Assumption 2.1 requires $L_{GC}$ to have a finite positive limit. Our $g(u)\sim Cu^{a-1}L(1/u)$ gives $L_{GC}(t)\propto L(\sqrt t)$ asymptotically, which is allowed only if $L$ converges to a constant in $(0,\infty)$. The source's Discussion leaves general $L$ open.
- **Things that do not transfer:**
  - The estimator here is the posterior **mean** $T_\tau$. It has no exact zeros, so support recovery is impossible. Our object is the EM fixed point / MAP (a weighted-LASSO KKT point).
  - The model is the unit-variance **normal means** model with dimension $n\to\infty$ and $q_n=o(n)$. It is not a GLM with $p$ coefficients and $n$ observations.
  - Optimality is minimax $\ell_2$ risk, contraction, or ABOS testing risk, never selection consistency plus asymptotic normality.
- **What does transfer qualitatively:** tail robustness, $|T_\tau(x)-x|\to0$ as $|x|\to\infty$ (Remark A.1). Its MAP analogue is that the EM weight $w(x)=M_2(x)/M_1(x)$, $M_k(x)=\int\lambda^ke^{-\lambda x}dG_\lambda$, satisfies $x\,w(x)\to a+1$ as $Hx\to\infty$ (derived here by the same Abelian argument). So the bias on large active coefficients is $O(1/|\beta|)$, uniformly in $H$. The noise-shrinkage analogue is $w(0)=H\,E[U^2]/E[U]\to\infty$ as $H\to\infty$, which needs $E U^2<\infty$.
- **Calibration of the global parameter:** the source's choice $\tau\asymp$ sparsity (known, or EB $\hat\tau$ of PKV2014) is a calibration of the *global* parameter that depends on the sparsity. Oracle analysis in issue #28 needs a growth rate for $H$ relative to $\sqrt n$. The source gives no such rate.

## Formalization targets

1. **Gaussian posterior-mean representation:** $E(\theta\mid x,\lambda,\tau)=(1-\kappa)x$, $\kappa=1/(1+\lambda^2\tau^2)$, and hence `POST_MEAN_OG2`. *Dependency:* Gaussian conjugacy (Mathlib `gaussianReal`, product densities). Elementary.
2. **`POST_VAR_IDENTITY` bound** $Var(\theta\mid x)\le1+x^2$. *Dependency:* law of total variance and $\kappa\in(0,1]$. Elementary.
3. **Tail robustness under Assumption 2.1:** for fixed $\tau$, $|T_\tau(x)-x|\to0$. *Dependency:* change of variables $t=\tau^{-2}(\kappa^{-1}-1)$ and dominated convergence. Under Assumption 2.1 no Karamata theorem is needed. For general slowly varying $L$ it needs Karamata's theorem (direct half; BGT Prop. 1.5.10, pending `bgt1987regvar`).
4. **Exponent translation** $g(u)\sim Cu^{a-1}$ at $0$ ⇒ $f_V(v)\sim C2^{a/2-1}\Gamma(a/2+1)v^{-a/2-1}$ at $\infty$. *Dependency:* pure-power case uses dominated convergence and `Real.Gamma_eq_integral`. The slowly varying case needs the Karamata Abelian theorem for Laplace–Stieltjes transforms (BGT Thm 1.7.1, pending).
5. **Scale-family EM weight limit** $x\,M_2(x)/M_1(x)\to a+1$. Same dependencies as item 4. Shared with `src:polsonscott2012levy`.
6. *(Not recommended now)* Thms 3.1 and 4.5. They depend on the GTGC2015 moment and concentration lemmas and on Gaussian tail asymptotics (Mills ratio). They are far from issue #28.
