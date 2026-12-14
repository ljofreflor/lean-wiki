# Source: Butucea–Ndaoud–Stepanova–Tsybakov (2018) — Variable selection with Hamming loss

**Stable ID:** `src:butucea2018hamming`
**Citation:** Butucea, C., Ndaoud, M., Stepanova, N. A. and Tsybakov, A. B. (2018). Variable selection with Hamming loss. *Ann. Statist.* 46(5):1837–1875. DOI [10.1214/17-AOS1572](https://doi.org/10.1214/17-AOS1572). arXiv [1512.01832](https://arxiv.org/abs/1512.01832). BibTeX: `sources/new_bib_35b.bib`.
**Version digested:** arXiv **v5** (12 Oct 2018), native LaTeX `sources/papers/butucea2018hamming/latex/hamming_loss.tex` (+ `hamming_loss_supp.tex`). The Section 3 extensions (dependent, non-Gaussian, crowdsourcing) were only skimmed.
**Status:** Digested. No Lean formalization.

## Numbering

- Theorems, corollaries and definitions are numbered **within sections** (Theorem 2.1, …, 5.2).
- Equation numbers are **global**. They were computed from the v5 source. The `%eNN` comments in the source are one too high after (13), left over from an older version.

## Setting

- **Model (1):** $X_j=\theta_j+\sigma\xi_j$, $j=1,\dots,d$, with $\xi_j$ i.i.d. $\mathcal N(0,1)$ and $\sigma>0$ **known**.
- **Classes:**
  - $\Theta_d(s,a)$: at most $s$ nonzero coordinates, each with $|\theta_j|\ge a$.
  - $\Theta_d^+(s,a)$: the same with $\theta_j\ge a$.
- **Selector:** any measurable $\hat\eta$ with values in $\{0,1\}^d$, estimating $\eta_j=I(\theta_j\ne0)$.
- **Loss:** Hamming loss $|\hat\eta-\eta|=\sum_jI(\hat\eta_j\ne\eta_j)$.
- **(2):** $P_\theta(\hat S\ne S(\theta))\le E_\theta|\hat\eta-\eta|$.
- **(3):** the normalized minimax risk is $\inf_{\tilde\eta}\sup_{\Theta}\tfrac1sE_\theta|\tilde\eta-\eta|$.
- **Separable selectors:** $\mathcal T$ is the set of selectors with $\tilde\eta_j$ depending only on $X_j$.

## Nonasymptotic results (Sec. 2)

- **Selector (4)–(5):** $\hat\eta^+_j=I(X_j\ge t)$ and $\hat\eta_j=I(|X_j|\ge t)$ (8), with
  $$t=\frac a2+\frac{\sigma^2}a\log\Big(\frac ds-1\Big).$$
- **Risk function:**
  $$\Psi_+(d,s,a)=\Big(\frac ds-1\Big)\Phi\Big(-\frac a{2\sigma}-\frac\sigma a\log(\tfrac ds-1)\Big)+\Phi\Big(-\frac a{2\sigma}+\frac\sigma a\log(\tfrac ds-1)\Big).$$
  $\Psi(d,s,a)$ is the same with the second term replaced by $\Phi(-(\tfrac a{2\sigma}-\tfrac\sigma a\log(\tfrac ds-1))_+)$, and (9) gives $\Psi\le\Psi_+$.
- **Theorem 2.1.** For any $a>0$ and $s\le d/2$: $\sup_{\Theta_d^+(s,a)}\tfrac1sE_\theta|\hat\eta^+-\eta|\le\Psi_+(d,s,a)$.
- **Theorem 2.2.** For any $a>0$ and $s<d$:
  - over separable selectors, $\inf_{\tilde\eta\in\mathcal T}\sup_{\Theta_d^+(s,a)}\tfrac1sE_\theta|\tilde\eta-\eta|\ge\Psi_+(d,s,a)$;
  - over all selectors, for any $s'\in(0,s]$, the risk is $\ge\tfrac{s'}s\Psi_+-\tfrac{4s'}s\exp(-\tfrac{(s-s')^2}{2s})$. The proof of this part is in the supplement.
- **(7):** consequently $\hat\eta^+$ is exactly minimax among separable selectors on $\Theta_d^+(s,a)$, with risk $\Psi_+$.
- **Theorem 2.3.** For $a>0$ and $s\le d/2$: $\sup_{\Theta_d(s,a)}\tfrac1sE|\hat\eta-\eta|\le2\Psi(d,s,a)$. **Corollary 2.1:** this is within a factor 2 of the separable minimax risk.
- **Selector (12)–(13):** $\bar\eta_j=I(\log\cosh(aX_j/\sigma^2)\ge t)$ with $t=\tfrac{a^2}{2\sigma^2}+\log(\tfrac ds-1)$.
  - **Theorem 2.4:** its risk is at most $\bar\Psi(d,s,a)\tfrac d{d-s}$.
  - **Theorem 2.5:** $\bar\Psi$ is a lower bound over $\mathcal T$.
- **Theorem 2.6 (wrong-recovery probability), for $s\le d/2$:**
  - (14) $\sup_{\Theta^+}P(S_{\hat\eta^+}\ne S)\le s\Psi_+$;
  - (15) $\sup_{\Theta}P(S_{\bar\eta}\ne S)\le s\bar\Psi\tfrac d{d-s}$;
  - (16) $\sup_\Theta P(S_{\hat\eta}\ne S)\le2s\Psi$;
  - lower bounds over $\mathcal T$: (17) $\frac{s\Psi_+}{1+s\Psi_+}$ and (18) $\frac{s\bar\Psi}{1+s\bar\Psi}$.

## Asymptotic results (Sec. 4; $d\to\infty$, $s=s_d$, $a=a_d$)

- **Definitions 4.1–4.2.**
  - *Exact recovery* (25): $\lim_d\sup_{\Theta_d(s_d,a_d)}E_\theta|\hat\eta-\eta|=0$.
  - *Almost full recovery* (26): $\lim_d\sup\tfrac1{s_d}E_\theta|\hat\eta-\eta|=0$.
  - Impossibility (27)–(28) means a positive $\liminf$ of the minimax risk over **all** selectors.
- **Theorem 4.1.**
  - (i) Almost full recovery is possible iff $s_d\to\infty$ and $\Psi_+(d,s_d,a_d)\to0$ (29).
  - (ii) **Exact recovery is possible iff $s_d\Psi_+(d,s_d,a_d)\to0$** (30).
  - In both cases $\hat\eta$ with threshold (5) achieves it.
- **Theorem 4.2** (assumes $s<d/2$).
  - (i) If $a^2\ge\sigma^2(2\log((d-s)/s)+W)$ for some $W>0$ (32), then $\sup_{\Theta_d(s,a)}E|\hat\eta-\eta|\le(2+\sqrt{2\pi})\,s\,\Phi(-\Delta)$ (33), where $\Delta=\frac{W}{2\sqrt{2\log((d-s)/s)+W}}$ (34).
  - (ii) If $a^2\le\sigma^2(2\log((d-s)/s)+W)$ (35), then for any $s'\in(0,s]$, $\inf_{\tilde\eta}\sup E|\tilde\eta-\eta|\ge s'\Phi(-\Delta)-4s'\exp(-\tfrac{(s-s')^2}{2s})$ (36).
- **Theorem 4.3 (almost full recovery)** (assumes $\limsup s_d/d<1/2$).
  - (i) If $a_d^2\ge\sigma^2(2\log((d-s_d)/s_d)+A_d\sqrt{2\log((d-s_d)/s_d)})$ with $A_d\to\infty$, then $\hat\eta$ achieves it.
  - (ii) If $a_d^2\le\sigma^2(2\log(\cdot)+A\sqrt{2\log(\cdot)})$ for some fixed $A>0$ (37), it is impossible.
  - Under (38), $s_d\to\infty$ and $d/s_d\to\infty$, the phase transition is $a_d^*=\sigma\sqrt{2\log((d-s_d)/s_d)}(1+o(1))$ (39).
  - **Corollary 4.1:** with $a_d=\sigma\sqrt{2(1+\delta)\log(d/s_d)}$, the threshold $t=\sigma\sqrt{2(1+\varepsilon(\delta))\log(d/s_d)}$ works.
- **Theorem 4.4 (exact recovery; necessary and sufficient with constants)** (assumes $s_d\to\infty$ and $\limsup s_d/d<1/2$).
  - (i) **Sufficient:** if $a_d^2\ge\sigma^2(2\log((d-s_d)/s_d)+W_d)$ for all large $d$, with
    $$\liminf_{d}\frac{W_d}{4(\log s_d+\sqrt{\log s_d\,\log(d-s_d)})}\ge1\quad(40),$$
    then $\hat\eta$ with (5) achieves exact recovery (41).
  - (ii) **Necessary:** if $a_d^2\le\sigma^2(2\log((d-s_d)/s_d)+W_d)$ with $\limsup_d\frac{W_d}{4(\log s_d+\sqrt{\log s_d\log(d-s_d)})}<1$ (42), then exact recovery is impossible. Moreover $\inf_{\tilde\eta}\sup E|\tilde\eta-\eta|\to\infty$.
  - Critical value (43): $a_d^*=\sigma(\sqrt{2\log(d-s_d)}+\sqrt{2\log s_d})$. The corresponding optimal threshold is $t_d^*=\sigma\sqrt{2\log(d-s_d)}$.
  - For $\limsup s_d<\infty$, exact and almost full recovery coincide (stated in text).
- **Theorem 4.5:** under (30), the selectors are sharp for the wrong-recovery probability: the ratio to $s_d\Psi_+$ (resp. $s_d\bar\Psi$) tends to 1, and $\limsup\le2$ for $\hat\eta$ on $\Theta_d$.

## Adaptive selectors (Sec. 5)

- **Theorem 5.1.** Assume $s_d\to\infty$, $\limsup s_d/d<1/2$ and $a_d\ge a_d^*$ from (43) for all $d$. Then $\hat\eta_j=I(|X_j|\ge\sigma\sqrt{2\log d})$ achieves exact recovery. The universal threshold is adaptive in $(a,s)$.
- **Theorem 5.2 (almost full recovery).**
  - Selector: Lepski/blockwise choice $\hat m$ (46) over dyadic grid values $g_m=2^{m-1}\le s_d^*$, with $w(s)=\sigma\sqrt{2\log(d/s-1)}$ and $\tau=(\log(d/s_d^*-1))^{-1/7}$.
  - Assumptions: $c_0\ge16$, (44) $d/s_d^*\to\infty$, $a_d\ge a_0(s_d,A_d)$ with $A_d\ge c_0(\log\log(d/s_d^*-1))^{1/2}$ (45).
  - Conclusion: almost full recovery uniformly (47).
- **Remark 5.2:** unknown $\sigma$ can be handled by $\hat\sigma$ from Collier et al. (2016), up to constants. No proof is given here.

## Relevance to glm-oracle RQ10b

1. **Benchmark for "fixed-level test" failures.** With orthogonal (or standardized, asymptotically independent) design, the $z$-statistics follow model (1) with $\sigma_j=\sigma/\|x_j\|$.
   - A selector $|Z_j|>c\,\sigma_j$ with fixed $c$, such as our individual-rate EM limit $|Z_j|>2\sigma/\sqrt n$ or ARD's $\sqrt\alpha$ [src:rudysapsis2021ard](rudysapsis2021ard.md), has $E[\#FP]=2(d-s)\Phi(-c)$.
   - This is bounded away from 0 for any $d>s$, so it never achieves exact recovery.
   - In the fixed-$d$, $n\to\infty$ (classical oracle) regime it is selection inconsistent with $P(\text{FP})\to1-(1-2\Phi(-c))^{d-s}>0$ (derived).
2. **What a consistent selector must look like.** Theorem 4.1(ii) and Theorem 4.4 say the threshold in t-units must sit near $\sqrt{2\log(d-s)}$.
   - The adaptive universal threshold $\sqrt{2\log d}$ (Theorem 5.1) is scale invariant when applied to t-statistics, i.e. to $X_j/\sigma_j$.
   - The two-point rate law of the SSL produces a threshold $\sqrt{2\log[1/p^\star_\theta(0)]}$ in t-units [src:bairockovageorge2021ssl](bairockovageorge2021ssl.md). It matches the Butucea threshold when $\log[1+\tfrac{\lambda_0}{\lambda_1}\tfrac{1-\theta}\theta]\approx\log(d-s)$; with $\theta\approx s/d$ this needs $\lambda_0/\lambda_1=O(\text{poly}(d))$ (derived heuristic).
3. **Scale invariance.**
   - The paper assumes a **common** known $\sigma$ and a common separation $a$, so it says nothing directly about heteroscedastic $\sigma_j$.
   - Applied to standardized statistics, the minimax-separable selector (5) depends on $(a/\sigma_j,s,d)$. It is scale invariant exactly when the separation is measured in t-units, i.e. when the class is defined by $|\theta_j|/\sigma_j\ge a$.
   - *Derived:* for a coordinatewise-rescaling-invariant support, the natural minimax class is the standardized one.
4. **Limits of transfer.** The asymptotics are in $d$ with known $\sigma$ in a sequence model. Transfer to a GLM with $n\to\infty$, fixed or diverging $p$, needs the usual asymptotic-normality reduction (not provided here).

## Formalization targets (not started)

- (B1) The Bayes-test identity behind (5): for one coordinate, minimizing $(\tfrac ds-1)P_0(X\ge t)+P_a(X<t)$ over $t$ gives $t=\tfrac a2+\tfrac{\sigma^2}a\log(\tfrac ds-1)$ (calculus on Gaussian densities).
- (B2) (2): $P(\hat S\ne S)\le E|\hat\eta-\eta|$.
- (B3) A fixed-$c$ threshold has $E\#FP=2(d-s)\Phi(-c)$ (independence not needed for the expectation).
