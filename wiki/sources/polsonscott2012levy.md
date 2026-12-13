# Source: Polson–Scott (2012) — Local shrinkage rules, Lévy processes and regularized regression

**Stable ID:** `src:polsonscott2012levy`  
**Citation:** [polsonscott2012levy](../../sources/bibliography.bib)  
**Status:** Digested from native arXiv LaTeX (`levyshrinkage-V3.tex`, arXiv:1010.3390v2, dated "Revised: April 2011"). No Lean formalization yet.  
**Authority:** Prefer `sources/papers/polsonscott2012levy/levyshrinkage-V3.tex`.  
**Version caveat:** the JRSS-B version (74(2):287–311) was not acquired. Its abstract (Crossref/OpenAlex) is word-for-word the arXiv v2 abstract. Numbering is from v2: `\newtheorem{theorem}{Theorem}`, with corollaries, lemmas and propositions sharing that counter. The source has exactly **two** numbered theorems.

## Important negative finding

This paper does **not** contain regular-variation or tail-robustness theorems about the local mixing density. Specifically, it has no theorem relating the tail of $p(\lambda_j^2)$ to (i) shrinkage of noise or (ii) preservation of large signals, and no theorem on the tails of the marginal or of the score. The words "regularly varying" and "slowly varying" do not occur in the LaTeX.

The results the session asked for (Polson–Scott's "Theorem 1" on tail robustness, cited by Ghosh–Chakrabarti 2017 as "Theorem 1 of \citet{PS2011}") are in a different paper: **Polson & Scott (2011), "Shrink globally, act locally: sparse Bayesian regularization and prediction", *Bayesian Statistics 9*, 501–538, DOI 10.1093/acprof:oso/9780199694587.003.0017**. It is cited here as `Polson:Scott:2010a`, and only for its bibliography. It is not on arXiv (arXiv API title search, 2026-12-13) and was **not acquired**. Do not attribute its statements to this source.

What this paper does provide that is relevant is (a) a robustness statement through the posterior-mean identity (Pericchi–Smith/Tweedie and Theorem 2), and (b) the Bernstein-function ↔ Laplace-rate-mixture correspondence that drives EM weights (Theorem 1 Part A).

## Global–local prior (source §1, eqs. `global-local1`–`global-local3`)

$$(\beta_j\mid\tau^2,\lambda_j^2)\sim N(0,\tau^2\lambda_j^2),\qquad \lambda_j^2\sim p(\lambda_j^2),\qquad (\tau^2,\sigma^2)\sim p(\tau^2,\sigma^2),$$
with the local shrinkage parameters $\lambda_j^2$. The penalty is $g(\beta_j)=-\log p(\beta_j\mid\tau^2)$ and the objective is $\lVert y-X\beta\rVert^2+\nu\sum_j g(\beta_j)$ (`pl.objective.equation`), "where $\tau^2$ has been re-expressed in terms of the regularization parameter $\nu$". The minimizer is the joint posterior mode.

## Extracted statements

### Theorem 1 (`the:subordinatorpenalty`)

> Let $\psi(t)$, $t>0$, be a nonnegative-real-valued, totally monotone function such that $\lim_{t\to0}\psi(t)=0$.
> **Part A:** Suppose that these conditions are met for $t\equiv f(\beta_j)$. Then the prior distribution $p(\beta_j\mid s)\propto\exp\{-s\psi[f(\beta_j)]\}$, where $s>0$, is the moment-generating function of a subordinator $T(s)$, evaluated at $f(\beta_j)$, whose Lévy measure satisfies $\psi(t)=\int_0^\infty\{1-\exp(-tx)\}\,\mu(dx)$.
> **Part B:** Suppose that these conditions are met for $t\equiv\beta_j^2/2$. Then $p(\beta_j\mid s)\propto\exp\{-s\psi(\beta_j^2/2)\}$, where $s>0$, is a mixture of normals given by $p(\beta_j\mid s)\propto\int_0^\infty N(\beta_j\mid0,T^{-1})\,T^{-1/2}p(T)\,dT$, where $p(T)$ is the density of the subordinator $T$, observed at time $s$, whose Lévy measure $\mu(dx)$ satisfies the display above.

- *Hypothesis caveat:* the source says "totally monotone", but its proof uses $(-1)^n\psi^{(n)}(t)\le0$, which is the defining property of a **Bernstein function** ($\psi\ge0$ with $\psi'$ completely monotone). The intended hypothesis is "$\psi$ is a Bernstein function with $\psi(0+)=0$". The proof cites "Bernstein's theorem" (Cont–Tankov 2004, Ch. 4) without detail. The step that $e^{-s\psi}$ is completely monotone for every $s>0$ is Bochner's composition theorem (pending `bochner1960harmonic`).
- *Examples given:* bridge $\nu|\beta_j|^\alpha$, $\alpha\in(0,2]$, corresponds to a positive $\alpha/2$-stable subordinator. The lasso corresponds to a Stable(1/2), i.e. inverse-Gaussian precision, with
  $e^{-\nu|\beta_j|}=\int_0^\infty e^{-T\beta_j^2/2}\frac{\nu}{\sqrt{2\pi T^3}}e^{-\nu^2/(2T)}\,dT$.

### Laplace-mixture EM step (source §5.3, unnumbered; generalizes LLA of Zou–Li 2008)

With $f(\beta_j)=|\beta_j|$, the source writes $\exp\{-\nu\psi(|\beta_j|)\}=\int_0^\infty e^{-T_j|\beta_j|}p(T_j)\,dT_j$ and states
$$\mathrm{sign}(\beta_j)\cdot\nu\psi'(|\beta_j|)=E(T_j\mid\beta_j),\qquad p(T_j\mid\beta_j)\propto e^{-T_j|\beta_j|}p(T_j),$$
with M-step a weighted LASSO with weights $E(T_j\mid\beta_j^{(g)})$. "The time $\nu$ at which the subordinator is observed corresponds to the global regularization parameter, assumed to be given."
- *Correction (derived, not in source):* differentiating the identity in $|\beta_j|$ gives $E(T_j\mid\beta_j)=\nu\psi'(|\beta_j|)\ge0$. The factor $\mathrm{sign}(\beta_j)$ is a typo.
- *Ridge version:* the source states $E(T_j\mid\beta_j)=\psi'(\beta_j^2/2)/|\beta_j|$ for the Gaussian augmentation `eqn:LQAidentity1`. Direct differentiation of `eqn:LQAidentity1` gives $\nu\psi'(\beta_j^2/2)$. The source formula is recorded verbatim and **flagged as inconsistent**.

### Pericchi–Smith identity (eq. `pericchismith`, cited, not proved)

For normal likelihood with known $\sigma^2$: $E(\beta\mid y)=y+\sigma^2\frac{d}{dy}\ln m(y)$. "Bayesian robustness may be achieved by choosing a prior for $\beta$ such that the derivative of the log predictive density is bounded as a function of $y$. Models meeting the slightly stronger condition that $[E(\beta\mid y)-y]\to0$ for large $|y|$ are said to have redescending score functions." This is the only tail-robustness criterion in the paper, and it is given as a definition, not a theorem about $p(\lambda^2)$.

### Theorem 2 (`thm:masreliezextension`)

> Let $p(|y-\beta|)$ be a likelihood that is symmetric in $y-\beta$. Let $\psi(t)$ be a penalty function satisfying the conditions of Theorem 1 for $t=\beta^2/2$, and for which the corresponding subordinator $T\equiv T(s)$, $s>0$, has a prior $p(T)$ satisfying $E\{T^{-1}\}<\infty$. Define $p^\star(T)=\frac{T^{-1}p(T)}{E(T)}$, $p^\star(\beta)=\int_0^\infty e^{-T\beta^2/2}p^\star(T)\,dT$, $m^\star(y)=\int_0^\infty p(y-\beta)p^\star(\beta)\,d\beta$. Then $E(\beta\mid y)=E(T^{-1})\frac{m^\star(y)}{m(y)}\frac{\partial}{\partial y}\ln m^\star(y)$.

- *Anomalies:*
  - The normalizer of $p^\star(T)$ is printed as $E(T)$. For $p^\star$ to be a probability density it must be $E(T^{-1})$, which matches the prefactor $E(T^{-1})$ in the conclusion.
  - $m^\star$ integrates only over $(0,\infty)$.
  - The proof's integration by parts tacitly uses $\partial_\beta p(y-\beta)=-\partial_yp(y-\beta)$ and differentiability of the likelihood. No regularity conditions are stated.
  
  Treat the statement as **unverified** until it is re-derived.

### Two-groups vs one-group asymptotics (source §5.1, unnumbered)

With $\Delta=\nu/p$ and $\beta_j$ the increments of a pure-jump Lévy process with Lévy measure $\mu$: $P(|\beta_j|>\epsilon)=\Delta\int_{\Omega(\epsilon)}\mu(dx)+o(\Delta)$. The source prints $\Omega(\epsilon)=(-\infty,\epsilon)\cup(\epsilon,\infty)$, presumably meaning $(-\infty,-\epsilon)\cup(\epsilon,\infty)$. This is heuristic and has no stated conditions.

### Statements about the global parameter

- $\tau^2$ is re-expressed as the regularization parameter $\nu$.
- In the Lévy construction, $\nu$ is the **time** at which the subordinator is observed, and the grid spacing is $\Delta=\nu p^{-1}$.
- The Final Remarks say: "The study of oracle properties provides a unifying framework in the classical literature for the study of regularized regression, but no such framework exists for Bayesians." The paper proves **no** oracle, consistency or rate result.

## Relevance to glm-oracle issue #28

Our hierarchy is $\beta_j\mid\lambda_j\sim\mathrm{Laplace}(\text{rate }\lambda_j)$ with density $\frac{\lambda_j}{2}e^{-\lambda_j|\beta_j|}$, $\lambda_j=HU_j$, $U_j\sim G$.

- **Part A with $f=|\cdot|$ is the Laplace-rate kernel, not Gaussian scale mixing.** The kernel in Part A is $e^{-T|\beta|}$ with **no** factor $T/2$. Our normalized Laplace kernel therefore corresponds to the subordinator law $p(T)\propto\lambda\,dG_\lambda(\lambda)$, the **size-biased** rate law. Then $\nu\psi(x)=-\log\frac{M_1(x)}{M_1(0)}$ with $M_k(x)=\int\lambda^ke^{-\lambda x}dG_\lambda$, and the EM weight is $E(T\mid\beta)=\nu\psi'(|\beta|)=M_2/M_1$ (after the sign correction). This agrees with [tech:exp-mixture-em-weight](../techniques/exp-mixture-em-weight.md).
- **Time vs scale (derived here, not in source).** The source's global parameter is the subordinator *time* $\nu$, giving penalties $\nu\psi(x)$. Ours is a *scale*: $\lambda=HU$ gives penalty $\psi_1(Hx)$, where $\psi_1(x)=-\log(E[Ue^{-Ux}]/E[U])$. The two parametrizations coincide only if $\psi_1(Hx)=c(H)\psi_1(x)$ for all $x$. That forces $\psi_1$ to be a power, i.e. the size-biased law of $U$ is a positive stable law. So Theorem 1's global-parameter calculus does **not** transfer to a general scale family $G$.
- **Bernstein requirement.** Theorem 1 needs $\psi$ to be Bernstein, i.e. the size-biased law of $U$ must be infinitely divisible. For a fixed scale family, $e^{-\psi_1}$ is always completely monotone (a Laplace transform), but $\psi_1$ need not be Bernstein. The EM identity $\psi_1'=M_2/M_1$ does **not** need infinite divisibility.
- **Tail robustness: no usable statement here.** The relevant regular-variation results (tail of $p(\lambda^2)$ ⇒ redescending score) are in Polson–Scott 2011 (not acquired) and are stated for Gaussian scale mixtures. For the Laplace-rate setting, the analogue is the weight limit $x\,M_2(x)/M_1(x)\to a+1$ when $g(u)\sim Cu^{a-1}L(1/u)$ at $0$. This follows from the Karamata Abelian theorem (BGT Thm 1.7.1, pending) and is derived in [src:ghoshchakrabarti2017onegroup](ghoshchakrabarti2017onegroup.md), not in this source.
- **What does not transfer:**
  - Theorem 2 concerns the posterior **mean** under the Gaussian kernel ($t=\beta^2/2$), not the MAP/EM fixed point.
  - There are no asymptotics in $n$ and no oracle results.
  - The §5.3 EM algorithm is stated for fixed, given $\nu$, with no convergence or selection analysis.

## Formalization targets

1. **Laplace-mixture EM weight identity:** for $x>0$, $\frac{d}{dx}\bigl[-\log\int\lambda e^{-\lambda x}dG(\lambda)\bigr]=\frac{\int\lambda^2e^{-\lambda x}dG}{\int\lambda e^{-\lambda x}dG}$, which is the corrected source identity. *Dependency:* differentiation under the integral sign (Mathlib `hasDerivAt_integral_of_dominated_loc_of_deriv_le`). Check first whether `tech:exp-mixture-em-weight` is already formalized beyond the Gamma special case.
2. **Theorem 1 Part A (correct form):** if $\psi$ is Bernstein with $\psi(0+)=0$, then for every $s>0$, $e^{-s\psi}$ is the Laplace transform of a probability measure on $[0,\infty)$. *Dependency:* Bochner's composition theorem (CM∘Bernstein is CM; pending `bochner1960harmonic`), then Hausdorff–Bernstein–Widder (reuse Tau Ceti `RepresentsLaplace`). Lévy–Khintchine for subordinators is not needed for the penalty statement.
3. **Lasso inverse-Gaussian identity** $e^{-\nu|\beta|}=\int_0^\infty e^{-T\beta^2/2}\frac{\nu}{\sqrt{2\pi T^3}}e^{-\nu^2/(2T)}dT$. *Dependency:* a closed-form Gaussian-type integral (substitution $T\mapsto\nu^2/T$ and the standard $\int_0^\infty e^{-a u-b/u}u^{-1/2}du$ formula). Possibly in Mathlib via `integral_gaussian`-type lemmas; check first.
4. **Pericchi–Smith/Tweedie identity** $E(\beta\mid y)=y+\sigma^2\partial_y\ln m(y)$ for Gaussian likelihood and any prior probability measure. *Dependency:* differentiation under the integral, with the Gaussian density derivative. This gives the exact definition of "redescending score".
5. **Theorem 2 after correcting the normalizer to $E(T^{-1})$,** for the Gaussian likelihood only. *Dependency:* Fubini plus targets 4 and 1. Formalize only together with an explicit erratum note.
6. **Scale-family weight limit** $x\,M_2(x)/M_1(x)\to a+1$. Pure-power case: dominated convergence and `Real.Gamma`. Slowly varying case: Karamata Abelian theorem (BGT Thm 1.7.1, pending `bgt1987regvar-book`). Converse (necessity of power behaviour of $G$ at $0$): Karamata Tauberian theorem with monotone density (same book).
