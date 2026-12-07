# Theorem: Andrews–Mallows normal scale-mixture characterization

**Stable ID:** `thm:andrews-mallows-characterization`  
**Source:** [src:andrewsmallows1974](../sources/andrewsmallows1974.md) §3 Theorem  
**Verification:** Dirac + weighted-finite-mixer necessity proved; BW sufficiency proved; Laplace and Student-$t$ candidates proved; recovering unweighted probability $G$ still open  
**Lean:** `LeanWikiLib.Probability.AndrewsMallows` — Dirac CM/Laplace; `representsLaplace_andrewsMallows`; `recoverWeightedMixer_andrewsMallows`; Laplace/Student-$t` AM candidates; `andrewsMallows_sqrt_iff_representsLaplace`

## Statement

Let $X$ have a density $f_X$ symmetric about $0$. There exist independent $V>0$ and $Z\sim\mathrm{N}(0,1)$ with $X=Z/V$ if and only if
$$
\Bigl(-\frac{d}{dy}\Bigr)^{r} f_X(\sqrt y)\ge 0
\quad\text{for all }r=0,1,2,\ldots\text{ and all }y>0.
$$
Equivalently: $y\mapsto f_X(\sqrt y)$ is completely monotone on $(0,\infty)$.

## Proof idea (paper)

- **Necessity:** differentiate the mixture integral (2.1) in the variable $y=x^{2}$.
- **Sufficiency:** Bernstein’s theorem ⇒ $f_X(\sqrt y)=\int e^{-yt}\,d\alpha(t)$; change of variables yields a mixing measure $A$ on $V$; monotone convergence shows $A$ is a proper distribution function.

## Examples {#examples}

1. **Student-$t$ / Pearson VII:** $f_X(x)\propto(1+x^{2}/a^{2})^{-m}$; then $\tfrac12 a^{2} V^{2}\sim\mathrm{Gamma}(m-\tfrac12)$. Cauchy ($m=1$) gives half-normal $V$.
2. **Laplace:** $f_X(x)=\tfrac12 e^{-\lvert x\rvert}$; then $(2V^{2})^{-1}\sim\mathrm{Exp}$.
3. **Logistic:** mixer related to the asymptotic Kolmogorov distribution (Watson 1961).
4. **Symmetric stable ($\alpha<2$):** known representation with positive stable $1/V^{2}$, but hard to recover via the present Laplace-transform method when $\alpha\neq 1$.

## Formalization status

**Proved:**
- Fixed mixer $v$: `y ↦ kernel(v,√y)` is completely monotone and an AM candidate.
- Dirac Laplace representation at rate $v^{2}/2$.
- Continuous CM of $y↦f(√y)$ ↔ existence of Laplace measure (Tau Ceti BW).
- Bijection `mixerToRate` / `rateToMixer`.
- Necessity for weighted-finite mixers: `representsLaplace_andrewsMallows`.
- Recovery of the weighted mixer: `recoverWeightedMixer_andrewsMallows`.
- Laplace and Student-$t$ / Pearson VII AM candidates.

**Remaining:**
- Recover an unweighted probability DF $G$ by undoing `mixerWeight = c·v` (singular at $v=0`).
