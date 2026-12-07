# Proposition: Continuous GDP thresholding subfamily

**Stable ID:** `prop:gdp-continuity`  
**Source:** [src:armagan2013gdp](../sources/armagan2013gdp.md) Proposition 4 and Eq. (4.3)  
**Verification:** Fan–Li continuity criterion proved in Lean; closed-form MAP root algebra declared but not yet verified.  
**Lean:** `fanLi_min_at_zero_of_continuity_param`; maps `continuousMapPos` / `continuousMapNeg` (unproved)  
**Axioms (proved part):** `propext`, `Classical.choice`, `Quot.sound`  
**Formula authority:** native TeX $\eta=\sqrt{\alpha+1}$

## Statement

The subfamily with $\eta=\sqrt{\alpha+1}$ yields a continuous thresholding rule. The MAP estimator is $0$ if $\lvert\hat\beta_j\rvert\le\sigma\sqrt{\alpha+1}$; otherwise
$$
\tilde\beta_j
=
\begin{cases}
\dfrac{\hat\beta_j-\sigma\sqrt{\alpha+1}+\bigl\{\hat\beta_j^{2}+2\hat\beta_j\sigma\sqrt{\alpha+1}-3\sigma^{2}(\alpha+1)\bigr\}^{1/2}}{2},
& \hat\beta_j>0,\\[1em]
\dfrac{\hat\beta_j+\sigma\sqrt{\alpha+1}-\bigl\{\hat\beta_j^{2}-2\hat\beta_j\sigma\sqrt{\alpha+1}-3\sigma^{2}(\alpha+1)\bigr\}^{1/2}}{2},
& \hat\beta_j<0.
\end{cases}
$$

## Proof idea (paper)

Fan–Li continuity criterion: the minimum of $\lvert\beta_j\rvert+\sigma^{2}p'(\lvert\beta_j\rvert)$ occurs at $0$, which holds when $\eta=\sqrt{\alpha+1}$. The displayed formula is the larger-absolute-value root of the stationarity equation.

## Formalization notes

Proved: under $\eta=\sqrt{\alpha+1}$, $\mathrm{fanLi}$ is minimized at $0$ with value $\sigma\sqrt{\alpha+1}$.

Queued: verify `continuousMapPos` / `continuousMapNeg` solve the stationarity equation and that the discarded root is suboptimal.
