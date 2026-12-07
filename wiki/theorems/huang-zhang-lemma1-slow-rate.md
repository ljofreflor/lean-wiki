# Theorem: Huang–Zhang Lemma 1(i) slow-rate (1D)

**Stable ID:** `thm:huang-zhang-lemma1-slow-rate`  
**Source:** [src:huangzhang2012apcm](../sources/huangzhang2012apcm.md), Lemma 1(i)

## Statement

Under convexity/differentiability of $\psi$, nonnegative weights, a KKT minimizer $\widehat\beta$, and the noise bound $|z-\psi'(\beta^*)|\le w\lambda$,
$$
\Delta(\widehat\beta,\beta^*)\le 2\lambda w|\beta^*|.
$$

## Lean

`LeanWikiLib.Optimization.symmetrizedBregman_le_two_lam_weight_abs` (**proved**).
