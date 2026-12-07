# Theorem: Huang–Zhang Bregman / symmetrized Bregman nonnegativity

**Stable ID:** `thm:huang-zhang-bregman-nonneg`  
**Source:** [src:huangzhang2012apcm](../sources/huangzhang2012apcm.md), Eq. (4)

## Statement

If $\psi:\mathbb R\to\mathbb R$ is convex on $\mathbb R$ and $\psi'$ is a derivative of $\psi$, then for all $\beta,\beta^*$,
$$
D(\beta,\beta^*)=\psi(\beta)-\psi(\beta^*)-\psi'(\beta^*)(\beta-\beta^*)\ge 0,
$$
and the symmetrized Bregman divergence
$$
\Delta(\beta,\beta^*)=(\beta-\beta^*)\bigl(\psi'(\beta)-\psi'(\beta^*)\bigr)
=D(\beta,\beta^*)+D(\beta^*,\beta)\ge 0.
$$

## Lean

- `LeanWikiLib.Optimization.bregmanD_nonneg` (**proved**)
- `LeanWikiLib.Optimization.symmetrizedBregman_nonneg` (**proved**)
- Identity: `symmetrizedBregman_eq_sum_bregmanD`
