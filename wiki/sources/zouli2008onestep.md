# Source: Zou & Li (2008) — One-Step Sparse Estimates / LLA

**Stable ID:** `src:zouli2008onestep`  
**Citation:** Zou, H. and Li, R. (2008). One-step sparse estimates in nonconcave penalized likelihood models. *Ann. Statist.* 36(4):1509–1533.  
**Authority:** `sources/papers/zouli2008onestep/zouli2008onestep.pdf` (PDF text extraction; native LaTeX unavailable)

## Digestion status

Digested from publisher PDF extract (25 pages). Mathpix not used.

## Core mathematical content

### Local linear approximation (LLA)

For a concave penalty $p_\lambda$, locally approximate
$$
p_\lambda(|\beta_j|) \approx p_\lambda(|\beta_j^{(0)}|) + p_\lambda'(|\beta_j^{(0)}|)\bigl(|\beta_j|-|\beta_j^{(0)}|\bigr).
$$
Each LLA step is a **weighted $\ell_1$** problem with weights $w_j = p_\lambda'(|\beta_j^{(0)}|)$.

### One-step estimator

With a $\sqrt n$-consistent pilot, a **single** LLA step yields an estimator with Fan–Li oracle properties under suitable $\lambda_n$, while avoiding LQA’s irreversible deletion pathology.

### Connection to GDP(OS)

Armagan–Dunson–Lee GDP(OS) is exactly this one-step weighted LASSO template with GDP-derived weights of the form $1/(|\beta_j^{(0)}|+\eta^\dagger)$. LeanWiki records the scalar proximal map in `weightedSoftThreshold` / `ridgeFlooredWeight`.

## Formalization targets

1. LLA weight identity $w = p'( |\beta^{(0)}| )$ for log-penalty / GDP (**partial**: `logPenaltyWeight`, `ridgeFlooredWeight`).
2. One-step weighted soft-threshold coordinate map (**done**: `weightedSoftThreshold`).
3. Full asymptotic oracle theorem — blocked pending measure-theoretic asymptotic infrastructure; keep as frontier.

## Links

- [frontier:armagan2013gdp](../frontiers/armagan2013gdp.md)
- [src:fanli2001scad](fanli2001scad.md)
- [src:zou2006adaptive](zou2006adaptive.md)
