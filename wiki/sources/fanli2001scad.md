# Source: Fan & Li (2001) — Variable Selection via Nonconcave Penalized Likelihood

**Stable ID:** `src:fanli2001scad`  
**Citation:** Fan, J. and Li, R. (2001). Variable selection via nonconcave penalized likelihood and its oracle properties. *JASA* 96(456):1348–1360.  
**Authority:** `sources/papers/fanli2001scad/fanli2001scad.pdf` (PDF text extraction; native LaTeX unavailable)

## Digestion status

Digested from publisher PDF extract (13 pages). Mathpix not used.

## Core mathematical content

### Fan–Li penalty desiderata

A penalty $p_\lambda(|\theta|)$ should:

1. Be **singular at the origin** (sparsity).
2. Satisfy continuity conditions (stable selection).
3. Be **bounded** for large coefficients (unbiasedness for large signals).

SCAD is the canonical example; LASSO / $L_q$ fail some of these.

### Oracle property

With suitable $\lambda_n$, the penalized likelihood estimator:

1. Selects the correct sparse support with probability → 1.
2. Estimates nonzero coefficients at the same asymptotic rate / distribution as the oracle MLE on the true submodel.

### Connection to GDP / LeanWiki

Armagan–Dunson–Lee encode Fan–Li sparsity/continuity/unbiasedness criteria for GDP via `fanLi` in `Shrinkage.GDP.FanLi`. SCAD itself is not yet a Lean declaration; GDP’s thresholding lemmas reuse the Fan–Li qualitative conditions rather than the SCAD closed form.

## Formalization targets

1. SCAD penalty definition + Fan–Li derivative conditions (optional; GDP already uses the qualitative criteria).
2. Abstract oracle selection predicate — started in `Optimization.AdaptiveLasso.OracleSelection`.
3. Do not import project-specific GLM normalizations.

## Links

- [frontier:armagan2013gdp](../frontiers/armagan2013gdp.md)
- [src:zouli2008onestep](zouli2008onestep.md)
- [src:zou2006adaptive](zou2006adaptive.md)
