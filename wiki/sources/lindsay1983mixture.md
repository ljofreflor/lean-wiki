# Lindsay (1983): Geometry of mixture likelihoods

- Lindsay, B. G. (1983). The geometry of mixture likelihoods: a general theory.
  *Annals of Statistics* 11(1):86–94.
- Local extract: MIT mirror PDF (OCR imperfect); DOI via IMS
- Status: acquired (HTML/text extract); formalization pending

## Role for glm-oracle

NPMLE of a mixing distribution is a geometric problem on the convex hull of the
likelihood curve. Existence, discreteness, support size, and uniqueness reduce to
supporting hyperplanes of that hull.

## Key results (audit against source)

- The mixture MLE exists under general conditions.
- Support size of the NPMLE is at most the number `K` of distinct observations
  (Carathéodory / convex-hull representation).
- Directional derivative criterion `D(θ; Q) ≤ 0` for all `θ`, with equality on
  the support of `Q`.
- Dual maximization / vertex direction methods; EM for fixed support size is a
  restricted problem and need not yield the global NPMLE.

## Connection to inverse prior design

Under orthogonal Gaussian regression, coordinate sufficient statistics yield a
product structure. Integrating Laplace coefficients against a rate mixer `π`
produces a Gaussian–Laplace mixture likelihood in `π`. Lindsay’s geometry then
constrains the NPMLE `π̂`: finite support of size ≤ number of distinct
`|Zⱼ|` (or coefficient-level observations). This is a candidate data-driven rule
`T`, distinct from joint MAP/ECME.

**Caveat:** true regression coefficients are fixed, not i.i.d. draws from the
prior; the EB problem may be misspecified. Identifiability with fixed support
size `s` and growing `pₙ` must be analyzed separately.

## Formalization frontier

- Convex hull of likelihood vectors; supporting hyperplanes.
- Support-size bound ≤ `K`.
- Directional derivative optimality certificate.
- Application to Gaussian–Laplace hierarchical marginals.
