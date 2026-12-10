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

- Finite-grid existence, directional score certificate, and unique fitted mixture vector: `LeanWikiLib.Probability.MixtureNPMLE`. The Carathéodory support bound (`#supp ≤ #ι`) remains a frontier obligation.
- Population identification of an arbitrary finite positive-rate Laplace mixture, including distinct unknown supports and the exponential tail of the slowest atom: `LeanWikiLib.Probability.LaplaceMixtureIdentifiability`.
- Slab equicontinuity of the empirical average log-likelihood, without the non-integrable component-density ratio: `empiricalLogAvg_abs_sub_le` in `LeanWikiLib.Probability.LaplaceMixtureEquicontinuity`.
- Identification of that mixer after convolution with `N(0,v)`, `v ≠ 0`, including the tail limits below and at a component rate: `LeanWikiLib.Probability.LaplaceGaussianConvolution`.
- Finite-net sample NPMLE consistency is proved in outer measure. For a general marginal, uniqueness of the population maximizer is a hypothesis (`tendsto_measureReal_exists_farSampleMax`). When the marginal is a probability weight on the grid, Gibbs' inequality discharges it (`tendsto_measureReal_exists_farSampleMax_of_wellSpecified`). A measurable argmax selector is not formalized. Above the slowest rate, a nonnegative Gaussian convolution of the mixture diverges (`tendsto_scaled_gaussMixture_above`).
