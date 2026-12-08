# Zhang–Li (2013): Compound Poisson subordinators and ECME

- arXiv: [1308.6069](https://arxiv.org/abs/1308.6069)
- Local source: `sources/arxiv/zhangli2013compound.tar.gz`
- Status: acquired; partial digest

## Role for glm-oracle

Hierarchical shrinkage via subordinators whose Laplace exponents are Bernstein
functions. ECME updates estimate local regularization parameters. Critical audit
point: proper versus improper (pseudo-)priors and hyperparameter-dependent
normalization constants.

## Key formal objects

- Subordinator `T(t)`; Laplace exponent `Ψ` (Bernstein) with Lévy–Khintchine form.
- Continuous compound Poisson (Gamma jumps) and discrete compound Poisson
  (logarithmic jumps) families; limits LOG / EXP / LFR / CEL.
- Hierarchical model: latent shrinkage as `η_j = T(t_j)`.
- Prior `exp(−t Ψ(|b|))`; proper iff `∫ η⁻¹ f_{T(t)}(η) dη < ∞`. Otherwise a
  pseudo-prior / improper Laplace scale mixture.
- ECME algorithm for simultaneous sparse estimation and local regularization
  adaptation.

## Properness warning

Replacing improper pseudo-priors by proper normalized priors introduces
normalization constants depending on unknown hyperparameters. ECME updates derived
under the improper model need re-derivation; do not silently discard those
constants.

## Connection to inverse design

Bernstein penalties arise as Laplace exponents. glm-oracle instead starts from a
probability measure `π` on rates, derives `w_π = −L″/L′`, and asks which `π` and
learning rules yield oracle weights. Zhang–Li supply hierarchical duals and ECME
benchmarks, not the inverse characterization.
