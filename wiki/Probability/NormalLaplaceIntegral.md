# Normal–Laplace density and characteristic integral

[Issue #5](https://github.com/ljofreflor/lean-wiki/issues/5) · [Proof](https://github.com/ljofreflor/lean-wiki/blob/718026f66015fac63b57c563261886c39dbc3407/LeanWikiLib/LeanWikiLib/Probability/NormalLaplaceIntegral.lean) · [Audit](https://github.com/ljofreflor/lean-wiki/blob/690566cdc06360ad001c616261c65f6920352427/LeanWikiLib/LeanWikiLib/AxiomAuditNormalLaplaceIntegral.lean)

Module `LeanWikiLib.Probability.NormalLaplaceIntegral`, namespace `LeanWikiLib.Probability.LaplaceGaussianConvolution`.

## Density and continuity

For n > 0 and λ > 0, Kₙ(z,λ) convolves the centered Gaussian density of variance 1/n with the centered Laplace density of rate λ. The Lean argument order is `normalLaplaceKernel n hn lam z`.

- `integral_normalLaplaceKernel_eq_one` specializes the normalized finite convolution to a singleton with weight one. `integrable_normalLaplaceKernel` follows from the nonzero integral.
- `continuousAt_laplaceGaussConv_params` allows the variance, rate and observation to vary continuously in a first-countable parameter space. Near a positive base variance v₀ and rate λ₀, take a = λ₀/2. Locally a < λ < 4a and the Gaussian height is at most 1/√(2πv₀) + 1. Four times this bound times the Laplace density at rate a dominates the integrand.
- `continuousOn_normalLaplaceKernel` gives joint continuity in (λ,z) on (0,∞) × ℝ for fixed n > 0.

## Characteristic integral

`integral_finiteLaplaceGaussMixture_char` combines the density identity for the convolution law, the characteristic function of a convolution and the Laplace mixture characteristic integral. The singleton specialization `integral_normalLaplaceKernel_char` proves for every real t

$$
\int_{\mathbb R} K_n(z,\lambda)e^{itz}\,dz =
e^{-t^2/(2n)}\frac{\lambda^2}{\lambda^2+t^2}.
$$

`integrable_normalLaplaceKernel_char` justifies taking real parts. The results `integral_normalLaplaceKernel_cos`, `integral_normalLaplaceKernel_cos_sqrt` and `integral_twoRateKernel_cos` give the corresponding real moments.

## Cosine separation

For f = η Kₙ(·,L) + (1−η) Kₙ(·,H), positive L,H and Gaussian density φₙ, `integral_gaussianPDFReal_cos_sqrt` and `twoRateKernel_cos_gap` prove

$$
\int \varphi_n(z)\cos(\sqrt n z)\,dz-\int f(z)\cos(\sqrt n z)\,dz
=e^{-1/2}\left[\eta\frac{n}{L^2+n}+(1-\eta)\frac{n}{H^2+n}\right].
$$

This identity covers coincident rates and endpoint weights. The probability mixture interpretation requires 0 ≤ η ≤ 1. The integral Cauchy–Schwarz inequality for Hellinger affinity remains a separate step.

All twelve public theorems passed the targeted Lake build and local transitive axiom audit using only propext, Classical.choice and Quot.sound. See the delivery PR for remote CI.
