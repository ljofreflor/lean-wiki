# Lemma 10 · Cosine separation, Hellinger affinity and forward KL

[Issue #5](https://github.com/ljofreflor/lean-wiki/issues/5) · [Integral cosine gap](NormalLaplaceIntegral.md) · [Analytical argument](https://github.com/ljofreflor/glm-oracle/blob/27e82e0fdb13806f1e1abf26040635c5f633508a/research/authentic-marginal-map-proof.md)

## Integral inequality

[HellingerIntegral.lean](https://github.com/ljofreflor/lean-wiki/blob/0303b21c0c298a2ade01fbf54d92b3f01bc4fea0/LeanWikiLib/LeanWikiLib/Probability/HellingerIntegral.lean) uses the namespace `LeanWikiLib.Probability.HellingerAffinity`. For continuous strictly positive densities p and q on ℝ of unit Lebesgue integral, define ρ = ∫√(pq) and D = ∫pψ − ∫qψ, where ψ is measurable and |ψ| ≤ 1.

- `integrable_affinity`, `affinity_pos` and `affinity_le_one` give an integrable geometric mean and 0 < ρ ≤ 1.
- `bounded_test_cs` integrates the nonnegative square of √p − √q − tψ(√p + √q), using ψ² ≤ 1. It obtains 2tD ≤ (2−2ρ) + t²(2+2ρ). Take t = D/(2+2ρ) to get D² ≤ (2−2ρ)(2+2ρ), including the case ρ = 1.
- `bounded_test_affinity` gives D² ≤ 8(1−ρ) and ρ ≤ 1−D²/8 ≤ exp(−D²/8). This part uses no logarithmic integrability assumption.
- `integrable_densityKL_of_lower` uses q ≥ p exp(−C) to bound |p log(p/q)| by |C|p + q. This justifies the real Bochner integral in `densityKL`.
- `neg_two_log_affinity_le_kl` integrates the logarithm's tangent bound at ρ for √(q/p), yielding KL(p‖q) ≥ −2 log ρ. Since −log ρ ≥ 1−ρ, `bounded_test_bounds` gives KL(p‖q) ≥ D²/4.

## Normal–Laplace application

[NormalLaplaceHellinger.lean](https://github.com/ljofreflor/lean-wiki/blob/386179282f49e9bf70f23d79b3662db9411294f9/LeanWikiLib/LeanWikiLib/Probability/NormalLaplaceHellinger.lean) uses the namespace `LeanWikiLib.Probability.LaplaceGaussianConvolution`. Let p be the centered Gaussian density of variance 1/n and q = ηKₙ(·,L) + (1−η)Kₙ(·,H), for n,L,H > 0 and 0 ≤ η ≤ 1.

`twoRate_gaussian_floor` derives the required lower bound with C = max(n/L²,n/H²) by applying Jensen separately at both rates. `integrable_twoRate_null_kl` proves absolute integrability without auxiliary assumptions. For ψ(z) = cos(√n z), `twoRate_hellinger_kl` establishes all four bounds above with

$$
D=e^{-1/2}\left[\eta\frac{n}{L^2+n}+(1-\eta)\frac{n}{H^2+n}\right].
$$

The orientation is Gaussian null relative to the mixture. The result holds for coincident rates and endpoint weights. No product independence is needed for this single-coordinate inequality. Likelihood-ratio tails and uniform learning rates are subsequent steps.

[Audit](../../LeanWikiLib/AxiomAuditNormalLaplaceHellinger.lean) covers 17 public declarations. Targeted Lake build and local checks passed with only propext, Classical.choice and Quot.sound. See the PR for full-library verification.
