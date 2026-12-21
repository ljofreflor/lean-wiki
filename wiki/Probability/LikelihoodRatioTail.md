# Likelihood-ratio tails from the Hellinger affinity

[LeanWiki #5](https://github.com/ljofreflor/lean-wiki/issues/5) · [Analytical Lemma 11](https://github.com/ljofreflor/glm-oracle/blob/bc2e9ffd6a78e58fdf1e04b2ebc88d0bf40ed5a6/research/authentic-marginal-map-proof.md) · [Hellinger affinity and KL (Lemma 10)](NormalLaplaceHellinger.md)

Module `LeanWikiLib.Probability.LikelihoodRatioTail`.

## General statement

Namespace `LeanWikiLib.Probability.LikelihoodRatioTail`. Let P be a probability measure on α, let g : α → ℝ with g ≥ 0 and √g ∈ L¹(P), and let ρ = ∫ √g dP. Under the product measure P^{⊗κ} over a finite index type κ, with m = |κ|:

- `integral_prod_sqrt`: E ∏ᵢ √g(Xᵢ) = ρ^m. This is Mathlib's `integral_fintype_prod_eq_pow`.
- `measureReal_prod_ge_le`: P(∏ᵢ g(Xᵢ) ≥ e^τ) ≤ ρ^m e^{−τ/2}. The proof is Markov's inequality on √R.
- `measureReal_sum_log_ge_le`: for g > 0, P(Σᵢ log g(Xᵢ) ≥ τ) ≤ ρ^m e^{−τ/2}.
- `measureReal_sum_log_ge_sep_le`: if ρ ≤ exp(−Δ²/8), then P(Σᵢ log g(Xᵢ) ≥ −mΔ²/8) ≤ exp(−mΔ²/16).
- `measureReal_sum_log_ge_log_le`: if ρ ≤ 1 and n > 0, then P(Σᵢ log g(Xᵢ) ≥ C log n) ≤ n^{−C/2}.

## Normal–Laplace specialization

Namespace `LeanWikiLib.Probability.LaplaceGaussianConvolution`. Let φₙ be the N(0, 1/n) density and f_{η,H} = η Kₙ(·,L) + (1−η) Kₙ(·,H), with η ∈ [0,1] and L, H > 0.

- `integral_sqrt_div_gaussian`: for X ∼ N(0, 1/n) and every q, E √(q/φₙ)(X) = `affinity` φₙ q.
- `integrable_sqrt_div_gaussian`: √(q/φₙ) ∈ L¹(N(0, 1/n)) for every positive density q.
- `twoRate_likelihoodRatio_tail` (Lemma 11): under N(0, 1/n)^{⊗m}, P(Σᵢ log(f_{η,H}/φₙ)(Xᵢ) ≥ τ) ≤ ρ^m e^{−τ/2}, with ρ = `affinity` φₙ f_{η,H}.
- `twoRate_likelihoodRatio_sep`: P(Σᵢ log(f_{η,H}/φₙ)(Xᵢ) ≥ −mΔ²/8) ≤ exp(−mΔ²/16). Here Δ is the cosine gap e^{−1/2}(η n/(L²+n) + (1−η) n/(H²+n)) of Lemma 10, and ρ ≤ exp(−Δ²/8) is taken from `twoRate_hellinger_kl`.
- `twoRate_likelihoodRatio_poly`: P(Σᵢ log(f_{η,H}/φₙ)(Xᵢ) ≥ C log n) ≤ n^{−C/2}.

## Lemma 13: uniform cosine gaps

Module `LeanWikiLib.Probability.NormalLaplaceCosineGapBounds`. `cosineGap n L η H` = e^{−1/2}(η n/(L²+n) + (1−η) n/(H²+n)). This is the Δ of `twoRate_hellinger_kl`, by definitional unfolding.

- `cosineGap_ge_of_sq_le` (high-rate region): if L² ≤ n, η ∈ [0,1], K ≥ 1 and H² ≤ nK, then Δ ≥ e^{−1/2}/(2K). The analytical regions are K = p^{1/4} (H ≤ √n p^{1/8}) and K = p^{1/2}(log n)^{−2} (H ≤ √n p^{1/4}/log n).
- `cosineGap_ge_weight` (mixing-weight region): if L² ≤ n and η ∈ [0,1], then Δ ≥ e^{−1/2} η/2 for every H.

The [audit module](../../LeanWikiLib/LeanWikiLib/AxiomAuditNormalLaplaceCosineGapBounds.lean) covers 4 theorems and 1 definition. All depend only on the standard axioms.

## Scope

These statements are for a single parameter point (η,H). The union over the grid of Lemma 9 and the learning rates of Theorems 4–7 are not formalized here.

## Verification

The [audit module](../../LeanWikiLib/LeanWikiLib/AxiomAuditLikelihoodRatioTail.lean) covers 12 theorems.

Local checks used Lean v4.37.0-rc1 and the pinned Mathlib. The module was compiled on its own with `lean`. It compiled with no errors or warnings, and every audited declaration depends only on propext, Classical.choice and Quot.sound.

The pull request's CI runs the full Lake build and the library-wide audit.
