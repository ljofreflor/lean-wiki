# The normal–Laplace kernel at a signal, for large rates

[LeanWiki #5](https://github.com/ljofreflor/lean-wiki/issues/5) · [Analytical Lemma 8](https://github.com/ljofreflor/glm-oracle/blob/bc2e9ffd6a78e58fdf1e04b2ebc88d0bf40ed5a6/research/authentic-marginal-map-proof.md) · [Jensen bound](NormalLaplaceJensen.md) · [Comparison witness](NormalLaplaceWitness.md)

Module `LeanWikiLib.Probability.NormalLaplaceSignal`.
Namespace `LeanWikiLib.Probability.LaplaceGaussianConvolution`.

## Statements

- `integral_laplaceRateKernel_tail`: for λ > 0 and t ≥ 0, the Laplace density (λ/2)e^{−λ|y|} has mass e^{−λt} on (t,∞) ∪ (−∞,−t]. This generalizes `integral_laplaceRateKernel_abs_gt_one`, which is the case t = 1. The one-sided masses are `integral_laplaceRateKernel_Ioi` and `integral_laplaceRateKernel_Iic_neg`.
- `gaussianPDFReal_le_of_le_abs`: if |x| ≥ b/4 and b ≥ 0, then φ_v(x) ≤ (2πv)^{−1/2} e^{−b²/(32v)}.
- `laplaceGaussConv_le_signal` (Lemma 8): for v ≠ 0, λ > 0, b ≥ 0 and |z| ≥ b/2,
  > K_v(z,λ) ≤ (2πv)^{−1/2} (e^{−b²/(32v)} + e^{−λb/4}).
- `normalLaplaceKernel_le_signal`: the case v = 1/n, giving Kₙ(z,λ) ≤ (2π/n)^{−1/2}(e^{−nb²/32} + e^{−λb/4}).
- `normalLaplaceKernel_signal_eventually` ("in particular" part of Lemma 8): for every M ∈ ℕ and b > 0, for all sufficiently large n ∈ ℕ, Kₙ(z,H) ≤ n^{−M} whenever H ≥ √n and |z| ≥ b/2.

## Proof

The integrand ℓ_λ(y) φ_v(z−y) is bounded pointwise. Off the tail set, |y| ≤ b/4, so |z−y| ≥ b/4 and the Gaussian factor is at most (2πv)^{−1/2} e^{−b²/(32v)}. On the tail set, the Gaussian factor is at most (2πv)^{−1/2}, and the tail mass gives e^{−λb/4}.

For the asymptotic form, write s = √n:
- the prefactor is at most s;
- for s ≥ 8/b, e^{−nb²/32} ≤ e^{−bs/4};
- H ≥ s gives e^{−Hb/4} ≤ e^{−bs/4};
- Mathlib's `tendsto_pow_mul_exp_neg_atTop_nhds_zero` gives s^{2M+1} e^{−bs/4} < 1/2 eventually.

## Scope

The analytical statement fixes b = b₀, the beta-min constant. Here b is any nonnegative real, and M is a natural number. Any real exponent is dominated by the next integer.

## Verification

The [audit module](../../LeanWikiLib/LeanWikiLib/AxiomAuditNormalLaplaceSignal.lean) covers 7 theorems.

Local checks used Lean v4.37.0-rc1 and Mathlib `31ce06e`. Each module was compiled on its own with `lean`, because memory was too limited for `lake build`. The module compiled with no errors or warnings, and every declaration depends only on propext, Classical.choice and Quot.sound.

The pull request's CI runs the full Lake build and the library-wide audit.
