# Localization and Theorem 2 for the two-rate objective

[LeanWiki #5](https://github.com/ljofreflor/lean-wiki/issues/5) · [Analytical Lemma 12 and Theorem 2](https://github.com/ljofreflor/glm-oracle/blob/bc2e9ffd6a78e58fdf1e04b2ebc88d0bf40ed5a6/research/authentic-marginal-map-proof.md) · [Grid selector](NormalLaplaceGrid.md) · [Existence](NormalLaplaceExistence.md) · [Comparison witness](NormalLaplaceWitness.md)

Module `LeanWikiLib.Probability.NormalLaplaceLocalization`.
Namespace `LeanWikiLib.Probability.LaplaceGaussianConvolution`.

## Lemma 12, deterministic form

Fix a finite index set I with |I| = p, a null block N with |N| + s = p, a sample Z and n ≥ 3. Write J for `twoRateObjective` and 𝒦 = `gridBox p L` = [e^{−p}, 1−e^{−p}] × [L, e^p].

- `twoRateLogPrior_lt_of_not_mem_gridBox`: on Θ \ `gridBox a L` with a ≥ 0, log η + log(1−η) − 2 log(1+H) < −a.
- `log_gaussianPDFReal_invSampleSize`: log φₙ(z) = log(2π/n)^{−1/2} − n z²/2.
- `twoRateEnvelope_le_log`: log(2π/n)^{−1/2} ≤ log n for n ≥ 1.
- `sum_log_gaussian_ge`: if Σ_{i∈N} n Zᵢ² ≤ (3/2)|N|, then Σ_{i∈N} log φₙ(Zᵢ) ≥ |N| log(2π/n)^{−1/2} − (3/4)|N|.
- `twoRateObjective_le_witness_sub_two` (Lemma 12) takes three inputs:
  - the comparison lower bound of Theorem 3, Σ_{i∈N} log φₙ(Zᵢ) − (s+3) log n − c ≤ J(1/n, n);
  - the null chi-square bound Σ_{i∈N} n Zᵢ² ≤ (3/2)|N|;
  - 4(2 + c + (2s+3) log n) ≤ p.
  Under these, every q ∈ Θ \ 𝒦 satisfies J(q) ≤ J(1/n, n) − 2.
- `witness_mem_gridBox`: (1/n, n) ∈ `gridBox a L` when n ≥ 3, L ≤ n and log n ≤ a.
- `twoRate_localization` (Theorem 2, deterministic form). Assume the same inputs, L ≤ n and log n ≤ p. Then any point that maximizes J over 𝒦 up to 1 is a 1-approximate maximizer over Θ, and every 1-approximate maximizer over Θ lies in 𝒦.

## Null chi-square

- `chiSquareVar` is Var(ε²) for ε ∼ N(0,1). Only its finiteness is used (`memLp_sq_gaussianReal`, from Mathlib's `memLp_id_gaussianReal'` at exponent 4). The value 2 is never needed.
- `integral_sq_gaussianReal`: E ε² = 1.
- `chiSquare_event_lower`: let (εᵢ) be independent (`iIndepFun`) with εᵢ ∼ N(0,1) for i ∈ N. Then P(Σ_{i∈N} εᵢ² ≤ (3/2)|N|) ≥ 1 − 4 Var(ε²)/|N|. The proof is Chebyshev with `IndepFun.variance_sum`.
- `tendsto_chiSquare_event`: this probability tends to 1 when |N| → ∞.

The analytical text uses the threshold |N| + |N|^{2/3}. The threshold (3/2)|N| is weaker, but it suffices: the deterministic gap becomes p − (3/4)|N| − O(log n) ≥ p/4 − O(log n) instead of p/2 − O(p^{2/3}) − O(log n).

## Theorem 2

`twoRate_theorem2` uses the model Zᵢ = β⁰ᵢ + εᵢ/√n with the following assumptions:

- the εᵢ are independent N(0,1);
- n^α ≤ p ≤ n with α > 0;
- |S| = s;
- b ≤ |β⁰ᵢ| ≤ B on S, and β⁰ᵢ = 0 off S.

It constructs Borel maps selₙ from samples to Θ, and events Gₙ with P(Gₙ) → 1. Eventually Gₙ is measurable, and on Gₙ:

- selₙ(Z) ∈ 𝒦;
- J(q) ≤ J(selₙ(Z)) + 1 for every q ∈ Θ, so selₙ(Z) is a 1-approximate global maximizer;
- every 1-approximate global maximizer lies in 𝒦.

Gₙ is the intersection of the comparison-witness event of `twoRate_comparison_witness` (Theorem 3) and the null chi-square event. The numerical conditions 4(2 + c + (2s+3) log n) ≤ p, log n ≤ p and p ≥ 1 hold eventually by `eventually_add_mul_log_le_rpow`, which uses Mathlib's `isLittleO_log_rpow_atTop`. The selectors are those of `exists_measurable_grid_selector` (Lemma 9).

No hypothesis of the theorem refers to the objective, to the selector or to the localization itself. All hypotheses are model assumptions.

## Not covered

Lemma 11 (single-point likelihood-ratio tail) and the learning rates (Theorems 4–7) are not formalized here.

## Verification

The [audit module](../../LeanWikiLib/LeanWikiLib/AxiomAuditNormalLaplaceLocalization.lean) covers 14 theorems and 1 definition.

Local checks used Lean v4.37.0-rc1 and the pinned Mathlib. The module was compiled on its own with `lean`. It compiled with no errors or warnings, and every audited declaration depends only on propext, Classical.choice and Quot.sound.

The pull request's CI runs the full Lake build and the library-wide audit.
