# Log-spaced grids and a Borel approximate maximizer for the two-rate objective

[LeanWiki #5](https://github.com/ljofreflor/lean-wiki/issues/5) · [Analytical Lemmas 6 and 9](https://github.com/ljofreflor/glm-oracle/blob/bc2e9ffd6a78e58fdf1e04b2ebc88d0bf40ed5a6/research/authentic-marginal-map-proof.md) · [Existence](NormalLaplaceExistence.md) · [Comparison witness](NormalLaplaceWitness.md)

Module `LeanWikiLib.Probability.NormalLaplaceGrid`.
Namespace `LeanWikiLib.Probability.LaplaceGaussianConvolution`.

## Lemma 6: multiplicative comparison

Write f_{η,H}(z) = η Kₙ(z,L) + (1−η) Kₙ(z,H).

- `twoRateMarginal_le_exp_mul_weight`: if η' ≤ η ≤ e^δ η', η ≤ 1, δ ≥ 0 and H ≥ L > 0, then f_{η,H} ≤ e^δ f_{η',H}.
- `twoRateMarginal_le_exp_two_mul`: if additionally η' ≥ 0 and h ≤ H ≤ e^δ h with h ≥ L, then f_{η,H} ≤ e^{2δ} f_{η',h}.

This closes the mixing-weight half of Lemma 6. The kernel half was already `normalLaplaceKernel_le_exp_mul`.

## Lemma 9: deterministic grid

- `twoRateObjective_le_of_near`: under the comparisons of Lemma 6, J(η,H) ≤ J(η',h) + (2|I|+1)δ, for every finite index set I and every sample.
- `gridBox a L` = [e^{−a}, 1−e^{−a}] × [L, e^a]. This is the analytical 𝒦ₙ with a = p. `gridBox_subset` places it inside Θ.
- `logGrid a L δ` is the set of points (e^{−a+kδ}, L e^{lδ}) with k ≤ ⌊a/δ⌋₊ and l ≤ ⌊(a − log L)/δ⌋₊ that lie in the box.
- `logGrid_cover`: every box point (η,H) has a grid point (η',h) with η' ≤ η ≤ e^δ η' and h ≤ H ≤ e^δ h.
- `card_logGrid_le`: the grid has at most (⌊a/δ⌋₊ + 1)(⌊(a − log L)/δ⌋₊ + 1) points.
- `card_logGrid_le_real`: for a ≥ 0 and log L ≤ a, at most (a/δ + 1)((a − log L)/δ + 1).
- `logGrid_approx`: with δ = 1/(4|I|) and I nonempty, J(q) ≤ J(g) + 1 for some grid point g, for every box point q.
- `exists_measurable_argmax`, `exists_measurable_argmax_finset`: on a nonempty finite set, the first maximizer in a fixed enumeration (`Finset.equivFin`) is a measurable function of the data. The proof uses Mathlib's `measurable_find`.
- `measurable_twoRateObjective`: for fixed (η,H) ∈ Θ, Z ↦ J is Borel for the product σ-algebra on ι → ℝ.
- `exists_measurable_grid_selector` assembles Lemma 9. If I is nonempty and the box is nonempty, there is a measurable map `sel` from samples to the grid such that, for every Z:
  - `sel Z` maximizes J over the grid;
  - sup over the box of J ≤ J(sel Z) + 1.

## Correspondence with the analytical text

The proof counts at most 1 + 4p² grid steps in each coordinate. For the rate coordinate the range is [log L, p], of length p − log L, which exceeds p when L < 1. The correct count is 4p(p − log L) + 1, as in `card_logGrid_le_real` with δ = 1/(4p).

The conclusion N ≤ n^8 for large n still holds when p ≤ n and L is fixed. That asymptotic inequality is not formalized here.

## Not covered

Theorem 2 needs, in addition, that with probability tending to one every 1-approximate maximizer over Θ lies in the box. That is Lemma 12 (null chi-square and localization), which is not formalized. The selector is a near-global maximizer over the box, not over Θ, until that localization is proved.

## Verification

The [audit module](../../LeanWikiLib/LeanWikiLib/AxiomAuditNormalLaplaceGrid.lean) covers 13 theorems and 4 definitions.

Local checks used Lean v4.37.0-rc1 and Mathlib `31ce06e`. Each module was compiled on its own with `lean`, because memory was too limited for `lake build`. The module compiled with no errors or warnings, and every audited declaration depends only on propext, Classical.choice and Quot.sound.

The pull request's CI runs the full Lake build and the library-wide audit.
