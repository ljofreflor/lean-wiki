# Existence of maximizers for the two-rate normal–Laplace marginal objective

[LeanWiki #5](https://github.com/ljofreflor/lean-wiki/issues/5) · [Analytical Theorem 1](https://github.com/ljofreflor/glm-oracle/blob/bc2e9ffd6a78e58fdf1e04b2ebc88d0bf40ed5a6/research/authentic-marginal-map-proof.md) · [Comparison witness](NormalLaplaceWitness.md) · [Kernel integrals](NormalLaplaceIntegral.md)

Module `LeanWikiLib.Probability.NormalLaplaceExistence`.
Namespace `LeanWikiLib.Probability.LaplaceGaussianConvolution`.

## Statement

Fix n > 0, a slab rate L > 0, a finite index set I (possibly empty) and any observations Z : I → ℝ. On Θ = (0,1) × [L,∞) (`twoRateParams L`) consider

> J(η,H) = ∑ᵢ log[η Kₙ(Zᵢ,L) + (1−η) Kₙ(Zᵢ,H)] + log η + log(1−η) − 2 log(1+H),

the existing `twoRateObjective`, where Kₙ is the normal–Laplace kernel with observational variance 1/n.

`twoRateObjective_existence` proves three facts.

1. **Continuity.** J is continuous on Θ (`continuousOn_twoRateObjective`).
2. **Boundary divergence.** For every M there are ε > 0 and R such that J(η,H) ≤ M on Θ whenever η ≤ ε, 1 − ε ≤ η or H ≥ R (`twoRateObjective_boundary`). This is J → −∞ at the boundary of Θ in [0,1] × [L,∞], with the thresholds stated explicitly.
3. **Existence.** Some q ∈ Θ satisfies J(q') ≤ J(q) for every q' ∈ Θ (`exists_isMaxOn_twoRateObjective`).

No probabilistic or sample assumption is used. The analytical document states the result for integers n ≥ 3. The formal version holds for every real n > 0.

## Proof and reuse

- `twoRateMarginal_pos` and `twoRateMarginal_le_invSqrt` give 0 < f_{η,H}(z) ≤ (2π/n)^{−1/2}, from `normalLaplaceKernel_pos` and `normalLaplaceKernel_le_invSqrt`.
- `twoRateObjective_le_envelope` sums the logarithm of this envelope: J ≤ |I| log (2π/n)^{−1/2} + log η + log(1−η) − 2 log(1+H). The constant is `twoRateEnvelope n`.
- Continuity composes `continuousOn_normalLaplaceKernel` (joint continuity in rate and observation) with `ContinuousOn.log` and `continuousOn_finsetSum`.
- Existence restricts J to the compact rectangle [δ, 1−δ] × [L, T], with δ = min(ε, 1/4) and T = max(R, L), chosen for M = J(1/2, L) − 1. `IsCompact.exists_isMaxOn` gives a maximizer there. Outside the rectangle the boundary bound gives J ≤ J(1/2, L) − 1, below the maximum.

The theorem gives existence only. It does not give uniqueness, a measurable selector (Lemma 9 and Theorem 2), localization or learning rates.

## Verification

The [audit module](../../LeanWikiLib/LeanWikiLib/AxiomAuditNormalLaplaceExistence.lean) covers seven theorems and two definitions.

Local checks used Lean v4.37.0-rc1 and Mathlib `31ce06e`. The module and its audit compiled with no errors or warnings. Every declaration depends only on propext, Classical.choice and Quot.sound.

The local machine had too little memory for `lake build`. Instead, each module was compiled on its own with `lean`, on top of the existing `.olean` files for the same commit. The pull request's CI is the authoritative check: it runs the full Lake build and the library-wide axiom audit.
