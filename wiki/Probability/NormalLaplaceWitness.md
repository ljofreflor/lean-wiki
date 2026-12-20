# Comparison point for a two-rate normal–Laplace marginal objective

[LeanWiki #5](https://github.com/ljofreflor/lean-wiki/issues/5) · [Analytical Theorem 3](https://github.com/ljofreflor/glm-oracle/blob/27e82e0fdb13806f1e1abf26040635c5f633508a/research/authentic-marginal-map-proof.md) · [Jensen bound](NormalLaplaceJensen.md)

Module `LeanWikiLib.Probability.NormalLaplaceWitness`, proof commit 6aafaa2ee56f242deee53971b4a6df5e4c05dc72.
Namespace `LeanWikiLib.Probability.LaplaceGaussianConvolution`.

## Statement

`twoRate_comparison_witness` uses observations Zᵢ = βᵢ + εᵢ/√n. Let S be a support of fixed size s with b ≤ |βᵢ| ≤ B on S, where b > 0. Assume p ≤ n and L > 0. It suffices for the dimensional and signal conditions to hold eventually. The noise coordinates on S must be measurable and marginally standard normal. Probability spaces, dimensions and supports may vary with n.

The log objective `twoRateObjective` sums log densities of η Kₙ(z,L) + (1−η) Kₙ(z,H) and adds log η + log(1−η) − 2 log(1+H). Here φₙ has variance 1/n. The point (η,H) = (1/n,n) is admissible for n ≥ max(3,L). On the event Wₙ where every active error has magnitude strictly below b/2,

> Jₙ(1/n,n) ≥ ∑ᵢ∉S log φₙ(Zᵢ) − (s+3) log n − C₀.

The proof gives C₀ = 3 + 3 log 2 − s log c, with c = (L/10) exp(−L(B+b/2+1)). This alternative to the analytical floor uses a unit interval and holds from n = 3. Neither constant depends on p or n.

## Proof and reuse

- `invSampleSize_mass_lower` bounds the Gaussian mass of [−1,1] from below by 1/5 via the two-sided Gaussian tail and exp(x) ≥ 1+x. `witnessFloor_le_kernel` combines this with the existing convolution envelope on |z| ≤ B+b/2.
- `witness_null_sum` sums the Jensen log bound over any set of at most n indices. The loss is at most 3. `witness_signal_log` contributes log c − log n per signal. `witness_prior_lower` contributes at least −3 log n − 3 log 2. `witness_objective_lower_bound` assembles these on finite sets.
- `witnessObservation_error_law` derives the residual variance from the standard normal law. `witnessEvent_probability` gives P(Wₙ) ≥ 1 − 2s exp(−nb²/8) by a union bound. `witnessEvent_tendsto` proves convergence to one. On Wₙ, |Zᵢ| ≥ b/2 and Kₙ(Zᵢ,L) ≥ c on S.

Independence and the null-coordinate laws are unnecessary here. Dependence may matter for later likelihood-ratio arguments. The comparison point gives a lower bound for the supremum. It does not select a maximizer or establish support recovery.

## Verification

[Audit module](../../LeanWikiLib/LeanWikiLib/AxiomAuditNormalLaplaceWitness.lean) covers all 14 lemmas/theorems and seven definitions. Local targeted Lake build and transitive axiom audit passed with only propext, Classical.choice and Quot.sound. The PR carries the full library CI status. Further obligations include measurable approximate selection, separation, learning rates and the one-step oracle transfer.
