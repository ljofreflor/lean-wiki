# Affine invariance of the two-rate marginal objective

[Kernel and witness](https://github.com/ljofreflor/lean-wiki/pull/41) · [Affine predictors](affine-equivariant-em-lasso.md) · [Issue #5](https://github.com/ljofreflor/lean-wiki/issues/5)

## From raw columns to the objective

For n > 0, transform each predictor by X′ᵢⱼ = dⱼ Xᵢⱼ + bⱼ with dⱼ ≠ 0. Keep the response, intrinsic slab rate L and hyperparameter domain fixed. Write U for the design centered and divided by each column's population standard deviation. Then

- U′ᵢⱼ = (dⱼ/|dⱼ|) Uᵢⱼ. The existing centered orthogonality condition on U is preserved.
- ζ = Uᵀ y / n transforms with the same signs. Its coordinate magnitudes are unchanged.
- Reflection in the convolution integral gives Kₙ(−z,λ) = Kₙ(z,λ) by symmetry of the two centered factors and invariance of Lebesgue measure.
- The criterion sums log[η Kₙ(ζⱼ,L) + (1−η) Kₙ(ζⱼ,H)] and adds log η + log(1−η) − 2 log(1+H). Its value is unchanged for every (η,H).

## Declarations

[NormalLaplaceSymmetry.lean](https://github.com/ljofreflor/lean-wiki/blob/acc88189bc6a5dfb33c6decf23a6868253f0fac8/LeanWikiLib/LeanWikiLib/Probability/NormalLaplaceSymmetry.lean) in `LeanWikiLib.Probability.LaplaceGaussianConvolution` proves `laplaceGaussConv_neg`, `normalLaplaceKernel_neg`, `twoRateMarginal_neg` and `twoRateObjective_congr_abs`.

[AffineMarginalObjective.lean](https://github.com/ljofreflor/lean-wiki/blob/4c0861961de9de4d92cabe7df997ff0f213947e9/LeanWikiLib/LeanWikiLib/Statistics/AffineMarginalObjective.lean) in `LeanWikiLib.Statistics.AffineMarginalObjective` proves `standardized_affDesign`, `zeta_standardized_affDesign`, `abs_zeta_standardized_affDesign`, `standardized_isStdOrth_affDesign` and `marginalCriterion_affDesign`. Its corollaries `marginal_argmax_affDesign`, `marginal_approx_argmax_affDesign` and `marginal_rule_affDesign` handle exact optimizer sets, additive tolerance sets (including tolerance one) and fixed rules depending only on the criterion.

## Scope

The algebraic equality holds even without orthogonality. The orthogonal Gaussian sequence interpretation needs the standardized design condition and the corresponding noise model. A constant column maps to zero by Lean's total division and cannot satisfy the positive Gram diagonal. Remove constant columns before interpreting the model statistically. Arbitrary mixing of columns is outside the claim.

Equality of optimizer sets permits ties and empty sets. A fixed objective-only rule returns the same pair in both designs. Existence of a measurable approximate maximizer, learning rates and the oracle transfer require separate proofs.

[Audit](../../LeanWikiLib/AxiomAuditAffineMarginalObjective.lean) covers all 14 declarations. Targeted Lake build and local transitive audit passed using only propext, Classical.choice and Quot.sound. See the pull request for full-library CI.
