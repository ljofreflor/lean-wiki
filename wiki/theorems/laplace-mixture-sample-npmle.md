# Theorem: Finite-net sample NPMLE consistency

**Stable ID:** `thm:laplace-mixture-sample-npmle`  
**Lean:** `LeanWikiLib.Probability.LaplaceMixtureIdentifiability.tendsto_measureReal_exists_farSampleMax`  
**Project alias:** `GlmOracle.NpmleSampleConsistency.sampleMax_close_in_probability`

## Statement

Let `s` be a nonempty finite set of positive rates and let `Q` be a probability measure on `ℝ` with `∫ |y| dQ < ∞`. On the canonical i.i.d. sequence with marginal `Q`, write `ℓ_n(w)` for the average log-likelihood of the finite Laplace mixture with weights `w`, and write `L(w)` for its population integral.

The probability simplex admits a finite `ℓ¹` net of mesh `2 (card s − 1) / N` (`exists_simplexNet_l1`). The empirical log-likelihood at each fixed weight, and the truncated envelope of order `λ_max |y|`, obey the strong law (`ae_tendsto_empiricalLog`, `ae_tendsto_empiricalTrunc`).

If `w*` maximizes `L` and is the only maximizer up to `ℓ¹` distance, then for every `ε > 0` the outer measure of the samples that admit a maximizer at `ℓ¹` distance at least `ε` from `w*` tends to `0`.

## Well-specified uniqueness

Let `Q` be the law of a probability weight `w*` on the same grid (`laplaceMixtureLaw`). Each positive-rate Laplace kernel integrates to `1` (`integral_laplaceRateKernel_eq_one`), and so does the mixture (`integral_finiteLaplaceMixtureDensity_eq_one`). Gibbs' inequality `log t ≤ t − 1` yields `popLogLik_le_of_wellSpecified`. Equal population log-likelihoods force the densities to agree, hence `l1On_eq_zero_of_popLogLik_eq`. The two directions are `popLogLik_eq_iff_l1On_eq_zero`.

`tendsto_measureReal_exists_farSampleMax_of_wellSpecified` is the sample theorem with that uniqueness supplied. Project aliases: `GlmOracle.NpmlePopulationUnique.populationLogLik_le`, `populationMaximizer_l1_unique`, `popLogLik_eq_iff`, `sampleMax_close_in_probability_of_wellSpecified`.

## Measurable selector

`sampleNpmle` is an exact maximizer of the empirical unconvolved log-likelihood. It is measurable, and the event that it is at least `ε` away from a unique population maximizer is measurable. `tendsto_measureReal_sampleNpmle_far` sends that probability to `0`. `tendsto_measureReal_sampleNpmle_far_of_wellSpecified` discharges uniqueness when the marginal is the finite mixture. The set of all far maximizers remains an outer measure.

## Gaussian convolution

The same uniqueness fails when the marginal is the Gaussian convolution of the mixture. For the equal mixture on `{1, 3}` convolved with `N(0, 100)`, `popLogLik_lt_slow_of_gaussConv` says the pure rate-`1` weight has strictly larger unconvolved population log-likelihood than the true weight. `not_popLogLik_unique_maximizer_of_gaussConv` records the positive `ℓ¹` distance. Project aliases: `GlmOracle.NpmleGaussConvMisspec.slowRate_beats_trueWeight_under_gaussConv`, `not_unique_popLogLik_maximizer_under_gaussConv`. This does not use `exp((λ_max − λ_min)|x|)`.

## Convolved criterion

The population integral of `log (finiteLaplaceGaussMixture v s w)` under `laplaceGaussMixtureLaw v s w*` obeys Gibbs' inequality. `convPopLogLik_le_of_wellSpecified` is the upper bound. `l1On_eq_zero_of_convPopLogLik_eq` says equal integrals force `ℓ¹` distance `0`, and `convPopLogLik_eq_iff_l1On_eq_zero` is the equivalence. The law is Lebesgue measure with that convolved density (`laplaceGaussMixtureLaw_eq_withDensity`).

`convSampleNpmle` selects one maximizer of the empirical average of the same logarithm, by the quadratic-penalty double limit used for `sampleNpmle`. `convSampleNpmle_isSampleMax` is exact. `measurable_convSampleNpmle` and `measurableSet_convSampleNpmle_far` make the selected far event measurable. `tendsto_measureReal_convSampleNpmle_of_pilot` sends its probability to `0` under the pilot kernel. `tendsto_measureReal_exists_farConvMax_of_pilot` is the corresponding outer measure of every far maximizer. Project aliases live in `GlmOracle.NpmleGaussConvGibbs`.

## Shifted coefficient

The centered convolution is the pilot law only at coefficient `0`. Its barycenter is `0` (`integral_id_laplaceGaussMixtureLaw`). The law at coefficient `μ` is the translate by `μ` (`shiftedLaplaceGaussMixtureLaw`). The barycenter of the translate is `μ` (`integral_id_shiftedLaplaceGaussMixtureLaw`), so the two laws agree if and only if `μ = 0` (`shiftedLaplaceGaussMixtureLaw_eq_center_iff`). The translate is Lebesgue measure with density `finiteLaplaceGaussMixture (· − μ)` (`shiftedLaplaceGaussMixtureLaw_eq_withDensity`). Equal shifted laws have the same coefficient and the same weights (`shiftedLaplaceGaussMixtureLaw_injective`).

The integral of `log (finiteLaplaceGaussMixture (· − μ))` against the shifted law equals the centered population log-likelihood (`shiftedConvPopLogLik_eq`). Gibbs' inequality and `ℓ¹` uniqueness transfer (`shiftedConvPopLogLik_eq_iff_l1On_eq_zero`). Subtracting the true coefficient from each observation makes `convSampleNpmle` a maximizer of the shifted empirical criterion (`convSampleNpmle_isShiftedSampleMax`), and `tendsto_measureReal_convSampleNpmle_of_shift` sends the probability of an `ℓ¹` error of at least `ε` to `0`. The outer measure of every far maximizer is not transferred. Project aliases live in `GlmOracle.NpmleGaussConvShift`.

## Foreign pilot

One observation at coefficient `μ` is `shiftedLaplaceGaussMixtureLaw μ`. The Laplace kernel has characteristic integral `λ²/(λ²+t²)` (`integral_laplaceRateKernel_char`), and the centered convolution's characteristic function does not vanish (`charFun_laplaceGaussMixtureLaw_ne_zero`). Subtracting a constant `c` restores the centered law if and only if `c = μ` (`map_sub_const_eq_centered_iff`). An independent pilot does so if and only if its law is the Dirac mass at `μ` (`map_sub_indepPilot_eq_centered_iff`). A pilot converging in probability to `c` sends the residual in distribution to the observation minus `c` (`tendstoInDistribution_sub_pilot`), whose law is the convolution shifted by `μ − c` (`map_obs_sub_const`). If `c ≠ μ`, that residual does not converge in distribution to a centered random variable (`not_tendstoInDistribution_sub_pilot_centered`), and the i.i.d. product of the wrong shift is not the centered sampling measure (`iidReal_foreignPilot_limit_ne_centered`). This does not call `tendsto_measureReal_convSampleNpmle_of_pilot` at a nonzero coefficient, and it does not compare population maximizers under the wrong shift. Project aliases live in `GlmOracle.NpmleGaussConvForeign`.

## Zero coordinates

The orthogonal design is the product of `shiftedLaplaceGaussMixtureLaw (β j)`. The marginal at `j` equals `laplaceGaussMixtureLaw` if and only if `β j = 0` (`design_marginal_eq_centered_iff`). If `ι` is injective and `β ∘ ι = 0`, `designLaw_map_zeroExtract` says the pushforward by `zeroExtract ι` is `iidReal` of the centered convolution. `tendsto_measureReal_convSampleNpmle_of_zeroCoords` sends `convSampleNpmle` on that sample to the shared weights in probability. One nonzero hit blocks the identification (`zeroExtract_ne_centered_of_hit`).

`thresholdCond t Q` is the law of one centered observation conditioned on `{|y| ≤ t}`. It is not `Q` (`thresholdCond_ne_centered`), and the i.i.d. product of the conditional law is not the centered sample (`iidReal_thresholdCond_ne_centered`). The probability that the first `m` extracted zeros all lie in a fixed slab tends to `0` (`tendsto_measureReal_zeroCoords_in_slab`). A map that agrees with `zeroExtract` on the first `n` coordinates except on an event of probability tending to `0` inherits consistency (`tendsto_measureReal_convSampleNpmle_of_selectionAgree`).

A common threshold does not supply that agreement. For every `T` of the sample, the probability that `{|y| ≤ T x}` contains the first `n` zero coordinates and excludes one nonzero coefficient tends to `0` (`tendsto_measureReal_thresholdSep`). The comparison event itself tends to `0` (`tendsto_measureReal_zeroMax_lt_active`). The increasing slab enumeration agrees with `zeroExtract` with probability tending to `0` (`tendsto_measureReal_slabSel_agrees`), and the disagreement does not tend to `0` (`not_tendsto_measureReal_slabSel_disagreement`). The obstruction is unconditional: the coordinate values are not conditioned on the slab. The centered selector is not applied at a nonzero coefficient. Project aliases live in `GlmOracle.NpmleGaussConvInactive`.

Growing-window rules on the fast grid `{1, nScale*fastLevel A n + 1}` fail the same way (`LaplaceGaussMixtureInactive`): the smallest-index maximizer (`tendsto_measureReal_growingMinFastPenalty_sep`) and the lower-median rule, which gives rate `1` to every window index at most `windowAbsMedian` (`tendsto_measureReal_growingMedFastPenalty_sep`). The upper-median rule gives rate `1` to every window index strictly above the median (`growingMedLarge`, `growingMedUpperPenalty`, module `LaplaceGaussMixtureInactiveUpper`). On a constant sample no index is selected (`growingMedLarge_const`), and a zero at most a selected spike is not selected (`growingMedLarge_misses_dominated`). If `jStar` is kept above the median, any covered window zero strictly above `|x jStar|` is also above the median, receives rate `1`, and cannot be excluded (`growingMedUpper_zero_le_active`). Separation therefore lies in `{every covered zero ≤ |x jStar|} ∪ {|x jStar| > fastLevel}` and tends to `0` (`tendsto_measureReal_growingMedUpperPenalty_sep`). The argument uses only that the selected set is upward closed in absolute value within the window.

## Status

**Proved in Lean.** Axiom audit: `propext`, `Classical.choice`, `Quot.sound` only.

Uniqueness of `w*` is a hypothesis when `Q` is an arbitrary probability measure with an integrable absolute moment. It is a theorem when `Q` is the finite mixture. It is false for the true weights of the Gaussian-convolution example above, so `sampleNpmle` does not recover that pilot. `convSampleNpmle` does: it maximizes the convolved criterion, whose population maximizer is the true weight. At a nonzero coefficient the same selector applies after centering by that coefficient. The centering location is the true coefficient. A sample-mean plug-in, a pooled sample of distinct coefficients, and a pilot converging to a constant other than the coefficient are not this theorem. An injective enumeration of true zero coefficients is: its pushforward is the centered sample, and `convSampleNpmle` recovers the shared weights. Conditioning those coordinates on a slab is not that sample. A common threshold does not agree with the enumeration off a vanishing event (`tendsto_measureReal_thresholdSep`, `not_tendsto_measureReal_slabSel_disagreement`). Above a single component rate, the Gaussian convolution of a Laplace density tends to `+∞` after scaling (`tendsto_scaled_conv_above`). Above the slowest rate, a nonnegative mixture with positive mass there does the same (`tendsto_scaled_gaussMixture_above`).

## Links

- [index](../index.md)
