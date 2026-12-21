/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveAsym

/-!
# Order-sensitive keep-or-swap does not transfer the centered sample

A swap-invariant rearrangement of the fixed odd pairs `(4t+1, 4t+3)` pushes
`designLaw` onto an i.i.d. sample when every odd coefficient is `0`. Dropping
invariance on a positive-mass set removes that identification.

`ruleAsym δ` is empty for a swap-invariant decision. If it has positive
product mass, `applyRule` misses it, so the pair law changes. On `evenSpike`
the selected indices are still exactly those pairs, in one order or the other,
and every selected coefficient is `0`. The readout is measurable from the
selected values. It is not the centered product, so
`tendsto_measureReal_convSampleNpmle_of_pilot` is not applied.

`thresholdSwapRule` swaps when the first coordinate exceeds `1` and the second
is negative. It is not swap-invariant and it is not the sort that puts the
smaller entry first. A null asymmetric set is not this obstruction. A readout
that is not a keep-or-swap of these pairs is not this theorem. The constant
coefficient `1` is not the reason the centered law fails here: the failure is
already at coefficient `0`.
-/

namespace GlmOracle.NpmleGaussConvInactiveAsym

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory
open scoped NNReal ENNReal

set_option linter.style.haveILetI false

/-- A swap-invariant decision has an empty asymmetric set. -/
theorem ruleAsym_empty_of_invariant {δ : ℕ → ℝ × ℝ → Bool}
    (hinv : PairSwapInvariant δ) (t : ℕ) :
    ruleAsym (δ t) = ∅ :=
  ruleAsym_empty_of_pairSwapInvariant hinv t

/-- Positive asymmetric mass means the keep-or-swap does not preserve the
product. -/
theorem not_map_applyRule_of_asym {μ : Measure ℝ} [IsProbabilityMeasure μ]
    {δ : ℝ × ℝ → Bool} (hδ : Measurable δ)
    (hpos : 0 < (μ.prod μ) (ruleAsym δ)) :
    (μ.prod μ).map (applyRule δ) ≠ μ.prod μ :=
  not_map_applyRule_prod_of_asym hδ hpos

/-- The index at each pair is that pair, possibly swapped. -/
theorem oddRule_rearranges_pair (δ : ℕ → ℝ × ℝ → Bool) (x : ℕ → ℝ) (t : ℕ) :
    (oddRuleIndex δ x (2 * t) = pairMate t ∧
        oddRuleIndex δ x (2 * t + 1) = pairBase t) ∨
      (oddRuleIndex δ x (2 * t) = pairBase t ∧
        oddRuleIndex δ x (2 * t + 1) = pairMate t) :=
  oddRuleIndex_rearranges_pair δ x t

/-- On `evenSpike` the rearranged pairs are zero coefficients. -/
theorem evenSpike_oddRule_zero (δ : ℕ → ℝ × ℝ → Bool) (x : ℕ → ℝ) (t : ℕ) :
    evenSpike (oddRuleIndex δ x (2 * t)) = 0 ∧
      evenSpike (oddRuleIndex δ x (2 * t + 1)) = 0 :=
  evenSpike_oddRule_pair_zero δ x t

/-- Order sensitivity of the first pair keeps the `evenSpike` readout off the
centered product. -/
theorem oddRule_not_centered_of_asym {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {δ : ℕ → ℝ × ℝ → Bool}
    (hδ : ∀ t, Measurable (δ t))
    (hasym : 0 < ((laplaceGaussMixtureLaw v s w).prod (laplaceGaussMixtureLaw v s w))
        (ruleAsym (δ 0))) :
    (designLaw evenSpike v s w).map (oddRuleRead δ) ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  oddRuleRead_ne_centered_of_asym hv hs hpos hw hδ hasym

/-- The threshold sees which coordinate is first. -/
theorem thresholdSwap_not_invariant :
    ¬ ∀ a b, thresholdSwapRule (a, b) = thresholdSwapRule (b, a) :=
  thresholdSwapRule_not_invariant

/-- The threshold is not the full sort. -/
theorem thresholdSwap_ne_pairSort : thresholdSwapRule ≠ pairSortRule :=
  thresholdSwapRule_ne_pairSort

/-- `[3/2, 2] × [-1/2, -1/4]` charges the asymmetric set whenever both
intervals do. -/
theorem thresholdSwap_asym_pos {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hhi : 0 < μ (Set.Icc ((3 : ℝ) / 2) 2))
    (hlo : 0 < μ (Set.Icc (-((1 : ℝ) / 2)) (-((1 : ℝ) / 4)))) :
    0 < (μ.prod μ) (ruleAsym thresholdSwapRule) :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.thresholdSwap_asym_pos hhi hlo

/-- The thresholded comparison does not preserve an i.i.d. product. -/
theorem thresholdSwap_not_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hhi : 0 < μ (Set.Icc ((3 : ℝ) / 2) 2))
    (hlo : 0 < μ (Set.Icc (-((1 : ℝ) / 2)) (-((1 : ℝ) / 4)))) :
    (μ.prod μ).map (applyRule thresholdSwapRule) ≠ μ.prod μ :=
  not_map_thresholdSwap_prod hhi hlo

/-- Agreement on the selected odds determines the threshold. -/
theorem thresholdSwap_selectedBlock {x x' : ℕ → ℝ}
    (hagree : ∀ i, x' (thresholdSwapIndex x i) = x (thresholdSwapIndex x i)) :
    thresholdSwapIndex x' = thresholdSwapIndex x :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.thresholdSwap_selectedBlock hagree

/-- On `evenSpike` the thresholded readout is not the centered product. -/
theorem thresholdSwap_not_centered {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) :
    (designLaw evenSpike v s w).map thresholdSwapRead ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  thresholdSwapRead_ne_centered hv hs hpos hw

end GlmOracle.NpmleGaussConvInactiveAsym
