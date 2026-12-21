/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import GlmOracle.NpmleGaussConvInactive
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveAnchor

/-!
# Anchor split measurable on the selected block

`anchorSplitRead` reads one of two enumerations according to the sign of an
anchor coordinate. Both enumerations emit that anchor, so the branch is a
function of a selected coordinate. The readout is not given `ι`. The selected
values are raw coordinates: they are not conditioned on a slab.

If both enumerations are injective and land on zeros, the pushforward is the
centered product and `convSampleNpmle` converges in probability to the shared
weights. Those weights reproduce the soft-threshold zero pattern at a fixed
pilot. The centered selector runs only after the pushforward is the centered
law. The pilot is not recentered.

`innerOddRead` uses the sign of coordinate `1` to choose `1, 3, 7, …` or
`1, 5, 9, …`. On `evenSpike` both pools are zeros, both signs have positive
probability, slot `1` is not almost surely a fixed index, and the readout is
not an index readout, not a disjoint-head choice, not the `n` smallest
absolute values, and not the spike-dropped block. Every even coefficient
equals `1`.

The constant coefficient `1` makes the anchor nonzero, so one anchor split
does not serve every design with infinitely many nonzeros.
-/

namespace GlmOracle.NpmleGaussConvInactiveAnchor

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Optimization.WeightedLassoStability
open GlmOracle.NpmleGaussConvInactive
open MeasureTheory Filter
open scoped BigOperators NNReal

set_option linter.style.haveILetI false

/-- An anchor split whose branches are injective zero enumerations sends
`convSampleNpmle` to the shared weights in probability. -/
theorem anchorSplit_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {anchor : ℕ} (ρLow ρHigh : ℕ → ℕ → ℕ)
    (hLowinj : ∀ n, Function.Injective (ρLow n))
    (hHighinj : ∀ n, Function.Injective (ρHigh n))
    (hLow0 : ∀ n, ρLow n 0 = anchor) (hHigh0 : ∀ n, ρHigh n 0 = anchor)
    (hLowzero : ∀ n i, β (ρLow n i) = 0) (hHighzero : ∀ n i, β (ρHigh n i) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n
          (anchorSplitRead anchor (ρLow n) (ρHigh n) x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_anchorSplit hv hs hpos hw ρLow ρHigh
    hLowinj hHighinj hLow0 hHigh0 hLowzero hHighzero hε

/-- A nonzero anchor keeps every anchor split off the centered law. -/
theorem anchorSplit_not_centered_of_anchor {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {anchor : ℕ} (hβ : β anchor ≠ 0)
    {ρLow ρHigh : ℕ → ℕ} (hLow0 : ρLow 0 = anchor) (hHigh0 : ρHigh 0 = anchor) :
    (designLaw β v s w).map (anchorSplitRead anchor ρLow ρHigh) ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  anchorSplitRead_ne_centered_of_anchor hv hs hpos hw hβ hLow0 hHigh0

/-- No anchor split is eventually centered on every design with infinitely many
nonzeros. -/
theorem not_forall_unbounded_anchorSplit_centered {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (anchor : ℕ) (ρLow ρHigh : ℕ → ℕ → ℕ)
    (hLow0 : ∀ n, ρLow n 0 = anchor) (hHigh0 : ∀ n, ρHigh n 0 = anchor) :
    ¬ (∀ β : ℕ → ℝ, (∀ N, ∃ j, N ≤ j ∧ β j ≠ 0) →
        ∀ᶠ n in atTop, (designLaw β v s w).map
          (anchorSplitRead anchor (ρLow n) (ρHigh n)) =
            iidReal (laplaceGaussMixtureLaw v s w)) :=
  not_forall_unbounded_anchorSplit_eventually_centered hv hs hpos hw anchor ρLow ρHigh hLow0 hHigh0

/-- Agreement on the selected coordinates determines the anchor split. -/
theorem anchorSplit_selectedBlock {anchor : ℕ} {ρLow ρHigh : ℕ → ℕ}
    (hLow0 : ρLow 0 = anchor) (hHigh0 : ρHigh 0 = anchor) {x x' : ℕ → ℝ}
    (hagree : ∀ i, x' (anchorSplitIndex anchor ρLow ρHigh x i) =
      x (anchorSplitIndex anchor ρLow ρHigh x i)) :
    anchorSplitIndex anchor ρLow ρHigh x' = anchorSplitIndex anchor ρLow ρHigh x :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.anchorSplit_selectedBlock
    hLow0 hHigh0 hagree

/-- On `evenSpike`, the inner-odd readout sends `convSampleNpmle` to the shared
weights. Every even coefficient equals `1`. The branch is coordinate `1`. -/
theorem innerOdd_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (innerOddRead x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_innerOdd hv hs hpos hw hε

/-- Both signs of coordinate `1` have positive `evenSpike` mass. -/
theorem innerOdd_branch_pos {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) :
    0 < (designLaw evenSpike v s w) {x | x 1 ≤ 0} ∧
      0 < (designLaw evenSpike v s w) {x | ¬ x 1 ≤ 0} :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.innerOdd_branch_pos hv hs hpos hw

/-- `innerOddRead` is not equal to any index readout. -/
theorem innerOddRead_not_indexRead (ρ : ℕ → ℕ → ℕ) (n : ℕ) :
    innerOddRead ≠ indexRead ρ n :=
  innerOddRead_ne_indexRead ρ n

/-- Slot `1` of the inner-odd index is not almost surely any fixed index. -/
theorem innerOdd_not_ae_fixed {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (ρ : ℕ) :
    ¬ ∀ᵐ x ∂(designLaw evenSpike v s w), innerOddIndex x 1 = ρ :=
  innerOddIndex_not_ae_fixed hv hs hpos hw ρ

/-- The inner-odd choice is not a head-measurable map into a disjoint block. -/
theorem innerOdd_not_headDisjoint (H : Finset ℕ) :
    ¬ ((∀ x y : ℕ → ℝ, (∀ j ∈ H, x j = y j) → ∀ i, innerOddIndex x i = innerOddIndex y i) ∧
        (∀ x i, innerOddIndex x i ∉ H)) :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.innerOdd_not_headDisjoint H

/-- The inner-odd readout is not the block of `n` smallest absolute values. -/
theorem innerOddRead_not_smallAbs (N : ℕ) : innerOddRead ≠ smallAbsRead N :=
  innerOddRead_ne_smallAbsRead N

/-- The inner-odd readout is not the spike-dropped block. -/
theorem innerOddRead_not_spikeDrop (N : ℕ) : innerOddRead ≠ spikeDropRead N :=
  innerOddRead_ne_spikeDropRead N

/-- Weights from an anchor split of zero enumerations reproduce the
soft-threshold pattern at a fixed pilot. `Z` is not recentered, and the
readout is not given `ι`. Selected values are not slab-conditioned. -/
theorem activeZeroPattern_anchorSplit_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {anchor : ℕ} (ρLow ρHigh : ℕ → ℕ → ℕ)
    (hLowinj : ∀ n, Function.Injective (ρLow n))
    (hHighinj : ∀ n, Function.Injective (ρHigh n))
    (hLow0 : ∀ n, ρLow n 0 = anchor) (hHigh0 : ∀ n, ρHigh n 0 = anchor)
    (hLowzero : ∀ n i, β (ρLow n i) = 0) (hHighzero : ∀ n i, β (ρHigh n i) = 0)
    {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw β v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m
              (anchorSplitRead anchor (ρLow m) (ρHigh m) x)) |Z|) Z = 0 ↔
          orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)})
      atTop (nhds 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have : NeZero v := ⟨hv⟩
  set Lip := mixturePenaltyLip s hs |Z|
  have hLip : 0 < Lip := mixturePenaltyLip_pos hs hpos |Z|
  set ε : ℝ := selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z / Lip
  have hε : 0 < ε := div_pos hmargin hLip
  have hsub : ∀ m,
      {x | ¬ (orthogonalMap (n : ℝ)
          (mixturePenalty s (convSampleNpmle (v := v) s m
            (anchorSplitRead anchor (ρLow m) (ρHigh m) x)) |Z|) Z = 0 ↔
        orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)} ⊆
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s m
          (anchorSplitRead anchor (ρLow m) (ρHigh m) x)) w} := by
    intro m x hx
    have hw' : isProbWeight s (convSampleNpmle (v := v) s m
        (anchorSplitRead anchor (ρLow m) (ρHigh m) x)) :=
      (convSampleNpmle_isSampleMax (v := v) hs hpos m
        (anchorSplitRead anchor (ρLow m) (ρHigh m) x)).1
    by_contra hnear
    have hl1 : l1On s (convSampleNpmle (v := v) s m
        (anchorSplitRead anchor (ρLow m) (ρHigh m) x)) w < ε :=
      not_le.mp hnear
    have hgap : Lip * l1On s w (convSampleNpmle (v := v) s m
          (anchorSplitRead anchor (ρLow m) (ρHigh m) x)) <
        selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
      calc
        Lip * l1On s w (convSampleNpmle (v := v) s m
              (anchorSplitRead anchor (ρLow m) (ρHigh m) x)) =
            Lip * l1On s (convSampleNpmle (v := v) s m
              (anchorSplitRead anchor (ρLow m) (ρHigh m) x)) w := by
          rw [l1On_comm]
        _ < Lip * ε := mul_lt_mul_of_pos_left hl1 hLip
        _ = selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
          rw [mul_div_cancel₀ _ hLip.ne']
    have hagree := orthogonalMap_zero_iff_of_mixtureL1 hs hpos hw hw' hn Z hgap
    exact hx hagree
  have htend := tendsto_measureReal_convSampleNpmle_of_anchorSplit hv hs hpos hw ρLow ρHigh
    hLowinj hHighinj hLow0 hHigh0 hLowzero hHighzero hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => ?_) htend
  exact measureReal_mono (hsub m) (measure_ne_top _ _)

/-- The inner-odd readout of `evenSpike` reproduces the soft-threshold pattern.
Infinitely many coefficients equal `1`. The branch is a selected coordinate.
The pilot is a fixed real. -/
theorem activeZeroPattern_innerOdd_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw evenSpike v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m (innerOddRead x)) |Z|) Z = 0 ↔
          orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)})
      atTop (nhds 0) := by
  simpa [innerOddRead] using
    activeZeroPattern_anchorSplit_close_in_probability (β := evenSpike) hv hs hpos hw
      (anchor := 1) (fun _ => innerOddLow) (fun _ => innerOddHigh)
      (fun _ => innerOddLow_injective) (fun _ => innerOddHigh_injective)
      (fun _ => innerOddLow_zero) (fun _ => innerOddHigh_zero)
      (fun _ i => evenSpike_innerOddLow_zero i)
      (fun _ i => evenSpike_innerOddHigh_zero i) hn Z hmargin

end GlmOracle.NpmleGaussConvInactiveAnchor
