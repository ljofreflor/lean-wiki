/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import GlmOracle.NpmleGaussConvInactive
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveHeadVanishing

/-!
# Head-measurable index choice with a vanishing miss

If a head-measurable choice in a disjoint block lands on nonzero coefficients
only on an event of probability tending to `0`, `convSampleNpmle` still
converges in probability to the shared weights. The proof replaces the readout
on that event by the index map of one good sample, whose pushforward is the
centered product. The centered selector runs only on that repair. The original
readout agrees with the repair off the miss set.

`rareOddRead` uses `|x 0| ≤ n` to choose the odds and otherwise the evens. On
`evenSpike` the odds are zeros and every even coefficient equals `1`. The miss
probability is positive at every `n`, tends to `0`, and the pushforward is not
the centered product. The universal zero hypothesis fails at every `n`.

The constant coefficient `1` has miss probability `1` for every index choice.
The pilot is not recentered. Selected values are not slab-conditioned.
-/

namespace GlmOracle.NpmleGaussConvInactiveHeadVanishing

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Optimization.WeightedLassoStability
open GlmOracle.NpmleGaussConvInactive
open MeasureTheory Filter
open scoped BigOperators NNReal

set_option linter.style.haveILetI false

/-- A head-block readout whose miss probability tends to `0` sends
`convSampleNpmle` to the shared weights in probability. -/
theorem headBlock_npmle_close_in_probability_of_vanishing {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} (H : ℕ → Finset ℕ)
    (idx : ℕ → (ℕ → ℝ) → ℕ → ℕ)
    (hHonly : ∀ n x y, (∀ j ∈ H n, x j = y j) → ∀ i, idx n x i = idx n y i)
    (hblock : ∀ n x i, idx n x i ∉ H n)
    (hinj : ∀ n x, Function.Injective (idx n x))
    (hmeas : ∀ n i, Measurable (fun x => idx n x i))
    (hmiss : Tendsto (fun n => (designLaw β v s w).real (headBlockMiss β (idx n)))
      atTop (nhds 0))
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (headBlockRead (idx n) x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_headBlock_vanishing hv hs hpos hw H idx
    hHonly hblock hinj hmeas hmiss hε

/-- The constant coefficient `1` has miss probability `1` for every index choice. -/
theorem not_forall_unbounded_headBlock_miss_tendsto {v : ℝ≥0} {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (idx : ℕ → (ℕ → ℝ) → ℕ → ℕ) :
    ¬ (∀ β : ℕ → ℝ, (∀ N, ∃ j, N ≤ j ∧ β j ≠ 0) →
        Tendsto (fun n => (designLaw β v s w).real (headBlockMiss β (idx n)))
          atTop (nhds 0)) :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.not_forall_unbounded_headBlock_miss_tendsto
    hs hpos hw idx

/-- On `evenSpike`, the rare-odd readout sends `convSampleNpmle` to the shared
weights. Every even coefficient equals `1`. The index depends on `|x 0|`. -/
theorem rareOdd_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (rareOddRead n x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_rareOdd hv hs hpos hw hε

/-- For `n ≥ 1` both branches of coordinate `0` have positive `evenSpike` mass. -/
theorem rareOdd_branch_pos {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {n : ℕ} (hn : 1 ≤ n) :
    0 < (designLaw evenSpike v s w) {x | |x 0| ≤ (n : ℝ)} ∧
      0 < (designLaw evenSpike v s w) {x | (n : ℝ) < |x 0|} :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.rareOdd_branch_pos hv hs hpos hw hn

/-- `rareOddRead` is not equal to any index readout. -/
theorem rareOddRead_not_indexRead (ρ : ℕ → ℕ → ℕ) (n : ℕ) :
    rareOddRead n ≠ indexRead ρ n :=
  rareOddRead_ne_indexRead ρ n

/-- The rare-odd index is not almost surely any fixed index when `n ≥ 1`. -/
theorem rareOdd_not_ae_fixed {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {n : ℕ} (hn : 1 ≤ n) (ρ : ℕ) :
    ¬ ∀ᵐ x ∂(designLaw evenSpike v s w), rareOddIndex n x 0 = ρ :=
  rareOddIndex_not_ae_fixed hv hs hpos hw hn ρ

/-- The rare-odd indices are not zeros on every sample at any large `n`. -/
theorem not_rareOdd_eventually_all_zero :
    ¬ ∃ J, ∀ n, J ≤ n → ∀ x i, evenSpike (rareOddIndex n x i) = 0 :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.not_rareOdd_eventually_all_zero

/-- The rare-odd pushforward is not the centered product. The miss branch has
positive mass and reads coefficient `1`. -/
theorem rareOdd_not_centered {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (n : ℕ) :
    (designLaw evenSpike v s w).map (rareOddRead n) ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  rareOddRead_ne_centered hv hs hpos hw n

/-- The rare-odd miss probability tends to `0`. -/
theorem tendsto_measureReal_rareOdd_miss {v : ℝ≥0} {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        (headBlockMiss evenSpike (rareOddIndex n))) atTop (nhds 0) :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.tendsto_measureReal_rareOdd_miss
    hs hpos hw

/-- Weights from a vanishing-miss head-block readout reproduce the
soft-threshold pattern at a fixed pilot. `Z` is not recentered. Selected
values are not slab-conditioned. -/
theorem activeZeroPattern_headBlock_vanishing_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} (H : ℕ → Finset ℕ)
    (idx : ℕ → (ℕ → ℝ) → ℕ → ℕ)
    (hHonly : ∀ n x y, (∀ j ∈ H n, x j = y j) → ∀ i, idx n x i = idx n y i)
    (hblock : ∀ n x i, idx n x i ∉ H n)
    (hinj : ∀ n x, Function.Injective (idx n x))
    (hmeas : ∀ n i, Measurable (fun x => idx n x i))
    (hmiss : Tendsto (fun n => (designLaw β v s w).real (headBlockMiss β (idx n)))
      atTop (nhds 0))
    {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw β v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m (headBlockRead (idx m) x)) |Z|) Z = 0 ↔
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
          (mixturePenalty s (convSampleNpmle (v := v) s m (headBlockRead (idx m) x)) |Z|) Z = 0 ↔
        orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)} ⊆
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s m (headBlockRead (idx m) x)) w} := by
    intro m x hx
    have hw' : isProbWeight s (convSampleNpmle (v := v) s m (headBlockRead (idx m) x)) :=
      (convSampleNpmle_isSampleMax (v := v) hs hpos m (headBlockRead (idx m) x)).1
    by_contra hnear
    have hl1 : l1On s (convSampleNpmle (v := v) s m (headBlockRead (idx m) x)) w < ε :=
      not_le.mp hnear
    have hgap : Lip * l1On s w (convSampleNpmle (v := v) s m (headBlockRead (idx m) x)) <
        selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
      calc
        Lip * l1On s w (convSampleNpmle (v := v) s m (headBlockRead (idx m) x)) =
            Lip * l1On s (convSampleNpmle (v := v) s m (headBlockRead (idx m) x)) w := by
          rw [l1On_comm]
        _ < Lip * ε := mul_lt_mul_of_pos_left hl1 hLip
        _ = selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
          rw [mul_div_cancel₀ _ hLip.ne']
    have hagree := orthogonalMap_zero_iff_of_mixtureL1 hs hpos hw hw' hn Z hgap
    exact hx hagree
  have htend := tendsto_measureReal_convSampleNpmle_of_headBlock_vanishing hv hs hpos hw H idx
    hHonly hblock hinj hmeas hmiss hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => ?_) htend
  exact measureReal_mono (hsub m) (measure_ne_top _ _)

/-- The rare-odd readout of `evenSpike` reproduces the soft-threshold pattern.
Infinitely many coefficients equal `1`. The miss event tends to probability `0`. -/
theorem activeZeroPattern_rareOdd_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw evenSpike v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m (rareOddRead m x)) |Z|) Z = 0 ↔
          orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)})
      atTop (nhds 0) := by
  simpa [rareOddRead] using
    activeZeroPattern_headBlock_vanishing_close_in_probability hv hs hpos hw
      (β := evenSpike) (fun _ => rareOddHead) rareOddIndex
      (fun n x y hxy => rareOdd_headOnly n x y hxy)
      (fun n x i => rareOdd_block n x i)
      (fun n x => rareOddIndex_injective n x)
      (fun n i => measurable_rareOddIndex n i)
      (LeanWikiLib.Probability.LaplaceGaussianConvolution.tendsto_measureReal_rareOdd_miss
        hs hpos hw) hn Z hmargin

end GlmOracle.NpmleGaussConvInactiveHeadVanishing
