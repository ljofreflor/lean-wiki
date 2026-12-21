/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import GlmOracle.NpmleGaussConvInactive
import LeanWikiLib.Probability.LaplaceGaussMixtureInactivePair

/-!
# Swap-invariant rearrangement of one fixed odd pairing

`oddRuleRead` keeps or swaps each pair `(4t+1, 4t+3)` by a measurable decision
that does not see the order of the two values. Both coordinates of every pair
are selected, so agreement on the selected values determines the indices. The
readout is not given an external index map.

If every odd coefficient equals `c`, the pushforward is i.i.d. of the shift by
`c`. When `c = 0`, that law is the centered product and `convSampleNpmle`
converges in probability to the shared weights. The centered selector runs
only after that pushforward.

`pairSwapRead` swaps a pair when the two values sum to a negative number. Every
function `ℕ → Bool` occurs as the keep/swap pattern, so the index is not a
level cut of one `ℕ`-valued functional of a fixed countable family of
enumerations. The constant coefficient `1` still shifts every coordinate.

Dropping swap-invariance is not harmless. Sorting each pair so that the first
entry is the smaller one does not preserve an i.i.d. pair, and on `evenSpike`
the sorted readout is not the centered product. This does not say that every
measurable readout fails.
-/

namespace GlmOracle.NpmleGaussConvInactivePair

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Optimization.WeightedLassoStability
open GlmOracle.NpmleGaussConvInactive
open MeasureTheory Filter Classical
open scoped BigOperators NNReal

set_option linter.style.haveILetI false

/-- Swap-invariant odd pairs of zeros send `convSampleNpmle` to the shared
weights in probability. -/
theorem oddRule_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} (δ : ℕ → ℕ → ℝ × ℝ → Bool)
    (hδ : ∀ n t, Measurable (δ n t)) (hinv : ∀ n, PairSwapInvariant (δ n))
    (hz : ∀ i, β (oddSlot i) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (oddRuleRead (δ n) x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_oddRule (β := β) hv hs hpos hw δ hδ hinv hz hε

/-- A common nonzero odd coefficient keeps the rearranged readout off the
centered law. -/
theorem oddRule_not_centered_of_shift {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {c : ℝ} {δ : ℕ → ℝ × ℝ → Bool}
    (hδ : ∀ t, Measurable (δ t)) (hinv : PairSwapInvariant δ) (hc : c ≠ 0)
    (hβ : ∀ i, β (oddSlot i) = c) :
    (designLaw β v s w).map (oddRuleRead δ) ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  oddRuleRead_ne_centered_of_shift (β := β) hv hs hpos hw hδ hinv hc hβ

/-- No swap-invariant rule on the fixed odd pairing is eventually centered on
every design with infinitely many nonzeros. -/
theorem not_forall_unbounded_oddRule_centered {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (δ : ℕ → ℕ → ℝ × ℝ → Bool)
    (hδ : ∀ n t, Measurable (δ n t)) (hinv : ∀ n, PairSwapInvariant (δ n)) :
    ¬ (∀ beta : ℕ → ℝ, (∀ N, ∃ j, N ≤ j ∧ beta j ≠ 0) →
        ∀ᶠ n in atTop, (designLaw beta v s w).map (oddRuleRead (δ n)) =
          iidReal (laplaceGaussMixtureLaw v s w)) :=
  not_forall_unbounded_oddRule_eventually_centered hv hs hpos hw δ hδ hinv

/-- Agreement on the selected odds determines the swap and the indices. -/
theorem oddRule_selectedBlock {δ : ℕ → ℝ × ℝ → Bool} {x x' : ℕ → ℝ}
    (hagree : ∀ i, x' (oddRuleIndex δ x i) = x (oddRuleIndex δ x i)) :
    oddRuleIndex δ x' = oddRuleIndex δ x :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.oddRule_selectedBlock hagree

/-- The sign-of-sum index is not a level cut. -/
theorem pairSwap_not_level (phi : (ℕ → ℝ) → ℕ) (ρ : ℕ → ℕ → ℕ) :
    pairSwapIndex ≠ levelIndex phi ρ :=
  pairSwapIndex_not_level phi ρ

/-- On `evenSpike`, the sign-of-sum readout sends `convSampleNpmle` to the
shared weights. Every even coefficient equals `1`. -/
theorem pairSwap_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (pairSwapRead x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_pairSwap hv hs hpos hw hε

/-- Sorting each pair does not preserve an i.i.d. product when two intervals
have positive mass. -/
theorem pairSort_not_prod {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hhi : 0 < μ (Set.Icc (1 : ℝ) 2))
    (hlo : 0 < μ (Set.Icc (0 : ℝ) ((1 : ℝ) / 2))) :
    (μ.prod μ).map (applyRule pairSortRule) ≠ μ.prod μ :=
  not_map_pairSort_prod hhi hlo

/-- On `evenSpike`, sorting the odd pairs is not the centered product. -/
theorem pairSort_not_centered {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) :
    (designLaw evenSpike v s w).map pairSortRead ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  pairSortRead_ne_centered hv hs hpos hw

/-- Weights from a swap-invariant rearrangement of zero odds reproduce the
soft-threshold pattern at a fixed pilot. `Z` is not recentered, and the
readout is not given an external index. Selected values are not slab-conditioned. -/
theorem activeZeroPattern_oddRule_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} (δ : ℕ → ℕ → ℝ × ℝ → Bool)
    (hδ : ∀ n t, Measurable (δ n t)) (hinv : ∀ n, PairSwapInvariant (δ n))
    (hz : ∀ i, β (oddSlot i) = 0)
    {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw β v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m (oddRuleRead (δ m) x)) |Z|) Z = 0 ↔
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
          (mixturePenalty s (convSampleNpmle (v := v) s m (oddRuleRead (δ m) x)) |Z|) Z = 0 ↔
        orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)} ⊆
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s m (oddRuleRead (δ m) x)) w} := by
    intro m x hx
    have hw' : isProbWeight s (convSampleNpmle (v := v) s m (oddRuleRead (δ m) x)) :=
      (convSampleNpmle_isSampleMax (v := v) hs hpos m (oddRuleRead (δ m) x)).1
    by_contra hnear
    have hl1 : l1On s (convSampleNpmle (v := v) s m (oddRuleRead (δ m) x)) w < ε :=
      not_le.mp hnear
    have hgap : Lip * l1On s w (convSampleNpmle (v := v) s m (oddRuleRead (δ m) x)) <
        selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
      calc
        Lip * l1On s w (convSampleNpmle (v := v) s m (oddRuleRead (δ m) x)) =
            Lip * l1On s (convSampleNpmle (v := v) s m (oddRuleRead (δ m) x)) w := by
          rw [l1On_comm]
        _ < Lip * ε := mul_lt_mul_of_pos_left hl1 hLip
        _ = selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
          rw [mul_div_cancel₀ _ hLip.ne']
    have hagree := orthogonalMap_zero_iff_of_mixtureL1 hs hpos hw hw' hn Z hgap
    exact hx hagree
  have htend := tendsto_measureReal_convSampleNpmle_of_oddRule (β := β) hv hs hpos hw
    δ hδ hinv hz hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => ?_) htend
  exact measureReal_mono (hsub m) (measure_ne_top _ _)

/-- The sign-of-sum readout of `evenSpike` reproduces the soft-threshold pattern.
Infinitely many coefficients equal `1`. The index is not a level cut. -/
theorem activeZeroPattern_pairSwap_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw evenSpike v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m (pairSwapRead x)) |Z|) Z = 0 ↔
          orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)})
      atTop (nhds 0) :=
  activeZeroPattern_oddRule_close_in_probability (β := evenSpike) hv hs hpos hw
    (fun _ => pairSwapRule) (fun _ => measurable_pairSwapRule)
    (fun _ => pairSwapRule_invariant) evenSpike_oddSlot_zero hn Z hmargin

end GlmOracle.NpmleGaussConvInactivePair
