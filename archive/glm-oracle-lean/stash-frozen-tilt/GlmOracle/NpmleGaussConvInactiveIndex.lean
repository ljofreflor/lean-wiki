/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import GlmOracle.NpmleGaussConvInactive
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveIndex

/-!
# Index readouts when infinitely many coefficients are nonzero

`indexRead` reads `x (ρ n i)`. It is not given `ι`. If those indices are
eventually zeros, `convSampleNpmle` converges in probability to the shared
weights, and the weights reproduce the soft-threshold zero pattern at a fixed
pilot. Other coefficients may be nonzero infinitely often.

`oddRead` is that readout on the odd coordinates. `evenSpike` equals `1` on
every even index and `0` on every odd index. The centered selector is applied
only after the pushforward is the centered law. The pilot is not recentered.

If the nonzero set is unbounded, `tailRead` is not a centered sample at any
`n`. The constant coefficient `1` makes every index readout miss the centered
law, so one index map does not serve every such design.
-/

namespace GlmOracle.NpmleGaussConvInactiveIndex

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Optimization.WeightedLassoStability
open GlmOracle.NpmleGaussConvInactive
open MeasureTheory Filter
open scoped BigOperators NNReal

set_option linter.style.haveILetI false

/-- An index readout whose indices are eventually zeros sends `convSampleNpmle`
to the shared weights in probability. -/
theorem indexRead_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ρ : ℕ → ℕ → ℕ}
    (hρ : ∀ n, Function.Injective (ρ n))
    (hzero : ∃ J, ∀ n, J ≤ n → ∀ i, β (ρ n i) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (indexRead ρ n x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_indexRead hv hs hpos hw hρ hzero hε

/-- Unbounded nonzero support keeps the tail off the centered product at every `n`. -/
theorem tailRead_not_centered_of_unbounded {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} (hunb : ∀ N, ∃ j, N ≤ j ∧ β j ≠ 0) (n : ℕ) :
    (designLaw β v s w).map (tailRead n) ≠ iidReal (laplaceGaussMixtureLaw v s w) :=
  tailRead_ne_centered_of_unbounded hv hs hpos hw hunb n

/-- The constant coefficient `1` makes every index readout miss the centered law. -/
theorem indexRead_not_centered_of_constant {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (ρ : ℕ → ℕ → ℕ) (n : ℕ) :
    (designLaw (fun _ : ℕ => (1 : ℝ)) v s w).map (indexRead ρ n) ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  indexRead_ne_centered_of_constant hv hs hpos hw one_ne_zero (fun _ => rfl) ρ n

/-- No index map is eventually centered on every design with infinitely many nonzeros. -/
theorem not_forall_unbounded_indexRead_centered {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (ρ : ℕ → ℕ → ℕ) :
    ¬ (∀ β : ℕ → ℝ, (∀ N, ∃ j, N ≤ j ∧ β j ≠ 0) →
        ∀ᶠ n in atTop, (designLaw β v s w).map (indexRead ρ n) =
          iidReal (laplaceGaussMixtureLaw v s w)) :=
  not_forall_unbounded_indexRead_eventually_centered hv hs hpos hw ρ

/-- Odd coordinates of `evenSpike` are centered, and `convSampleNpmle` converges.
Every even coefficient equals `1`. -/
theorem oddRead_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (oddRead n x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_oddRead hv hs hpos hw hε

/-- Weights from an eventually zero index readout reproduce the soft-threshold
pattern at a fixed pilot. `Z` is not recentered, and the readout is not given `ι`. -/
theorem activeZeroPattern_indexRead_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ρ : ℕ → ℕ → ℕ}
    (hρ : ∀ n, Function.Injective (ρ n))
    (hzero : ∃ J, ∀ n, J ≤ n → ∀ i, β (ρ n i) = 0)
    {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw β v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m (indexRead ρ m x)) |Z|) Z = 0 ↔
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
          (mixturePenalty s (convSampleNpmle (v := v) s m (indexRead ρ m x)) |Z|) Z = 0 ↔
        orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)} ⊆
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s m (indexRead ρ m x)) w} := by
    intro m x hx
    have hw' : isProbWeight s (convSampleNpmle (v := v) s m (indexRead ρ m x)) :=
      (convSampleNpmle_isSampleMax (v := v) hs hpos m (indexRead ρ m x)).1
    by_contra hnear
    have hl1 : l1On s (convSampleNpmle (v := v) s m (indexRead ρ m x)) w < ε :=
      not_le.mp hnear
    have hgap : Lip * l1On s w (convSampleNpmle (v := v) s m (indexRead ρ m x)) <
        selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
      calc
        Lip * l1On s w (convSampleNpmle (v := v) s m (indexRead ρ m x)) =
            Lip * l1On s (convSampleNpmle (v := v) s m (indexRead ρ m x)) w := by
          rw [l1On_comm]
        _ < Lip * ε := mul_lt_mul_of_pos_left hl1 hLip
        _ = selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
          rw [mul_div_cancel₀ _ hLip.ne']
    have hagree := orthogonalMap_zero_iff_of_mixtureL1 hs hpos hw hw' hn Z hgap
    exact hx hagree
  have htend := tendsto_measureReal_convSampleNpmle_of_indexRead hv hs hpos hw hρ hzero hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => ?_) htend
  exact measureReal_mono (hsub m) (measure_ne_top _ _)

/-- The odd readout of `evenSpike` reproduces the soft-threshold pattern.
Infinitely many coefficients equal `1`. The pilot is a fixed real. -/
theorem activeZeroPattern_oddRead_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw evenSpike v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m (oddRead m x)) |Z|) Z = 0 ↔
          orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)})
      atTop (nhds 0) := by
  simpa [oddRead] using
    activeZeroPattern_indexRead_close_in_probability hv hs hpos hw
      (β := evenSpike) oddIndex_injective
      ⟨0, fun k _ i => evenSpike_oddIndex_zero k i⟩ hn Z hmargin

end GlmOracle.NpmleGaussConvInactiveIndex
