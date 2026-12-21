/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import GlmOracle.NpmleGaussConvInactive
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveReadout

/-!
# Tail readout and smallest-absolute-value readout

`tailRead` reads coordinates `n, n+1, …`. It is not given `ι`. When only
finitely many coefficients are nonzero, `convSampleNpmle` on that block
converges in probability to the shared weights, and those weights reproduce
the soft-threshold zero pattern at a fixed active pilot. The pilot is not
recentered. A single `n`-independent enumeration does not match the tail.

The `n` smallest absolute values on a window that contains one nonzero
coefficient, and the same block after the absolute-value maximum is removed,
agree with every injective zero enumeration with probability tending to `0`.
`selection_agree_npmle_close_in_probability` does not apply to them.
-/

namespace GlmOracle.NpmleGaussConvInactiveReadout

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Optimization.WeightedLassoStability
open GlmOracle.NpmleGaussConvInactive
open MeasureTheory Filter Finset
open scoped BigOperators NNReal

set_option linter.style.haveILetI false

/-- Past the last nonzero coefficient, the tail is a centered sample and
`convSampleNpmle` converges in probability to the shared weights. -/
theorem tailRead_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} (hfin : ∃ J, ∀ j, J ≤ j → β j = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (tailRead n x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_tailRead hv hs hpos hw hfin hε

/-- The tail agrees with one fixed enumeration with probability tending to `0`. -/
theorem tailRead_fixedEnum_agreement_prob_tendsto_zero {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (β : ℕ → ℝ) (ι : ℕ → ℕ) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | agreesOn n (tailRead n x) (zeroExtract ι x)})
      atTop (nhds 0) :=
  tendsto_measureReal_tailRead_fixedEnum_agrees hv hs hpos hw β ι

/-- Disagreement of the tail with a fixed enumeration does not tend to `0`. -/
theorem tailRead_fixedEnum_disagreement_not_tendsto_zero {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (β : ℕ → ℝ) (ι : ℕ → ℕ) :
    ¬ Tendsto (fun n => (designLaw β v s w).real
        {x | ¬ agreesOn n (tailRead n x) (zeroExtract ι x)})
      atTop (nhds 0) :=
  not_tendsto_measureReal_tailRead_fixedEnum_disagreement hv hs hpos hw β ι

/-- The `n` smallest absolute values agree with every zero enumeration with
probability tending to `0` when the window contains `jStar` and has at least
`n` indices. -/
theorem smallAbsRead_agreement_prob_tendsto_zero {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (N : ℕ → ℕ) (hwin : ∀ n, n ≤ N n + 1) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | agreesOn n (smallAbsRead (N n) x) (zeroExtract ι x)})
      atTop (nhds 0) :=
  tendsto_measureReal_smallAbsRead_agrees hv hs hpos hw hι hzero hj N hwin

/-- That disagreement does not tend to `0`, so selection agreement does not apply. -/
theorem smallAbsRead_disagreement_not_tendsto_zero {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (N : ℕ → ℕ) (hwin : ∀ n, n ≤ N n + 1) :
    ¬ Tendsto (fun n => (designLaw β v s w).real
        {x | ¬ agreesOn n (smallAbsRead (N n) x) (zeroExtract ι x)})
      atTop (nhds 0) :=
  not_tendsto_measureReal_smallAbsRead_disagreement hv hs hpos hw hι hzero hj N hwin

/-- Dropping the absolute-value maximum and keeping the `n` lowest is the same
obstruction when the window has at least `n + 1` indices. -/
theorem spikeDropRead_agreement_prob_tendsto_zero {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (N : ℕ → ℕ) (hdrop : ∀ n, n ≤ N n) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | agreesOn n (spikeDropRead (N n) x) (zeroExtract ι x)})
      atTop (nhds 0) :=
  tendsto_measureReal_spikeDropRead_agrees hv hs hpos hw hι hzero hj N hdrop

/-- Disagreement of the spike-dropped readout does not tend to `0`. -/
theorem spikeDropRead_disagreement_not_tendsto_zero {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ}
    (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (N : ℕ → ℕ) (hdrop : ∀ n, n ≤ N n) :
    ¬ Tendsto (fun n => (designLaw β v s w).real
        {x | ¬ agreesOn n (spikeDropRead (N n) x) (zeroExtract ι x)})
      atTop (nhds 0) :=
  not_tendsto_measureReal_spikeDropRead_disagreement hv hs hpos hw hι hzero hj N hdrop

/-- Weights from the tail reproduce the soft-threshold zero pattern at a fixed
active pilot. `Z` is not recentered, and the readout is not given `ι`. -/
theorem activeZeroPattern_tailRead_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} (hfin : ∃ J, ∀ j, J ≤ j → β j = 0)
    {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw β v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m (tailRead m x)) |Z|) Z = 0 ↔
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
          (mixturePenalty s (convSampleNpmle (v := v) s m (tailRead m x)) |Z|) Z = 0 ↔
        orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)} ⊆
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s m (tailRead m x)) w} := by
    intro m x hx
    have hw' : isProbWeight s (convSampleNpmle (v := v) s m (tailRead m x)) :=
      (convSampleNpmle_isSampleMax (v := v) hs hpos m (tailRead m x)).1
    by_contra hnear
    have hl1 : l1On s (convSampleNpmle (v := v) s m (tailRead m x)) w < ε :=
      not_le.mp hnear
    have hgap : Lip * l1On s w (convSampleNpmle (v := v) s m (tailRead m x)) <
        selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
      calc
        Lip * l1On s w (convSampleNpmle (v := v) s m (tailRead m x)) =
            Lip * l1On s (convSampleNpmle (v := v) s m (tailRead m x)) w := by
          rw [l1On_comm]
        _ < Lip * ε := mul_lt_mul_of_pos_left hl1 hLip
        _ = selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
          rw [mul_div_cancel₀ _ hLip.ne']
    have hagree := orthogonalMap_zero_iff_of_mixtureL1 hs hpos hw hw' hn Z hgap
    exact hx hagree
  have htend := tendsto_measureReal_convSampleNpmle_of_tailRead hv hs hpos hw hfin hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => ?_) htend
  exact measureReal_mono (hsub m) (measure_ne_top _ _)

end GlmOracle.NpmleGaussConvInactiveReadout
