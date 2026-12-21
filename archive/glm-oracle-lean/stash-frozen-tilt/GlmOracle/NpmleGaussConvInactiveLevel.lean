/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import GlmOracle.NpmleGaussConvInactive
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveLevel

/-!
# Countable level cut measurable on the selected tuple

`levelRead` follows one enumeration from a fixed countable family according to
a measurable `ℕ`-valued functional of the selected tuple. The functional is the
same on every enumeration, so agreement on the selected coordinates determines
the indices. The readout is not given `ι`. Selected values are raw coordinates.

If every enumeration is injective and lands on the coefficient `c`, the
pushforward is i.i.d. of the shift by `c`. When `c = 0`, that law is the
centered product and `convSampleNpmle` converges in probability to the shared
weights. The centered selector runs only after that pushforward.

`floorSlotRead` chooses slot `0` among `3, 5, 7, …` by the floor of the
absolute value of coordinate `1`. On `evenSpike` every selected coefficient is
`0`. The index is not a three-level cut, not a sign split, not an anchor
split, not an index readout, not a disjoint-head choice, not the `n` smallest
absolute values, and not the spike-dropped block. Every even coefficient
equals `1`.

The constant coefficient `1` shifts every coordinate. The countable family is
fixed in advance. An index that is not a level cut of one invariant functional
of a fixed countable family is not this theorem.
-/

namespace GlmOracle.NpmleGaussConvInactiveLevel

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Optimization.WeightedLassoStability
open GlmOracle.NpmleGaussConvInactive
open MeasureTheory Filter Classical
open scoped BigOperators NNReal

set_option linter.style.haveILetI false

/-- A countable level cut of injective zero enumerations sends `convSampleNpmle`
to the shared weights in probability. -/
theorem level_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} (phi : (ℕ → ℝ) → ℕ) (hphi : Measurable phi)
    (ρ : ℕ → ℕ → ℕ → ℕ) (hinv : ∀ n, LevelInvariant phi (ρ n))
    (hinj : ∀ n k, Function.Injective (ρ n k))
    (hz : ∀ n k i, β (ρ n k i) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (levelRead phi (ρ n) x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_level (beta := β) hv hs hpos hw phi hphi ρ hinv hinj hz hε

/-- A common nonzero coefficient keeps the level readout off the centered law. -/
theorem level_not_centered_of_shift {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {c : ℝ} {phi : (ℕ → ℝ) → ℕ}
    (hphi : Measurable phi) {ρ : ℕ → ℕ → ℕ} (hinv : LevelInvariant phi ρ)
    (hinj : ∀ k, Function.Injective (ρ k)) (hc : c ≠ 0)
    (hβ : ∀ k i, β (ρ k i) = c) :
    (designLaw β v s w).map (levelRead phi ρ) ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  levelRead_ne_centered_of_shift (beta := β) hv hs hpos hw hphi hinv hinj hc hβ

/-- No countable level cut is eventually centered on every design with infinitely
many nonzeros. -/
theorem not_forall_unbounded_level_centered {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (phi : (ℕ → ℝ) → ℕ) (hphi : Measurable phi)
    (ρ : ℕ → ℕ → ℕ → ℕ) (hinv : ∀ n, LevelInvariant phi (ρ n))
    (hinj : ∀ n k, Function.Injective (ρ n k)) :
    ¬ (∀ β : ℕ → ℝ, (∀ N, ∃ j, N ≤ j ∧ β j ≠ 0) →
        ∀ᶠ n in atTop, (designLaw β v s w).map (levelRead phi (ρ n)) =
          iidReal (laplaceGaussMixtureLaw v s w)) :=
  not_forall_unbounded_level_eventually_centered hv hs hpos hw phi hphi ρ hinv hinj

/-- Agreement on the selected coordinates determines the level index. -/
theorem level_selectedBlock {phi : (ℕ → ℝ) → ℕ} {ρ : ℕ → ℕ → ℕ}
    (hinv : LevelInvariant phi ρ) {x x' : ℕ → ℝ}
    (hagree : ∀ i, x' (levelIndex phi ρ x i) = x (levelIndex phi ρ x i)) :
    levelIndex phi ρ x' = levelIndex phi ρ x :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.level_selectedBlock hinv hagree

/-- On `evenSpike`, the floor readout sends `convSampleNpmle` to the shared
weights. Every even coefficient equals `1`. Slot `0` is unbounded. -/
theorem floorSlot_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (floorSlotRead x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_floorSlot hv hs hpos hw hε

/-- Each value `3, 5, 7, …` of slot `0` has positive `evenSpike` mass. -/
theorem floorSlot_level_pos {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (k : ℕ) :
    0 < (designLaw evenSpike v s w) {x | floorSlotIndex x 0 = 2 * (k + 1) + 1} :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.floorSlot_level_pos hv hs hpos hw k

/-- Slot `0` is arbitrarily large. -/
theorem floorSlot_unbounded (N : ℕ) : ∃ x : ℕ → ℝ, N ≤ floorSlotIndex x 0 :=
  floorSlotIndex_unbounded N

/-- Slot `0` of the floor index is not almost surely any fixed index. -/
theorem floorSlot_not_ae_fixed {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (ρ : ℕ) :
    ¬ ∀ᵐ x ∂(designLaw evenSpike v s w), floorSlotIndex x 0 = ρ :=
  floorSlotIndex_not_ae_fixed hv hs hpos hw ρ

/-- The floor index is not a three-level cut. -/
theorem floorSlot_not_tuplePiece (phi : (ℕ → ℝ) → ℝ) (ρ0 ρ1 ρ2 : ℕ → ℕ) :
    floorSlotIndex ≠ tuplePieceIndex phi ρ0 ρ1 ρ2 :=
  floorSlotIndex_not_tuplePiece phi ρ0 ρ1 ρ2

/-- The floor index is not a sign split between two fixed enumerations. -/
theorem floorSlot_not_signSplit (decide : (ℕ → ℝ) → Prop) (ρA ρB : ℕ → ℕ) :
    floorSlotIndex ≠ (fun x i => if decide x then ρA i else ρB i) :=
  floorSlotIndex_not_signSplit decide ρA ρB

/-- The floor readout is not an anchor split. -/
theorem floorSlotRead_not_anchorSplit (anchor : ℕ) (ρLow ρHigh : ℕ → ℕ)
    (hLow0 : ρLow 0 = anchor) (hHigh0 : ρHigh 0 = anchor) :
    floorSlotRead ≠ anchorSplitRead anchor ρLow ρHigh :=
  floorSlotRead_ne_anchorSplit anchor ρLow ρHigh hLow0 hHigh0

/-- `floorSlotRead` is not equal to any index readout. -/
theorem floorSlotRead_not_indexRead (ρ : ℕ → ℕ → ℕ) (n : ℕ) :
    floorSlotRead ≠ indexRead ρ n :=
  floorSlotRead_ne_indexRead ρ n

/-- The floor choice is not a head-measurable map into a disjoint block. -/
theorem floorSlot_not_headDisjoint (H : Finset ℕ) :
    ¬ ((∀ x y : ℕ → ℝ, (∀ j ∈ H, x j = y j) → ∀ i, floorSlotIndex x i = floorSlotIndex y i) ∧
        (∀ x i, floorSlotIndex x i ∉ H)) :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.floorSlot_not_headDisjoint H

/-- The floor readout is not the block of `n` smallest absolute values. -/
theorem floorSlotRead_not_smallAbs (N : ℕ) : floorSlotRead ≠ smallAbsRead N :=
  floorSlotRead_ne_smallAbsRead N

/-- The floor readout is not the spike-dropped block. -/
theorem floorSlotRead_not_spikeDrop (N : ℕ) : floorSlotRead ≠ spikeDropRead N :=
  floorSlotRead_ne_spikeDropRead N

/-- Weights from a countable level cut of zero enumerations reproduce the
soft-threshold pattern at a fixed pilot. `Z` is not recentered, and the
readout is not given `ι`. Selected values are not slab-conditioned. -/
theorem activeZeroPattern_level_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} (phi : (ℕ → ℝ) → ℕ) (hphi : Measurable phi)
    (ρ : ℕ → ℕ → ℕ → ℕ) (hinv : ∀ n, LevelInvariant phi (ρ n))
    (hinj : ∀ n k, Function.Injective (ρ n k))
    (hz : ∀ n k i, β (ρ n k i) = 0)
    {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw β v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m (levelRead phi (ρ m) x)) |Z|) Z = 0 ↔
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
          (mixturePenalty s (convSampleNpmle (v := v) s m (levelRead phi (ρ m) x)) |Z|) Z = 0 ↔
        orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)} ⊆
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s m (levelRead phi (ρ m) x)) w} := by
    intro m x hx
    have hw' : isProbWeight s (convSampleNpmle (v := v) s m (levelRead phi (ρ m) x)) :=
      (convSampleNpmle_isSampleMax (v := v) hs hpos m (levelRead phi (ρ m) x)).1
    by_contra hnear
    have hl1 : l1On s (convSampleNpmle (v := v) s m (levelRead phi (ρ m) x)) w < ε :=
      not_le.mp hnear
    have hgap : Lip * l1On s w (convSampleNpmle (v := v) s m (levelRead phi (ρ m) x)) <
        selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
      calc
        Lip * l1On s w (convSampleNpmle (v := v) s m (levelRead phi (ρ m) x)) =
            Lip * l1On s (convSampleNpmle (v := v) s m (levelRead phi (ρ m) x)) w := by
          rw [l1On_comm]
        _ < Lip * ε := mul_lt_mul_of_pos_left hl1 hLip
        _ = selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
          rw [mul_div_cancel₀ _ hLip.ne']
    have hagree := orthogonalMap_zero_iff_of_mixtureL1 hs hpos hw hw' hn Z hgap
    exact hx hagree
  have htend := tendsto_measureReal_convSampleNpmle_of_level (beta := β) hv hs hpos hw
    phi hphi ρ hinv hinj hz hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => ?_) htend
  exact measureReal_mono (hsub m) (measure_ne_top _ _)

/-- The floor readout of `evenSpike` reproduces the soft-threshold pattern.
Infinitely many coefficients equal `1`. Slot `0` takes infinitely many values.
The pilot is a fixed real. -/
theorem activeZeroPattern_floorSlot_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw evenSpike v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m (floorSlotRead x)) |Z|) Z = 0 ↔
          orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)})
      atTop (nhds 0) := by
  simpa [floorSlotRead] using
    activeZeroPattern_level_close_in_probability (β := evenSpike) hv hs hpos hw
      floorAbsFun measurable_floorAbsFun (fun _ => rankEnum)
      (fun _ => floorAbs_levelInvariant)
      (fun _ k => rankEnum_injective k)
      (fun _ k i => evenSpike_rankEnum_zero k i) hn Z hmargin

end GlmOracle.NpmleGaussConvInactiveLevel
