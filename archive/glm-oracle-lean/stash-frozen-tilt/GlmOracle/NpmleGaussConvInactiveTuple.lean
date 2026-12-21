/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import GlmOracle.NpmleGaussConvInactive
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveTuple

/-!
# Three-piece readout measurable on the selected tuple

`tuplePieceRead` cuts one measurable functional of the selected tuple into
three pieces and reads one of three fixed enumerations. The functional is the
same on all three enumerations, so agreement on the selected coordinates
determines the indices. The readout is not given `ι`. Selected values are raw
coordinates: they are not conditioned on a slab.

If every enumeration is injective and lands on the coefficient `c`, the
pushforward is i.i.d. of the shift by `c`. When `c = 0`, that law is the
centered product and `convSampleNpmle` converges in probability to the shared
weights. Those weights reproduce the soft-threshold zero pattern at a fixed
pilot. The centered selector runs only after the pushforward is the centered
law. The pilot is not recentered.

`cycleSumRead` rotates the first three odd coordinates by the sum of those
three selected values. On `evenSpike` every selected coefficient is `0`, all
three pieces have positive mass, and slot `0` takes the values `1`, `3`, and
`5`. The readout is not a sign split of two fixed enumerations, not an anchor
split, not an index readout, not a disjoint-head choice, not the `n` smallest
absolute values, and not the spike-dropped block. Every even coefficient
equals `1`.

The constant coefficient `1` shifts every coordinate, so one three-piece split
does not serve every design with infinitely many nonzeros. The three pools are
fixed in advance. An index map whose image is not a three-level cut of one
invariant real functional is not this theorem.
-/

namespace GlmOracle.NpmleGaussConvInactiveTuple

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Optimization.WeightedLassoStability
open GlmOracle.NpmleGaussConvInactive
open MeasureTheory Filter Classical
open scoped BigOperators NNReal

set_option linter.style.haveILetI false

/-- A three-piece split of injective zero enumerations sends `convSampleNpmle`
to the shared weights in probability. -/
theorem tuplePiece_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} (phi : (ℕ → ℝ) → ℝ) (hphi : Measurable phi)
    (ρ0 ρ1 ρ2 : ℕ → ℕ → ℕ)
    (hinv : ∀ n, TuplePieceInvariant phi (ρ0 n) (ρ1 n) (ρ2 n))
    (h0 : ∀ n, Function.Injective (ρ0 n)) (h1 : ∀ n, Function.Injective (ρ1 n))
    (h2 : ∀ n, Function.Injective (ρ2 n))
    (hz0 : ∀ n i, β (ρ0 n i) = 0) (hz1 : ∀ n i, β (ρ1 n i) = 0)
    (hz2 : ∀ n i, β (ρ2 n i) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n
          (tuplePieceRead phi (ρ0 n) (ρ1 n) (ρ2 n) x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_tuplePiece (beta := β) hv hs hpos hw phi hphi
    ρ0 ρ1 ρ2 hinv h0 h1 h2 hz0 hz1 hz2 hε

/-- A common nonzero coefficient keeps the three-piece readout off the centered law. -/
theorem tuplePiece_not_centered_of_shift {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {c : ℝ} {phi : (ℕ → ℝ) → ℝ}
    (hphi : Measurable phi) {ρ0 ρ1 ρ2 : ℕ → ℕ} (hinv : TuplePieceInvariant phi ρ0 ρ1 ρ2)
    (h0 : Function.Injective ρ0) (h1 : Function.Injective ρ1) (h2 : Function.Injective ρ2)
    (hc : c ≠ 0) (hc0 : ∀ i, β (ρ0 i) = c) (hc1 : ∀ i, β (ρ1 i) = c)
    (hc2 : ∀ i, β (ρ2 i) = c) :
    (designLaw β v s w).map (tuplePieceRead phi ρ0 ρ1 ρ2) ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  tuplePieceRead_ne_centered_of_shift (beta := β) hv hs hpos hw hphi hinv h0 h1 h2 hc
    hc0 hc1 hc2

/-- No three-piece split is eventually centered on every design with infinitely
many nonzeros. -/
theorem not_forall_unbounded_tuplePiece_centered {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (phi : (ℕ → ℝ) → ℝ) (hphi : Measurable phi)
    (ρ0 ρ1 ρ2 : ℕ → ℕ → ℕ)
    (hinv : ∀ n, TuplePieceInvariant phi (ρ0 n) (ρ1 n) (ρ2 n))
    (h0 : ∀ n, Function.Injective (ρ0 n)) (h1 : ∀ n, Function.Injective (ρ1 n))
    (h2 : ∀ n, Function.Injective (ρ2 n)) :
    ¬ (∀ β : ℕ → ℝ, (∀ N, ∃ j, N ≤ j ∧ β j ≠ 0) →
        ∀ᶠ n in atTop, (designLaw β v s w).map
          (tuplePieceRead phi (ρ0 n) (ρ1 n) (ρ2 n)) =
            iidReal (laplaceGaussMixtureLaw v s w)) :=
  not_forall_unbounded_tuplePiece_eventually_centered hv hs hpos hw phi hphi ρ0 ρ1 ρ2
    hinv h0 h1 h2

/-- Agreement on the selected coordinates determines the three-piece index. -/
theorem tuplePiece_selectedBlock {phi : (ℕ → ℝ) → ℝ} {ρ0 ρ1 ρ2 : ℕ → ℕ}
    (hinv : TuplePieceInvariant phi ρ0 ρ1 ρ2) {x x' : ℕ → ℝ}
    (hagree : ∀ i, x' (tuplePieceIndex phi ρ0 ρ1 ρ2 x i) =
      x (tuplePieceIndex phi ρ0 ρ1 ρ2 x i)) :
    tuplePieceIndex phi ρ0 ρ1 ρ2 x' = tuplePieceIndex phi ρ0 ρ1 ρ2 x :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.tuplePiece_selectedBlock hinv hagree

/-- On `evenSpike`, the sum readout sends `convSampleNpmle` to the shared
weights. Every even coefficient equals `1`. -/
theorem cycleSum_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (cycleSumRead x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_cycleSum hv hs hpos hw hε

/-- All three cuts of the selected sum have positive `evenSpike` mass. -/
theorem cycleSum_piece_pos {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) :
    0 < (designLaw evenSpike v s w)
        {x | cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 0} ∧
      0 < (designLaw evenSpike v s w)
        {x | ¬ cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 0 ∧
          cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 1} ∧
      0 < (designLaw evenSpike v s w)
        {x | ¬ cycleSumFun (zeroExtract (cycleEnum 0) x) ≤ 1} :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.cycleSum_piece_pos hv hs hpos hw

/-- Slot `0` of the sum index is not almost surely any fixed index. -/
theorem cycleSum_not_ae_fixed {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (ρ : ℕ) :
    ¬ ∀ᵐ x ∂(designLaw evenSpike v s w), cycleSumIndex x 0 = ρ :=
  cycleSumIndex_not_ae_fixed hv hs hpos hw ρ

/-- `cycleSumRead` is not equal to any index readout. -/
theorem cycleSumRead_not_indexRead (ρ : ℕ → ℕ → ℕ) (n : ℕ) :
    cycleSumRead ≠ indexRead ρ n :=
  cycleSumRead_ne_indexRead ρ n

/-- The sum choice is not a head-measurable map into a disjoint block. -/
theorem cycleSum_not_headDisjoint (H : Finset ℕ) :
    ¬ ((∀ x y : ℕ → ℝ, (∀ j ∈ H, x j = y j) → ∀ i, cycleSumIndex x i = cycleSumIndex y i) ∧
        (∀ x i, cycleSumIndex x i ∉ H)) :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.cycleSum_not_headDisjoint H

/-- The sum index is not a sign split between two fixed enumerations. -/
theorem cycleSum_not_signSplit (decide : (ℕ → ℝ) → Prop) (ρA ρB : ℕ → ℕ) :
    cycleSumIndex ≠ fun x i => if decide x then ρA i else ρB i :=
  cycleSumIndex_not_signSplit decide ρA ρB

/-- The sum readout is not an anchor split. Slot `0` is not one fixed coordinate. -/
theorem cycleSumRead_not_anchorSplit (anchor : ℕ) (ρLow ρHigh : ℕ → ℕ)
    (hLow0 : ρLow 0 = anchor) (hHigh0 : ρHigh 0 = anchor) :
    cycleSumRead ≠ anchorSplitRead anchor ρLow ρHigh :=
  cycleSumRead_ne_anchorSplit anchor ρLow ρHigh hLow0 hHigh0

/-- The sum readout is not the block of `n` smallest absolute values. -/
theorem cycleSumRead_not_smallAbs (N : ℕ) : cycleSumRead ≠ smallAbsRead N :=
  cycleSumRead_ne_smallAbsRead N

/-- The sum readout is not the spike-dropped block. -/
theorem cycleSumRead_not_spikeDrop (N : ℕ) : cycleSumRead ≠ spikeDropRead N :=
  cycleSumRead_ne_spikeDropRead N

/-- Weights from a three-piece split of zero enumerations reproduce the
soft-threshold pattern at a fixed pilot. `Z` is not recentered, and the
readout is not given `ι`. Selected values are not slab-conditioned. -/
theorem activeZeroPattern_tuplePiece_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} (phi : (ℕ → ℝ) → ℝ) (hphi : Measurable phi)
    (ρ0 ρ1 ρ2 : ℕ → ℕ → ℕ)
    (hinv : ∀ n, TuplePieceInvariant phi (ρ0 n) (ρ1 n) (ρ2 n))
    (h0 : ∀ n, Function.Injective (ρ0 n)) (h1 : ∀ n, Function.Injective (ρ1 n))
    (h2 : ∀ n, Function.Injective (ρ2 n))
    (hz0 : ∀ n i, β (ρ0 n i) = 0) (hz1 : ∀ n i, β (ρ1 n i) = 0)
    (hz2 : ∀ n i, β (ρ2 n i) = 0)
    {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw β v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m
              (tuplePieceRead phi (ρ0 m) (ρ1 m) (ρ2 m) x)) |Z|) Z = 0 ↔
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
            (tuplePieceRead phi (ρ0 m) (ρ1 m) (ρ2 m) x)) |Z|) Z = 0 ↔
        orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)} ⊆
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s m
          (tuplePieceRead phi (ρ0 m) (ρ1 m) (ρ2 m) x)) w} := by
    intro m x hx
    have hw' : isProbWeight s (convSampleNpmle (v := v) s m
        (tuplePieceRead phi (ρ0 m) (ρ1 m) (ρ2 m) x)) :=
      (convSampleNpmle_isSampleMax (v := v) hs hpos m
        (tuplePieceRead phi (ρ0 m) (ρ1 m) (ρ2 m) x)).1
    by_contra hnear
    have hl1 : l1On s (convSampleNpmle (v := v) s m
        (tuplePieceRead phi (ρ0 m) (ρ1 m) (ρ2 m) x)) w < ε :=
      not_le.mp hnear
    have hgap : Lip * l1On s w (convSampleNpmle (v := v) s m
          (tuplePieceRead phi (ρ0 m) (ρ1 m) (ρ2 m) x)) <
        selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
      calc
        Lip * l1On s w (convSampleNpmle (v := v) s m
              (tuplePieceRead phi (ρ0 m) (ρ1 m) (ρ2 m) x)) =
            Lip * l1On s (convSampleNpmle (v := v) s m
              (tuplePieceRead phi (ρ0 m) (ρ1 m) (ρ2 m) x)) w := by
          rw [l1On_comm]
        _ < Lip * ε := mul_lt_mul_of_pos_left hl1 hLip
        _ = selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z := by
          rw [mul_div_cancel₀ _ hLip.ne']
    have hagree := orthogonalMap_zero_iff_of_mixtureL1 hs hpos hw hw' hn Z hgap
    exact hx hagree
  have htend := tendsto_measureReal_convSampleNpmle_of_tuplePiece (beta := β) hv hs hpos hw
    phi hphi ρ0 ρ1 ρ2 hinv h0 h1 h2 hz0 hz1 hz2 hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => ?_) htend
  exact measureReal_mono (hsub m) (measure_ne_top _ _)

/-- The sum readout of `evenSpike` reproduces the soft-threshold pattern.
Infinitely many coefficients equal `1`. The index is a function of the selected
sum. The pilot is a fixed real. -/
theorem activeZeroPattern_cycleSum_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw evenSpike v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m (cycleSumRead x)) |Z|) Z = 0 ↔
          orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)})
      atTop (nhds 0) := by
  simpa [cycleSumRead] using
    activeZeroPattern_tuplePiece_close_in_probability (β := evenSpike) hv hs hpos hw
      cycleSumFun measurable_cycleSumFun
      (fun _ => cycleEnum 0) (fun _ => cycleEnum 1) (fun _ => cycleEnum 2)
      (fun _ => cycleSum_invariant)
      (fun _ => cycleEnum_injective)
      (fun _ => cycleEnum_injective)
      (fun _ => cycleEnum_injective)
      (fun _ i => evenSpike_cycleEnum_zero (by decide) i)
      (fun _ i => evenSpike_cycleEnum_zero (by decide) i)
      (fun _ i => evenSpike_cycleEnum_zero (by decide) i) hn Z hmargin

end GlmOracle.NpmleGaussConvInactiveTuple
