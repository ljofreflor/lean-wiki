/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import GlmOracle.NpmleGaussConvInactive
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveHead

/-!
# Head-measurable index choice in a disjoint block

`headBlockRead` reads `x (idx x i)`. The index may depend on the sample, but
only through a fixed finite head `H`, and every selected index lies outside
`H`. The readout is not given `ι`. The selected values are raw coordinates:
they are not conditioned on a slab.

If those indices are eventually zeros, `convSampleNpmle` converges in
probability to the shared weights, and the weights reproduce the soft-threshold
zero pattern at a fixed pilot. Other coefficients may be nonzero infinitely
often.

`signOddRead` uses the sign of coordinate `0` to choose one of two odd
sublattices. On `evenSpike` both are zeros, both signs have positive
probability, and the choice is not almost surely any fixed index map. Every
even coefficient equals `1`.

The constant coefficient `1` makes every head-block readout miss the centered
law, so one such choice does not serve every design with infinitely many
nonzeros. The centered selector is applied only after the pushforward is the
centered law. The pilot is not recentered.
-/

namespace GlmOracle.NpmleGaussConvInactiveHead

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Optimization.WeightedLassoStability
open GlmOracle.NpmleGaussConvInactive
open MeasureTheory Filter
open scoped BigOperators NNReal

set_option linter.style.haveILetI false

/-- A head-block readout whose indices are eventually zeros sends
`convSampleNpmle` to the shared weights in probability. -/
theorem headBlock_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} (H : ℕ → Finset ℕ)
    (idx : ℕ → (ℕ → ℝ) → ℕ → ℕ)
    (hHonly : ∀ n x y, (∀ j ∈ H n, x j = y j) → ∀ i, idx n x i = idx n y i)
    (hblock : ∀ n x i, idx n x i ∉ H n)
    (hinj : ∀ n x, Function.Injective (idx n x))
    (hmeas : ∀ n i, Measurable (fun x => idx n x i))
    (hzero : ∃ J, ∀ n, J ≤ n → ∀ x i, β (idx n x i) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (headBlockRead (idx n) x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_headBlock hv hs hpos hw H idx
    hHonly hblock hinj hmeas hzero hε

/-- The constant coefficient `1` makes every head-block readout miss the centered law. -/
theorem headBlock_not_centered_of_constant {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (H : Finset ℕ) {idx : (ℕ → ℝ) → ℕ → ℕ}
    (hHonly : ∀ x y, (∀ j ∈ H, x j = y j) → ∀ i, idx x i = idx y i)
    (hblock : ∀ x i, idx x i ∉ H)
    (hinj : ∀ x, Function.Injective (idx x))
    (hmeas : ∀ i, Measurable (fun x => idx x i)) :
    (designLaw (fun _ : ℕ => (1 : ℝ)) v s w).map (headBlockRead idx) ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  headBlockRead_ne_centered_of_constant hv hs hpos hw one_ne_zero (fun _ => rfl) H
    hHonly hblock hinj hmeas

/-- No head-block choice is eventually centered on every design with infinitely
many nonzeros. -/
theorem not_forall_unbounded_headBlock_centered {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (H : ℕ → Finset ℕ) (idx : ℕ → (ℕ → ℝ) → ℕ → ℕ)
    (hHonly : ∀ n x y, (∀ j ∈ H n, x j = y j) → ∀ i, idx n x i = idx n y i)
    (hblock : ∀ n x i, idx n x i ∉ H n)
    (hinj : ∀ n x, Function.Injective (idx n x))
    (hmeas : ∀ n i, Measurable (fun x => idx n x i)) :
    ¬ (∀ β : ℕ → ℝ, (∀ N, ∃ j, N ≤ j ∧ β j ≠ 0) →
        ∀ᶠ n in atTop, (designLaw β v s w).map (headBlockRead (idx n)) =
          iidReal (laplaceGaussMixtureLaw v s w)) :=
  not_forall_unbounded_headBlock_eventually_centered hv hs hpos hw H idx
    hHonly hblock hinj hmeas

/-- On `evenSpike`, the sign-odd readout sends `convSampleNpmle` to the shared
weights. Every even coefficient equals `1`. The index depends on coordinate `0`. -/
theorem signOdd_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (signOddRead x)) w})
      atTop (nhds 0) :=
  tendsto_measureReal_convSampleNpmle_of_signOdd hv hs hpos hw hε

/-- Both signs of coordinate `0` have positive `evenSpike` mass. -/
theorem signOdd_branch_pos {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) :
    0 < (designLaw evenSpike v s w) {x | 0 ≤ x 0} ∧
      0 < (designLaw evenSpike v s w) {x | x 0 < 0} :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.signOdd_branch_pos hv hs hpos hw

/-- `signOddRead` is not equal to any index readout. -/
theorem signOddRead_not_indexRead (ρ : ℕ → ℕ → ℕ) (n : ℕ) :
    signOddRead ≠ indexRead ρ n :=
  signOddRead_ne_indexRead ρ n

/-- The sign-odd index is not almost surely any fixed index. -/
theorem signOdd_not_ae_fixed {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (ρ : ℕ) :
    ¬ ∀ᵐ x ∂(designLaw evenSpike v s w), signOddIndex x 0 = ρ :=
  signOddIndex_not_ae_fixed hv hs hpos hw ρ

/-- Weights from an eventually zero head-block readout reproduce the
soft-threshold pattern at a fixed pilot. `Z` is not recentered, and the
readout is not given `ι`. Selected values are not slab-conditioned. -/
theorem activeZeroPattern_headBlock_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} (H : ℕ → Finset ℕ)
    (idx : ℕ → (ℕ → ℝ) → ℕ → ℕ)
    (hHonly : ∀ n x y, (∀ j ∈ H n, x j = y j) → ∀ i, idx n x i = idx n y i)
    (hblock : ∀ n x i, idx n x i ∉ H n)
    (hinj : ∀ n x, Function.Injective (idx n x))
    (hmeas : ∀ n i, Measurable (fun x => idx n x i))
    (hzero : ∃ J, ∀ n, J ≤ n → ∀ x i, β (idx n x i) = 0)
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
  have htend := tendsto_measureReal_convSampleNpmle_of_headBlock hv hs hpos hw H idx
    hHonly hblock hinj hmeas hzero hε
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun m => ?_) htend
  exact measureReal_mono (hsub m) (measure_ne_top _ _)

/-- The sign-odd readout of `evenSpike` reproduces the soft-threshold pattern.
Infinitely many coefficients equal `1`. The index depends on the sample.
The pilot is a fixed real. -/
theorem activeZeroPattern_signOdd_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {n : ℕ} (hn : 0 < n) (Z : ℝ)
    (hmargin : 0 < selectionMargin (n : ℝ) (mixturePenalty s w |Z|) Z) :
    Tendsto (fun m => (designLaw evenSpike v s w).real
        {x | ¬ (orthogonalMap (n : ℝ)
            (mixturePenalty s (convSampleNpmle (v := v) s m (signOddRead x)) |Z|) Z = 0 ↔
          orthogonalMap (n : ℝ) (mixturePenalty s w |Z|) Z = 0)})
      atTop (nhds 0) := by
  simpa [signOddRead] using
    activeZeroPattern_headBlock_close_in_probability hv hs hpos hw
      (β := evenSpike) (fun _ => signOddHead) (fun _ => signOddIndex)
      (fun _ x y hxy => signOdd_headOnly x y hxy)
      (fun _ x i => signOdd_block x i)
      (fun _ x => signOddIndex_injective x)
      (fun _ i => measurable_signOddIndex i)
      ⟨0, fun _ _ x i => evenSpike_signOddIndex_zero x i⟩ hn Z hmargin

end GlmOracle.NpmleGaussConvInactiveHead
