/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveHead

/-!
# Anchor split measurable on the selected block

`anchorSplitRead anchor ρLow ρHigh` reads `ρLow` when the anchor coordinate is at most
`0`, and `ρHigh` otherwise. Both enumerations send slot `0` to the anchor, so the
branch is a function of a coordinate that the readout always emits. If two
samples agree on the selected coordinates, they agree on the anchor and
therefore select the same indices.

The values are the raw coordinates. They are not conditioned on a slab. The
readout is not given an enumeration `ι` of the true zeros. It is not a
head-measurable choice in a disjoint block: the deciding coordinate is
selected. It is not the block of `n` smallest absolute values, and it is not
the block left after the absolute-value maximum is removed.

If both enumerations are injective and land on coefficient `0`, each branch is
a centered sample. The branch event is the event that the first readout
coordinate is at most `0`, so the two centered pushforwards glue to the
centered product. `convSampleNpmle` then converges in probability to the
shared weights. The centered selector runs only on that product.

`innerOddRead` takes the anchor to be coordinate `1`. The nonpositive branch
reads `1, 3, 7, 11, …` and the positive branch reads `1, 5, 9, 13, …`. On
`evenSpike` both pools are zeros and every even coefficient equals `1`. The
two signs of coordinate `1` have positive mass, slot `1` is not almost surely
any fixed index, and the readout is not an index readout.

The constant coefficient `1` makes the anchor nonzero, so no anchor split is
centered for every design with infinitely many nonzeros. The formula does not
discover unknown zeros: both pools are fixed in advance.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

set_option linter.style.haveILetI false

/-- Slot `i` of the nonpositive branch when the anchor value is at most `0`,
and of the positive branch otherwise. Slot `0` of each branch is the anchor. -/
def anchorSplitIndex (anchor : ℕ) (ρLow ρHigh : ℕ → ℕ) (x : ℕ → ℝ) (i : ℕ) : ℕ :=
  if x anchor ≤ 0 then ρLow i else ρHigh i

/-- Read the anchor-split coordinates. The branch is the sign of the anchor,
which is itself selected. -/
def anchorSplitRead (anchor : ℕ) (ρLow ρHigh : ℕ → ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun i => x (anchorSplitIndex anchor ρLow ρHigh x i)

lemma anchorSplitRead_eq_of_le {anchor : ℕ} {ρLow ρHigh : ℕ → ℕ} {x : ℕ → ℝ}
    (hx : x anchor ≤ 0) :
    anchorSplitRead anchor ρLow ρHigh x = zeroExtract ρLow x := by
  funext i
  simp [anchorSplitRead, anchorSplitIndex, zeroExtract, hx]

lemma anchorSplitRead_eq_of_not_le {anchor : ℕ} {ρLow ρHigh : ℕ → ℕ} {x : ℕ → ℝ}
    (hx : ¬ x anchor ≤ 0) :
    anchorSplitRead anchor ρLow ρHigh x = zeroExtract ρHigh x := by
  funext i
  simp [anchorSplitRead, anchorSplitIndex, zeroExtract, hx]

lemma measurable_anchorSplitRead (anchor : ℕ) (ρLow ρHigh : ℕ → ℕ) :
    Measurable (anchorSplitRead anchor ρLow ρHigh) := by
  have hset : MeasurableSet {x : ℕ → ℝ | x anchor ≤ 0} :=
    measurableSet_le (measurable_pi_apply anchor) measurable_const
  have hEq : anchorSplitRead anchor ρLow ρHigh = fun x =>
      if x anchor ≤ 0 then zeroExtract ρLow x else zeroExtract ρHigh x := by
    funext x
    by_cases hx : x anchor ≤ 0
    · rw [anchorSplitRead_eq_of_le hx]
      simp [hx]
    · rw [anchorSplitRead_eq_of_not_le hx]
      simp [hx]
  rw [hEq]
  exact Measurable.ite hset (measurable_zeroExtract ρLow) (measurable_zeroExtract ρHigh)

/-- Agreement on the selected coordinates determines the anchor, hence the branch. -/
theorem anchorSplit_selectedBlock {anchor : ℕ} {ρLow ρHigh : ℕ → ℕ}
    (hLow0 : ρLow 0 = anchor) (hHigh0 : ρHigh 0 = anchor) {x x' : ℕ → ℝ}
    (hagree : ∀ i, x' (anchorSplitIndex anchor ρLow ρHigh x i) =
      x (anchorSplitIndex anchor ρLow ρHigh x i)) :
    anchorSplitIndex anchor ρLow ρHigh x' = anchorSplitIndex anchor ρLow ρHigh x := by
  have hslot : anchorSplitIndex anchor ρLow ρHigh x 0 = anchor := by
    by_cases hx : x anchor ≤ 0
    · simp [anchorSplitIndex, hx, hLow0]
    · simp [anchorSplitIndex, hx, hHigh0]
  have hanchor : x' anchor = x anchor := by
    rw [← hslot]
    exact hagree 0
  funext i
  simp [anchorSplitIndex, hanchor]

lemma anchorSplit_preimage_le {anchor : ℕ} {ρLow ρHigh : ℕ → ℕ}
    (hLow0 : ρLow 0 = anchor) (B : Set (ℕ → ℝ)) :
    anchorSplitRead anchor ρLow ρHigh ⁻¹' B ∩ {x | x anchor ≤ 0} =
      zeroExtract ρLow ⁻¹' (B ∩ {y | y 0 ≤ 0}) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxB, hxle⟩
    have hread : anchorSplitRead anchor ρLow ρHigh x = zeroExtract ρLow x :=
      anchorSplitRead_eq_of_le hxle
    refine ⟨?_, ?_⟩
    · rw [← hread]
      exact hxB
    · simpa [zeroExtract, hLow0] using hxle
  · rintro ⟨hxB, hxle⟩
    have hxanchor : x anchor ≤ 0 := by
      simpa [zeroExtract, hLow0] using hxle
    have hread : anchorSplitRead anchor ρLow ρHigh x = zeroExtract ρLow x :=
      anchorSplitRead_eq_of_le hxanchor
    refine ⟨?_, hxanchor⟩
    · rw [hread]
      exact hxB

lemma anchorSplit_preimage_not_le {anchor : ℕ} {ρLow ρHigh : ℕ → ℕ}
    (hHigh0 : ρHigh 0 = anchor) (B : Set (ℕ → ℝ)) :
    anchorSplitRead anchor ρLow ρHigh ⁻¹' B ∩ {x | x anchor ≤ 0}ᶜ =
      zeroExtract ρHigh ⁻¹' (B ∩ {y | y 0 ≤ 0}ᶜ) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxB, hxgt⟩
    have hread : anchorSplitRead anchor ρLow ρHigh x = zeroExtract ρHigh x :=
      anchorSplitRead_eq_of_not_le hxgt
    refine ⟨?_, ?_⟩
    · rw [← hread]
      exact hxB
    · simpa [zeroExtract, hHigh0] using hxgt
  · rintro ⟨hxB, hxgt⟩
    have hxanchor : ¬ x anchor ≤ 0 := by
      simpa [zeroExtract, hHigh0] using hxgt
    have hread : anchorSplitRead anchor ρLow ρHigh x = zeroExtract ρHigh x :=
      anchorSplitRead_eq_of_not_le hxanchor
    refine ⟨?_, hxanchor⟩
    · rw [hread]
      exact hxB

/-- Two injective zero enumerations that share an anchor glue to the centered
product. On `{x anchor ≤ 0}` the readout is the first enumeration; on the
complement it is the second. Each of those events is the corresponding
constraint on the first coordinate of a centered sample. -/
theorem designLaw_map_anchorSplit (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {anchor : ℕ} {ρLow ρHigh : ℕ → ℕ}
    (hLowinj : Function.Injective ρLow) (hHighinj : Function.Injective ρHigh)
    (hLow0 : ρLow 0 = anchor) (hHigh0 : ρHigh 0 = anchor)
    (hLowzero : ∀ i, β (ρLow i) = 0) (hHighzero : ∀ i, β (ρHigh i) = 0) :
    (designLaw β v s w).map (anchorSplitRead anchor ρLow ρHigh) =
      iidReal (laplaceGaussMixtureLaw v s w) := by
  have hLowpush := designLaw_map_zeroExtract hv hs hpos hw hLowinj hLowzero
  have hHighpush := designLaw_map_zeroExtract hv hs hpos hw hHighinj hHighzero
  have hmeas := measurable_anchorSplitRead anchor ρLow ρHigh
  apply Measure.ext
  intro B hB
  have hLe : MeasurableSet {y : ℕ → ℝ | y 0 ≤ 0} :=
    measurableSet_le (measurable_pi_apply 0) measurable_const
  have hAnchor : MeasurableSet {x : ℕ → ℝ | x anchor ≤ 0} :=
    measurableSet_le (measurable_pi_apply anchor) measurable_const
  have hSLow : MeasurableSet (B ∩ {y : ℕ → ℝ | y 0 ≤ 0}) := hB.inter hLe
  have hSHigh : MeasurableSet (B ∩ {y : ℕ → ℝ | y 0 ≤ 0}ᶜ) := hB.inter hLe.compl
  have hsplit : anchorSplitRead anchor ρLow ρHigh ⁻¹' B =
      (anchorSplitRead anchor ρLow ρHigh ⁻¹' B ∩ {x | x anchor ≤ 0}) ∪
        (anchorSplitRead anchor ρLow ρHigh ⁻¹' B ∩ {x | x anchor ≤ 0}ᶜ) := by
    ext x
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_preimage]
    constructor
    · intro hx
      by_cases hle : x anchor ≤ 0
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr ⟨hx, hle⟩
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
  have hdisj : Disjoint
      (anchorSplitRead anchor ρLow ρHigh ⁻¹' B ∩ {x | x anchor ≤ 0})
      (anchorSplitRead anchor ρLow ρHigh ⁻¹' B ∩ {x | x anchor ≤ 0}ᶜ) := by
    rw [Set.disjoint_left]
    intro x hx₁ hx₂
    exact hx₂.2 hx₁.2
  have hmeasPos : MeasurableSet
      (anchorSplitRead anchor ρLow ρHigh ⁻¹' B ∩ {x | x anchor ≤ 0}ᶜ) :=
    (hmeas hB).inter hAnchor.compl
  have hμ : (designLaw β v s w) (anchorSplitRead anchor ρLow ρHigh ⁻¹' B) =
      (designLaw β v s w) (zeroExtract ρLow ⁻¹' (B ∩ {y | y 0 ≤ 0})) +
        (designLaw β v s w) (zeroExtract ρHigh ⁻¹' (B ∩ {y | y 0 ≤ 0}ᶜ)) := by
    rw [hsplit, measure_union hdisj hmeasPos, anchorSplit_preimage_le hLow0 B,
      anchorSplit_preimage_not_le hHigh0 B]
  rw [Measure.map_apply hmeas hB, hμ,
    ← Measure.map_apply (measurable_zeroExtract ρLow) hSLow, hLowpush,
    ← Measure.map_apply (measurable_zeroExtract ρHigh) hSHigh, hHighpush]
  have hdisjY : Disjoint (B ∩ {y : ℕ → ℝ | y 0 ≤ 0})
      (B ∩ {y : ℕ → ℝ | y 0 ≤ 0}ᶜ) := by
    rw [Set.disjoint_left]
    intro y hy₁ hy₂
    exact hy₂.2 hy₁.2
  have hunionY : (B ∩ {y : ℕ → ℝ | y 0 ≤ 0}) ∪ (B ∩ {y : ℕ → ℝ | y 0 ≤ 0}ᶜ) = B := by
    ext y
    simp only [Set.mem_union, Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq]
    constructor
    · rintro (⟨hy, _⟩ | ⟨hy, _⟩) <;> exact hy
    · intro hy
      by_cases hle : y 0 ≤ 0
      · exact Or.inl ⟨hy, hle⟩
      · exact Or.inr ⟨hy, hle⟩
  rw [← measure_union hdisjY hSHigh, hunionY]

/-- A nonzero anchor keeps the readout off the centered product. Slot `0` is
that anchor on both branches. -/
theorem anchorSplitRead_ne_centered_of_anchor (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {anchor : ℕ} (hβ : β anchor ≠ 0)
    {ρLow ρHigh : ℕ → ℕ} (hLow0 : ρLow 0 = anchor) (hHigh0 : ρHigh 0 = anchor) :
    (designLaw β v s w).map (anchorSplitRead anchor ρLow ρHigh) ≠
      iidReal (laplaceGaussMixtureLaw v s w) := by
  intro hEq
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  haveI : ∀ _j : ℕ, IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    fun _ => inferInstance
  have hcomp : (fun y : ℕ → ℝ => y 0) ∘ anchorSplitRead anchor ρLow ρHigh =
      fun x => x anchor := by
    funext x
    by_cases hx : x anchor ≤ 0
    · rw [Function.comp_apply, anchorSplitRead_eq_of_le hx, zeroExtract, hLow0]
    · rw [Function.comp_apply, anchorSplitRead_eq_of_not_le hx, zeroExtract, hHigh0]
  have hL := congrArg (Measure.map (fun y : ℕ → ℝ => y 0)) hEq
  rw [Measure.map_map (measurable_pi_apply 0) (measurable_anchorSplitRead anchor ρLow ρHigh),
    hcomp, designLaw, Measure.infinitePi_map_eval (μ := coeffLaw β v s w) anchor, iidReal,
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => laplaceGaussMixtureLaw v s w) 0] at hL
  exact hβ ((shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw (β anchor)).1
    (by simpa [coeffLaw] using hL))

/-- No anchor split is eventually centered for every coefficient vector with
infinitely many nonzeros. The constant vector `1` makes the anchor nonzero. -/
theorem not_forall_unbounded_anchorSplit_eventually_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (anchor : ℕ) (ρLow ρHigh : ℕ → ℕ → ℕ)
    (hLow0 : ∀ n, ρLow n 0 = anchor) (hHigh0 : ∀ n, ρHigh n 0 = anchor) :
    ¬ (∀ β : ℕ → ℝ, (∀ N, ∃ j, N ≤ j ∧ β j ≠ 0) →
        ∀ᶠ n in atTop, (designLaw β v s w).map
          (anchorSplitRead anchor (ρLow n) (ρHigh n)) =
            iidReal (laplaceGaussMixtureLaw v s w)) := by
  intro h
  have hunb : ∀ N, ∃ j, N ≤ j ∧ (fun _ : ℕ => (1 : ℝ)) j ≠ 0 :=
    fun N => ⟨N, le_rfl, one_ne_zero⟩
  have hfeq := h (fun _ => 1) hunb
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfeq
  exact anchorSplitRead_ne_centered_of_anchor hv hs hpos hw
    (β := fun _ => 1) (anchor := anchor) one_ne_zero (hLow0 N) (hHigh0 N) (hN N le_rfl)

/-- If both branches are injective enumerations of zeros, `convSampleNpmle`
converges in probability to the shared weights. The centered selector runs
only after the pushforward is the centered product. -/
theorem tendsto_measureReal_convSampleNpmle_of_anchorSplit (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {anchor : ℕ} (ρLow ρHigh : ℕ → ℕ → ℕ)
    (hLowinj : ∀ n, Function.Injective (ρLow n))
    (hHighinj : ∀ n, Function.Injective (ρHigh n))
    (hLow0 : ∀ n, ρLow n 0 = anchor) (hHigh0 : ∀ n, ρHigh n 0 = anchor)
    (hLowzero : ∀ n i, β (ρLow n i) = 0) (hHighzero : ∀ n i, β (ρHigh n i) = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n
          (anchorSplitRead anchor (ρLow n) (ρHigh n) x)) w})
      atTop (𝓝 0) := by
  haveI : NeZero v := ⟨hv⟩
  have hcent := tendsto_measureReal_convSampleNpmle_of_pilot hv hs hpos w hw hε
  refine hcent.congr' (Eventually.of_forall fun n => ?_)
  have hpush := designLaw_map_anchorSplit hv hs hpos hw (hLowinj n) (hHighinj n)
    (hLow0 n) (hHigh0 n) (fun i => hLowzero n i) (fun i => hHighzero n i)
  let bad : Set (ℕ → ℝ) :=
    {y | ε ≤ l1On s (convSampleNpmle (v := v) s n y) w}
  have hbad : MeasurableSet bad :=
    measurableSet_convSampleNpmle_far (v := v) hs hpos n w ε
  have hpre : {x | ε ≤ l1On s (convSampleNpmle (v := v) s n
        (anchorSplitRead anchor (ρLow n) (ρHigh n) x)) w} =
      anchorSplitRead anchor (ρLow n) (ρHigh n) ⁻¹' bad := rfl
  dsimp
  rw [hpre, measureReal_def, measureReal_def,
    ← Measure.map_apply (measurable_anchorSplitRead anchor (ρLow n) (ρHigh n)) hbad, hpush]

/-! ## Odd anchor at coordinate `1` -/

/-- Nonpositive branch: `1` at slot `0`, then `3, 7, 11, …`. -/
def innerOddLow (i : ℕ) : ℕ :=
  if i = 0 then 1 else 4 * (i - 1) + 3

/-- Positive branch: `1` at slot `0`, then `5, 9, 13, …`. -/
def innerOddHigh (i : ℕ) : ℕ :=
  if i = 0 then 1 else 4 * (i - 1) + 5

lemma innerOddLow_zero : innerOddLow 0 = 1 := by
  simp [innerOddLow]

lemma innerOddHigh_zero : innerOddHigh 0 = 1 := by
  simp [innerOddHigh]

lemma innerOddLow_injective : Function.Injective innerOddLow := by
  intro a b h
  unfold innerOddLow at h
  split_ifs at h <;> omega

lemma innerOddHigh_injective : Function.Injective innerOddHigh := by
  intro a b h
  unfold innerOddHigh at h
  split_ifs at h <;> omega

lemma not_even_innerOddLow (i : ℕ) : ¬ Even (innerOddLow i) := by
  by_cases hi : i = 0
  · simp [innerOddLow, hi]
  · have hEq : innerOddLow i = 2 * (2 * (i - 1) + 1) + 1 := by
      have hform : innerOddLow i = 4 * (i - 1) + 3 := by simp [innerOddLow, hi]
      omega
    intro hE
    rw [hEq] at hE
    have h2 : Even (2 * (2 * (i - 1) + 1)) := even_two_mul _
    have h1 : Even (1 : ℕ) := (Nat.even_add.mp hE).mp h2
    exact absurd h1 (by decide : ¬ Even (1 : ℕ))

lemma not_even_innerOddHigh (i : ℕ) : ¬ Even (innerOddHigh i) := by
  by_cases hi : i = 0
  · simp [innerOddHigh, hi]
  · have hEq : innerOddHigh i = 2 * (2 * (i - 1) + 2) + 1 := by
      have hform : innerOddHigh i = 4 * (i - 1) + 5 := by simp [innerOddHigh, hi]
      omega
    intro hE
    rw [hEq] at hE
    have h2 : Even (2 * (2 * (i - 1) + 2)) := even_two_mul _
    have h1 : Even (1 : ℕ) := (Nat.even_add.mp hE).mp h2
    exact absurd h1 (by decide : ¬ Even (1 : ℕ))

lemma evenSpike_innerOddLow_zero (i : ℕ) : evenSpike (innerOddLow i) = 0 := by
  simp [evenSpike, not_even_innerOddLow i]

lemma evenSpike_innerOddHigh_zero (i : ℕ) : evenSpike (innerOddHigh i) = 0 := by
  simp [evenSpike, not_even_innerOddHigh i]

/-- Choose the odd pool from the sign of coordinate `1`, which stays selected. -/
def innerOddIndex (x : ℕ → ℝ) (i : ℕ) : ℕ :=
  anchorSplitIndex 1 innerOddLow innerOddHigh x i

/-- The inner-odd readout. It does not take `ι`. -/
def innerOddRead (x : ℕ → ℝ) : ℕ → ℝ :=
  anchorSplitRead 1 innerOddLow innerOddHigh x

theorem innerOdd_selectedBlock (x x' : ℕ → ℝ)
    (hagree : ∀ i, x' (innerOddIndex x i) = x (innerOddIndex x i)) :
    innerOddIndex x' = innerOddIndex x :=
  anchorSplit_selectedBlock (anchor := 1) innerOddLow_zero innerOddHigh_zero hagree

/-- Both signs of the anchor have positive probability under `evenSpike`. -/
theorem innerOdd_branch_pos (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    0 < (designLaw evenSpike v s w) {x | x 1 ≤ 0} ∧
      0 < (designLaw evenSpike v s w) {x | ¬ x 1 ≤ 0} := by
  refine ⟨?_, ?_⟩
  · have hlt : (-1 : ℝ) < 0 := by norm_num
    have hposI := designLaw_coord_Icc_pos hv hs hpos hw evenSpike 1 (a := -1) (b := 0) hlt
    have hsub : {x : ℕ → ℝ | x 1 ∈ Set.Icc (-1 : ℝ) 0} ⊆ {x | x 1 ≤ 0} := by
      intro x hx
      exact hx.2
    exact lt_of_lt_of_le hposI (measure_mono hsub)
  · have hposI := designLaw_coord_Icc_pos hv hs hpos hw evenSpike 1 (a := 1) (b := 2)
      (by norm_num : (1 : ℝ) < 2)
    have hsub : {x : ℕ → ℝ | x 1 ∈ Set.Icc (1 : ℝ) 2} ⊆ {x | ¬ x 1 ≤ 0} := by
      intro x hx
      exact not_le.mpr (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hx.1)
    exact lt_of_lt_of_le hposI (measure_mono hsub)

/-- Slot `1` is not almost surely any fixed index. The two signs select `3` and `5`. -/
theorem innerOddIndex_not_ae_fixed (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (ρ : ℕ) :
    ¬ ∀ᵐ x ∂(designLaw evenSpike v s w), innerOddIndex x 1 = ρ := by
  intro h
  have hzero : (designLaw evenSpike v s w) {x : ℕ → ℝ | innerOddIndex x 1 ≠ ρ} = 0 := by
    simpa [ae_iff] using h
  obtain ⟨hneg, hposB⟩ := innerOdd_branch_pos hv hs hpos hw
  by_cases hρ : ρ = 3
  · have hsub : {x : ℕ → ℝ | ¬ x 1 ≤ 0} ⊆ {x | innerOddIndex x 1 ≠ ρ} := by
      intro x hx
      have hx' : ¬ x 1 ≤ 0 := by simpa using hx
      have h5 : innerOddIndex x 1 = 5 := by
        unfold innerOddIndex anchorSplitIndex innerOddHigh
        rw [ite_eq_right hx']
        rfl
      change innerOddIndex x 1 ≠ ρ
      rw [h5, hρ]
      decide
    have hle : (designLaw evenSpike v s w) {x | ¬ x 1 ≤ 0} ≤
        (designLaw evenSpike v s w) {x | innerOddIndex x 1 ≠ ρ} :=
      measure_mono hsub
    exact not_lt_of_ge (hle.trans (le_of_eq hzero)) hposB
  · have hsub : {x : ℕ → ℝ | x 1 ≤ 0} ⊆ {x | innerOddIndex x 1 ≠ ρ} := by
      intro x hx
      have hx' : x 1 ≤ 0 := by simpa using hx
      have h3 : innerOddIndex x 1 = 3 := by
        unfold innerOddIndex anchorSplitIndex innerOddLow
        rw [ite_eq_left hx']
        rfl
      change innerOddIndex x 1 ≠ ρ
      rw [h3]
      exact fun heq => hρ heq.symm
    have hle : (designLaw evenSpike v s w) {x | x 1 ≤ 0} ≤
        (designLaw evenSpike v s w) {x | innerOddIndex x 1 ≠ ρ} :=
      measure_mono hsub
    exact not_lt_of_ge (hle.trans (le_of_eq hzero)) hneg

/-- `innerOddRead` is not an index readout: the two signs select different values at slot `1`. -/
theorem innerOddRead_ne_indexRead (ρ : ℕ → ℕ → ℕ) (n : ℕ) :
    innerOddRead ≠ indexRead ρ n := by
  intro h
  let xA : ℕ → ℝ := fun j => if j = 1 then -1 else if j = 3 then 1 else 0
  let xB : ℕ → ℝ := fun j => if j = 1 then 1 else if j = 3 then 1 else 0
  have hA := congrFun (congrFun h xA) 1
  have hB := congrFun (congrFun h xB) 1
  have hxA : xA 1 ≤ 0 := by simp [xA]
  have hxB : ¬ xB 1 ≤ 0 := by simp [xB]
  have hsignA : innerOddRead xA 1 = 1 := by
    rw [innerOddRead, anchorSplitRead, anchorSplitIndex, ite_eq_left hxA, innerOddLow]
    simp [xA]
  have hsignB : innerOddRead xB 1 = 0 := by
    rw [innerOddRead, anchorSplitRead, anchorSplitIndex, ite_eq_right hxB, innerOddHigh]
    simp [xB]
  by_cases hρ3 : ρ n 1 = 3
  · have hright : indexRead ρ n xB 1 = 1 := by simp [indexRead, zeroExtract, hρ3, xB]
    exact absurd (hsignB.symm.trans (hB.trans hright)) (by norm_num)
  · by_cases hρ1 : ρ n 1 = 1
    · have hright : indexRead ρ n xA 1 = -1 := by simp [indexRead, zeroExtract, hρ1, xA]
      exact absurd (hsignA.symm.trans (hA.trans hright)) (by norm_num)
    · have hagree : xA (ρ n 1) = xB (ρ n 1) := by
        simp [xA, xB, hρ1, hρ3]
      have hrightA : indexRead ρ n xA 1 = xA (ρ n 1) := by simp [indexRead, zeroExtract]
      have hrightB : indexRead ρ n xB 1 = xB (ρ n 1) := by simp [indexRead, zeroExtract]
      have h10 : (1 : ℝ) = 0 := by
        rw [← hsignA, hA, hrightA, hagree, ← hrightB, ← hB, hsignB]
      exact one_ne_zero h10

/-- The deciding coordinate is selected, so the choice is not a head-measurable
map into the complement of that head. -/
theorem innerOdd_not_headDisjoint (H : Finset ℕ) :
    ¬ ((∀ x y : ℕ → ℝ, (∀ j ∈ H, x j = y j) → ∀ i, innerOddIndex x i = innerOddIndex y i) ∧
        (∀ x i, innerOddIndex x i ∉ H)) := by
  intro ⟨honly, hblock⟩
  by_cases h1 : (1 : ℕ) ∈ H
  · have hmem : innerOddIndex (fun _ => (0 : ℝ)) 0 ∈ H := by
      have hidx : innerOddIndex (fun _ => (0 : ℝ)) 0 = 1 := by
        unfold innerOddIndex anchorSplitIndex innerOddLow
        rw [ite_eq_left (by norm_num : (0 : ℝ) ≤ 0)]
        rfl
      simpa [hidx] using h1
    exact hblock (fun _ => (0 : ℝ)) 0 hmem
  · let xA : ℕ → ℝ := fun j => if j = 1 then -1 else 0
    let xB : ℕ → ℝ := fun j => if j = 1 then 1 else 0
    have hagree : ∀ j ∈ H, xA j = xB j := by
      intro j hj
      have hj1 : j ≠ 1 := fun h => h1 (h ▸ hj)
      simp [xA, xB, hj1]
    have hidx := honly xA xB hagree 1
    have hA : innerOddIndex xA 1 = 3 := by
      have hx : xA 1 ≤ 0 := by simp [xA]
      unfold innerOddIndex anchorSplitIndex innerOddLow
      rw [ite_eq_left hx]
      rfl
    have hB : innerOddIndex xB 1 = 5 := by
      have hx : ¬ xB 1 ≤ 0 := by simp [xB]
      unfold innerOddIndex anchorSplitIndex innerOddHigh
      rw [ite_eq_right hx]
      rfl
    have h35 : (3 : ℕ) = 5 := by
      rw [← hA, hidx, hB]
    exact absurd h35 (by decide)

lemma rankCount_zero_of_zero {N : ℕ} {x : ℕ → ℝ} (h0 : x 0 = 0) :
    rankCount N x 0 = 0 := by
  rw [rankCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro i _ hlt
  rcases hlt with hlt | ⟨_, hi⟩
  · have hneg : |x i| < 0 := by simpa [h0, abs_zero] using hlt
    exact not_lt.mpr (abs_nonneg (x i)) hneg
  · exact Nat.not_lt_zero i hi

/-- The anchor readout is not the `n` smallest absolute values. Slot `0` is
coordinate `1`, which need not be a window minimum. -/
theorem innerOddRead_ne_smallAbsRead (N : ℕ) : innerOddRead ≠ smallAbsRead N := by
  intro h
  let x : ℕ → ℝ := fun j => if j = 1 then 2 else 0
  have h0 := congrFun (congrFun h x) 0
  have hleft : innerOddRead x 0 = 2 := by
    have hx : ¬ x 1 ≤ 0 := by simp [x]
    rw [innerOddRead, anchorSplitRead, anchorSplitIndex, ite_eq_right hx, innerOddHigh]
    simp [x]
  have hidx : smallAbsIndex N 0 x = 0 :=
    smallAbsIndex_eq_of_rank (Nat.zero_le N) (Nat.zero_le N)
      (rankCount_zero_of_zero (by simp [x]))
  have hright : smallAbsRead N x 0 = 0 := by
    simp [smallAbsRead, hidx, x]
  have h20 : (2 : ℝ) = 0 := by
    rw [← hleft, h0, hright]
  exact absurd h20 (by norm_num)

/-- The same witness separates the readout from the spike-dropped block. -/
theorem innerOddRead_ne_spikeDropRead (N : ℕ) : innerOddRead ≠ spikeDropRead N := by
  rw [spikeDropRead_eq_smallAbsRead]
  exact innerOddRead_ne_smallAbsRead N

/-- On `evenSpike`, the inner-odd readout is a centered sample and
`convSampleNpmle` converges in probability to the shared weights. Every even
coefficient equals `1`. The branch is the sign of the selected anchor. -/
theorem tendsto_measureReal_convSampleNpmle_of_innerOdd (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (innerOddRead x)) w})
      atTop (𝓝 0) := by
  simpa [innerOddRead] using
    tendsto_measureReal_convSampleNpmle_of_anchorSplit (β := evenSpike) hv hs hpos hw
      (anchor := 1) (fun _ => innerOddLow) (fun _ => innerOddHigh)
      (fun _ => innerOddLow_injective) (fun _ => innerOddHigh_injective)
      (fun _ => innerOddLow_zero) (fun _ => innerOddHigh_zero)
      (fun _ i => evenSpike_innerOddLow_zero i)
      (fun _ i => evenSpike_innerOddHigh_zero i) hε

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
