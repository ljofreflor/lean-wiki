/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactive

/-!
# Upper-median fast-grid penalty on a growing window

On the window `0, …, N`, the upper-median rule places rate `1` at every index
whose absolute value is strictly above `windowAbsMedian N x`, and the fast cap
`nScale * fastLevel A n + 1` at every other index. The rule reads the window
and is not given the active index.

The rule is neither the lower-median rule nor the smallest-index maximizer. On
a constant sample no index is above the median (`growingMedLarge_const`), and
on a spike sample a zero that is at most the spike is not selected
(`growingMedLarge_misses_dominated`).

Separation still fails. If the penalty covers the first `n` zero coordinates and
keeps one nonzero coefficient `jStar`, then either `|x jStar|` exceeds the fast
level, or `jStar` is above the median and every covered zero in the window is
at most `|x jStar|`: a covered zero strictly above `|x jStar|` is itself above
the median, receives rate `1`, and so cannot be excluded. Both events have
probability tending to `0` (`tendsto_measureReal_growingMedUpperPenalty_sep`).
The values are not conditioned on a slab.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ENNReal NNReal BigOperators

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

/-- Index of the window `0, …, N` whose absolute value is strictly above the
window median. -/
def growingMedLarge (N : ℕ) (x : ℕ → ℝ) (j : ℕ) : Prop :=
  j ≤ N ∧ windowAbsMedian N x < |x j|

/-- On a constant sample no index is strictly above the window median. -/
lemma growingMedLarge_const (N j : ℕ) (c : ℝ) :
    ¬ growingMedLarge N (fun _ => c) j := by
  rintro ⟨-, h⟩
  have hmed : windowAbsMedian N (fun _ => c) = |c| := by
    simp [windowAbsMedian]
  rw [hmed] at h
  exact lt_irrefl _ h

/-- A coordinate that is at most a selected coordinate need not be selected:
on a spike sample the spike is above the median and every other index of the
window, whose value `0` is at most the spike, is not. -/
theorem growingMedLarge_misses_dominated {N k j : ℕ} (hk : k ≤ N) (hN : 1 ≤ N)
    (hjk : j ≠ k) {a : ℝ} (ha : 0 < a) :
    let x : ℕ → ℝ := fun i => if i = k then a else 0
    growingMedLarge N x k ∧ |x j| ≤ |x k| ∧ ¬ growingMedLarge N x j := by
  intro x
  have hmed : windowAbsMedian N x = 0 := windowAbsMedian_spike hk hN ha
  have hxk : x k = a := by simp [x]
  have hxj : x j = 0 := by simp [x, hjk]
  refine ⟨⟨hk, ?_⟩, ?_, ?_⟩
  · rw [hmed, hxk, abs_of_pos ha]
    exact ha
  · rw [hxk, hxj, abs_zero]
    exact abs_nonneg a
  · rintro ⟨-, h⟩
    rw [hmed, hxj, abs_zero] at h
    exact lt_irrefl _ h

/-- Penalty `1` at every window index strictly above the median, and the fast
cap at every other index. -/
noncomputable def growingMedUpperPenalty (nScale A : ℝ) (n N : ℕ)
    (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if growingMedLarge N x j then 1 else nScale * fastLevel A n + 1

lemma growingMedUpperPenalty_of_large {nScale A : ℝ} {n N : ℕ} {x : ℕ → ℝ} {j : ℕ}
    (hj : growingMedLarge N x j) :
    growingMedUpperPenalty nScale A n N x j = 1 := by
  unfold growingMedUpperPenalty
  simp [hj]

lemma growingMedUpperPenalty_of_not_large {nScale A : ℝ} {n N : ℕ} {x : ℕ → ℝ}
    {j : ℕ} (hj : ¬ growingMedLarge N x j) :
    growingMedUpperPenalty nScale A n N x j = nScale * fastLevel A n + 1 := by
  unfold growingMedUpperPenalty
  simp [hj]

/-- Deterministic core: if the upper-median penalty excludes every covered
zero and keeps `jStar` while `jStar` is above the median, then every covered
zero of the window is at most `|x jStar|`. -/
lemma growingMedUpper_zero_le_active {nScale A : ℝ} (hnScale : 0 < nScale)
    {n N : ℕ} {x : ℕ → ℝ} {ι : ℕ → ℕ} {jStar : ℕ}
    (hcover : ∀ i ∈ Finset.range n,
      nScale * |x (ι i)| ≤ growingMedUpperPenalty nScale A n N x (ι i))
    (hkeep : growingMedUpperPenalty nScale A n N x jStar < nScale * |x jStar|)
    (hlarge : growingMedLarge N x jStar)
    {i : ℕ} (hi : i ∈ Finset.range n) (hιN : ι i ≤ N) :
    |x (ι i)| ≤ |x jStar| := by
  by_contra hgt
  have hlt : |x jStar| < |x (ι i)| := not_le.mp hgt
  have hiLarge : growingMedLarge N x (ι i) := ⟨hιN, hlarge.2.trans hlt⟩
  have hcov := hcover i hi
  rw [growingMedUpperPenalty_of_large hiLarge] at hcov
  rw [growingMedUpperPenalty_of_large hlarge] at hkeep
  have hmul := mul_lt_mul_of_pos_left hlt hnScale
  linarith

/-- The upper-median fast penalty covers the first `n` zero coordinates and
excludes one nonzero coefficient with probability tending to `0` when the
window length tends to infinity. The penalty is not given `jStar`; the values
are not conditioned on a slab. -/
theorem tendsto_measureReal_growingMedUpperPenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hnScale : 0 < nScale)
    {A : ℝ} (hA : 0 ≤ A) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              growingMedUpperPenalty nScale A n (N n) x (ι i)) ∧
          growingMedUpperPenalty nScale A n (N n) x jStar < nScale * |x jStar|})
      atTop (𝓝 0) := by
  have : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  have : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hle := tendsto_measureReal_zeroMax_le_active hv hs hpos hw hι hzero hj
  have htail := tendsto_measureReal_coord_abs_gt (v := v) hs hpos hw β jStar
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  have hhalf : 0 < ε / 2 := half_pos hε
  obtain ⟨m, hm⟩ := (Metric.tendsto_atTop.mp hle) (ε / 2) hhalf
  obtain ⟨T, hT⟩ := (Metric.tendsto_atTop.mp htail) (ε / 2) hhalf
  obtain ⟨n0, hn0⟩ := eventually_atTop.mp (eventually_window_covers_prefix (ι := ι) hN m)
  refine ⟨max n0 (max m T), fun n hn => ?_⟩
  have hn0n : n0 ≤ n := le_trans (le_max_left _ _) hn
  have hmn : m ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hTn : T ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hlevel : (T : ℝ) ≤ fastLevel A n := by
    have hcast : (T : ℝ) ≤ (n : ℝ) := by exact_mod_cast hTn
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hsq : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 2 := by nlinarith
    have hmul : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ 2 * (A + 1) := by
      have hnn : 0 ≤ ((n : ℝ) + 1) ^ 2 := by positivity
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hnn
    unfold fastLevel
    linarith
  set Sep : Set (ℕ → ℝ) :=
    {x | (∀ i ∈ Finset.range n,
        nScale * |x (ι i)| ≤ growingMedUpperPenalty nScale A n (N n) x (ι i)) ∧
      growingMedUpperPenalty nScale A n (N n) x jStar < nScale * |x jStar|}
  set Dom : Set (ℕ → ℝ) := {x | ∀ i ∈ Finset.range m, |x (ι i)| ≤ |x jStar|}
  have hsub : Sep ⊆ Dom ∪ {x | (T : ℝ) < |x jStar|} := by
    intro x hx
    by_cases hlarge : growingMedLarge (N n) x jStar
    · left
      intro i hi
      have hin : i ∈ Finset.range n :=
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hmn)
      exact growingMedUpper_zero_le_active hnScale hx.1 hx.2 hlarge hin (hn0 n hn0n i hi)
    · right
      have hexcl := hx.2
      rw [growingMedUpperPenalty_of_not_large hlarge] at hexcl
      have hfast : fastLevel A n < |x jStar| := by
        by_contra hleAbs
        have habs : |x jStar| ≤ fastLevel A n := not_lt.mp hleAbs
        have hmul := mul_le_mul_of_nonneg_left habs hnScale.le
        linarith
      exact lt_of_le_of_lt hlevel hfast
  have hsepLe := measureReal_mono (μ := designLaw β v s w) hsub (measure_ne_top _ _)
  have hunion := measureReal_union_le (μ := designLaw β v s w)
    Dom {x | (T : ℝ) < |x jStar|}
  have hDomε : (designLaw β v s w).real Dom < ε / 2 := by
    have hdist := hm m le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hdist
  have hTailε : (designLaw β v s w).real {x | (T : ℝ) < |x jStar|} < ε / 2 := by
    have hdist := hT T le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hdist
  have hsep0 : 0 ≤ (designLaw β v s w).real Sep := measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsep0]
  linarith

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
