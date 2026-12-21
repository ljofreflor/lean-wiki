/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveUpper

/-!
# Upward-closed fast-grid penalties on a growing window

The upper-median obstruction uses only that the set receiving rate `1` is
upward closed in absolute value on the window `0, …, N`. This module records
that property and the separation theorem for every fast-cap penalty with it.

`growingMedLarge` is upward closed, and so is `windowTopKeep K`, the set of
window indices with fewer than `K` strictly larger absolute values. On
`0, 1, 2, 3` the upper median keeps index `2` and top-`1` does not, so the
class is strictly larger than the upper median.

If `N n → ∞`, every such penalty covers the first `n` zero coordinates and
excludes one fixed nonzero coefficient with probability tending to `0`. The
penalty is not given the active index, and the coordinate values are not
conditioned on a slab. A keep-set that is not upward closed, such as a band
between two window quantiles, is not this theorem.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ENNReal NNReal BigOperators

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

/-- `keep` is upward closed in absolute value on the window `0, …, N`. -/
def absUpwardClosed (N : ℕ) (keep : (ℕ → ℝ) → ℕ → Prop) : Prop :=
  ∀ x j k, keep x j → j ≤ N → k ≤ N → |x j| < |x k| → keep x k

/-- Rate `1` on `keep`, and the fast cap at every other index. -/
noncomputable def upwardClosedPenalty (keep : (ℕ → ℝ) → ℕ → Prop)
    (nScale A : ℝ) (n : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if keep x j then 1 else nScale * fastLevel A n + 1

lemma upwardClosedPenalty_of_keep {keep : (ℕ → ℝ) → ℕ → Prop} {nScale A : ℝ}
    {n : ℕ} {x : ℕ → ℝ} {j : ℕ} (hj : keep x j) :
    upwardClosedPenalty keep nScale A n x j = 1 := by
  unfold upwardClosedPenalty
  simp [hj]

lemma upwardClosedPenalty_of_not_keep {keep : (ℕ → ℝ) → ℕ → Prop} {nScale A : ℝ}
    {n : ℕ} {x : ℕ → ℝ} {j : ℕ} (hj : ¬ keep x j) :
    upwardClosedPenalty keep nScale A n x j = nScale * fastLevel A n + 1 := by
  unfold upwardClosedPenalty
  simp [hj]

/-- The upper-median keep-set is upward closed on its window. -/
lemma growingMedLarge_absUpwardClosed (N : ℕ) :
    absUpwardClosed N (growingMedLarge N) := by
  intro x j k hj _ hkN hlt
  exact ⟨hkN, hj.2.trans hlt⟩

lemma growingMedUpperPenalty_eq_upwardClosedPenalty (nScale A : ℝ) (n N : ℕ)
    (x : ℕ → ℝ) (j : ℕ) :
    growingMedUpperPenalty nScale A n N x j =
      upwardClosedPenalty (growingMedLarge N) nScale A n x j := by
  unfold growingMedUpperPenalty upwardClosedPenalty
  rfl

/-- Indices of `0, …, N` whose absolute value is strictly above `|x j|`. -/
def windowStrictlyAbove (N : ℕ) (x : ℕ → ℝ) (j : ℕ) : Finset ℕ :=
  (Finset.range (N + 1)).filter fun i => |x j| < |x i|

/-- `j` is among the top `K` absolute values on `0, …, N`: fewer than `K`
window indices are strictly larger. Ties are kept together. -/
def windowTopKeep (K N : ℕ) (x : ℕ → ℝ) (j : ℕ) : Prop :=
  j ≤ N ∧ (windowStrictlyAbove N x j).card < K

/-- Top-`K` is upward closed: a strictly larger window index has a strictly
smaller set of indices above it. -/
lemma windowTopKeep_absUpwardClosed (K N : ℕ) :
    absUpwardClosed N (windowTopKeep K N) := by
  intro x j k hj _ hkN hlt
  refine ⟨hkN, ?_⟩
  have hsub : windowStrictlyAbove N x k ⊆ windowStrictlyAbove N x j := by
    intro i hi
    simp only [windowStrictlyAbove, Finset.mem_filter] at hi ⊢
    exact ⟨hi.1, hlt.trans hi.2⟩
  have hkmem : k ∈ windowStrictlyAbove N x j := by
    simp only [windowStrictlyAbove, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_of_le hkN, hlt⟩
  have hnot : k ∉ windowStrictlyAbove N x k := by
    intro hk
    simp only [windowStrictlyAbove, Finset.mem_filter] at hk
    exact lt_irrefl _ hk.2
  have hne : windowStrictlyAbove N x k ≠ windowStrictlyAbove N x j := by
    intro heq
    exact hnot (heq ▸ hkmem)
  have hcard : (windowStrictlyAbove N x k).card < (windowStrictlyAbove N x j).card :=
    lt_of_le_of_ne (Finset.card_le_card hsub) fun hce =>
      hne (Finset.eq_of_subset_of_card_le hsub (le_of_eq hce.symm))
  exact hcard.trans hj.2

/-- On `0, 1, 2, 3` the lower median of the absolute values is `1`. -/
lemma windowAbsMedian_id_three :
    windowAbsMedian 3 (fun i : ℕ => (i : ℝ)) = 1 := by
  let x : ℕ → ℝ := fun i => (i : ℝ)
  have hcard : ∀ k : ℕ, k ≤ 3 → windowCardLe 3 x (k : ℝ) = k + 1 := by
    intro k hk
    unfold windowCardLe
    have hfilter :
        (Finset.range (3 + 1)).filter (fun i => |x i| ≤ (k : ℝ)) =
          Finset.range (k + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range, x]
      constructor
      · intro hi
        rw [abs_of_nonneg (Nat.cast_nonneg i)] at hi
        exact Nat.lt_succ_of_le (Nat.cast_le.mp hi.2)
      · intro hi
        have hik : i ≤ k := Nat.lt_succ_iff.mp hi
        refine ⟨Nat.lt_succ_of_le (hik.trans hk), ?_⟩
        rw [abs_of_nonneg (Nat.cast_nonneg i)]
        exact_mod_cast hik
    rw [hfilter, Finset.card_range]
  have hspec := windowMedianIndex_spec 3 x
  have hmem1 : (1 : ℕ) ∈ windowMedianCandIdx 3 x := by
    simp only [windowMedianCandIdx, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hc : windowCardLe 3 x |x 1| = 2 := by
      have habs : |x 1| = (1 : ℝ) := abs_of_nonneg (Nat.cast_nonneg (1 : ℕ))
      rw [habs]
      exact hcard 1 (by omega)
    rw [hc]
    omega
  have hle : windowAbsMedian 3 x ≤ 1 := by
    have hmin := hspec.2 1 hmem1
    have habs : |x 1| = 1 := abs_of_nonneg (Nat.cast_nonneg (1 : ℕ))
    simpa [habs] using hmin
  have hge : 1 ≤ windowAbsMedian 3 x := by
    by_contra hlt
    have hlt' : windowAbsMedian 3 x < 1 := not_le.mp hlt
    have hidx := hspec.1
    simp only [windowMedianCandIdx, Finset.mem_filter, Finset.mem_range] at hidx
    have habs : windowAbsMedian 3 x = (windowMedianIndex 3 x : ℝ) := by
      simp only [windowAbsMedian, x]
      exact abs_of_nonneg (Nat.cast_nonneg _)
    have hidx0 : windowMedianIndex 3 x = 0 := by
      have : (windowMedianIndex 3 x : ℝ) < 1 := by simpa [habs] using hlt'
      have : windowMedianIndex 3 x < 1 := by exact_mod_cast this
      omega
    rw [hidx0] at hidx
    have habs0 : |x 0| = (0 : ℝ) := abs_of_nonneg (Nat.cast_nonneg (0 : ℕ))
    rw [habs0] at hidx
    have hc0 : windowCardLe 3 x (0 : ℝ) = 1 := hcard 0 (by omega)
    rw [hc0] at hidx
    exact lt_irrefl _ hidx.2
  linarith

/-- Top-`1` on `0, 1, 2, 3` keeps the maximum and drops index `2`, which the
upper median keeps. The two keep-sets are not the same predicate. -/
theorem windowTopKeep_ne_growingMedLarge :
    ¬ (∀ N x j, windowTopKeep 1 N x j ↔ growingMedLarge N x j) := by
  let x : ℕ → ℝ := fun i => (i : ℝ)
  intro h
  have hmed : windowAbsMedian 3 x = 1 := windowAbsMedian_id_three
  have hlarge : growingMedLarge 3 x 2 := by
    refine ⟨by omega, ?_⟩
    rw [hmed, abs_of_nonneg (Nat.cast_nonneg (2 : ℕ))]
    norm_num
  have hnot : ¬ windowTopKeep 1 3 x 2 := by
    intro htop
    have hfilter : windowStrictlyAbove 3 x 2 = {3} := by
      ext i
      simp only [windowStrictlyAbove, Finset.mem_filter, Finset.mem_range,
        Finset.mem_singleton, x]
      constructor
      · intro hi
        rw [abs_of_nonneg (Nat.cast_nonneg (2 : ℕ))] at hi
        rw [abs_of_nonneg (Nat.cast_nonneg i)] at hi
        have hi2 : 2 < i := by exact_mod_cast hi.2
        have hi4 : i < 4 := hi.1
        omega
      · intro hi
        subst hi
        refine ⟨by omega, ?_⟩
        rw [abs_of_nonneg (Nat.cast_nonneg (2 : ℕ)),
          abs_of_nonneg (Nat.cast_nonneg (3 : ℕ))]
        norm_num
    have hcard : (windowStrictlyAbove 3 x 2).card < 1 := htop.2
    rw [hfilter, Finset.card_singleton] at hcard
    exact lt_irrefl _ hcard
  exact hnot ((h 3 x 2).mpr hlarge)

/-- On the same sample, top-`1` keeps the maximum. -/
theorem windowTopKeep_id_three_max :
    windowTopKeep 1 3 (fun i : ℕ => (i : ℝ)) 3 := by
  let x : ℕ → ℝ := fun i => (i : ℝ)
  refine ⟨by omega, ?_⟩
  have hempty : windowStrictlyAbove 3 x 3 = ∅ := by
    ext i
    simp only [windowStrictlyAbove, Finset.mem_filter, Finset.mem_range, x]
    constructor
    · intro hi
      rw [abs_of_nonneg (Nat.cast_nonneg (3 : ℕ))] at hi
      rw [abs_of_nonneg (Nat.cast_nonneg i)] at hi
      have hi3 : 3 < i := by exact_mod_cast hi.2
      have hi4 : i < 4 := hi.1
      omega
    · intro hi
      simp at hi
  rw [hempty]
  simp

/-- Penalty `1` on the top-`K` window indices, and the fast cap elsewhere. -/
noncomputable def windowTopPenalty (K : ℕ) (nScale A : ℝ) (n N : ℕ)
    (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  upwardClosedPenalty (windowTopKeep K N) nScale A n x j

/-- An index strictly past the window is not a top-`K` index, so it carries
the fast cap. -/
lemma windowTopPenalty_outside {K : ℕ} {nScale A : ℝ} {n N : ℕ} {x : ℕ → ℝ} :
    windowTopPenalty K nScale A n N x (N + 1) = nScale * fastLevel A n + 1 := by
  have hnot : ¬ windowTopKeep K N x (N + 1) := by
    intro hj
    exact Nat.not_succ_le_self N hj.1
  simpa [windowTopPenalty] using
    upwardClosedPenalty_of_not_keep (keep := windowTopKeep K N) hnot

/-- The outside index of a top-`K` penalty exceeds every fixed bound for a
large enough sample size, so the penalty is not valued in one fixed finite
rate set. -/
theorem exists_windowTopPenalty_outside_gt {K : ℕ} {nScale A B : ℝ}
    (hn : 0 < nScale) (hA : 0 ≤ A) (N : ℕ → ℕ) :
    ∃ n, B < windowTopPenalty K nScale A n (N n) (fun _ => (0 : ℝ)) (N n + 1) := by
  let n0 : ℕ := max 1 (Nat.ceil ((max B 0) / nScale))
  have hnbig : (max B 0) / nScale ≤ (n0 : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 (Nat.ceil _))
  have hscale : max B 0 ≤ nScale * (n0 : ℝ) := by
    have hmul : max B 0 = max B 0 / nScale * nScale := by field_simp
    have hstep : max B 0 / nScale * nScale ≤ (n0 : ℝ) * nScale :=
      mul_le_mul_of_nonneg_right hnbig hn.le
    linarith
  have hgt : max B 0 < nScale * fastLevel A n0 + 1 := by
    have hone : (1 : ℝ) ≤ (n0 : ℝ) := by exact_mod_cast (le_max_left 1 _)
    have hpow : (n0 : ℝ) < ((n0 : ℝ) + 1) ^ 2 := by nlinarith
    have hmul : nScale * (n0 : ℝ) < nScale * ((n0 : ℝ) + 1) ^ 2 :=
      mul_lt_mul_of_pos_left hpow hn
    have hA1 : (1 : ℝ) ≤ A + 1 := by linarith
    have hbig : nScale * ((n0 : ℝ) + 1) ^ 2 ≤
        nScale * ((n0 : ℝ) + 1) ^ 2 * (A + 1) := by
      have hnonneg : 0 ≤ nScale * ((n0 : ℝ) + 1) ^ 2 := mul_nonneg hn.le (sq_nonneg _)
      simpa [mul_one] using mul_le_mul_of_nonneg_left hA1 hnonneg
    have hlt : nScale * (n0 : ℝ) < nScale * fastLevel A n0 := by
      unfold fastLevel
      have hassoc : nScale * ((n0 : ℝ) + 1) ^ 2 * (A + 1) =
          nScale * (((n0 : ℝ) + 1) ^ 2 * (A + 1)) := by ring
      rw [← hassoc]
      exact hmul.trans_le hbig
    linarith
  refine ⟨n0, ?_⟩
  rw [windowTopPenalty_outside]
  exact (le_max_left B 0).trans_lt hgt

/-- If an upward-closed fast-cap penalty keeps `jStar` inside the window and
excludes a covered zero, that zero is at most `|x jStar|`. A strictly larger
covered zero would be kept and could not satisfy both inequalities. -/
lemma upwardClosed_zero_le_active {keep : (ℕ → ℝ) → ℕ → Prop} {N : ℕ}
    (hup : absUpwardClosed N keep) {nScale A : ℝ} (hnScale : 0 < nScale)
    {n : ℕ} {x : ℕ → ℝ} {ι : ℕ → ℕ} {jStar : ℕ}
    (hcover : ∀ i ∈ Finset.range n,
      nScale * |x (ι i)| ≤ upwardClosedPenalty keep nScale A n x (ι i))
    (hkeep : upwardClosedPenalty keep nScale A n x jStar < nScale * |x jStar|)
    (hsel : keep x jStar) (hjN : jStar ≤ N)
    {i : ℕ} (hi : i ∈ Finset.range n) (hιN : ι i ≤ N) :
    |x (ι i)| ≤ |x jStar| := by
  by_contra hgt
  have hlt : |x jStar| < |x (ι i)| := not_le.mp hgt
  have hiKeep : keep x (ι i) := hup x jStar (ι i) hsel hjN hιN hlt
  have hcov := hcover i hi
  rw [upwardClosedPenalty_of_keep hiKeep] at hcov
  rw [upwardClosedPenalty_of_keep hsel] at hkeep
  have hmul := mul_lt_mul_of_pos_left hlt hnScale
  linarith

/-- Every upward-closed fast-cap penalty covers the first `n` zero coordinates
and excludes one nonzero coefficient with probability tending to `0` when the
window length tends to infinity. `keep n` is not given `jStar`. The coordinate
values are not conditioned on a slab. -/
theorem tendsto_measureReal_upwardClosedPenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hnScale : 0 < nScale)
    {A : ℝ} (hA : 0 ≤ A) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop)
    (keep : ℕ → (ℕ → ℝ) → ℕ → Prop)
    (hup : ∀ n, absUpwardClosed (N n) (keep n)) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              upwardClosedPenalty (keep n) nScale A n x (ι i)) ∧
          upwardClosedPenalty (keep n) nScale A n x jStar < nScale * |x jStar|})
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
  obtain ⟨nStar, hnStar⟩ := eventually_atTop.mp
    (hN (show ∀ᶠ n : ℕ in atTop, jStar ≤ n from eventually_ge_atTop jStar))
  refine ⟨max nStar (max n0 (max m T)), fun n hn => ?_⟩
  have hnS : nStar ≤ n := (le_max_left _ _).trans hn
  have hn0n : n0 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hmn : m ≤ n :=
    (le_max_left _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hTn : T ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hn))
  have hjN : jStar ≤ N n := hnStar n hnS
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
        nScale * |x (ι i)| ≤ upwardClosedPenalty (keep n) nScale A n x (ι i)) ∧
      upwardClosedPenalty (keep n) nScale A n x jStar < nScale * |x jStar|}
  set Dom : Set (ℕ → ℝ) := {x | ∀ i ∈ Finset.range m, |x (ι i)| ≤ |x jStar|}
  have hsub : Sep ⊆ Dom ∪ {x | (T : ℝ) < |x jStar|} := by
    intro x hx
    by_cases hsel : keep n x jStar
    · left
      intro i hi
      have hin : i ∈ Finset.range n :=
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hmn)
      exact upwardClosed_zero_le_active (hup n) hnScale hx.1 hx.2 hsel hjN hin
        (hn0 n hn0n i hi)
    · right
      have hexcl := hx.2
      rw [upwardClosedPenalty_of_not_keep hsel] at hexcl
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

/-- The upper-median fast penalty is the upward-closed penalty of
`growingMedLarge`, so its separation probability tends to `0`. -/
theorem tendsto_measureReal_growingMedUpperPenalty_sep_of_upwardClosed
    (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι)
    (hzero : ∀ i, β (ι i) = 0) {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ}
    (hnScale : 0 < nScale) {A : ℝ} (hA : 0 ≤ A) {N : ℕ → ℕ}
    (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤
              growingMedUpperPenalty nScale A n (N n) x (ι i)) ∧
          growingMedUpperPenalty nScale A n (N n) x jStar < nScale * |x jStar|})
      atTop (𝓝 0) := by
  simpa [growingMedUpperPenalty_eq_upwardClosedPenalty] using
    tendsto_measureReal_upwardClosedPenalty_sep hv hs hpos hw hι hzero hj hnScale hA hN
      (fun n => growingMedLarge (N n)) (fun n => growingMedLarge_absUpwardClosed (N n))

/-- Top-`K` by absolute value on a growing window is upward closed, so the same
separation probability tends to `0`. `K` may depend on nothing in the sample.
The penalty is not given `jStar`. -/
theorem tendsto_measureReal_windowTopPenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hnScale : 0 < nScale)
    {A : ℝ} (hA : 0 ≤ A) (K : ℕ) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤ windowTopPenalty K nScale A n (N n) x (ι i)) ∧
          windowTopPenalty K nScale A n (N n) x jStar < nScale * |x jStar|})
      atTop (𝓝 0) := by
  simpa [windowTopPenalty] using
    tendsto_measureReal_upwardClosedPenalty_sep hv hs hpos hw hι hzero hj hnScale hA hN
      (fun n => windowTopKeep K (N n)) (fun n => windowTopKeep_absUpwardClosed K (N n))

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
