/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveBand
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.Moments.Variance
import Mathlib.Tactic.IntervalCases
import Mathlib.Topology.Order.IntermediateValue

/-!
# Smallest label inside a growing-window quantile band

On the window `0, …, N`, rate `1` sits only at the smallest index whose absolute
value lies strictly above `windowAbsMedian` and at most `windowAbsUpper`. Every
other index carries the fast cap. The penalty is not given the active index.

The rate-`1` set is not upward closed: on `0, 1, 2, 3, 4` the band is the
singleton `{3}`, so the smallest label drops the strictly larger index `4`.
It is not invariant under swaps of two indices inside the window: on a sample
whose band is `{1, 2}` with equal absolute values, swapping those indices does
not move the penalty.

Separation does not tend to `0` for every design. If every coefficient except
index `0` is zero, the window is `0, …, n`, and the scale `nScale` is larger
than the reciprocal of a fixed positive quantile gap of the centered law, the
probability of covering the first `n` zeros and excluding index `0` stays
bounded away from `0`. The argument is a binomial count of centered absolute
values, Chebyshev's inequality, and one shifted coordinate in a fixed interval
of positive mass. Coordinate values are not conditioned on a slab.

This does not transfer unconditionally centered `convSampleNpmle`. The rate-`1`
set is a single index. The selection-agreement hypothesis is not discharged.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ENNReal NNReal BigOperators

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

set_option linter.style.haveILetI false

/-- The smallest index of `0, …, N` that lies in the quantile band. -/
def bandMinLabel (N : ℕ) (x : ℕ → ℝ) (j : ℕ) : Prop :=
  quantileBand N x j ∧ ∀ i, quantileBand N x i → j ≤ i

/-- Penalty `1` at the smallest label in the quantile band, and the fast cap
at every other index. -/
noncomputable def bandMinPenalty (nScale A : ℝ) (n N : ℕ)
    (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if bandMinLabel N x j then 1 else nScale * fastLevel A n + 1

lemma bandMinPenalty_of_label {nScale A : ℝ} {n N : ℕ} {x : ℕ → ℝ} {j : ℕ}
    (hj : bandMinLabel N x j) :
    bandMinPenalty nScale A n N x j = 1 := by
  unfold bandMinPenalty
  simp [hj]

lemma bandMinPenalty_of_not_label {nScale A : ℝ} {n N : ℕ} {x : ℕ → ℝ} {j : ℕ}
    (hj : ¬ bandMinLabel N x j) :
    bandMinPenalty nScale A n N x j = nScale * fastLevel A n + 1 := by
  unfold bandMinPenalty
  simp [hj]

lemma bandMinPenalty_outside {nScale A : ℝ} {n N : ℕ} {x : ℕ → ℝ} :
    bandMinPenalty nScale A n N x (N + 1) = nScale * fastLevel A n + 1 := by
  have hnot : ¬ bandMinLabel N x (N + 1) := by
    intro hj
    exact Nat.not_succ_le_self N hj.1.1
  exact bandMinPenalty_of_not_label hnot

/-- The outside index exceeds every fixed bound for a large enough sample size. -/
theorem exists_bandMinPenalty_outside_gt {nScale A B : ℝ}
    (hn : 0 < nScale) (hA : 0 ≤ A) (N : ℕ → ℕ) :
    ∃ n, B < bandMinPenalty nScale A n (N n) (fun _ => (0 : ℝ)) (N n + 1) := by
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
  rw [bandMinPenalty_outside]
  exact (le_max_left B 0).trans_lt hgt

lemma quantileBand_id_four_iff (j : ℕ) :
    quantileBand 4 (fun i : ℕ => (i : ℝ)) j ↔ j = 3 := by
  let x : ℕ → ℝ := fun i => (i : ℝ)
  constructor
  · intro h
    have hj : j ≤ 4 := h.1
    have hmed := h.2.1
    rw [windowAbsMedian_id_four] at hmed
    have habs : |x j| = (j : ℝ) := abs_of_nonneg (Nat.cast_nonneg _)
    have hgt : (2 : ℝ) < (j : ℝ) := by simpa [x, habs] using hmed
    have hj2 : 2 < j := by exact_mod_cast hgt
    have hne4 : j ≠ 4 := by
      intro h4
      have hup := h.2.2
      rw [windowAbsUpper_id_four] at hup
      subst h4
      simp [x, windowAbsUpper_id_four] at hup
      norm_num at hup
    omega
  · intro hj
    subst hj
    refine ⟨by omega, ?_, ?_⟩
    · simp [x, windowAbsMedian_id_four]
      norm_num
    · simp [x, windowAbsUpper_id_four]

lemma bandMinLabel_id_four_iff (j : ℕ) :
    bandMinLabel 4 (fun i : ℕ => (i : ℝ)) j ↔ j = 3 := by
  constructor
  · intro h
    exact (quantileBand_id_four_iff j).1 h.1
  · intro hj
    subst hj
    refine ⟨(quantileBand_id_four_iff 3).2 rfl, ?_⟩
    intro i hi
    have := (quantileBand_id_four_iff i).1 hi
    omega

/-- On `0, 1, 2, 3, 4` the smallest band label is `3`, and index `4` is larger
and is not kept. -/
theorem bandMin_not_absUpwardClosed :
    ¬ absUpwardClosed 4 (bandMinLabel 4) := by
  intro h
  let x : ℕ → ℝ := fun i => (i : ℝ)
  have h3 : bandMinLabel 4 x 3 := (bandMinLabel_id_four_iff 3).2 rfl
  have hnot4 : ¬ bandMinLabel 4 x 4 := by
    intro h4
    have := (bandMinLabel_id_four_iff 4).1 h4
    omega
  have hlt : |x 3| < |x 4| := by
    simp only [x]
    norm_num
  exact hnot4 (h x 3 4 h3 (by omega) (by omega) hlt)

/-- Window with two equal in-band absolute values at indices `1` and `2`. -/
def twoPointWindow (i : ℕ) : ℝ :=
  if i = 1 ∨ i = 2 then 3 else if i = 3 then 1 else if i = 4 then 2 else 0

lemma twoPoint_abs0 : |twoPointWindow 0| = 0 := by
  simp [twoPointWindow]

lemma twoPoint_abs1 : |twoPointWindow 1| = 3 := by
  have : twoPointWindow 1 = 3 := by simp [twoPointWindow]
  rw [this]
  exact abs_of_nonneg (by norm_num)

lemma twoPoint_abs2 : |twoPointWindow 2| = 3 := by
  have : twoPointWindow 2 = 3 := by simp [twoPointWindow]
  rw [this]
  exact abs_of_nonneg (by norm_num)

lemma twoPoint_abs3 : |twoPointWindow 3| = 1 := by
  have : twoPointWindow 3 = 1 := by simp [twoPointWindow]
  rw [this]
  exact abs_of_nonneg (by norm_num)

lemma twoPoint_abs4 : |twoPointWindow 4| = 2 := by
  have : twoPointWindow 4 = 2 := by simp [twoPointWindow]
  rw [this]
  exact abs_of_nonneg (by norm_num)

lemma twoPoint_card0 : windowCardLe 4 twoPointWindow 0 = 1 := by
  unfold windowCardLe
  have hfilter : (Finset.range (4 + 1)).filter (fun i => |twoPointWindow i| ≤ (0 : ℝ)) = {0} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hle⟩
      interval_cases i
      · rfl
      · rw [twoPoint_abs1] at hle; exact absurd hle (by norm_num)
      · rw [twoPoint_abs2] at hle; exact absurd hle (by norm_num)
      · rw [twoPoint_abs3] at hle; exact absurd hle (by norm_num)
      · rw [twoPoint_abs4] at hle; exact absurd hle (by norm_num)
    · intro hi
      rw [hi]
      exact ⟨by decide, by rw [twoPoint_abs0]⟩
  rw [hfilter]
  decide

lemma twoPoint_card1 : windowCardLe 4 twoPointWindow 1 = 2 := by
  unfold windowCardLe
  have hfilter : (Finset.range (4 + 1)).filter (fun i => |twoPointWindow i| ≤ (1 : ℝ)) = {0, 3} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hle⟩
      interval_cases i
      · simp
      · rw [twoPoint_abs1] at hle; exact absurd hle (by norm_num)
      · rw [twoPoint_abs2] at hle; exact absurd hle (by norm_num)
      · simp
      · rw [twoPoint_abs4] at hle; exact absurd hle (by norm_num)
    · intro hi
      rcases hi with rfl | rfl
      · exact ⟨by decide, by rw [twoPoint_abs0]; norm_num⟩
      · exact ⟨by decide, by rw [twoPoint_abs3]⟩
  rw [hfilter]
  decide

lemma twoPoint_card2 : windowCardLe 4 twoPointWindow 2 = 3 := by
  unfold windowCardLe
  have hfilter : (Finset.range (4 + 1)).filter (fun i => |twoPointWindow i| ≤ (2 : ℝ)) =
      {0, 3, 4} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hi, hle⟩
      interval_cases i
      · simp
      · rw [twoPoint_abs1] at hle; exact absurd hle (by norm_num)
      · rw [twoPoint_abs2] at hle; exact absurd hle (by norm_num)
      · simp
      · simp
    · intro hi
      rcases hi with rfl | rfl | rfl
      · exact ⟨by decide, by rw [twoPoint_abs0]; norm_num⟩
      · exact ⟨by decide, by rw [twoPoint_abs3]; norm_num⟩
      · exact ⟨by decide, by rw [twoPoint_abs4]⟩
  rw [hfilter]
  decide

lemma twoPoint_card3 : windowCardLe 4 twoPointWindow 3 = 5 := by
  unfold windowCardLe
  have hfilter : (Finset.range (4 + 1)).filter (fun i => |twoPointWindow i| ≤ (3 : ℝ)) =
      Finset.range (4 + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hi, _⟩
      exact hi
    · intro hi
      refine ⟨hi, ?_⟩
      interval_cases i
      · rw [twoPoint_abs0]; norm_num
      · rw [twoPoint_abs1]
      · rw [twoPoint_abs2]
      · rw [twoPoint_abs3]; norm_num
      · rw [twoPoint_abs4]; norm_num
  rw [hfilter]
  decide

/-- A count past half the window forces the median at most `t`. -/
lemma windowAbsMedian_le_of_card {N : ℕ} {x : ℕ → ℝ} {t : ℝ}
    (ht : N / 2 < windowCardLe N x t) :
    windowAbsMedian N x ≤ t := by
  let u := (Finset.range (N + 1)).filter (fun i => |x i| ≤ t)
  have hne : u.Nonempty := by
    refine Finset.card_pos.mp ?_
    have : 0 < windowCardLe N x t := Nat.lt_of_le_of_lt (Nat.zero_le _) ht
    simpa [u, windowCardLe] using this
  obtain ⟨k, hk, hmax⟩ := u.exists_max_image (fun i => |x i|) hne
  have hkf := Finset.mem_filter.mp hk
  have hsub : u ⊆ (Finset.range (N + 1)).filter (fun i => |x i| ≤ |x k|) := by
    intro i hi
    have hile := hmax i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1, hile⟩
  have hcard : windowCardLe N x t ≤ windowCardLe N x |x k| := by
    simpa [windowCardLe, u] using Finset.card_le_card hsub
  have hmem : k ∈ windowMedianCandIdx N x := by
    refine Finset.mem_filter.mpr ⟨hkf.1, ?_⟩
    exact Nat.lt_of_lt_of_le ht hcard
  exact (windowMedianIndex_spec N x).2 k hmem |>.trans hkf.2

/-- If fewer than the upper-quantile count lie strictly below `t`, the upper
cutoff is at least `t`. -/
lemma windowAbsUpper_ge_of_strict_card {N : ℕ} {x : ℕ → ℝ} {t : ℝ}
    (ht : ((Finset.range (N + 1)).filter (fun i => |x i| < t)).card ≤ (3 * N) / 4) :
    t ≤ windowAbsUpper N x := by
  by_contra hlt
  have hlt' : windowAbsUpper N x < t := not_le.mp hlt
  have hidx := (windowUpperIndex_spec N x).1
  have hcard := (Finset.mem_filter.mp hidx).2
  have habs : |x (windowUpperIndex N x)| < t := by
    simpa [windowAbsUpper] using hlt'
  have hsub : (Finset.range (N + 1)).filter
        (fun i => |x i| ≤ |x (windowUpperIndex N x)|) ⊆
      (Finset.range (N + 1)).filter (fun i => |x i| < t) := by
    intro i hi
    have hmem := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨hmem.1, lt_of_le_of_lt hmem.2 habs⟩
  have hle := Finset.card_le_card hsub
  have hle' : windowCardLe N x (windowAbsUpper N x) ≤
      ((Finset.range (N + 1)).filter (fun i => |x i| < t)).card := by
    unfold windowCardLe windowAbsUpper
    exact hle
  have hltcard : (3 * N) / 4 < windowCardLe N x (windowAbsUpper N x) := hcard
  omega

lemma twoPoint_median :
    windowAbsMedian 4 twoPointWindow = 2 := by
  have h4 : (4 : ℕ) ∈ windowMedianCandIdx 4 twoPointWindow := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [twoPoint_abs4, twoPoint_card2]
    omega
  have hle : windowAbsMedian 4 twoPointWindow ≤ 2 := by
    have hmin := (windowMedianIndex_spec 4 twoPointWindow).2 4 h4
    simpa [twoPoint_abs4] using hmin
  have hge : 2 ≤ windowAbsMedian 4 twoPointWindow := by
    by_contra hlt
    have hlt' : windowAbsMedian 4 twoPointWindow < 2 := not_le.mp hlt
    have hidx := (windowMedianIndex_spec 4 twoPointWindow).1
    set k := windowMedianIndex 4 twoPointWindow
    have hk : k ≤ 4 :=
      Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hidx).1)
    have hcard : 4 / 2 < windowCardLe 4 twoPointWindow |twoPointWindow k| :=
      (Finset.mem_filter.mp hidx).2
    have habs : |twoPointWindow k| < 2 := by simpa [windowAbsMedian, k] using hlt'
    interval_cases k
    · rw [twoPoint_abs0, twoPoint_card0] at hcard
      omega
    · rw [twoPoint_abs1] at habs
      norm_num at habs
    · rw [twoPoint_abs2] at habs
      norm_num at habs
    · rw [twoPoint_abs3, twoPoint_card1] at hcard
      omega
    · rw [twoPoint_abs4] at habs
      norm_num at habs
  linarith

lemma twoPoint_upper :
    windowAbsUpper 4 twoPointWindow = 3 := by
  have hle : windowAbsUpper 4 twoPointWindow ≤ 3 := by
    have hmem : (1 : ℕ) ∈ windowUpperCandIdx 4 twoPointWindow := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
      rw [twoPoint_abs1, twoPoint_card3]
      omega
    have hmin := (windowUpperIndex_spec 4 twoPointWindow).2 1 hmem
    simpa [twoPoint_abs1] using hmin
  have hge : 3 ≤ windowAbsUpper 4 twoPointWindow := by
    have hstrict : ((Finset.range (4 + 1)).filter (fun i => |twoPointWindow i| < 3)).card ≤
        (3 * 4) / 4 := by
      have hfilter : (Finset.range (4 + 1)).filter (fun i => |twoPointWindow i| < 3) =
          {0, 3, 4} := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hi, hlt⟩
          interval_cases i
          · simp
          · rw [twoPoint_abs1] at hlt; exact absurd hlt (by norm_num)
          · rw [twoPoint_abs2] at hlt; exact absurd hlt (by norm_num)
          · simp
          · simp
        · intro hi
          rcases hi with rfl | rfl | rfl
          · exact ⟨by decide, by rw [twoPoint_abs0]; norm_num⟩
          · exact ⟨by decide, by rw [twoPoint_abs3]; norm_num⟩
          · exact ⟨by decide, by rw [twoPoint_abs4]; norm_num⟩
      rw [hfilter]
      decide
    exact windowAbsUpper_ge_of_strict_card (N := 4) (x := twoPointWindow) (t := 3) hstrict
  linarith

lemma twoPoint_band_iff (j : ℕ) :
    quantileBand 4 twoPointWindow j ↔ j = 1 ∨ j = 2 := by
  constructor
  · intro h
    have hj : j ≤ 4 := h.1
    have hmed := h.2.1
    have hup := h.2.2
    rw [twoPoint_median] at hmed
    rw [twoPoint_upper] at hup
    interval_cases j
    · rw [twoPoint_abs0] at hmed; norm_num at hmed
    · left; rfl
    · right; rfl
    · rw [twoPoint_abs3] at hmed; norm_num at hmed
    · rw [twoPoint_abs4] at hmed; norm_num at hmed
  · intro h
    rcases h with rfl | rfl
    · refine ⟨by omega, ?_, ?_⟩
      · rw [twoPoint_median, twoPoint_abs1]; norm_num
      · rw [twoPoint_upper, twoPoint_abs1]
    · refine ⟨by omega, ?_, ?_⟩
      · rw [twoPoint_median, twoPoint_abs2]; norm_num
      · rw [twoPoint_upper, twoPoint_abs2]


lemma twoPoint_bandMin_iff (j : ℕ) :
    bandMinLabel 4 twoPointWindow j ↔ j = 1 := by
  constructor
  · intro h
    have hb := (twoPoint_band_iff j).1 h.1
    rcases hb with rfl | rfl
    · rfl
    · have h1 : quantileBand 4 twoPointWindow 1 := (twoPoint_band_iff 1).2 (Or.inl rfl)
      have := h.2 1 h1
      omega
  · intro hj
    subst hj
    refine ⟨(twoPoint_band_iff 1).2 (Or.inl rfl), ?_⟩
    intro i hi
    have hb := (twoPoint_band_iff i).1 hi
    omega

/-- The smallest label is not the whole band: indices `1` and `2` are both in
the band, and only `1` receives rate `1`. -/
theorem bandMinLabel_ne_quantileBand :
    ¬ (∀ N x j, bandMinLabel N x j ↔ quantileBand N x j) := by
  intro h
  have h2 : quantileBand 4 twoPointWindow 2 := (twoPoint_band_iff 2).2 (Or.inr rfl)
  have hnot : ¬ bandMinLabel 4 twoPointWindow 2 := by
    intro hlab
    have := (twoPoint_bandMin_iff 2).1 hlab
    omega
  exact hnot ((h 4 twoPointWindow 2).mpr h2)

theorem bandMinPenalty_not_sameValue {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n : ℕ) :
    ¬ SameValuePenalty (bandMinPenalty nScale A n 4) := by
  intro h
  have hval : twoPointWindow 1 = twoPointWindow 2 := by simp [twoPointWindow]
  have heq := h twoPointWindow twoPointWindow 1 2 hval
  have hleft : bandMinPenalty nScale A n 4 twoPointWindow 1 = 1 :=
    bandMinPenalty_of_label ((twoPoint_bandMin_iff 1).2 rfl)
  have hnot : ¬ bandMinLabel 4 twoPointWindow 2 := by
    intro hlab
    have := (twoPoint_bandMin_iff 2).1 hlab
    omega
  have hright := bandMinPenalty_of_not_label (nScale := nScale) (A := A) (n := n)
    (N := 4) (x := twoPointWindow) (j := 2) hnot
  rw [hleft, hright] at heq
  exact (fastCap_gt_one hn hA n).ne' heq.symm

/-- Swapping the two equal in-band labels does not move the penalty. -/
theorem bandMinPenalty_not_swap_window {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n : ℕ) :
    ¬ ∀ x j,
      bandMinPenalty nScale A n 4 (fun i => x (Equiv.swap 1 2 i)) j =
        bandMinPenalty nScale A n 4 x (Equiv.swap 1 2 j) := by
  intro h
  let x : ℕ → ℝ := twoPointWindow
  let σ := Equiv.swap 1 2
  have hxσ : ∀ i, x (σ i) = x i := by
    intro i
    by_cases h1 : i = 1
    · simp [x, σ, h1, twoPointWindow, Equiv.swap_apply_left]
    · by_cases h2 : i = 2
      · simp [x, σ, h2, twoPointWindow, Equiv.swap_apply_right]
      · simp [x, σ, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have heq := h x 1
  have hσ : σ 1 = 2 := Equiv.swap_apply_left 1 2
  have hleft : bandMinPenalty nScale A n 4 (fun i => x (σ i)) 1 = 1 := by
    have hfun : (fun i => x (σ i)) = x := funext hxσ
    rw [hfun]
    exact bandMinPenalty_of_label ((twoPoint_bandMin_iff 1).2 rfl)
  have hnot : ¬ bandMinLabel 4 x 2 := by
    intro hlab
    have := (twoPoint_bandMin_iff 2).1 hlab
    omega
  have hright : bandMinPenalty nScale A n 4 x 2 = nScale * fastLevel A n + 1 :=
    bandMinPenalty_of_not_label hnot
  rw [hσ, hleft, hright] at heq
  exact (fastCap_gt_one hn hA n).ne heq

theorem bandMinPenalty_not_indexEquivariant {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n : ℕ) :
    ¬ IndexEquivariant (bandMinPenalty nScale A n 4) := by
  intro h
  exact bandMinPenalty_not_swap_window hn hA n (fun x j => h (Equiv.swap 1 2) x j)

/-- Absolute cdf of one centered observation. -/
noncomputable def centeredAbsCdf (w : ℝ → ℝ) (t : ℝ) : ℝ :=
  (laplaceGaussMixtureLaw v s w (Set.Icc (-t) t)).toReal

lemma centeredAbsCdf_zero (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (hv : v ≠ 0) :
    centeredAbsCdf (v := v) (s := s) w 0 = 0 := by
  unfold centeredAbsCdf
  rw [laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw, withDensity_apply _ measurableSet_Icc]
  have hvol : volume (Set.Icc (-(0 : ℝ)) 0) = 0 := by
    simp [Real.volume_Icc]
  rw [setLIntegral_measure_zero _ _ hvol]
  simp

lemma centeredAbsCdf_mono {w : ℝ → ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (hw : isProbWeight s w) {s0 t : ℝ} (hs0 : 0 ≤ s0) (ht : s0 ≤ t) :
    centeredAbsCdf (v := v) (s := s) w s0 ≤ centeredAbsCdf (v := v) (s := s) w t := by
  haveI : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  unfold centeredAbsCdf
  have hsub : Set.Icc (-s0) s0 ⊆ Set.Icc (-t) t := by
    intro z hz
    exact ⟨le_trans (neg_le_neg ht) hz.1, hz.2.trans ht⟩
  exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)

lemma convDensityCeiling (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (z : ℝ) :
    finiteLaplaceGaussMixture v s w z ≤ (√(2 * π * (v : ℝ)))⁻¹ :=
  finiteLaplaceGaussMixture_le_invSqrt (v := v) hpos hw z

lemma convLaw_le_ceiling (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) {A : Set ℝ} (hA : MeasurableSet A) :
    laplaceGaussMixtureLaw v s w A ≤
      ENNReal.ofReal ((√(2 * π * (v : ℝ)))⁻¹) * (volume A) := by
  rw [laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw, withDensity_apply _ hA]
  refine (setLIntegral_mono' hA fun z _ =>
    ENNReal.ofReal_le_ofReal (convDensityCeiling hpos hw z)).trans ?_
  rw [setLIntegral_const]

lemma centeredAbsCdf_lip (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) {s0 t : ℝ} (hs0 : 0 ≤ s0) (ht : s0 ≤ t) :
    centeredAbsCdf (v := v) (s := s) w t - centeredAbsCdf (v := v) (s := s) w s0 ≤
      2 * (√(2 * π * (v : ℝ)))⁻¹ * (t - s0) := by
  let Q := laplaceGaussMixtureLaw v s w
  haveI : IsProbabilityMeasure Q := isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  set D : ℝ := (√(2 * π * (v : ℝ)))⁻¹
  have hD0 : 0 ≤ D := by
    unfold D
    exact inv_nonneg.mpr (Real.sqrt_nonneg _)
  have hsub : Set.Icc (-s0) s0 ⊆ Set.Icc (-t) t := by
    intro z hz
    exact ⟨le_trans (neg_le_neg ht) hz.1, hz.2.trans ht⟩
  have hdiff : Q (Set.Icc (-t) t \ Set.Icc (-s0) s0) =
      Q (Set.Icc (-t) t) - Q (Set.Icc (-s0) s0) :=
    measure_sdiff hsub measurableSet_Icc.nullMeasurableSet (measure_ne_top _ _)
  have hset : Set.Icc (-t) t \ Set.Icc (-s0) s0 ⊆
      Set.Icc (-t) (-s0) ∪ Set.Icc s0 t := by
    intro z hz
    simp only [Set.mem_sdiff, Set.mem_Icc, Set.mem_union] at hz ⊢
    rcases not_and_or.mp hz.2 with hlt | hgt
    · left
      exact ⟨hz.1.1, le_of_lt (not_le.mp hlt)⟩
    · right
      exact ⟨le_of_lt (not_le.mp hgt), hz.1.2⟩
  have hleft : Q (Set.Icc (-t) (-s0)) ≤ ENNReal.ofReal D * ENNReal.ofReal (t - s0) := by
    have hvol : volume (Set.Icc (-t) (-s0)) = ENNReal.ofReal (t - s0) := by
      rw [Real.volume_Icc, neg_sub_neg]
    have hle := convLaw_le_ceiling hv hs hpos hw
      (measurableSet_Icc (a := -t) (b := -s0))
    simpa [Q, D, hvol] using hle
  have hright : Q (Set.Icc s0 t) ≤ ENNReal.ofReal D * ENNReal.ofReal (t - s0) := by
    have hvol : volume (Set.Icc s0 t) = ENNReal.ofReal (t - s0) := Real.volume_Icc
    have hle := convLaw_le_ceiling hv hs hpos hw
      (measurableSet_Icc (a := s0) (b := t))
    simpa [Q, D, hvol] using hle
  have hunion : Q (Set.Icc (-t) (-s0) ∪ Set.Icc s0 t) ≤
      ENNReal.ofReal D * ENNReal.ofReal (t - s0) +
        ENNReal.ofReal D * ENNReal.ofReal (t - s0) :=
    (measure_union_le _ _).trans (add_le_add hleft hright)
  have hQdiff : Q (Set.Icc (-t) t \ Set.Icc (-s0) s0) ≤
      ENNReal.ofReal (2 * D * (t - s0)) := by
    refine (measure_mono hset).trans (hunion.trans ?_)
    have hnn : 0 ≤ D * (t - s0) := mul_nonneg hD0 (sub_nonneg.mpr ht)
    rw [← ENNReal.ofReal_mul hD0, ← ENNReal.ofReal_add hnn hnn]
    refine le_of_eq ?_
    ring_nf
  have hsubQ : Q (Set.Icc (-s0) s0) ≤ Q (Set.Icc (-t) t) := measure_mono hsub
  have hto : (Q (Set.Icc (-t) t)).toReal - (Q (Set.Icc (-s0) s0)).toReal =
      (Q (Set.Icc (-t) t) - Q (Set.Icc (-s0) s0)).toReal :=
    (ENNReal.toReal_sub_of_le hsubQ (measure_ne_top _ _)).symm
  rw [← hdiff] at hto
  have hreal : (Q (Set.Icc (-t) t \ Set.Icc (-s0) s0)).toReal ≤ 2 * D * (t - s0) :=
    (ENNReal.toReal_le_of_le_ofReal (mul_nonneg (mul_nonneg (by norm_num) hD0)
      (sub_nonneg.mpr ht)) hQdiff)
  unfold centeredAbsCdf
  rw [hto]
  simpa [Q, D] using hreal

lemma continuousOn_centeredAbsCdf (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (T : ℝ)
    (hT : 0 ≤ T) :
    ContinuousOn (centeredAbsCdf (v := v) (s := s) w) (Set.Icc 0 T) := by
  set D : ℝ := (√(2 * π * (v : ℝ)))⁻¹
  have hD0 : 0 ≤ D := inv_nonneg.mpr (Real.sqrt_nonneg _)
  refine Metric.continuousOn_iff.mpr ?_
  intro t ht ε hε
  refine ⟨ε / (2 * D + 1), by positivity, ?_⟩
  intro u hu hdist
  rw [Real.dist_eq] at hdist ⊢
  have habs : |centeredAbsCdf (v := v) (s := s) w u -
      centeredAbsCdf (v := v) (s := s) w t| ≤ 2 * D * |u - t| := by
    by_cases hle : t ≤ u
    · have hlip := centeredAbsCdf_lip hv hs hpos hw ht.1 hle
      have hnonneg : 0 ≤ centeredAbsCdf (v := v) (s := s) w u -
          centeredAbsCdf (v := v) (s := s) w t :=
        sub_nonneg.mpr (centeredAbsCdf_mono hs hpos hw ht.1 hle)
      rw [abs_of_nonneg hnonneg, abs_of_nonneg (sub_nonneg.mpr hle)]
      simpa [D] using hlip
    · have hle' : u ≤ t := le_of_not_ge hle
      have hlip := centeredAbsCdf_lip hv hs hpos hw hu.1 hle'
      have hnonneg : 0 ≤ centeredAbsCdf (v := v) (s := s) w t -
          centeredAbsCdf (v := v) (s := s) w u :=
        sub_nonneg.mpr (centeredAbsCdf_mono hs hpos hw hu.1 hle')
      rw [abs_sub_comm, abs_of_nonneg hnonneg]
      have habsu : |u - t| = t - u := by
        rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hle')]
      rw [habsu]
      simpa [D] using hlip
  have hmul : 2 * D * |u - t| < ε := by
    have hden : 0 < 2 * D + 1 := by positivity
    have hstep : |u - t| < ε / (2 * D + 1) := hdist
    have hmul' : (2 * D + 1) * |u - t| < ε := by
      have hstep' : |u - t| * (2 * D + 1) < ε := (lt_div_iff₀ hden).mp hstep
      rwa [mul_comm] at hstep'
    have hleD : 2 * D * |u - t| ≤ (2 * D + 1) * |u - t| := by
      have : 2 * D ≤ 2 * D + 1 := by linarith
      exact mul_le_mul_of_nonneg_right this (abs_nonneg _)
    exact hleD.trans_lt hmul'
  exact habs.trans_lt hmul

lemma shiftedLaplaceGaussMixtureLaw_Icc_pos (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (μ a b : ℝ) (hab : a < b) :
    0 < shiftedLaplaceGaussMixtureLaw μ v s w (Set.Icc a b) := by
  rw [shiftedLaplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw μ]
  set R : ℝ := max |a - μ| |b - μ|
  set c : ℝ := convFloorConst v s hs * exp (-(s.max' hs) * R)
  have hc : 0 < c := mul_pos (convFloorConst_pos hv hs hpos) (exp_pos _)
  have hmono : ∫⁻ z in Set.Icc a b, ENNReal.ofReal c ∂(volume : Measure ℝ) ≤
      ∫⁻ z in Set.Icc a b,
        ENNReal.ofReal (finiteLaplaceGaussMixture v s w (z - μ)) ∂(volume : Measure ℝ) := by
    refine setLIntegral_mono' measurableSet_Icc fun z hz => ?_
    refine ENNReal.ofReal_le_ofReal ?_
    have habs : |z - μ| ≤ R := by
      have hz' : z - μ ∈ Set.Icc (a - μ) (b - μ) := by
        refine ⟨?_, ?_⟩ <;> linarith [hz.1, hz.2]
      rw [abs_le]
      constructor
      · have hneg : -(max |a - μ| |b - μ|) ≤ a - μ := by
          have : |a - μ| ≤ max |a - μ| |b - μ| := le_max_left _ _
          linarith [neg_abs_le (a - μ), this]
        exact hneg.trans hz'.1
      · have hposR : b - μ ≤ max |a - μ| |b - μ| := by
          have : |b - μ| ≤ max |a - μ| |b - μ| := le_max_right _ _
          exact (le_abs_self (b - μ)).trans this
        exact hz'.2.trans hposR
    have hlam : 0 ≤ s.max' hs := (max'_pos_of_rate hs hpos).le
    have hexp : exp (-(s.max' hs) * R) ≤ exp (-(s.max' hs) * |z - μ|) := by
      rw [exp_le_exp]
      nlinarith [habs, hlam]
    exact (mul_le_mul_of_nonneg_left hexp (convFloorConst_pos hv hs hpos).le).trans
      (finiteLaplaceGaussMixture_ge_floor (v := v) hs hpos hw (z - μ))
  rw [setLIntegral_const, Real.volume_Icc] at hmono
  have hbase : 0 < ENNReal.ofReal c * ENNReal.ofReal (b - a) := by
    rw [← ENNReal.ofReal_mul hc.le]
    exact ENNReal.ofReal_pos.mpr (mul_pos hc (sub_pos.mpr hab))
  exact lt_of_lt_of_le hbase (hmono.trans (withDensity_apply_le _ _))

lemma bandMinLabel_of_counts {n : ℕ} {a b : ℝ} {x : ℕ → ℝ}
    (hx : a < |x 0| ∧ |x 0| ≤ b)
    (hmed : n / 2 < ((Finset.Icc 1 n).filter (fun i => |x i| ≤ a)).card)
    (hup : ((Finset.Icc 1 n).filter (fun i => |x i| ≤ b)).card + 1 ≤ (3 * n) / 4) :
    bandMinLabel n x 0 := by
  have hnotA : ¬ |x 0| ≤ a := not_le.mpr hx.1
  have hcardA : windowCardLe n x a =
      ((Finset.Icc 1 n).filter (fun i => |x i| ≤ a)).card := by
    unfold windowCardLe
    congr 1
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]
    constructor
    · rintro ⟨hi, hle⟩
      have hi0 : i ≠ 0 := by
        intro h
        exact hnotA (h ▸ hle)
      have hposi : 1 ≤ i := Nat.one_le_iff_ne_zero.mpr hi0
      exact ⟨⟨hposi, Nat.lt_succ_iff.mp hi⟩, hle⟩
    · rintro ⟨⟨h1, h2⟩, hle⟩
      exact ⟨Nat.lt_succ_of_le h2, hle⟩
  have hmedW : n / 2 < windowCardLe n x a := by simpa [hcardA] using hmed
  have hmedLe : windowAbsMedian n x ≤ a := windowAbsMedian_le_of_card hmedW
  have hinsert : (Finset.range (n + 1)).filter (fun i => |x i| ≤ b) =
      insert 0 ((Finset.Icc 1 n).filter (fun i => |x i| ≤ b)) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    constructor
    · rintro ⟨hi, hle⟩
      rcases Nat.eq_zero_or_pos i with h0 | hposi
      · exact Or.inl h0
      · exact Or.inr ⟨⟨hposi, Nat.lt_succ_iff.mp hi⟩, hle⟩
    · intro h
      rcases h with rfl | ⟨⟨_, h2⟩, hle⟩
      · exact ⟨Nat.succ_pos n, hx.2⟩
      · exact ⟨Nat.lt_succ_of_le h2, hle⟩
  have hnot0 : 0 ∉ (Finset.Icc 1 n).filter (fun i => |x i| ≤ b) := by
    intro hmem
    have := (Finset.mem_Icc.mp (Finset.mem_of_mem_filter _ hmem)).1
    omega
  have hcardB : ((Finset.range (n + 1)).filter (fun i => |x i| ≤ b)).card =
      ((Finset.Icc 1 n).filter (fun i => |x i| ≤ b)).card + 1 := by
    rw [hinsert, Finset.card_insert_of_notMem hnot0]
  have hstrictSub : (Finset.range (n + 1)).filter (fun i => |x i| < b) ⊆
      (Finset.range (n + 1)).filter (fun i => |x i| ≤ b) := by
    intro i hi
    exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hi).1,
      le_of_lt (Finset.mem_filter.mp hi).2⟩
  have hstrict : ((Finset.range (n + 1)).filter (fun i => |x i| < b)).card ≤
      (3 * n) / 4 := by
    have hle := Finset.card_le_card hstrictSub
    rw [hcardB] at hle
    exact hle.trans hup
  have hupGe : b ≤ windowAbsUpper n x := windowAbsUpper_ge_of_strict_card hstrict
  refine ⟨⟨Nat.zero_le _, ?_, ?_⟩, fun _ _ => Nat.zero_le _⟩
  · exact hmedLe.trans_lt hx.1
  · exact hx.2.trans hupGe

/-- On the one-spike design, separation for the smallest band label does not
tend to `0`. Index `0` is the only nonzero coefficient, the zeros are
`1, …, n`, and the window is `0, …, n`. The penalty does not receive `ι` or
`jStar`. -/
theorem exists_nScale_not_tendsto_measureReal_bandMinPenalty_sep
    (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) {β : ℕ → ℝ}
    (hβ0 : β 0 ≠ 0) (hβ : ∀ j, j ≠ 0 → β j = 0) :
    ∃ nScale : ℝ, 0 < nScale ∧
      ¬ Tendsto (fun n => (designLaw β v s w).real
          {x | (∀ i ∈ Finset.range n,
              nScale * |x (i + 1)| ≤
                bandMinPenalty nScale (∫ y, |y| ∂(laplaceGaussMixtureLaw v s w))
                  n n x (i + 1)) ∧
            bandMinPenalty nScale (∫ y, |y| ∂(laplaceGaussMixtureLaw v s w))
              n n x 0 < nScale * |x 0|})
        atTop (𝓝 0) := by
  haveI : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  let Q := laplaceGaussMixtureLaw v s w
  let F : ℝ → ℝ := centeredAbsCdf (v := v) (s := s) w
  let A : ℝ := ∫ y, |y| ∂Q
  have hA0 : 0 ≤ A := integral_nonneg fun _ => abs_nonneg _
  have hAint : Integrable (fun y : ℝ => |y|) Q :=
    integrable_abs_laplaceGaussMixtureLaw (v := v) hs hpos hw
  set T : ℝ := max (4 * (A + 1)) 1
  have hT0 : 0 < T := by
    unfold T
    have : (1 : ℝ) ≤ max (4 * (A + 1)) 1 := le_max_right _ _
    linarith
  have hTge : 4 * (A + 1) ≤ T := le_max_left _ _
  have htailBound : A / T < (1 : ℝ) / 4 := by
    have hden : 0 < 4 * (A + 1) := by linarith
    have hfrac : A / (4 * (A + 1)) < (1 : ℝ) / 4 := by
      rw [div_lt_div_iff₀ (by linarith) (by norm_num)]
      nlinarith
    have hle : A / T ≤ A / (4 * (A + 1)) := by
      refine div_le_div_of_nonneg_left hA0 hden hTge
    exact hle.trans_lt hfrac
  have hFT : (3 : ℝ) / 4 < F T := by
    have hMpos : 0 < T := hT0
    have hmul := mul_meas_ge_le_integral_of_nonneg
      (μ := Q) (f := fun y : ℝ => |y|)
      (ae_of_all _ fun _ => abs_nonneg _) hAint T
    have htail : Q.real {y | T ≤ |y|} ≤ A / T := by
      rw [← show A = ∫ y, |y| ∂Q from rfl] at hmul
      exact (le_div_iff₀ hMpos).mpr (by simpa [mul_comm] using hmul)
    have houtSub : (Set.Icc (-T) T)ᶜ ⊆ {y | T ≤ |y|} := by
      intro y hy
      simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_setOf_eq, not_and_or, not_le] at hy ⊢
      rcases hy with hy | hy
      · have hyneg : y < 0 := by linarith
        rw [abs_of_neg hyneg]
        linarith
      · exact (le_of_lt hy).trans (le_abs_self y)
    have hmono := measureReal_mono (μ := Q) houtSub (measure_ne_top _ _)
    have hcompl : Q.real (Set.Icc (-T) T)ᶜ = 1 - (Q (Set.Icc (-T) T)).toReal := by
      rw [measureReal_compl (μ := Q) measurableSet_Icc]
      simp [measureReal_def, measure_univ]
    have hFge : 1 - A / T ≤ F T := by
      unfold F centeredAbsCdf
      have hle : 1 - (Q (Set.Icc (-T) T)).toReal ≤ A / T := by
        rw [← hcompl]
        exact hmono.trans htail
      linarith
    linarith
  have hF0 : F 0 = 0 := centeredAbsCdf_zero hs hpos hw hv
  have hcont : ContinuousOn F (Set.Icc 0 T) :=
    continuousOn_centeredAbsCdf hv hs hpos hw T hT0.le
  have h5mem : (5 / 8 : ℝ) ∈ Set.Icc (F 0) (F T) := by
    refine ⟨?_, ?_⟩
    · rw [hF0]; norm_num
    · exact le_of_lt (by linarith [hFT] : (5 / 8 : ℝ) < F T)
  obtain ⟨a, haI, hFa⟩ :=
    (intermediate_value_Icc (by linarith : (0 : ℝ) ≤ T) hcont) h5mem
  have ha_pos : 0 < a := by
    have ha_ne : a ≠ 0 := by
      intro h
      have : F 0 = 5 / 8 := by simpa [h] using hFa
      rw [hF0] at this
      norm_num at this
    exact lt_of_le_of_ne haI.1 (Ne.symm ha_ne)
  have h11mem : ((11 : ℝ) / 16) ∈ Set.Icc (F a) (F T) := by
    refine ⟨?_, ?_⟩
    · rw [hFa]; norm_num
    · exact le_of_lt (by linarith [hFT] : (11 : ℝ) / 16 < F T)
  obtain ⟨b, hbI, hFb⟩ :=
    (intermediate_value_Icc haI.2
      (hcont.mono (Set.Icc_subset_Icc haI.1 le_rfl))) h11mem
  have hab : a < b := by
    have hne : a ≠ b := by
      intro h
      have : (5 : ℝ) / 8 = 11 / 16 := by
        calc (5 : ℝ) / 8 = F a := hFa.symm
          _ = F b := by simp [h]
          _ = 11 / 16 := hFb
      norm_num at this
    exact lt_of_le_of_ne hbI.1 hne
  set nScale : ℝ := 1 / a + 1
  have hnScale : 0 < nScale := by positivity
  have hnA : 1 < nScale * a := by
    unfold nScale
    have hmul : nScale * a = 1 + a := by
      unfold nScale
      field_simp [ha_pos.ne']
    linarith [ha_pos, hmul]
  set mid : ℝ := (a + b) / 2
  have hmid : a < mid ∧ mid < b := by
    unfold mid
    constructor <;> linarith
  have hshiftPos : 0 < (shiftedLaplaceGaussMixtureLaw (β 0) v s w).real
      {y | a < |y| ∧ |y| ≤ b} := by
    have hbox : 0 < shiftedLaplaceGaussMixtureLaw (β 0) v s w (Set.Icc mid b) :=
      shiftedLaplaceGaussMixtureLaw_Icc_pos hv hs hpos hw (β 0) mid b hmid.2
    have hsub : Set.Icc mid b ⊆ {y | a < |y| ∧ |y| ≤ b} := by
      intro y hy
      have hy0 : 0 ≤ y := by linarith [hmid.1, hy.1, ha_pos.le]
      refine ⟨?_, ?_⟩
      · rw [abs_of_nonneg hy0]
        exact hmid.1.trans_le hy.1
      · rw [abs_of_nonneg hy0]
        exact hy.2
    haveI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw (β 0) v s w) :=
      shiftedLaplaceGaussMixtureLaw_isProbability hs hpos hw (β 0)
    have hto : (shiftedLaplaceGaussMixtureLaw (β 0) v s w (Set.Icc mid b)).toReal ≤
        (shiftedLaplaceGaussMixtureLaw (β 0) v s w {y | a < |y| ∧ |y| ≤ b}).toReal :=
      ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hsub)
    have hposR : 0 < (shiftedLaplaceGaussMixtureLaw (β 0) v s w (Set.Icc mid b)).toReal :=
      ENNReal.toReal_pos hbox.ne' (measure_ne_top _ _)
    exact hposR.trans_le (by simpa [Measure.real] using hto)
  set δ : ℝ := (shiftedLaplaceGaussMixtureLaw (β 0) v s w).real
    {y | a < |y| ∧ |y| ≤ b}
  have hδ : 0 < δ := hshiftPos
  refine ⟨nScale, hnScale, ?_⟩
  intro htend
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp htend) (δ / 4) (by positivity)
  let n0 : ℕ := max (max N1 544) (Nat.ceil (1088 / δ))
  have hn0 : N1 ≤ n0 := le_trans (le_max_left _ _) (le_max_left _ _)
  have hn544 : 544 ≤ n0 := le_trans (le_max_right _ _) (le_max_left _ _)
  have hnδ : 1088 / δ ≤ (n0 : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right _ _)
  let n : ℕ := n0
  have hdist := hN1 n hn0
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
  let μ := designLaw β v s w
  let Sset : Finset ℕ := Finset.Icc 1 n
  let XA : ℕ → (ℕ → ℝ) → ℝ := fun i x => if |x i| ≤ a then 1 else 0
  let XB : ℕ → (ℕ → ℝ) → ℝ := fun i x => if |x i| ≤ b then 1 else 0
  have hmeasA : ∀ i, Measurable (XA i) := by
    intro i
    exact Measurable.ite
      (measurableSet_le ((measurable_pi_apply i).norm) measurable_const)
      measurable_const measurable_const
  have hmeasB : ∀ i, Measurable (XB i) := by
    intro i
    exact Measurable.ite
      (measurableSet_le ((measurable_pi_apply i).norm) measurable_const)
      measurable_const measurable_const
  have hLpA : ∀ i ∈ Sset, MemLp (XA i) 2 μ := by
    intro i _
    refine memLp_of_bounded (a := 0) (b := 1) (ae_of_all _ fun x => ?_)
      (hmeasA i).aestronglyMeasurable 2
    change 0 ≤ (if |x i| ≤ a then (1 : ℝ) else 0) ∧
      (if |x i| ≤ a then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  have hLpB : ∀ i ∈ Sset, MemLp (XB i) 2 μ := by
    intro i _
    refine memLp_of_bounded (a := 0) (b := 1) (ae_of_all _ fun x => ?_)
      (hmeasB i).aestronglyMeasurable 2
    change 0 ≤ (if |x i| ≤ b then (1 : ℝ) else 0) ∧
      (if |x i| ≤ b then (1 : ℝ) else 0) ≤ 1
    split_ifs <;> norm_num
  have hindep : iIndepFun (fun i (x : ℕ → ℝ) => x i) μ := by
    simpa [μ, designLaw] using
      (iIndepFun_infinitePi (P := coeffLaw β v s w)
        (X := fun _ : ℕ => (id : ℝ → ℝ)) (fun _ => measurable_id))
  have hpairA : Set.Pairwise (↑Sset) fun i j => XA i ⟂ᵢ[μ] XA j := by
    intro i hi j hj hij
    have hφ : Measurable (fun y : ℝ => if |y| ≤ a then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le measurable_norm measurable_const)
        measurable_const measurable_const
    exact (hindep.indepFun hij).comp hφ hφ
  have hpairB : Set.Pairwise (↑Sset) fun i j => XB i ⟂ᵢ[μ] XB j := by
    intro i hi j hj hij
    have hφ : Measurable (fun y : ℝ => if |y| ≤ b then (1 : ℝ) else 0) :=
      Measurable.ite (measurableSet_le measurable_norm measurable_const)
        measurable_const measurable_const
    exact (hindep.indepFun hij).comp hφ hφ
  have hvarA : variance (∑ i ∈ Sset, XA i) μ ≤ (n : ℝ) / 4 := by
    rw [IndepFun.variance_sum hLpA hpairA]
    have hterm : ∀ i ∈ Sset, variance (XA i) μ ≤ (1 : ℝ) / 4 := by
      intro i hi
      have hbound : ∀ᵐ x ∂μ, XA i x ∈ Set.Icc 0 1 :=
        ae_of_all _ fun x => by
          by_cases h : |x i| ≤ a
          · simp [XA, h]
          · simp [XA, h]
      have hle := variance_le_sq_of_bounded hbound (hmeasA i).aemeasurable
      have hsq : ((1 - 0) / 2) ^ 2 = (1 : ℝ) / 4 := by ring
      exact hle.trans_eq hsq
    have hsum : ∑ i ∈ Sset, variance (XA i) μ ≤ ∑ i ∈ Sset, ((1 : ℝ) / 4) :=
      Finset.sum_le_sum hterm
    have hcard : Sset.card = n := by
      simpa [Sset] using Finset.card_Icc (1 : ℕ) n
    have hconst : ∑ i ∈ Sset, ((1 : ℝ) / 4) = (n : ℝ) / 4 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      ring
    exact hsum.trans_eq hconst
  have hvarB : variance (∑ i ∈ Sset, XB i) μ ≤ (n : ℝ) / 4 := by
    rw [IndepFun.variance_sum hLpB hpairB]
    have hterm : ∀ i ∈ Sset, variance (XB i) μ ≤ (1 : ℝ) / 4 := by
      intro i hi
      have hbound : ∀ᵐ x ∂μ, XB i x ∈ Set.Icc 0 1 :=
        ae_of_all _ fun x => by
          by_cases h : |x i| ≤ b
          · simp [XB, h]
          · simp [XB, h]
      have hle := variance_le_sq_of_bounded hbound (hmeasB i).aemeasurable
      have hsq : ((1 - 0) / 2) ^ 2 = (1 : ℝ) / 4 := by ring
      exact hle.trans_eq hsq
    have hsum : ∑ i ∈ Sset, variance (XB i) μ ≤ ∑ i ∈ Sset, ((1 : ℝ) / 4) :=
      Finset.sum_le_sum hterm
    have hcard : Sset.card = n := by
      simpa [Sset] using Finset.card_Icc (1 : ℕ) n
    have hconst : ∑ i ∈ Sset, ((1 : ℝ) / 4) = (n : ℝ) / 4 := by
      rw [Finset.sum_const, hcard, nsmul_eq_mul]
      ring
    exact hsum.trans_eq hconst
  have hcoord (i : ℕ) (hi : i ∈ Sset) :
      (μ.map (fun x => x i)) = Q := by
    have hne : i ≠ 0 := by
      have := (Finset.mem_Icc.mp hi).1
      omega
    simpa [μ, Q] using
      (design_marginal_eq_centered_iff hv hs hpos hw β i).2 (hβ i hne)
  have hintA (i : ℕ) (hi : i ∈ Sset) :
      ∫ x, XA i x ∂μ = F a := by
    have hset : MeasurableSet {x : ℕ → ℝ | |x i| ≤ a} :=
      measurableSet_le ((measurable_pi_apply i).norm) measurable_const
    have hind : XA i = ({x : ℕ → ℝ | |x i| ≤ a}).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : |x i| ≤ a
      · simp [XA, hx, Set.indicator_of_mem]
      · simp [XA, hx, Set.indicator_of_notMem]
    rw [hind, integral_indicator hset, setIntegral_const, smul_eq_mul, mul_one]
    have hpre : {x : ℕ → ℝ | |x i| ≤ a} =
        (fun x => x i) ⁻¹' Set.Icc (-a) a := by
      ext x
      simp [abs_le]
    unfold F centeredAbsCdf
    rw [measureReal_def]
    congr 1
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc, hcoord i hi]
  have hintB (i : ℕ) (hi : i ∈ Sset) :
      ∫ x, XB i x ∂μ = F b := by
    have hset : MeasurableSet {x : ℕ → ℝ | |x i| ≤ b} :=
      measurableSet_le ((measurable_pi_apply i).norm) measurable_const
    have hind : XB i = ({x : ℕ → ℝ | |x i| ≤ b}).indicator (fun _ => (1 : ℝ)) := by
      funext x
      by_cases hx : |x i| ≤ b
      · simp [XB, hx, Set.indicator_of_mem]
      · simp [XB, hx, Set.indicator_of_notMem]
    rw [hind, integral_indicator hset, setIntegral_const, smul_eq_mul, mul_one]
    have hpre : {x : ℕ → ℝ | |x i| ≤ b} =
        (fun x => x i) ⁻¹' Set.Icc (-b) b := by
      ext x
      simp [abs_le]
    unfold F centeredAbsCdf
    rw [measureReal_def]
    congr 1
    rw [hpre, ← Measure.map_apply (measurable_pi_apply i) measurableSet_Icc, hcoord i hi]
  have hmeanA : ∫ x, (∑ i ∈ Sset, XA i) x ∂μ = (n : ℝ) * (5 / 8) := by
    have hfun : (∑ i ∈ Sset, XA i) = fun x => ∑ i ∈ Sset, XA i x := by
      ext x
      simp [Finset.sum_apply]
    rw [hfun, integral_finsetSum Sset fun i hi => (hLpA i hi).integrable one_le_two]
    have hsum : ∑ i ∈ Sset, ∫ x, XA i x ∂μ = ∑ i ∈ Sset, (5 / 8 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hintA i hi, hFa]
    rw [hsum]
    have hcard : Sset.card = n := by simpa [Sset] using Finset.card_Icc (1 : ℕ) n
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hmeanB : ∫ x, (∑ i ∈ Sset, XB i) x ∂μ = (n : ℝ) * (11 / 16) := by
    have hfun : (∑ i ∈ Sset, XB i) = fun x => ∑ i ∈ Sset, XB i x := by
      ext x
      simp [Finset.sum_apply]
    rw [hfun, integral_finsetSum Sset fun i hi => (hLpB i hi).integrable one_le_two]
    have hsum : ∑ i ∈ Sset, ∫ x, XB i x ∂μ = ∑ i ∈ Sset, (11 / 16 : ℝ) := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [hintB i hi, hFb]
    rw [hsum]
    have hcard : Sset.card = n := by simpa [Sset] using Finset.card_Icc (1 : ℕ) n
    rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hmeasSumA : Measurable (∑ i ∈ Sset, XA i) := by
    convert Finset.measurable_sum Sset fun i _ => hmeasA i using 1
    ext x
    simp [Finset.sum_apply]
  have hmeasSumB : Measurable (∑ i ∈ Sset, XB i) := by
    convert Finset.measurable_sum Sset fun i _ => hmeasB i using 1
    ext x
    simp [Finset.sum_apply]
  have hsumLpA : MemLp (∑ i ∈ Sset, XA i) 2 μ := by
    refine memLp_of_bounded (a := 0) (b := (n : ℝ)) (ae_of_all _ fun x => ?_)
      hmeasSumA.aestronglyMeasurable 2
    have hpt : (∑ i ∈ Sset, XA i) x = ∑ i ∈ Sset, XA i x := by simp [Finset.sum_apply]
    rw [hpt]
    constructor
    · refine Finset.sum_nonneg fun i _ => ?_
      unfold XA
      split_ifs <;> norm_num
    · have hcard : Sset.card = n := by simpa [Sset] using Finset.card_Icc (1 : ℕ) n
      have hle : ∑ i ∈ Sset, XA i x ≤ ∑ i ∈ Sset, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold XA
        split_ifs <;> norm_num
      simpa [Finset.sum_const, hcard, nsmul_eq_mul] using hle
  have hsumLpB : MemLp (∑ i ∈ Sset, XB i) 2 μ := by
    refine memLp_of_bounded (a := 0) (b := (n : ℝ)) (ae_of_all _ fun x => ?_)
      hmeasSumB.aestronglyMeasurable 2
    have hpt : (∑ i ∈ Sset, XB i) x = ∑ i ∈ Sset, XB i x := by simp [Finset.sum_apply]
    rw [hpt]
    constructor
    · refine Finset.sum_nonneg fun i _ => ?_
      unfold XB
      split_ifs <;> norm_num
    · have hcard : Sset.card = n := by simpa [Sset] using Finset.card_Icc (1 : ℕ) n
      have hle : ∑ i ∈ Sset, XB i x ≤ ∑ i ∈ Sset, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        unfold XB
        split_ifs <;> norm_num
      simpa [Finset.sum_const, hcard, nsmul_eq_mul] using hle
  let badA : Set (ℕ → ℝ) := {x | (∑ i ∈ Sset, XA i) x ≤ (n : ℝ) / 2}
  let badB : Set (ℕ → ℝ) := {x | ((3 * n) / 4 : ℕ) ≤ (∑ i ∈ Sset, XB i) x}
  have hmeasBadA : MeasurableSet badA := measurableSet_le hmeasSumA measurable_const
  have hmeasBadB : MeasurableSet badB := measurableSet_le measurable_const hmeasSumB
  have hcA : (0 : ℝ) < (n : ℝ) / 8 := by positivity
  have hchebA := meas_ge_le_variance_div_sq (μ := μ) hsumLpA hcA
  have hsubA : badA ⊆ {x | (n : ℝ) / 8 ≤
      |(∑ i ∈ Sset, XA i) x - μ[∑ i ∈ Sset, XA i]|} := by
    intro x hx
    have hxle : (∑ i ∈ Sset, XA i) x ≤ (n : ℝ) / 2 := by simpa [badA] using hx
    have hdev : (n : ℝ) / 8 ≤ ∫ y, (∑ i ∈ Sset, XA i) y ∂μ - (∑ i ∈ Sset, XA i) x := by
      rw [hmeanA]
      calc
        (n : ℝ) / 8 = (n : ℝ) * (5 / 8) - (n : ℝ) / 2 := by ring
        _ ≤ (n : ℝ) * (5 / 8) - (∑ i ∈ Sset, XA i) x := by gcongr
    have habs : (n : ℝ) / 8 ≤
        |∫ y, (∑ i ∈ Sset, XA i) y ∂μ - (∑ i ∈ Sset, XA i) x| :=
      hdev.trans (le_abs_self _)
    rw [abs_sub_comm] at habs
    exact habs
  have hbadA : μ.real badA ≤ 16 / (n : ℝ) := by
    have hmono := measureReal_mono (μ := μ) hsubA (measure_ne_top _ _)
    have hchebReal : μ.real {x | (n : ℝ) / 8 ≤
        |(∑ i ∈ Sset, XA i) x - μ[∑ i ∈ Sset, XA i]|} ≤
        variance (∑ i ∈ Sset, XA i) μ / ((n : ℝ) / 8) ^ 2 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hchebA
    have hvc : variance (∑ i ∈ Sset, XA i) μ / ((n : ℝ) / 8) ^ 2 ≤ 16 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hvarA]
    exact hmono.trans (hchebReal.trans hvc)
  have hfloor : (n : ℝ) * (11 / 16) + (n : ℝ) / 32 ≤ ((3 * n) / 4 : ℕ) := by
    have hmod : (3 * n) % 4 ≤ 3 := by
      have : (3 * n) % 4 < 4 := Nat.mod_lt _ (by decide)
      omega
    have hsplit := Nat.div_add_mod (3 * n) 4
    have hcoe : (3 * (n : ℝ)) / 4 =
        (((3 * n) / 4 : ℕ) : ℝ) + ((((3 * n) % 4) : ℕ) : ℝ) / 4 := by
      have hcast : (3 * n : ℝ) =
          4 * (((3 * n) / 4 : ℕ) : ℝ) + ((((3 * n) % 4) : ℕ) : ℝ) := by
        exact_mod_cast hsplit.symm
      field_simp
      linarith
    have hmodR : ((((3 * n) % 4) : ℕ) : ℝ) / 4 ≤ 3 / 4 := by
      have : ((((3 * n) % 4) : ℕ) : ℝ) ≤ 3 := by exact_mod_cast hmod
      linarith
    have hlow : (3 * (n : ℝ)) / 4 - 3 / 4 ≤ ((3 * n) / 4 : ℕ) := by
      linarith
    have hnR : (544 : ℝ) ≤ n := by exact_mod_cast hn544
    have hgap : (n : ℝ) * (11 / 16) + (n : ℝ) / 32 ≤ (3 * (n : ℝ)) / 4 - 3 / 4 := by
      nlinarith
    linarith
  have hcB : (0 : ℝ) < (n : ℝ) / 32 := by positivity
  have hchebB := meas_ge_le_variance_div_sq (μ := μ) hsumLpB hcB
  have hsubB : badB ⊆ {x | (n : ℝ) / 32 ≤
      |(∑ i ∈ Sset, XB i) x - μ[∑ i ∈ Sset, XB i]|} := by
    intro x hx
    have hdev : (n : ℝ) / 32 ≤ (∑ i ∈ Sset, XB i) x - ∫ y, (∑ i ∈ Sset, XB i) y ∂μ := by
      rw [hmeanB]
      linarith [hfloor.trans hx]
    have habs : (n : ℝ) / 32 ≤
        |(∑ i ∈ Sset, XB i) x - ∫ y, (∑ i ∈ Sset, XB i) y ∂μ| :=
      hdev.trans (le_abs_self _)
    exact habs
  have hbadB : μ.real badB ≤ 256 / (n : ℝ) := by
    have hmono := measureReal_mono (μ := μ) hsubB (measure_ne_top _ _)
    have hchebReal : μ.real {x | (n : ℝ) / 32 ≤
        |(∑ i ∈ Sset, XB i) x - μ[∑ i ∈ Sset, XB i]|} ≤
        variance (∑ i ∈ Sset, XB i) μ / ((n : ℝ) / 32) ^ 2 := by
      rw [measureReal_def]
      exact ENNReal.toReal_le_of_le_ofReal
        (div_nonneg (variance_nonneg _ _) (sq_nonneg _)) hchebB
    have hvc : variance (∑ i ∈ Sset, XB i) μ / ((n : ℝ) / 32) ^ 2 ≤ 256 / (n : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith [hvarB]
    exact hmono.trans (hchebReal.trans hvc)
  let countGood : Set (ℕ → ℝ) := (badA ∪ badB)ᶜ
  have hmeasCount : MeasurableSet countGood := (hmeasBadA.union hmeasBadB).compl
  have hcountGe : 1 - 272 / (n : ℝ) ≤ μ.real countGood := by
    have hcompl : μ.real countGood = 1 - μ.real (badA ∪ badB) := by
      rw [show countGood = (badA ∪ badB)ᶜ from rfl,
        measureReal_compl (hmeasBadA.union hmeasBadB)]
      simp [measureReal_def, measure_univ]
    have hunion : μ.real (badA ∪ badB) ≤ μ.real badA + μ.real badB := by
      calc
        μ.real (badA ∪ badB) ≤ (μ badA + μ badB).toReal := by
          rw [measureReal_def]
          exact ENNReal.toReal_mono
            (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩)
            (measure_union_le _ _)
        _ ≤ μ.real badA + μ.real badB := by
          simpa [measureReal_def] using (ENNReal.toReal_add_le (a := μ badA) (b := μ badB))
    rw [hcompl]
    have h272 : (16 : ℝ) / n + 256 / n = 272 / n := by ring
    linarith [hbadA, hbadB, hunion, h272]
  let abs0 : Set (ℕ → ℝ) := {x | a < |x 0| ∧ |x 0| ≤ b}
  have hmeasAbs : MeasurableSet abs0 :=
    (measurableSet_lt measurable_const ((measurable_pi_apply 0).norm)).inter
      (measurableSet_le ((measurable_pi_apply 0).norm) measurable_const)
  have hlaw0 : μ.map (fun x => x 0) = shiftedLaplaceGaussMixtureLaw (β 0) v s w := by
    simpa [μ, designLaw, coeffLaw] using
      (Measure.infinitePi_map_eval (μ := coeffLaw β v s w) 0)
  have habsReal : μ.real abs0 = δ := by
    have hpre : abs0 = (fun x => x 0) ⁻¹' {y | a < |y| ∧ |y| ≤ b} := by
      ext x
      simp [abs0]
    have hmeasY : MeasurableSet {y : ℝ | a < |y| ∧ |y| ≤ b} :=
      (measurableSet_lt measurable_const measurable_norm).inter
        (measurableSet_le measurable_norm measurable_const)
    rw [measureReal_def, hpre, ← Measure.map_apply (measurable_pi_apply 0) hmeasY, hlaw0]
    rfl
  let G : Set (ℕ → ℝ) := countGood ∩ abs0
  have hmeasG : MeasurableSet G := hmeasCount.inter hmeasAbs
  have h272 : (272 : ℝ) / n ≤ δ / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hbig : 1088 / δ ≤ (n : ℝ) := hnδ
    rw [div_le_iff₀ hδ] at hbig
    linarith
  have hG : (3 : ℝ) / 4 * δ ≤ μ.real G := by
    have hadd := measure_union_add_inter (μ := μ) countGood hmeasAbs
    have hre : μ.real (countGood ∪ abs0) + μ.real G =
        μ.real countGood + μ.real abs0 := by
      have hto := congrArg ENNReal.toReal hadd
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
    have hunionLe : μ.real (countGood ∪ abs0) ≤ 1 := by
      rw [show (1 : ℝ) = μ.real Set.univ by simp [measureReal_def, measure_univ]]
      exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
    have hlow : δ - 272 / (n : ℝ) ≤ μ.real G := by
      linarith [hcountGe, habsReal]
    linarith
  set M : ℝ := fastLevel A n
  have hMpos : 0 < M := by
    unfold M fastLevel
    positivity
  have htail : Q.real {y | M ≤ |y|} ≤ A / M := by
    have hmul := mul_meas_ge_le_integral_of_nonneg (μ := Q) (f := fun y : ℝ => |y|)
      (ae_of_all _ fun _ => abs_nonneg _) hAint M
    exact (le_div_iff₀ hMpos).mpr (by simpa [mul_comm, A] using hmul)
  have hfrac : A / M ≤ 1 / ((n : ℝ) + 1) ^ 2 := by
    have hA1 : A / (A + 1) ≤ 1 := by
      rw [div_le_one (by linarith : (0 : ℝ) < A + 1)]
      linarith
    unfold M fastLevel
    have hrewrite : A / (((n : ℝ) + 1) ^ 2 * (A + 1)) =
        (A / (A + 1)) / ((n : ℝ) + 1) ^ 2 := by
      rw [div_div, mul_comm]
    rw [hrewrite]
    exact div_le_div_of_nonneg_right hA1 (by positivity)
  have hntail : (n : ℝ) * Q.real {y | M ≤ |y|} ≤ 1 / ((n : ℝ) + 1) := by
    calc
      (n : ℝ) * Q.real {y | M ≤ |y|} ≤ (n : ℝ) * (A / M) := by gcongr
      _ ≤ (n : ℝ) * (1 / ((n : ℝ) + 1) ^ 2) := by gcongr
      _ = (n : ℝ) / ((n : ℝ) + 1) ^ 2 := by ring
      _ ≤ 1 / ((n : ℝ) + 1) := by
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
  have hsmall : 1 / ((n : ℝ) + 1) < δ / 4 := by
    have h4 : 4 / δ ≤ 1088 / δ :=
      div_le_div_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 1088) hδ.le
    have hlt : 4 / δ < (n : ℝ) + 1 := by linarith [hnδ, h4]
    have hinv : ((n : ℝ) + 1)⁻¹ < (4 / δ)⁻¹ :=
      (inv_lt_inv₀ (by positivity) (by positivity)).mpr hlt
    simpa [one_div, inv_div] using hinv
  set Eset : Set (ℕ → ℝ) := {x | ∀ i ∈ Finset.range n, |x (i + 1)| ≤ M}
  have hEeq : μ.real Eset = (Q (Set.Icc (-M) M)).toReal ^ n := by
    simpa [μ, Eset] using
      measureReal_zeroCoords_in_slab_eq (v := v) hv hs hpos hw (β := β) (ι := Nat.succ)
        Nat.succ_injective (fun i => hβ (Nat.succ i) (Nat.succ_ne_zero i)) M n
  have houtSub : (Set.Icc (-M) M)ᶜ ⊆ {y | M ≤ |y|} := by
    intro y hy
    simp only [Set.mem_compl_iff, Set.mem_Icc, Set.mem_setOf_eq, not_and_or, not_le] at hy ⊢
    rcases hy with hy | hy
    · have hyneg : y < 0 := by linarith
      rw [abs_of_neg hyneg]
      linarith
    · exact (le_of_lt hy).trans (le_abs_self y)
  have htailLe1 : Q.real {y | M ≤ |y|} ≤ 1 := by
    simpa [measureReal_def, measure_univ] using
      measureReal_mono (μ := Q) (s₁ := {y : ℝ | M ≤ |y|}) (subset_univ _) (measure_ne_top _ _)
  have hρ : 1 - Q.real {y | M ≤ |y|} ≤ (Q (Set.Icc (-M) M)).toReal := by
    have hmono := measureReal_mono (μ := Q) houtSub (measure_ne_top _ _)
    have hcompl : Q.real (Set.Icc (-M) M)ᶜ = 1 - (Q (Set.Icc (-M) M)).toReal := by
      rw [measureReal_compl (μ := Q) measurableSet_Icc]
      simp [measureReal_def, measure_univ]
    rw [hcompl] at hmono
    linarith
  have hbern : 1 - (n : ℝ) * Q.real {y | M ≤ |y|} ≤
      (1 - Q.real {y | M ≤ |y|}) ^ n := by
    have hbase : -(2 : ℝ) ≤ -Q.real {y | M ≤ |y|} := by linarith
    simpa [sub_eq_add_neg, mul_neg] using one_add_mul_le_pow hbase n
  have hE : 1 - δ / 4 < μ.real Eset := by
    have hpow : (1 - Q.real {y | M ≤ |y|}) ^ n ≤ (Q (Set.Icc (-M) M)).toReal ^ n :=
      pow_le_pow_left₀ (by linarith) hρ n
    rw [hEeq]
    have hgap : 1 - δ / 4 < 1 - (n : ℝ) * Q.real {y | M ≤ |y|} := by
      linarith [lt_of_le_of_lt hntail hsmall]
    exact hgap.trans_le (hbern.trans hpow)
  have hmeasE : MeasurableSet Eset := by
    have hEq : Eset = ⋂ i ∈ (Finset.range n : Set ℕ), {x | |x (i + 1)| ≤ M} := by
      ext x
      simp [Eset]
    rw [hEq]
    refine MeasurableSet.biInter (Finset.range n).countable_toSet fun i _ =>
      measurableSet_le ((measurable_pi_apply (i + 1)).norm) measurable_const
  have hinter : δ / 2 < μ.real (G ∩ Eset) := by
    have hadd := measure_union_add_inter (μ := μ) G hmeasE
    have hre : μ.real (G ∪ Eset) + μ.real (G ∩ Eset) = μ.real G + μ.real Eset := by
      have hto := congrArg ENNReal.toReal hadd
      rwa [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _),
        ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hto
    have hunionLe : μ.real (G ∪ Eset) ≤ 1 := by
      rw [show (1 : ℝ) = μ.real Set.univ by simp [measureReal_def, measure_univ]]
      exact measureReal_mono (subset_univ _) (measure_ne_top _ _)
    linarith
  have hsub : G ∩ Eset ⊆
      {x | (∀ i ∈ Finset.range n,
          nScale * |x (i + 1)| ≤ bandMinPenalty nScale A n n x (i + 1)) ∧
        bandMinPenalty nScale A n n x 0 < nScale * |x 0|} := by
    intro x hx
    have habsx : a < |x 0| ∧ |x 0| ≤ b := hx.1.2
    have he : ∀ i ∈ Finset.range n, |x (i + 1)| ≤ M := hx.2
    have hmem : x ∈ (badA ∪ badB)ᶜ := hx.1.1
    simp only [Set.mem_compl_iff, Set.mem_union, not_or, badA, badB] at hmem
    have hgtA : (n : ℝ) / 2 < (∑ i ∈ Sset, XA i) x := not_le.mp hmem.1
    have hltB : (∑ i ∈ Sset, XB i) x < ((3 * n) / 4 : ℕ) := not_le.mp hmem.2
    have hcardEqA : (∑ i ∈ Sset, XA i) x =
        ((Sset.filter (fun i => |x i| ≤ a)).card : ℝ) := by
      rw [Finset.sum_apply]
      simp only [XA]
      exact Finset.sum_boole (fun i => |x i| ≤ a) Sset
    have hcardEqB : (∑ i ∈ Sset, XB i) x =
        ((Sset.filter (fun i => |x i| ≤ b)).card : ℝ) := by
      rw [Finset.sum_apply]
      simp only [XB]
      exact Finset.sum_boole (fun i => |x i| ≤ b) Sset
    have hmedNat : n / 2 < (Sset.filter (fun i => |x i| ≤ a)).card := by
      rw [hcardEqA] at hgtA
      by_contra h
      have hle : (Sset.filter (fun i => |x i| ≤ a)).card ≤ n / 2 := Nat.le_of_not_lt h
      have hcast : ((Sset.filter (fun i => |x i| ≤ a)).card : ℝ) ≤ ((n / 2 : ℕ) : ℝ) :=
        Nat.cast_le.mpr hle
      linarith [hcast.trans Nat.cast_div_le]
    have hupNat : (Sset.filter (fun i => |x i| ≤ b)).card + 1 ≤ (3 * n) / 4 := by
      rw [hcardEqB] at hltB
      have hltNat : (Sset.filter (fun i => |x i| ≤ b)).card < (3 * n) / 4 := by
        exact_mod_cast hltB
      omega
    have hlabel := bandMinLabel_of_counts habsx (by simpa [Sset] using hmedNat)
      (by simpa [Sset] using hupNat)
    refine ⟨fun i hi => ?_, ?_⟩
    · have hnot : ¬ bandMinLabel n x (i + 1) := by
        intro hlab
        have hle : i + 1 ≤ 0 := hlab.2 0 hlabel.1
        omega
      rw [bandMinPenalty_of_not_label hnot]
      have habs' : |x (i + 1)| ≤ fastLevel A n := by simpa [M] using he i hi
      have hmul : nScale * |x (i + 1)| ≤ nScale * fastLevel A n :=
        mul_le_mul_of_nonneg_left habs' hnScale.le
      linarith
    · rw [bandMinPenalty_of_label hlabel]
      have hgt : nScale * a < nScale * |x 0| := mul_lt_mul_of_pos_left habsx.1 hnScale
      linarith [hnA]
  have hsep : δ / 2 < μ.real
      {x | (∀ i ∈ Finset.range n,
          nScale * |x (i + 1)| ≤ bandMinPenalty nScale A n n x (i + 1)) ∧
        bandMinPenalty nScale A n n x 0 < nScale * |x 0|} :=
    lt_of_lt_of_le hinter (measureReal_mono hsub (measure_ne_top _ _))
  linarith [hdist]
