/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveUpward

/-!
# Quantile-band fast-grid penalty on a growing window

On the window `0, …, N`, rate `1` sits at every index whose absolute value is
strictly above `windowAbsMedian` and at most `windowAbsUpper`, the least
absolute value that already covers more than `(3 N) / 4` window indices. Every
other index carries the fast cap. Both cutoffs are read from the window. The
penalty is not given the active index.

The rate-`1` set is not upward closed: on `0, 1, 2, 3, 4` it keeps index `3`
and drops index `4`. It is not the upper median. It is not index-equivariant,
because a swap that moves an index out of the window moves the penalty.

Separation still fails when `N n → ∞`. Once the window contains `jStar` and a
long initial segment of zero indices, swapping `jStar` with one of those zeros
preserves the window multiset, hence both cutoffs, and permutes the penalties.
The same likelihood-ratio bound as the index-equivariant theorem makes the
separation probability `O(1/m)`. The coordinate values are not conditioned on a
slab. This does not transfer unconditionally centered `convSampleNpmle`.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ENNReal NNReal BigOperators

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

set_option linter.style.haveILetI false

/-- Indices whose absolute value already covers more than `(3 N) / 4` points
of `0, …, N`. The upper cutoff is the smallest such absolute value. -/
def windowUpperCandIdx (N : ℕ) (x : ℕ → ℝ) : Finset ℕ :=
  (Finset.range (N + 1)).filter (fun i => (3 * N) / 4 < windowCardLe N x |x i|)

lemma windowUpperCandIdx_nonempty (N : ℕ) (x : ℕ → ℝ) :
    (windowUpperCandIdx N x).Nonempty := by
  obtain ⟨j, hjle, hmax⟩ := exists_isWindowMax N x
  refine ⟨j, ?_⟩
  refine mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hjle), ?_⟩
  have hcard : windowCardLe N x |x j| = N + 1 := windowCardLe_of_forall_le hmax
  have hlt : (3 * N) / 4 < N + 1 := by
    have hmul : 3 * N ≤ 4 * N := by omega
    have hdiv : (3 * N) / 4 ≤ (4 * N) / 4 := Nat.div_le_div_right hmul
    have hcancel : (4 * N) / 4 = N := Nat.mul_div_cancel_left N (by decide : 0 < 4)
    omega
  rw [hcard]
  exact hlt

lemma windowUpperCand_existsMin (N : ℕ) (x : ℕ → ℝ) :
    ∃ i ∈ windowUpperCandIdx N x, ∀ j ∈ windowUpperCandIdx N x, |x i| ≤ |x j| :=
  Finset.exists_min_image _ _ (windowUpperCandIdx_nonempty N x)

/-- An index attaining the upper window cutoff. -/
noncomputable def windowUpperIndex (N : ℕ) (x : ℕ → ℝ) : ℕ :=
  Classical.choose (windowUpperCand_existsMin N x)

/-- Least absolute value on `0, …, N` that covers more than `(3 N) / 4` indices. -/
noncomputable def windowAbsUpper (N : ℕ) (x : ℕ → ℝ) : ℝ :=
  |x (windowUpperIndex N x)|

lemma windowUpperIndex_spec (N : ℕ) (x : ℕ → ℝ) :
    windowUpperIndex N x ∈ windowUpperCandIdx N x ∧
      ∀ j ∈ windowUpperCandIdx N x, windowAbsUpper N x ≤ |x j| := by
  have h := Classical.choose_spec (windowUpperCand_existsMin N x)
  refine ⟨h.1, ?_⟩
  intro j hj
  simpa [windowAbsUpper, windowUpperIndex] using h.2 j hj

lemma windowAbsUpper_const (N : ℕ) (c : ℝ) :
    windowAbsUpper N (fun _ => c) = |c| := by
  simp [windowAbsUpper]

/-- Rate `1` on the indices of `0, …, N` lying strictly above the window median
and at most the upper window cutoff. -/
def quantileBand (N : ℕ) (x : ℕ → ℝ) (j : ℕ) : Prop :=
  j ≤ N ∧ windowAbsMedian N x < |x j| ∧ |x j| ≤ windowAbsUpper N x

lemma windowCardLe_id_le (N k : ℕ) (hk : k ≤ N) :
    windowCardLe N (fun i : ℕ => (i : ℝ)) (k : ℝ) = k + 1 := by
  unfold windowCardLe
  have hfilter :
      Finset.filter (fun i : ℕ => |(i : ℝ)| ≤ (k : ℝ)) (Finset.range (N + 1)) =
        Finset.range (k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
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

lemma windowAbsMedian_id_four :
    windowAbsMedian 4 (fun i : ℕ => (i : ℝ)) = 2 := by
  let x : ℕ → ℝ := fun i => (i : ℝ)
  have hspec := windowMedianIndex_spec 4 x
  have hmem2 : (2 : ℕ) ∈ windowMedianCandIdx 4 x := by
    simp only [windowMedianCandIdx, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hc : windowCardLe 4 x |x 2| = 3 := by
      have habs : |x 2| = (2 : ℝ) := abs_of_nonneg (Nat.cast_nonneg (2 : ℕ))
      rw [habs]
      exact windowCardLe_id_le 4 2 (by omega)
    rw [hc]
    omega
  have hle : windowAbsMedian 4 x ≤ 2 := by
    have hmin := hspec.2 2 hmem2
    have habs : |x 2| = 2 := abs_of_nonneg (Nat.cast_nonneg (2 : ℕ))
    simpa [habs] using hmin
  have hge : 2 ≤ windowAbsMedian 4 x := by
    by_contra hlt
    have hlt' : windowAbsMedian 4 x < 2 := not_le.mp hlt
    have hidx := hspec.1
    simp only [windowMedianCandIdx, Finset.mem_filter, Finset.mem_range] at hidx
    have habs : windowAbsMedian 4 x = (windowMedianIndex 4 x : ℝ) := by
      simp only [windowAbsMedian, x]
      exact abs_of_nonneg (Nat.cast_nonneg _)
    have hsmall : windowMedianIndex 4 x < 2 := by
      have : (windowMedianIndex 4 x : ℝ) < 2 := by simpa [habs] using hlt'
      exact_mod_cast this
    have hk : windowMedianIndex 4 x ≤ 4 := Nat.lt_succ_iff.mp hidx.1
    have hc := windowCardLe_id_le 4 (windowMedianIndex 4 x) hk
    have habsIdx : |x (windowMedianIndex 4 x)| = (windowMedianIndex 4 x : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [habsIdx] at hidx
    rw [hc] at hidx
    omega
  linarith

lemma windowAbsUpper_id_four :
    windowAbsUpper 4 (fun i : ℕ => (i : ℝ)) = 3 := by
  let x : ℕ → ℝ := fun i => (i : ℝ)
  have hspec := windowUpperIndex_spec 4 x
  have hmem3 : (3 : ℕ) ∈ windowUpperCandIdx 4 x := by
    simp only [windowUpperCandIdx, Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    have hc : windowCardLe 4 x |x 3| = 4 := by
      have habs : |x 3| = (3 : ℝ) := abs_of_nonneg (Nat.cast_nonneg (3 : ℕ))
      rw [habs]
      exact windowCardLe_id_le 4 3 (by omega)
    rw [hc]
    omega
  have hle : windowAbsUpper 4 x ≤ 3 := by
    have hmin := hspec.2 3 hmem3
    have habs : |x 3| = 3 := abs_of_nonneg (Nat.cast_nonneg (3 : ℕ))
    simpa [habs] using hmin
  have hge : 3 ≤ windowAbsUpper 4 x := by
    by_contra hlt
    have hlt' : windowAbsUpper 4 x < 3 := not_le.mp hlt
    have hidx := hspec.1
    simp only [windowUpperCandIdx, Finset.mem_filter, Finset.mem_range] at hidx
    have habs : windowAbsUpper 4 x = (windowUpperIndex 4 x : ℝ) := by
      simp only [windowAbsUpper, x]
      exact abs_of_nonneg (Nat.cast_nonneg _)
    have hsmall : windowUpperIndex 4 x < 3 := by
      have : (windowUpperIndex 4 x : ℝ) < 3 := by simpa [habs] using hlt'
      exact_mod_cast this
    have hk : windowUpperIndex 4 x ≤ 4 := Nat.lt_succ_iff.mp hidx.1
    have hc := windowCardLe_id_le 4 (windowUpperIndex 4 x) hk
    have habsIdx : |x (windowUpperIndex 4 x)| = (windowUpperIndex 4 x : ℝ) :=
      abs_of_nonneg (Nat.cast_nonneg _)
    rw [habsIdx] at hidx
    rw [hc] at hidx
    omega
  linarith

/-- On `0, 1, 2, 3, 4` the band keeps `3` and drops the strictly larger index `4`. -/
theorem quantileBand_not_absUpwardClosed :
    ¬ absUpwardClosed 4 (quantileBand 4) := by
  intro h
  let x : ℕ → ℝ := fun i => (i : ℝ)
  have h3 : quantileBand 4 x 3 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [windowAbsMedian_id_four, abs_of_nonneg (Nat.cast_nonneg (3 : ℕ))]
      norm_num
    · rw [windowAbsUpper_id_four, abs_of_nonneg (Nat.cast_nonneg (3 : ℕ))]
      norm_num
  have hnot4 : ¬ quantileBand 4 x 4 := by
    intro h4
    have hle := h4.2.2
    rw [windowAbsUpper_id_four, abs_of_nonneg (Nat.cast_nonneg (4 : ℕ))] at hle
    norm_num at hle
  have hlt : |x 3| < |x 4| := by
    rw [abs_of_nonneg (Nat.cast_nonneg (3 : ℕ)), abs_of_nonneg (Nat.cast_nonneg (4 : ℕ))]
    norm_num
  exact hnot4 (h x 3 4 h3 (by omega) (by omega) hlt)

/-- The upper median keeps index `4` on the same sample. The two keep-sets differ. -/
theorem quantileBand_ne_growingMedLarge :
    ¬ (∀ N x j, quantileBand N x j ↔ growingMedLarge N x j) := by
  intro h
  let x : ℕ → ℝ := fun i => (i : ℝ)
  have hlarge : growingMedLarge 4 x 4 := by
    refine ⟨by omega, ?_⟩
    rw [windowAbsMedian_id_four, abs_of_nonneg (Nat.cast_nonneg (4 : ℕ))]
    norm_num
  have hnot : ¬ quantileBand 4 x 4 := by
    intro h4
    have hle := h4.2.2
    rw [windowAbsUpper_id_four, abs_of_nonneg (Nat.cast_nonneg (4 : ℕ))] at hle
    norm_num at hle
  exact hnot ((h 4 x 4).mpr hlarge)

/-- Penalty `1` on the quantile band, and the fast cap at every other index. -/
noncomputable def quantileBandPenalty (nScale A : ℝ) (n N : ℕ)
    (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  if quantileBand N x j then 1 else nScale * fastLevel A n + 1

lemma quantileBandPenalty_of_band {nScale A : ℝ} {n N : ℕ} {x : ℕ → ℝ} {j : ℕ}
    (hj : quantileBand N x j) :
    quantileBandPenalty nScale A n N x j = 1 := by
  unfold quantileBandPenalty
  simp [hj]

lemma quantileBandPenalty_of_not_band {nScale A : ℝ} {n N : ℕ} {x : ℕ → ℝ} {j : ℕ}
    (hj : ¬ quantileBand N x j) :
    quantileBandPenalty nScale A n N x j = nScale * fastLevel A n + 1 := by
  unfold quantileBandPenalty
  simp [hj]

lemma quantileBandPenalty_outside {nScale A : ℝ} {n N : ℕ} {x : ℕ → ℝ} :
    quantileBandPenalty nScale A n N x (N + 1) = nScale * fastLevel A n + 1 := by
  have hnot : ¬ quantileBand N x (N + 1) := by
    intro hj
    exact Nat.not_succ_le_self N hj.1
  exact quantileBandPenalty_of_not_band hnot

/-- The outside index exceeds every fixed bound for a large enough sample size. -/
theorem exists_quantileBandPenalty_outside_gt {nScale A B : ℝ}
    (hn : 0 < nScale) (hA : 0 ≤ A) (N : ℕ → ℕ) :
    ∃ n, B < quantileBandPenalty nScale A n (N n) (fun _ => (0 : ℝ)) (N n + 1) := by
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
  rw [quantileBandPenalty_outside]
  exact (le_max_left B 0).trans_lt hgt

theorem quantileBandPenalty_not_sameValue {nScale A : ℝ} (hn : 0 < nScale) (hA : 0 ≤ A)
    (n : ℕ) :
    ¬ SameValuePenalty (quantileBandPenalty nScale A n 4) := by
  intro h
  let x : ℕ → ℝ := fun i => (i : ℝ)
  let x' : ℕ → ℝ := fun _ => 3
  have hval : x 3 = x' 0 := by simp [x, x']
  have hband : quantileBand 4 x 3 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [windowAbsMedian_id_four, abs_of_nonneg (Nat.cast_nonneg (3 : ℕ))]
      norm_num
    · rw [windowAbsUpper_id_four, abs_of_nonneg (Nat.cast_nonneg (3 : ℕ))]
      norm_num
  have hleft := quantileBandPenalty_of_band (nScale := nScale) (A := A) (n := n)
    (N := 4) (x := x) hband
  have hnot : ¬ quantileBand 4 x' 0 := by
    intro hj
    have hmed : windowAbsMedian 4 x' = 3 := by
      simpa [x'] using windowAbsMedian_const 4 (3 : ℝ)
    have habs : |x' 0| = 3 := by simp [x']
    have hlt := hj.2.1
    rw [hmed, habs] at hlt
    exact lt_irrefl _ hlt
  have hright := quantileBandPenalty_of_not_band (nScale := nScale) (A := A) (n := n)
    (N := 4) (x := x') (j := 0) hnot
  have heq := h x x' 3 0 hval
  rw [hleft, hright] at heq
  exact (fastCap_gt_one hn hA n).ne' heq.symm

/-- Swapping an in-band index with an index past the window moves the penalty. -/
theorem quantileBandPenalty_not_indexEquivariant {nScale A : ℝ}
    (hn : 0 < nScale) (hA : 0 ≤ A) (n : ℕ) :
    ¬ IndexEquivariant (quantileBandPenalty nScale A n 4) := by
  intro h
  let x : ℕ → ℝ := fun i => (i : ℝ)
  let σ := Equiv.swap 3 5
  have heq := h σ x 5
  have hσ : σ 5 = 3 := Equiv.swap_apply_right 3 5
  have hband : quantileBand 4 x 3 := by
    refine ⟨by omega, ?_, ?_⟩
    · rw [windowAbsMedian_id_four, abs_of_nonneg (Nat.cast_nonneg (3 : ℕ))]
      norm_num
    · rw [windowAbsUpper_id_four, abs_of_nonneg (Nat.cast_nonneg (3 : ℕ))]
      norm_num
  have hright := quantileBandPenalty_of_band (nScale := nScale) (A := A) (n := n)
    (N := 4) (x := x) hband
  have hnot : ¬ quantileBand 4 (fun i => x (σ i)) 5 := by
    intro hj
    have : (5 : ℕ) ≤ 4 := hj.1
    omega
  have hleft := quantileBandPenalty_of_not_band (nScale := nScale) (A := A) (n := n)
    (N := 4) (x := fun i => x (σ i)) (j := 5) hnot
  rw [hσ, hright, hleft] at heq
  exact (fastCap_gt_one hn hA n).ne' heq

/-- A swap of two window indices preserves the window. -/
lemma window_swap_le {N a b i : ℕ} (ha : a ≤ N) (hb : b ≤ N) (hi : i ≤ N) :
    Equiv.swap a b i ≤ N := by
  by_cases hia : i = a
  · simpa [hia] using hb
  · by_cases hib : i = b
    · simpa [hib] using ha
    · simpa [Equiv.swap_apply_of_ne_of_ne hia hib] using hi

lemma windowCardLe_swap {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (x : ℕ → ℝ) (t : ℝ) :
    windowCardLe N (fun i => x (Equiv.swap a b i)) t = windowCardLe N x t := by
  let e := Equiv.swap a b
  unfold windowCardLe
  refine Finset.card_bij (fun i _ => e i) ?_ ?_ ?_
  · intro i hi
    rw [Finset.mem_filter] at hi ⊢
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (window_swap_le ha hb (Nat.lt_succ_iff.mp
      (Finset.mem_range.mp hi.1)))), ?_⟩
    simpa [e] using hi.2
  · intro i hi j hj hij
    exact e.injective hij
  · intro j hj
    rw [Finset.mem_filter] at hj
    refine ⟨e j, ?_, ?_⟩
    · rw [Finset.mem_filter]
      refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (window_swap_le ha hb
        (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj.1)))), ?_⟩
      simpa [e, Equiv.swap_apply_self] using hj.2
    · simp [e, Equiv.swap_apply_self]

lemma windowMedianCand_swap {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (x : ℕ → ℝ) (i : ℕ) :
    i ∈ windowMedianCandIdx N (fun t => x (Equiv.swap a b t)) ↔
      Equiv.swap a b i ∈ windowMedianCandIdx N x := by
  let e := Equiv.swap a b
  let y : ℕ → ℝ := fun t => x (e t)
  simp only [windowMedianCandIdx, Finset.mem_filter]
  constructor
  · intro hi
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (window_swap_le ha hb
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi.1)))), ?_⟩
    have hcard := windowCardLe_swap ha hb x |y i|
    rw [← hcard]
    simpa [y, e] using hi.2
  · intro hi
    have hiN : i ≤ N := by
      have heN : e i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi.1)
      rw [← Equiv.swap_apply_self a b i]
      exact window_swap_le ha hb heN
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hiN), ?_⟩
    have hcard := windowCardLe_swap ha hb x |x (e i)|
    rw [hcard]
    simpa [y, e] using hi.2

lemma windowAbsMedian_swap {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (x : ℕ → ℝ) :
    windowAbsMedian N (fun i => x (Equiv.swap a b i)) = windowAbsMedian N x := by
  let e := Equiv.swap a b
  let y : ℕ → ℝ := fun i => x (e i)
  let kx := windowMedianIndex N x
  let ky := e kx
  have hkx := (windowMedianIndex_spec N x).1
  have hky : ky ∈ windowMedianCandIdx N y := by
    have h := (windowMedianCand_swap ha hb x ky).mpr ?_
    · simpa [ky, e, Equiv.swap_apply_self] using h
    · simpa [ky, e, Equiv.swap_apply_self] using hkx
  have habs : |y ky| = windowAbsMedian N x := by
    unfold windowAbsMedian y ky kx e
    simp [Equiv.swap_apply_self]
  have hmy_le : windowAbsMedian N y ≤ windowAbsMedian N x := by
    have hmin := (windowMedianIndex_spec N y).2 ky hky
    simpa [habs] using hmin
  have hmx_le : windowAbsMedian N x ≤ windowAbsMedian N y := by
    let iy := windowMedianIndex N y
    have hiy := (windowMedianIndex_spec N y).1
    have hix : e iy ∈ windowMedianCandIdx N x :=
      (windowMedianCand_swap ha hb x iy).mp hiy
    have hmin := (windowMedianIndex_spec N x).2 (e iy) hix
    have hyabs : |x (e iy)| = |y iy| := by simp [y, e]
    simpa [windowAbsMedian, hyabs] using hmin
  linarith

lemma windowUpperCand_swap {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (x : ℕ → ℝ) (i : ℕ) :
    i ∈ windowUpperCandIdx N (fun t => x (Equiv.swap a b t)) ↔
      Equiv.swap a b i ∈ windowUpperCandIdx N x := by
  let e := Equiv.swap a b
  let y : ℕ → ℝ := fun t => x (e t)
  simp only [windowUpperCandIdx, Finset.mem_filter]
  constructor
  · intro hi
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (window_swap_le ha hb
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi.1)))), ?_⟩
    have hcard := windowCardLe_swap ha hb x |y i|
    rw [← hcard]
    simpa [y, e] using hi.2
  · intro hi
    have hiN : i ≤ N := by
      have heN : e i ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi.1)
      rw [← Equiv.swap_apply_self a b i]
      exact window_swap_le ha hb heN
    refine ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hiN), ?_⟩
    have hcard := windowCardLe_swap ha hb x |x (e i)|
    rw [hcard]
    simpa [y, e] using hi.2

lemma windowAbsUpper_swap {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (x : ℕ → ℝ) :
    windowAbsUpper N (fun i => x (Equiv.swap a b i)) = windowAbsUpper N x := by
  let e := Equiv.swap a b
  let y : ℕ → ℝ := fun i => x (e i)
  let kx := windowUpperIndex N x
  let ky := e kx
  have hkx := (windowUpperIndex_spec N x).1
  have hky : ky ∈ windowUpperCandIdx N y := by
    have h := (windowUpperCand_swap ha hb x ky).mpr ?_
    · simpa [ky, e, Equiv.swap_apply_self] using h
    · simpa [ky, e, Equiv.swap_apply_self] using hkx
  have habs : |y ky| = windowAbsUpper N x := by
    unfold windowAbsUpper y ky kx e
    simp [Equiv.swap_apply_self]
  have hmy_le : windowAbsUpper N y ≤ windowAbsUpper N x := by
    have hmin := (windowUpperIndex_spec N y).2 ky hky
    simpa [habs] using hmin
  have hmx_le : windowAbsUpper N x ≤ windowAbsUpper N y := by
    let iy := windowUpperIndex N y
    have hiy := (windowUpperIndex_spec N y).1
    have hix : e iy ∈ windowUpperCandIdx N x :=
      (windowUpperCand_swap ha hb x iy).mp hiy
    have hmin := (windowUpperIndex_spec N x).2 (e iy) hix
    have hyabs : |x (e iy)| = |y iy| := by simp [y, e]
    simpa [windowAbsUpper, hyabs] using hmin
  linarith

lemma quantileBand_swap {N a b : ℕ} (ha : a ≤ N) (hb : b ≤ N) (x : ℕ → ℝ) (j : ℕ) :
    quantileBand N (fun i => x (Equiv.swap a b i)) j ↔
      quantileBand N x (Equiv.swap a b j) := by
  let e := Equiv.swap a b
  let y : ℕ → ℝ := fun i => x (e i)
  have hmed := windowAbsMedian_swap ha hb x
  have hup := windowAbsUpper_swap ha hb x
  by_cases hj : j ≤ N
  · have hej : e j ≤ N := window_swap_le ha hb hj
    constructor
    · intro h
      refine ⟨hej, ?_, ?_⟩
      · rw [← hmed, ← show |x (e j)| = |y j| by simp [y, e]]
        exact h.2.1
      · rw [← hup, ← show |x (e j)| = |y j| by simp [y, e]]
        exact h.2.2
    · intro h
      refine ⟨hj, ?_, ?_⟩
      · rw [hmed]
        simpa [y, e] using h.2.1
      · rw [hup]
        simpa [y, e] using h.2.2
  · have hej : e j = j := by
      have hna : j ≠ a := by
        intro hja
        exact hj (hja ▸ ha)
      have hnb : j ≠ b := by
        intro hjb
        exact hj (hjb ▸ hb)
      exact Equiv.swap_apply_of_ne_of_ne hna hnb
    constructor
    · intro h
      exact (hj h.1).elim
    · intro h
      rw [hej] at h
      exact (hj h.1).elim

lemma quantileBandPenalty_swap_window {nScale A : ℝ} {n N a b : ℕ}
    (ha : a ≤ N) (hb : b ≤ N) (x : ℕ → ℝ) (j : ℕ) :
    quantileBandPenalty nScale A n N (fun i => x (Equiv.swap a b i)) j =
      quantileBandPenalty nScale A n N x (Equiv.swap a b j) := by
  by_cases hband : quantileBand N x (Equiv.swap a b j)
  · rw [quantileBandPenalty_of_band hband,
      quantileBandPenalty_of_band ((quantileBand_swap ha hb x j).mpr hband)]
  · rw [quantileBandPenalty_of_not_band hband,
      quantileBandPenalty_of_not_band ((quantileBand_swap ha hb x j).not.mpr hband)]

lemma measurableSet_abs_le (i j : ℕ) :
    MeasurableSet {x : ℕ → ℝ | |x i| ≤ |x j|} :=
  measurableSet_le
    (continuous_abs.measurable.comp (measurable_pi_apply i))
    (continuous_abs.measurable.comp (measurable_pi_apply j))

lemma measurableSet_abs_lt (i j : ℕ) :
    MeasurableSet {x : ℕ → ℝ | |x i| < |x j|} :=
  measurableSet_lt
    (continuous_abs.measurable.comp (measurable_pi_apply i))
    (continuous_abs.measurable.comp (measurable_pi_apply j))

lemma measurableSet_all_le_on (j : ℕ) (S : Finset ℕ) :
    MeasurableSet {x : ℕ → ℝ | ∀ i ∈ S, |x i| ≤ |x j|} := by
  have heq : {x : ℕ → ℝ | ∀ i ∈ S, |x i| ≤ |x j|} =
      ⋂ i ∈ (S : Set ℕ), {x : ℕ → ℝ | |x i| ≤ |x j|} := by
    ext x
    simp
  rw [heq]
  exact MeasurableSet.biInter S.countable_toSet fun i _ => measurableSet_abs_le i j

lemma measurableSet_windowCardGt (level N j : ℕ) :
    MeasurableSet {x : ℕ → ℝ | level < windowCardLe N x |x j|} := by
  let subs := (Finset.range (N + 1)).powerset.filter (fun S => S.card = level + 1)
  have hEq : {x : ℕ → ℝ | level < windowCardLe N x |x j|} =
      ⋃ S ∈ subs, {x : ℕ → ℝ | ∀ i ∈ S, |x i| ≤ |x j|} := by
    ext x
    simp only [Set.mem_iUnion]
    constructor
    · intro hx
      let s := (Finset.range (N + 1)).filter (fun i => |x i| ≤ |x j|)
      have hlt : level < s.card := by simpa [windowCardLe, s] using hx
      obtain ⟨S, hsub, hcard⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hlt)
      refine ⟨S, ?_, ?_⟩
      · refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (hsub.trans (Finset.filter_subset _ _)), ?_⟩
        exact hcard
      · intro i hi
        exact (Finset.mem_filter.mp (hsub hi)).2
    · rintro ⟨S, hS, hall⟩
      rw [Finset.mem_filter] at hS
      have hrange := Finset.mem_powerset.mp hS.1
      have hsub : S ⊆ (Finset.range (N + 1)).filter (fun i => |x i| ≤ |x j|) := by
        intro i hi
        exact Finset.mem_filter.mpr ⟨hrange hi, hall i hi⟩
      have hle : S.card ≤ windowCardLe N x |x j| := by
        simpa [windowCardLe] using Finset.card_le_card hsub
      rw [hS.2] at hle
      exact Nat.lt_of_succ_le hle
  rw [hEq]
  exact MeasurableSet.biUnion subs.countable_toSet fun _ _ => measurableSet_all_le_on j _

/-- The median is strictly below `|x a|` exactly when some median candidate is. -/
lemma windowAbsMedian_lt_iff (N a : ℕ) (x : ℕ → ℝ) :
    windowAbsMedian N x < |x a| ↔
      ∃ k ∈ Finset.range (N + 1), N / 2 < windowCardLe N x |x k| ∧ |x k| < |x a| := by
  constructor
  · intro hlt
    have hspec := windowMedianIndex_spec N x
    refine ⟨windowMedianIndex N x, ?_, ?_, ?_⟩
    · exact (Finset.mem_filter.mp hspec.1).1
    · exact (Finset.mem_filter.mp hspec.1).2
    · simpa [windowAbsMedian] using hlt
  · rintro ⟨k, hk, hcard, habs⟩
    have hmem : k ∈ windowMedianCandIdx N x := by
      exact Finset.mem_filter.mpr ⟨hk, hcard⟩
    have hmin := (windowMedianIndex_spec N x).2 k hmem
    exact hmin.trans_lt habs

lemma windowAbsUpper_lt_iff (N a : ℕ) (x : ℕ → ℝ) :
    windowAbsUpper N x < |x a| ↔
      ∃ k ∈ Finset.range (N + 1),
        (3 * N) / 4 < windowCardLe N x |x k| ∧ |x k| < |x a| := by
  constructor
  · intro hlt
    have hspec := windowUpperIndex_spec N x
    refine ⟨windowUpperIndex N x, ?_, ?_, ?_⟩
    · exact (Finset.mem_filter.mp hspec.1).1
    · exact (Finset.mem_filter.mp hspec.1).2
    · simpa [windowAbsUpper] using hlt
  · rintro ⟨k, hk, hcard, habs⟩
    have hmem : k ∈ windowUpperCandIdx N x := Finset.mem_filter.mpr ⟨hk, hcard⟩
    have hmin := (windowUpperIndex_spec N x).2 k hmem
    exact hmin.trans_lt habs

lemma measurableSet_windowAbsMedian_lt (N a : ℕ) :
    MeasurableSet {x : ℕ → ℝ | windowAbsMedian N x < |x a|} := by
  have hEq : {x : ℕ → ℝ | windowAbsMedian N x < |x a|} =
      ⋃ k ∈ (Finset.range (N + 1) : Set ℕ),
        {x : ℕ → ℝ | N / 2 < windowCardLe N x |x k|} ∩ {x : ℕ → ℝ | |x k| < |x a|} := by
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · intro hx
      obtain ⟨k, hk, hcard, habs⟩ := (windowAbsMedian_lt_iff N a x).mp hx
      refine ⟨k, hk, ?_⟩
      simpa [Set.mem_inter_iff, Set.mem_setOf_eq] using And.intro hcard habs
    · intro hx
      obtain ⟨k, hk, hmem⟩ := hx
      have hpair : N / 2 < windowCardLe N x |x k| ∧ |x k| < |x a| := by
        simpa [Set.mem_inter_iff, Set.mem_setOf_eq] using hmem
      exact (windowAbsMedian_lt_iff N a x).mpr ⟨k, hk, hpair.1, hpair.2⟩
  rw [hEq]
  exact MeasurableSet.biUnion (Finset.range (N + 1)).countable_toSet fun k _ =>
    (measurableSet_windowCardGt (N / 2) N k).inter (measurableSet_abs_lt k a)

lemma measurableSet_windowAbsUpper_lt (N a : ℕ) :
    MeasurableSet {x : ℕ → ℝ | windowAbsUpper N x < |x a|} := by
  have hEq : {x : ℕ → ℝ | windowAbsUpper N x < |x a|} =
      ⋃ k ∈ (Finset.range (N + 1) : Set ℕ),
        {x : ℕ → ℝ | (3 * N) / 4 < windowCardLe N x |x k|} ∩
          {x : ℕ → ℝ | |x k| < |x a|} := by
    ext x
    rw [Set.mem_iUnion₂]
    constructor
    · intro hx
      obtain ⟨k, hk, hcard, habs⟩ := (windowAbsUpper_lt_iff N a x).mp hx
      refine ⟨k, hk, ?_⟩
      simpa [Set.mem_inter_iff, Set.mem_setOf_eq] using And.intro hcard habs
    · intro hx
      obtain ⟨k, hk, hmem⟩ := hx
      have hpair : (3 * N) / 4 < windowCardLe N x |x k| ∧ |x k| < |x a| := by
        simpa [Set.mem_inter_iff, Set.mem_setOf_eq] using hmem
      exact (windowAbsUpper_lt_iff N a x).mpr ⟨k, hk, hpair.1, hpair.2⟩
  rw [hEq]
  exact MeasurableSet.biUnion (Finset.range (N + 1)).countable_toSet fun k _ =>
    (measurableSet_windowCardGt ((3 * N) / 4) N k).inter (measurableSet_abs_lt k a)

lemma measurableSet_quantileBand (N j : ℕ) :
    MeasurableSet {x : ℕ → ℝ | quantileBand N x j} := by
  by_cases hj : j ≤ N
  · have hEq : {x : ℕ → ℝ | quantileBand N x j} =
        {x | windowAbsMedian N x < |x j|} ∩ {x | windowAbsUpper N x < |x j|}ᶜ := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_setOf_eq, quantileBand]
      constructor
      · rintro ⟨-, hmed, hup⟩
        exact ⟨hmed, not_lt.mpr hup⟩
      · rintro ⟨hmed, hup⟩
        exact ⟨hj, hmed, not_lt.mp hup⟩
    rw [hEq]
    exact (measurableSet_windowAbsMedian_lt N j).inter
      (measurableSet_windowAbsUpper_lt N j).compl
  · have hEq : {x : ℕ → ℝ | quantileBand N x j} = ∅ := by
      ext x
      constructor
      · intro hx
        exact False.elim (hj hx.1)
      · intro hx
        cases hx
    rw [hEq]
    exact MeasurableSet.empty

lemma measurable_quantileBandPenalty (nScale A : ℝ) (n N j : ℕ) :
    Measurable fun x : ℕ → ℝ => quantileBandPenalty nScale A n N x j := by
  unfold quantileBandPenalty
  exact Measurable.ite (measurableSet_quantileBand N j) measurable_const measurable_const

/-- The quantile-band penalty covers the first `n` zero coordinates and excludes
one nonzero coefficient with probability tending to `0` when the window length
tends to infinity. Swaps inside the window preserve the band. The penalty is
not given `jStar`. The coordinate values are not conditioned on a slab. -/
theorem tendsto_measureReal_quantileBandPenalty_sep (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) {nScale : ℝ} (hnScale : 0 < nScale)
    {A : ℝ} (hA : 0 ≤ A) {N : ℕ → ℕ} (hN : Tendsto N atTop atTop) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | (∀ i ∈ Finset.range n,
            nScale * |x (ι i)| ≤ quantileBandPenalty nScale A n (N n) x (ι i)) ∧
          quantileBandPenalty nScale A n (N n) x jStar < nScale * |x jStar|})
      atTop (𝓝 0) := by
  have _usedScale : 0 < nScale := hnScale
  have _usedA : 0 ≤ A := hA
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  set R : ℝ := Real.exp (2 * (s.max' hs) * |β jStar|)
  have hR0 : 0 ≤ R := Real.exp_nonneg _
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  let m : ℕ := Nat.ceil (R / ε) + 1
  have hmpos : 0 < m := by positivity
  have hmR : R / (m : ℝ) < ε := by
    have hceil : R / ε ≤ (Nat.ceil (R / ε) : ℝ) := Nat.le_ceil _
    have hmgt : (Nat.ceil (R / ε) : ℝ) + 1 ≤ (m : ℝ) := by simp [m]
    have hden : 0 < (m : ℝ) := Nat.cast_pos.mpr hmpos
    have hdiv : R / ε < (m : ℝ) := by linarith
    have hmul : R < ε * (m : ℝ) := by
      have hdiv' : R < (m : ℝ) * ε := by rwa [div_lt_iff₀ hε] at hdiv
      linarith
    rw [div_lt_iff₀ hden]
    exact hmul
  have hwin := eventually_window_covers_prefix (ι := ι) hN m
  rcases eventually_atTop.mp hwin with ⟨n0, hn0⟩
  rcases eventually_atTop.mp
      (hN (show ∀ᶠ n : ℕ in atTop, jStar ≤ n from eventually_ge_atTop jStar)) with
    ⟨nStar, hnStar⟩
  refine ⟨max nStar (max n0 m), fun n hn => ?_⟩
  have hnS : nStar ≤ n := (le_max_left _ _).trans hn
  have hn0n : n0 ≤ n := (le_max_left _ _).trans ((le_max_right _ _).trans hn)
  have hmn : m ≤ n :=
    (le_max_right _ _).trans ((le_max_right _ _).trans hn)
  have hjN : jStar ≤ N n := hnStar n hnS
  have hcover : ∀ i ∈ Finset.range m, ι i ≤ N n := hn0 n hn0n
  let φ : (ℕ → ℝ) → ℕ → ℝ := quantileBandPenalty nScale A n (N n)
  let excl : ℕ → Set (ℕ → ℝ) := fun j => {x | φ x j < nScale * |x j|}
  have hexcl : ∀ j, MeasurableSet (excl j) := by
    intro j
    exact measurableSet_lt (measurable_quantileBandPenalty nScale A n (N n) j)
      (Measurable.mul measurable_const
        (continuous_abs.measurable.comp (measurable_pi_apply j)))
  let sepM : Set (ℕ → ℝ) :=
    {x | x ∈ excl jStar ∧ ∀ i ∈ Finset.range m, x ∉ excl (ι i)}
  have hsepMeas : MeasurableSet sepM := by
    have hrest : MeasurableSet {x | ∀ i ∈ Finset.range m, x ∉ excl (ι i)} := by
      have heq : {x | ∀ i ∈ Finset.range m, x ∉ excl (ι i)} =
          ⋂ i : Finset.range m, (excl (ι i.val))ᶜ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_compl_iff]
        constructor
        · intro hx i
          exact hx i i.property
        · intro hx i hi
          exact hx ⟨i, hi⟩
      rw [heq]
      exact MeasurableSet.iInter fun i => (hexcl (ι i.val)).compl
    rw [show sepM = excl jStar ∩ {x | ∀ i ∈ Finset.range m, x ∉ excl (ι i)} by
      ext x; simp [sepM]]
    exact (hexcl jStar).inter hrest
  have hsepEq : {x | (∀ i ∈ Finset.range m,
        nScale * |x (ι i)| ≤ φ x (ι i)) ∧ φ x jStar < nScale * |x jStar|} = sepM := by
    ext x
    simp only [sepM, excl, φ, Set.mem_setOf]
    constructor
    · intro hx
      refine ⟨hx.2, fun i hi => not_lt.mpr (hx.1 i hi)⟩
    · intro hx
      refine ⟨fun i hi => not_lt.mp (hx.2 i hi), hx.1⟩
  let alt : ℕ → Set (ℕ → ℝ) := fun k =>
    {x | x ∈ excl (ι k) ∧ x ∉ excl jStar ∧
      ∀ i ∈ Finset.range m, i ≠ k → x ∉ excl (ι i)}
  have haltMeas : ∀ k, MeasurableSet (alt k) := by
    intro k
    have hrest : MeasurableSet {x | ∀ i ∈ Finset.range m, i ≠ k → x ∉ excl (ι i)} := by
      let rest : Finset ℕ := (Finset.range m).erase k
      have heq : {x | ∀ i ∈ Finset.range m, i ≠ k → x ∉ excl (ι i)} =
          ⋂ i : rest, (excl (ι i.val))ᶜ := by
        ext x
        simp only [Set.mem_iInter, Set.mem_compl_iff]
        constructor
        · intro hx i
          have hi := Finset.mem_erase.mp i.property
          exact hx i.val hi.2 hi.1
        · intro hx i hi hik
          exact hx ⟨i, Finset.mem_erase.mpr ⟨hik, hi⟩⟩
      rw [heq]
      exact MeasurableSet.iInter fun i => (hexcl (ι i.val)).compl
    exact (hexcl (ι k)).inter ((hexcl jStar).compl.inter hrest)
  have hdisj : PairwiseDisjoint (↑(Finset.range m)) alt := by
    intro a ha b hb hab
    simp only [Function.onFun]
    rw [Set.disjoint_left]
    intro x hx hxb
    have hnot : x ∉ excl (ι a) := hxb.2.2 a ha hab
    exact hnot hx.1
  have hterm : ∀ k ∈ Finset.range m,
      (designLaw β v s w).real sepM ≤ R * (designLaw β v s w).real (alt k) := by
    intro k hk
    have hstar : ι k ≠ jStar := by
      intro h
      exact hj (by simpa [h] using hzero k)
    have hιN : ι k ≤ N n := hcover k hk
    let e := Equiv.swap jStar (ι k)
    let T := MeasurableEquiv.piCongrLeft (fun _ : ℕ => ℝ) e
    have hTx : ∀ x j, T x j = x (e j) := by
      intro x j
      have happly :=
        MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : ℕ => ℝ) e x (e j)
      rw [Equiv.swap_apply_self] at happly
      exact happly
    have hswapPen : ∀ x j,
        φ (fun i => x (e i)) j = φ x (e j) :=
      fun x j => quantileBandPenalty_swap_window hjN hιN x j
    have hexclIff : ∀ x j, T x ∈ excl j ↔ x ∈ excl (e j) := by
      intro x j
      simp only [excl, Set.mem_setOf]
      have hcomp : T x = fun i => x (e i) := funext fun i => hTx x i
      rw [hcomp, hswapPen x j]
    have hpre : T ⁻¹' sepM = alt k := by
      ext x
      constructor
      · intro hx
        have hstarMem : x ∈ excl (ι k) := by
          have h := (hexclIff x jStar).mp hx.1
          simpa [e, Equiv.swap_apply_left] using h
        have hnotStar : x ∉ excl jStar := by
          intro hbad
          have hnot := hx.2 k hk
          have h := (hexclIff x (ι k)).not.mp hnot
          exact h (by simpa [e, Equiv.swap_apply_right] using hbad)
        refine ⟨hstarMem, hnotStar, ?_⟩
        intro i hi hik
        have hnot := hx.2 i hi
        have he : e (ι i) = ι i := by
          have hiStar : ι i ≠ jStar := by
            intro h
            exact hj (by simpa [h] using hzero i)
          have hiK : ι i ≠ ι k := fun h => hik (hι h)
          exact Equiv.swap_apply_of_ne_of_ne hiStar hiK
        have h := (hexclIff x (ι i)).not.mp hnot
        simpa [he] using h
      · intro hx
        refine ⟨?_, ?_⟩
        · have h := (hexclIff x jStar).mpr ?_
          · simpa [sepM] using h
          · simpa [e, Equiv.swap_apply_left] using hx.1
        · intro i hi
          have h := (hexclIff x (ι i)).not.mpr ?_
          · exact h
          · by_cases hik : i = k
            · subst hik
              simpa [e, Equiv.swap_apply_right] using hx.2.1
            · have he : e (ι i) = ι i := by
                have hiStar : ι i ≠ jStar := by
                  intro h
                  exact hj (by simpa [h] using hzero i)
                have hiK : ι i ≠ ι k := fun h => hik (hι h)
                exact Equiv.swap_apply_of_ne_of_ne hiStar hiK
              simpa [he] using hx.2.2 i hi hik
    haveI : ∀ j, IsProbabilityMeasure (coeffLaw (β ∘ e) v s w j) :=
      fun j => coeffLaw_isProbability hs hpos hw (β ∘ e) j
    have hmap := Measure.infinitePi_map_piCongrLeft (μ := coeffLaw (β ∘ e) v s w)
      (X := fun _ : ℕ => ℝ) e
    have hpush : (designLaw β v s w).map T = designLaw (β ∘ e) v s w := by
      have hμ : (fun i => coeffLaw (β ∘ e) v s w (e i)) = coeffLaw β v s w := by
        funext i
        simp only [coeffLaw]
        rw [Function.comp_apply, Equiv.swap_apply_self]
      simpa [designLaw, T, hμ] using hmap
    have hprob : (designLaw (β ∘ e) v s w).real sepM =
        (designLaw β v s w).real (alt k) := by
      have hmapSet : (designLaw β v s w).map T sepM =
          (designLaw β v s w) (T ⁻¹' sepM) :=
        Measure.map_apply T.measurable hsepMeas
      rw [hpre] at hmapSet
      have hpushSep := congr_arg (fun μ : Measure (ℕ → ℝ) => μ sepM) hpush
      have hmeasEq : (designLaw (β ∘ e) v s w) sepM =
          (designLaw β v s w) (alt k) := by
        rw [← hpushSep, hmapSet]
      simp [Measure.real, hmeasEq]
    have hle := designLaw_real_le_swap (a := jStar) (b := ι k) hv hs hpos hw
      (Ne.symm hstar) (hzero k) hsepMeas
    rw [hprob] at hle
    simpa [R] using hle
  have hunion : (designLaw β v s w).real (⋃ k ∈ Finset.range m, alt k) =
      ∑ k ∈ Finset.range m, (designLaw β v s w).real (alt k) := by
    rw [measureReal_biUnion_finset hdisj (fun k _ => haltMeas k)
      (fun _ _ => measure_ne_top _ _)]
  have hunionLe : (designLaw β v s w).real (⋃ k ∈ Finset.range m, alt k) ≤ 1 := by
    rw [show (1 : ℝ) = (designLaw β v s w).real Set.univ by
      simp [measureReal_def, measure_univ]]
    exact measureReal_mono (Set.subset_univ _) (measure_ne_top _ _)
  have hsum : (m : ℝ) * (designLaw β v s w).real sepM ≤ R := by
    have hsumLe : ∑ k ∈ Finset.range m, (designLaw β v s w).real sepM ≤
        R * (designLaw β v s w).real (⋃ k ∈ Finset.range m, alt k) := by
      calc
        ∑ k ∈ Finset.range m, (designLaw β v s w).real sepM
            ≤ ∑ k ∈ Finset.range m, R * (designLaw β v s w).real (alt k) :=
              Finset.sum_le_sum hterm
        _ = R * ∑ k ∈ Finset.range m, (designLaw β v s w).real (alt k) := by
              rw [Finset.mul_sum]
        _ = R * (designLaw β v s w).real (⋃ k ∈ Finset.range m, alt k) := by
              rw [hunion]
    have hcard : ∑ k ∈ Finset.range m, (designLaw β v s w).real sepM =
        (m : ℝ) * (designLaw β v s w).real sepM := by
      simp [Finset.sum_const, Finset.card_range]
    have hRmul : R * (designLaw β v s w).real (⋃ k ∈ Finset.range m, alt k) ≤ R := by
      have := mul_le_mul_of_nonneg_left hunionLe hR0
      simpa using this
    linarith
  have hsepMle : (designLaw β v s w).real sepM ≤ R / (m : ℝ) := by
    have hmcast : (0 : ℝ) < m := Nat.cast_pos.mpr hmpos
    exact (le_div_iff₀ hmcast).2 (by simpa [mul_comm] using hsum)
  set Sep : Set (ℕ → ℝ) :=
    {x | (∀ i ∈ Finset.range n,
        nScale * |x (ι i)| ≤ quantileBandPenalty nScale A n (N n) x (ι i)) ∧
      quantileBandPenalty nScale A n (N n) x jStar < nScale * |x jStar|}
  have hsub : Sep ⊆ {x | (∀ i ∈ Finset.range m,
      nScale * |x (ι i)| ≤ φ x (ι i)) ∧ φ x jStar < nScale * |x jStar|} := by
    intro x hx
    refine ⟨?_, hx.2⟩
    intro i hi
    exact hx.1 i (Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hmn))
  have hsepLe := measureReal_mono (μ := designLaw β v s w) hsub (measure_ne_top _ _)
  have hsep0 : 0 ≤ (designLaw β v s w).real Sep := measureReal_nonneg
  rw [Real.dist_eq, sub_zero, abs_of_nonneg hsep0]
  have hmid : (designLaw β v s w).real
      {x | (∀ i ∈ Finset.range m, nScale * |x (ι i)| ≤ φ x (ι i)) ∧
        φ x jStar < nScale * |x jStar|} = (designLaw β v s w).real sepM := by
    rw [hsepEq]
  have hfin : (designLaw β v s w).real Sep ≤ R / (m : ℝ) := by
    exact hsepLe.trans (hmid ▸ hsepMle)
  exact hfin.trans_lt hmR

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
