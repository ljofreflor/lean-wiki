/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactive
import Mathlib.Tactic.IntervalCases

/-!
# Readouts of `n` coordinates

Two measurable maps from the orthogonal sample to `n` coordinates. Neither is
given an enumeration `ι` of the true zeros.

`tailRead n` reads coordinates `n, n+1, …`. If only finitely many coefficients
are nonzero, then for every large `n` this block is an injective enumeration of
true zeros, and `convSampleNpmle` on it converges in probability to the shared
weights. The enumeration depends on `n`. A single `n`-independent `ι` does not
match the block. The pilot theorem is applied only after the pushforward is the
centered law.

`smallAbsRead` reads the `n` indices in `0, …, N n` of smallest absolute value,
with ties broken by the smaller index. When `n ≤ N n`, those indices are the
`n` lowest after the absolute-value maximum is removed. If the window contains
one fixed nonzero coefficient, this readout agrees with every injective zero
enumeration with probability tending to `0`. The hypothesis of
`tendsto_measureReal_convSampleNpmle_of_selectionAgree` fails for it. The
coordinate values are not conditioned on a slab.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ENNReal NNReal BigOperators

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

set_option linter.style.haveILetI false

/-- Coordinates `n, n+1, …`. The map does not read `ι` or the coefficient vector. -/
def tailRead (n : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun i => x (n + i)

lemma tailRead_eq_zeroExtract (n : ℕ) :
    tailRead n = zeroExtract (fun i => n + i) := rfl

lemma measurable_tailRead (n : ℕ) : Measurable (tailRead n) :=
  measurable_zeroExtract _

lemma tailRead_injective (n : ℕ) : Function.Injective (fun i => n + i) :=
  fun _ _ h => Nat.add_left_cancel h

/-- If every coefficient past a fixed index vanishes, the tail is centered for
every large block, and `convSampleNpmle` converges in probability to the shared
weights. The centered selector is applied only to that pushforward. -/
theorem tendsto_measureReal_convSampleNpmle_of_tailRead (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} (hfin : ∃ J, ∀ j, J ≤ j → β j = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (tailRead n x)) w})
      atTop (𝓝 0) := by
  obtain ⟨J, hJ⟩ := hfin
  haveI : NeZero v := ⟨hv⟩
  have hcent := tendsto_measureReal_convSampleNpmle_of_pilot hv hs hpos w hw hε
  refine hcent.congr' ?_
  filter_upwards [eventually_ge_atTop J] with n hn
  let ιn : ℕ → ℕ := fun i => n + i
  have hι : Function.Injective ιn := tailRead_injective n
  have hzero : ∀ i, β (ιn i) = 0 := fun i =>
    hJ (n + i) (le_trans hn (Nat.le_add_right _ _))
  have hpush := designLaw_map_zeroExtract hv hs hpos hw hι hzero
  let bad : Set (ℕ → ℝ) :=
    {y | ε ≤ l1On s (convSampleNpmle (v := v) s n y) w}
  have hbad : MeasurableSet bad :=
    measurableSet_convSampleNpmle_far (v := v) hs hpos n w ε
  have hpre : {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (tailRead n x)) w} =
      zeroExtract ιn ⁻¹' bad := by
    have hfun : tailRead n = zeroExtract ιn := rfl
    simp [hfun, bad]
  rw [hpre, measureReal_def, measureReal_def,
    ← Measure.map_apply (measurable_zeroExtract ιn) hbad, hpush]

/-- A probability and the probability of its complement sum to at least `1`. -/
lemma one_le_measureReal_add_compl {μ : Measure (ℕ → ℝ)} [IsProbabilityMeasure μ]
    (A : Set (ℕ → ℝ)) : 1 ≤ μ.real A + μ.real Aᶜ := by
  have hle : μ Set.univ ≤ μ A + μ Aᶜ := by
    simpa [Set.union_compl_self] using measure_union_le (μ := μ) A Aᶜ
  rw [measure_univ] at hle
  have hA : μ A ≠ ⊤ := measure_ne_top μ A
  have hC : μ Aᶜ ≠ ⊤ := measure_ne_top μ Aᶜ
  have hsum : (μ A + μ Aᶜ).toReal = (μ A).toReal + (μ Aᶜ).toReal :=
    ENNReal.toReal_add hA hC
  have hmono : ((1 : ℝ≥0∞).toReal) ≤ (μ A + μ Aᶜ).toReal :=
    ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hA, hC⟩) hle
  simpa [Measure.real, hsum, ENNReal.toReal_one] using hmono

lemma not_tendsto_measureReal_compl_of_tendsto_zero {μ : Measure (ℕ → ℝ)}
    [IsProbabilityMeasure μ] {A : ℕ → Set (ℕ → ℝ)}
    (hA : Tendsto (fun n => μ.real (A n)) atTop (𝓝 0)) :
    ¬ Tendsto (fun n => μ.real (A n)ᶜ) atTop (𝓝 0) := by
  intro hdis
  have hhalf : (0 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨N1, hN1⟩ := (Metric.tendsto_atTop.mp hA) (1 / 2) hhalf
  obtain ⟨N2, hN2⟩ := (Metric.tendsto_atTop.mp hdis) (1 / 2) hhalf
  let n := max N1 N2
  have hAn : μ.real (A n) < 1 / 2 := by
    have hdist := hN1 n (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hdist
  have hDn : μ.real (A n)ᶜ < 1 / 2 := by
    have hdist := hN2 n (le_max_right _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hdist
  have hsum := one_le_measureReal_add_compl (μ := μ) (A n)
  linarith

/-- The tail does not agree with one fixed zero enumeration. For every large `n`
the first tail coordinate is a different index, so agreement sits in a null
diagonal. -/
theorem tendsto_measureReal_tailRead_fixedEnum_agrees (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (β : ℕ → ℝ) (ι : ℕ → ℕ) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | agreesOn n (tailRead n x) (zeroExtract ι x)})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  refine ⟨ι 0 + 1, fun n hn => ?_⟩
  have hne : n ≠ ι 0 := by omega
  have hsub : {x | agreesOn n (tailRead n x) (zeroExtract ι x)} ⊆ {x | x n = x (ι 0)} := by
    intro x hx
    have h0 : 0 ∈ Finset.range n := Finset.mem_range.mpr (by omega)
    simpa [agreesOn, tailRead, zeroExtract] using hx 0 h0
  have hnull : (designLaw β v s w).real {x | x n = x (ι 0)} = 0 := by
    rw [measureReal_def, designLaw_coord_eq_zero hv hs hpos hw β hne, ENNReal.toReal_zero]
  have hbound : (designLaw β v s w).real
      {x | agreesOn n (tailRead n x) (zeroExtract ι x)} ≤ 0 := by
    calc
      (designLaw β v s w).real {x | agreesOn n (tailRead n x) (zeroExtract ι x)} ≤
          (designLaw β v s w).real {x | x n = x (ι 0)} :=
        measureReal_mono hsub (measure_ne_top _ _)
      _ = 0 := hnull
  have hzero : (designLaw β v s w).real
      {x | agreesOn n (tailRead n x) (zeroExtract ι x)} = 0 :=
    le_antisymm hbound measureReal_nonneg
  rw [hzero, Real.dist_eq, sub_zero, abs_zero]
  exact hε

/-- Disagreement of the tail with a fixed enumeration does not tend to `0`.
`tendsto_measureReal_convSampleNpmle_of_selectionAgree` does not apply to one
`n`-independent `ι`. -/
theorem not_tendsto_measureReal_tailRead_fixedEnum_disagreement (hv : v ≠ 0)
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (β : ℕ → ℝ) (ι : ℕ → ℕ) :
    ¬ Tendsto (fun n => (designLaw β v s w).real
        {x | ¬ agreesOn n (tailRead n x) (zeroExtract ι x)})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hagree := tendsto_measureReal_tailRead_fixedEnum_agrees hv hs hpos hw β ι
  have hset : ∀ n, {x | ¬ agreesOn n (tailRead n x) (zeroExtract ι x)} =
      {x | agreesOn n (tailRead n x) (zeroExtract ι x)}ᶜ := by
    intro n
    ext x
    simp
  simpa [hset] using
    not_tendsto_measureReal_compl_of_tendsto_zero (μ := designLaw β v s w) hagree

/-! ## Smallest absolute values on a window -/

/-- Strict lexicographic order: smaller absolute value, then smaller index. -/
def absLexLt (x : ℕ → ℝ) (i j : ℕ) : Prop :=
  |x i| < |x j| ∨ |x i| = |x j| ∧ i < j

lemma absLexLt_irrefl (x : ℕ → ℝ) (i : ℕ) : ¬ absLexLt x i i := by
  intro h
  rcases h with hlt | ⟨_, hlt⟩
  · exact lt_irrefl _ hlt
  · exact lt_irrefl _ hlt

lemma absLexLt_abs_le {x : ℕ → ℝ} {i j : ℕ} (h : absLexLt x i j) :
    |x i| ≤ |x j| := by
  rcases h with hlt | ⟨heq, _⟩
  · exact le_of_lt hlt
  · exact le_of_eq heq

lemma absLexLt_trans {x : ℕ → ℝ} {a b c : ℕ}
    (hab : absLexLt x a b) (hbc : absLexLt x b c) : absLexLt x a c := by
  rcases hab with hab | ⟨hab, habi⟩
  · rcases hbc with hbc | ⟨hbc, _⟩
    · exact Or.inl (hab.trans hbc)
    · exact Or.inl (hab.trans_eq hbc)
  · rcases hbc with hbc | ⟨hbc, hbci⟩
    · exact Or.inl (hab.trans_lt hbc)
    · exact Or.inr ⟨hab.trans hbc, habi.trans hbci⟩

lemma absLexLt_total (x : ℕ → ℝ) {i j : ℕ} (hne : i ≠ j) :
    absLexLt x i j ∨ absLexLt x j i := by
  rcases lt_trichotomy |x i| |x j| with hlt | heq | hgt
  · exact Or.inl (Or.inl hlt)
  · rcases lt_or_gt_of_ne hne with hij | hji
    · exact Or.inl (Or.inr ⟨heq, hij⟩)
    · exact Or.inr (Or.inr ⟨heq.symm, hji⟩)
  · exact Or.inr (Or.inl hgt)

/-- Number of window indices strictly before `j` in `absLexLt`. -/
def rankCount (N : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℕ :=
  ((Finset.range (N + 1)).filter (fun i => absLexLt x i j)).card

lemma rankCount_lt_of_absLexLt {N i j : ℕ} {x : ℕ → ℝ}
    (hi : i ≤ N) (h : absLexLt x i j) :
    rankCount N x i < rankCount N x j := by
  unfold rankCount
  set fi := (Finset.range (N + 1)).filter (fun k => absLexLt x k i)
  set fj := (Finset.range (N + 1)).filter (fun k => absLexLt x k j)
  have hsub : fi ⊆ fj := by
    intro k hk
    obtain ⟨hkN, hkt⟩ := Finset.mem_filter.mp hk
    exact Finset.mem_filter.mpr ⟨hkN, absLexLt_trans hkt h⟩
  have hmem : i ∈ fj \ fi := by
    refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hi), h⟩
    · intro hifi
      exact absLexLt_irrefl x i (Finset.mem_filter.mp hifi).2
  have hcard := Finset.card_sdiff_add_card_eq_card hsub
  have hpos : 0 < (fj \ fi).card := Finset.card_pos.mpr ⟨i, hmem⟩
  omega

lemma rankCount_injective {N i j : ℕ} {x : ℕ → ℝ} (hi : i ≤ N) (hj : j ≤ N)
    (h : rankCount N x i = rankCount N x j) : i = j := by
  by_contra hne
  rcases absLexLt_total x hne with hlt | hlt
  · exact (ne_of_lt (rankCount_lt_of_absLexLt hi hlt)) h
  · exact (ne_of_lt (rankCount_lt_of_absLexLt hj hlt)) h.symm

lemma rankCount_injOn (N : ℕ) (x : ℕ → ℝ) :
    Set.InjOn (rankCount N x) (Finset.range (N + 1)) := by
  intro a ha b hb hab
  exact rankCount_injective (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb)) hab

lemma rankCount_le_of_le {N j : ℕ} (hj : j ≤ N) (x : ℕ → ℝ) :
    rankCount N x j ≤ N := by
  unfold rankCount
  have hsub : (Finset.range (N + 1)).filter (fun i => absLexLt x i j) ⊆
      (Finset.range (N + 1)).erase j := by
    intro i hi
    obtain ⟨hiN, hlt⟩ := Finset.mem_filter.mp hi
    refine Finset.mem_erase.mpr ⟨?_, hiN⟩
    intro hij
    exact absLexLt_irrefl x j (hij ▸ hlt)
  have herase : ((Finset.range (N + 1)).erase j).card = N := by
    rw [Finset.card_erase_of_mem (Finset.mem_range.mpr (Nat.lt_succ_of_le hj)),
      Finset.card_range]
    omega
  exact (Finset.card_le_card hsub).trans (le_of_eq herase)

lemma exists_rankCount {N k : ℕ} (hk : k ≤ N) (x : ℕ → ℝ) :
    ∃ j, j ≤ N ∧ rankCount N x j = k := by
  let img := (Finset.range (N + 1)).image (rankCount N x)
  have hcard : img.card = N + 1 := by
    rw [Finset.card_image_of_injOn (rankCount_injOn N x), Finset.card_range]
  have hsub : img ⊆ Finset.range (N + 1) := by
    intro m hm
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
    exact Finset.mem_range.mpr
      (Nat.lt_succ_of_le (rankCount_le_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)) x))
  have hle : (Finset.range (N + 1)).card ≤ img.card := by
    rw [hcard, Finset.card_range]
  have hfull : img = Finset.range (N + 1) :=
    Finset.eq_of_subset_of_card_le hsub hle
  have hkmem : k ∈ img := by
    rw [hfull]
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le hk)
  obtain ⟨j, hj, hjr⟩ := Finset.mem_image.mp hkmem
  exact ⟨j, Nat.lt_succ_iff.mp (Finset.mem_range.mp hj), hjr⟩

/-- Index in `0, …, N` whose `absLexLt` rank is `k`. It is `0` when `k > N`. -/
def smallAbsIndex (N k : ℕ) (x : ℕ → ℝ) : ℕ :=
  if h : ∃ j, j ≤ N ∧ rankCount N x j = k then Nat.find h else 0

lemma smallAbsIndex_spec {N k : ℕ} (hk : k ≤ N) (x : ℕ → ℝ) :
    smallAbsIndex N k x ≤ N ∧ rankCount N x (smallAbsIndex N k x) = k := by
  have hex := exists_rankCount hk x
  unfold smallAbsIndex
  split
  · rename_i h
    exact Nat.find_spec h
  · rename_i hnot
    exact absurd hex hnot

lemma smallAbsIndex_eq_of_rank {N k j : ℕ} {x : ℕ → ℝ} (hk : k ≤ N) (hj : j ≤ N)
    (hr : rankCount N x j = k) : smallAbsIndex N k x = j := by
  have hs := smallAbsIndex_spec hk x
  exact rankCount_injective hs.1 hj (hs.2.trans hr.symm)

lemma absLexLt_of_rankCount_lt {N i j : ℕ} {x : ℕ → ℝ} (_hi : i ≤ N) (hj : j ≤ N)
    (h : rankCount N x i < rankCount N x j) : absLexLt x i j := by
  by_contra hnot
  have hne : i ≠ j := by
    intro hij
    subst hij
    exact lt_irrefl _ h
  rcases absLexLt_total x hne with hlt | hlt
  · exact hnot hlt
  · exact not_lt_of_ge (rankCount_lt_of_absLexLt hj hlt).le h

/-- The absolute-value maximum on `0, …, N`, with the largest index on a tie. -/
def absMaxIndex (N : ℕ) (x : ℕ → ℝ) : ℕ :=
  smallAbsIndex N N x

lemma abs_le_absMaxIndex {N i : ℕ} (hi : i ≤ N) (x : ℕ → ℝ) :
    |x i| ≤ |x (absMaxIndex N x)| := by
  have hmax := smallAbsIndex_spec (le_refl N) x
  by_cases h : i = absMaxIndex N x
  · simp [h]
  · have hrne : rankCount N x i ≠ N := by
      intro hr
      exact h (smallAbsIndex_eq_of_rank (le_refl N) hi hr).symm
    have hlt : rankCount N x i < rankCount N x (absMaxIndex N x) := by
      have hrle := rankCount_le_of_le hi x
      have hmaxr : rankCount N x (absMaxIndex N x) = N := hmax.2
      omega
    exact absLexLt_abs_le (absLexLt_of_rankCount_lt hi hmax.1 hlt)

lemma smallAbsIndex_ne_absMax {N k : ℕ} (hk : k < N) (x : ℕ → ℝ) :
    smallAbsIndex N k x ≠ absMaxIndex N x := by
  intro h
  have hkN : k ≤ N := le_of_lt hk
  have hrankk := (smallAbsIndex_spec hkN x).2
  have hrankN := (smallAbsIndex_spec (le_refl N) x).2
  rw [h] at hrankk
  exact (ne_of_lt hk) (hrankk.symm.trans hrankN)

/-- For `i < n ≤ N`, the spike-dropped coordinate is not the absolute-value maximum. -/
theorem spikeDropIndex_ne_absMax {N n i : ℕ} (hn : n ≤ N) (hi : i < n) (x : ℕ → ℝ) :
    smallAbsIndex N i x ≠ absMaxIndex N x :=
  smallAbsIndex_ne_absMax (Nat.lt_of_lt_of_le hi hn) x

/-- The `n` coordinates of smallest absolute value on `0, …, N`, in rank order.
The map is not given `ι`. -/
def smallAbsRead (N : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun i => x (smallAbsIndex N i x)

/-- Same coordinates. When `i < n ≤ N`, each index differs from `absMaxIndex`,
so the block is the `n` lowest absolute values after that maximum is removed. -/
def spikeDropRead (N : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  smallAbsRead N x

lemma spikeDropRead_eq_smallAbsRead (N : ℕ) : spikeDropRead N = smallAbsRead N := rfl

/-- Window that is `0` at index `0` and `1` elsewhere. -/
def pairLeft (i : ℕ) : ℝ :=
  if i = 0 then 0 else 1

/-- Window that is `1` at index `0` and `0` elsewhere. -/
def pairRight (i : ℕ) : ℝ :=
  if i = 0 then 1 else 0

lemma rankCount_pairLeft_zero : rankCount 1 pairLeft 0 = 0 := by
  unfold rankCount
  refine Finset.card_eq_zero.mpr ?_
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
  intro ⟨hi, hlt⟩
  interval_cases i
  · exact absLexLt_irrefl _ _ hlt
  · have h0 : pairLeft 0 = 0 := by simp [pairLeft]
    have h1 : pairLeft 1 = 1 := by simp [pairLeft]
    rcases hlt with hlt | ⟨heq, hlt⟩
    · rw [h1, h0] at hlt
      norm_num at hlt
    · omega

lemma rankCount_pairRight_one : rankCount 1 pairRight 1 = 0 := by
  unfold rankCount
  refine Finset.card_eq_zero.mpr ?_
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]
  intro ⟨hi, hlt⟩
  interval_cases i
  · have h0 : pairRight 0 = 1 := by simp [pairRight]
    have h1 : pairRight 1 = 0 := by simp [pairRight]
    rcases hlt with hlt | ⟨heq, _⟩
    · rw [h0, h1] at hlt
      norm_num at hlt
    · rw [h0, h1] at heq
      norm_num at heq
  · exact absLexLt_irrefl _ _ hlt

/-- The first selected index changes when the spike moves from index `1` to index `0`. -/
theorem smallAbsIndex_data_dependent :
    smallAbsIndex 1 0 pairLeft = 0 ∧ smallAbsIndex 1 0 pairRight = 1 := by
  refine ⟨?_, ?_⟩
  · exact smallAbsIndex_eq_of_rank (N := 1) (k := 0) (j := 0) (x := pairLeft)
      (by omega) (by omega) rankCount_pairLeft_zero
  · exact smallAbsIndex_eq_of_rank (N := 1) (k := 0) (j := 1) (x := pairRight)
      (by omega) (by omega) rankCount_pairRight_one

lemma agreesOn_smallAbs_subset_index_or_diagonal {N n : ℕ} {ι : ℕ → ℕ} :
    {x | agreesOn n (smallAbsRead N x) (zeroExtract ι x)} ⊆
      {x | ∀ i ∈ Finset.range n, smallAbsIndex N i x = ι i} ∪
        {x | ∃ a b, a ≠ b ∧ x a = x b} := by
  intro x hx
  by_cases hidx : ∀ i ∈ Finset.range n, smallAbsIndex N i x = ι i
  · left
    exact hidx
  · right
    push Not at hidx
    obtain ⟨i, hi, hne⟩ := hidx
    refine ⟨smallAbsIndex N i x, ι i, hne, ?_⟩
    simpa [agreesOn, smallAbsRead, zeroExtract] using hx i hi

lemma smallAbsIndex_eq_imp_le_active {N n jStar : ℕ} {x : ℕ → ℝ} {ι : ℕ → ℕ}
    (hwin : n ≤ N + 1) (hstar : jStar ≤ N)
    (hidx : ∀ i ∈ Finset.range n, smallAbsIndex N i x = ι i)
    (hnot : ∀ i, ι i ≠ jStar) :
    ∀ i ∈ Finset.range n, |x (ι i)| ≤ |x jStar| := by
  have hrankStar : n ≤ rankCount N x jStar := by
    by_contra hlt
    have hrlt : rankCount N x jStar < n := not_le.mp hlt
    have hrle : rankCount N x jStar ≤ N := rankCount_le_of_le hstar x
    have heq := smallAbsIndex_eq_of_rank hrle hstar rfl
    have hmem : rankCount N x jStar ∈ Finset.range n := Finset.mem_range.mpr hrlt
    exact hnot _ (by rw [← hidx _ hmem, heq])
  intro i hi
  have hiN : i ≤ N := by
    have hin : i < n := Finset.mem_range.mp hi
    omega
  have hidxi := hidx i hi
  have hιle : ι i ≤ N := by
    rw [← hidxi]
    exact (smallAbsIndex_spec hiN x).1
  have hrank : rankCount N x (ι i) = i := by
    rw [← hidxi]
    exact (smallAbsIndex_spec hiN x).2
  have hlt : rankCount N x (ι i) < rankCount N x jStar := by
    rw [hrank]
    exact lt_of_lt_of_le (Finset.mem_range.mp hi) hrankStar
  exact absLexLt_abs_le (absLexLt_of_rankCount_lt hιle hstar hlt)

/-- The `n` smallest absolute values on a window that contains `jStar` agree with
every injective zero enumeration with probability tending to `0`. The window
`N n` has at least `n` indices. -/
theorem tendsto_measureReal_smallAbsRead_agrees (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (N : ℕ → ℕ) (hwin : ∀ n, n ≤ N n + 1) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | agreesOn n (smallAbsRead (N n) x) (zeroExtract ι x)})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hmax := tendsto_measureReal_zeroMax_le_active hv hs hpos hw hι hzero hj
  have hdiag0 : (designLaw β v s w).real {x | ∃ a b, a ≠ b ∧ x a = x b} = 0 := by
    rw [measureReal_def, designLaw_diagonal_eq_zero hv hs hpos hw β, ENNReal.toReal_zero]
  have hnot : ∀ i, ι i ≠ jStar := fun i => zeroExtract_ne_active hzero hj
  refine Metric.tendsto_atTop.mpr ?_
  intro ε hε
  obtain ⟨n0, hn0⟩ := (Metric.tendsto_atTop.mp hmax) ε hε
  refine ⟨max n0 (jStar + 1), fun n hn => ?_⟩
  have hn0le : n0 ≤ n := le_trans (le_max_left _ _) hn
  have hstar : jStar ≤ N n := by
    have hnj : jStar + 1 ≤ n := le_trans (le_max_right _ _) hn
    have hwin_n := hwin n
    omega
  have hsub : {x | agreesOn n (smallAbsRead (N n) x) (zeroExtract ι x)} ⊆
      {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ |x jStar|} ∪
        {x | ∃ a b, a ≠ b ∧ x a = x b} := by
    intro x hx
    rcases agreesOn_smallAbs_subset_index_or_diagonal hx with hidx | hdiagx
    · left
      exact smallAbsIndex_eq_imp_le_active (hwin n) hstar hidx hnot
    · right
      exact hdiagx
  have hmaxlt : (designLaw β v s w).real
      {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ |x jStar|} < ε := by
    have hdist := hn0 n hn0le
    rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg] at hdist
    exact hdist
  have hbound : (designLaw β v s w).real
      {x | agreesOn n (smallAbsRead (N n) x) (zeroExtract ι x)} < ε := by
    calc
      (designLaw β v s w).real
          {x | agreesOn n (smallAbsRead (N n) x) (zeroExtract ι x)} ≤
          (designLaw β v s w).real
            ({x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ |x jStar|} ∪
              {x | ∃ a b, a ≠ b ∧ x a = x b}) :=
        measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (designLaw β v s w).real
            {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ |x jStar|} +
          (designLaw β v s w).real {x | ∃ a b, a ≠ b ∧ x a = x b} :=
        measureReal_union_le _ _
      _ = (designLaw β v s w).real
            {x | ∀ i ∈ Finset.range n, |x (ι i)| ≤ |x jStar|} := by
        rw [hdiag0, add_zero]
      _ < ε := hmaxlt
  rw [Real.dist_eq, sub_zero, abs_of_nonneg measureReal_nonneg]
  exact hbound

/-- Disagreement of the smallest-absolute-value readout with `zeroExtract` does
not tend to `0`. -/
theorem not_tendsto_measureReal_smallAbsRead_disagreement (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (N : ℕ → ℕ) (hwin : ∀ n, n ≤ N n + 1) :
    ¬ Tendsto (fun n => (designLaw β v s w).real
        {x | ¬ agreesOn n (smallAbsRead (N n) x) (zeroExtract ι x)})
      atTop (𝓝 0) := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw β v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw β j
  haveI : IsProbabilityMeasure (designLaw β v s w) := by
    unfold designLaw
    infer_instance
  have hagree :=
    tendsto_measureReal_smallAbsRead_agrees hv hs hpos hw hι hzero hj N hwin
  have hset : ∀ n, {x | ¬ agreesOn n (smallAbsRead (N n) x) (zeroExtract ι x)} =
      {x | agreesOn n (smallAbsRead (N n) x) (zeroExtract ι x)}ᶜ := by
    intro n
    ext x
    simp
  simpa [hset] using
    not_tendsto_measureReal_compl_of_tendsto_zero (μ := designLaw β v s w) hagree

/-- After the absolute-value maximum is removed, the same agreement probability
tends to `0`. The window has at least `n + 1` indices. -/
theorem tendsto_measureReal_spikeDropRead_agrees (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (N : ℕ → ℕ) (hdrop : ∀ n, n ≤ N n) :
    Tendsto (fun n => (designLaw β v s w).real
        {x | agreesOn n (spikeDropRead (N n) x) (zeroExtract ι x)})
      atTop (𝓝 0) := by
  have hwin : ∀ n, n ≤ N n + 1 := fun n => le_trans (hdrop n) (Nat.le_succ _)
  simpa [spikeDropRead] using
    tendsto_measureReal_smallAbsRead_agrees hv hs hpos hw hι hzero hj N hwin

/-- Disagreement of the spike-dropped readout with `zeroExtract` does not tend to `0`. -/
theorem not_tendsto_measureReal_spikeDropRead_disagreement (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {β : ℕ → ℝ} {ι : ℕ → ℕ} (hι : Function.Injective ι) (hzero : ∀ i, β (ι i) = 0)
    {jStar : ℕ} (hj : β jStar ≠ 0) (N : ℕ → ℕ) (hdrop : ∀ n, n ≤ N n) :
    ¬ Tendsto (fun n => (designLaw β v s w).real
        {x | ¬ agreesOn n (spikeDropRead (N n) x) (zeroExtract ι x)})
      atTop (𝓝 0) := by
  have hwin : ∀ n, n ≤ N n + 1 := fun n => le_trans (hdrop n) (Nat.le_succ _)
  simpa [spikeDropRead] using
    not_tendsto_measureReal_smallAbsRead_disagreement hv hs hpos hw hι hzero hj N hwin

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
