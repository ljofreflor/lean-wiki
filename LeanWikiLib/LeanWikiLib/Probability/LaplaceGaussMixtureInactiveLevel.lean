/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureInactiveTuple
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.MeasureTheory.Function.Floor

/-!
# Countable level cut of the selected tuple

`levelRead phi ρ` reads the enumeration `ρ k`, where `k` is the value of a
measurable `ℕ`-valued functional `phi` of the selected tuple. `LevelInvariant`
says every enumeration in the family sees that same value, so agreement on the
selected coordinates determines the index (`level_selectedBlock`).

The index image is not confined to three enumerations. Slot `0` of
`floorSlotIndex` is `3, 5, 7, …` according to `Nat.floor` of the absolute value
of the shared odd coordinate, so the image is unbounded
(`floorSlotIndex_unbounded`). An index with unbounded slot `0` is not a
three-level cut (`slot0_unbounded_not_tuplePiece`).

If every enumeration is injective and lands on coefficient `c`, countable
additivity glues the shifted pushforwards
(`designLaw_map_level_of_const`). When `c = 0`, `convSampleNpmle` converges.
The centered selector runs only on that product. The constant coefficient `1`
shifts every coordinate. The countable family is fixed before the sample is
seen.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory ProbabilityTheory Filter
open scoped Topology ENNReal NNReal BigOperators Function

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

set_option linter.style.haveILetI false

/-- Every enumeration sees one common value of `phi`. -/
def LevelInvariant (phi : (ℕ → ℝ) → ℕ) (ρ : ℕ → ℕ → ℕ) : Prop :=
  ∀ x k, phi (zeroExtract (ρ k) x) = phi (zeroExtract (ρ 0) x)

/-- Slot `i` of the enumeration selected by `phi` on `ρ 0`. -/
def levelIndex (phi : (ℕ → ℝ) → ℕ) (ρ : ℕ → ℕ → ℕ) (x : ℕ → ℝ) (i : ℕ) : ℕ :=
  ρ (phi (zeroExtract (ρ 0) x)) i

/-- Read the level selected by `phi`. The branch is a function of the tuple
once the family is invariant. -/
def levelRead (phi : (ℕ → ℝ) → ℕ) (ρ : ℕ → ℕ → ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun i => x (levelIndex phi ρ x i)

lemma levelRead_of_eq {phi : (ℕ → ℝ) → ℕ} {ρ : ℕ → ℕ → ℕ} {x : ℕ → ℝ} {k : ℕ}
    (hk : phi (zeroExtract (ρ 0) x) = k) :
    levelRead phi ρ x = zeroExtract (ρ k) x := by
  funext i
  simp [levelRead, levelIndex, zeroExtract, hk]

lemma measurable_apply_index {f : (ℕ → ℝ) → ℕ} (hf : Measurable f) :
    Measurable (fun x : ℕ → ℝ => x (f x)) := by
  intro S hS
  have hpre : (fun x => x (f x)) ⁻¹' S =
      ⋃ k : ℕ, f ⁻¹' ({k} : Set ℕ) ∩ (fun x => x k) ⁻¹' S := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_singleton_iff]
    constructor
    · intro hx
      exact ⟨f x, rfl, hx⟩
    · rintro ⟨k, hk, hx⟩
      subst hk
      exact hx
  rw [hpre]
  exact MeasurableSet.iUnion fun k =>
    (hf (measurableSet_singleton k)).inter ((measurable_pi_apply k) hS)

lemma measurable_levelRead {phi : (ℕ → ℝ) → ℕ} (hphi : Measurable phi) (ρ : ℕ → ℕ → ℕ) :
    Measurable (levelRead phi ρ) := by
  rw [measurable_pi_iff]
  intro i
  simpa [levelRead, levelIndex] using
    measurable_apply_index
      ((measurable_of_countable (fun k => ρ k i)).comp
        (hphi.comp (measurable_zeroExtract (ρ 0))))

/-- Agreement on the selected coordinates determines the level, hence the indices. -/
theorem level_selectedBlock {phi : (ℕ → ℝ) → ℕ} {ρ : ℕ → ℕ → ℕ}
    (hinv : LevelInvariant phi ρ) {x x' : ℕ → ℝ}
    (hagree : ∀ i, x' (levelIndex phi ρ x i) = x (levelIndex phi ρ x i)) :
    levelIndex phi ρ x' = levelIndex phi ρ x := by
  set k := phi (zeroExtract (ρ 0) x) with hk
  have hvals : zeroExtract (ρ k) x' = zeroExtract (ρ k) x := by
    funext i
    have hi := hagree i
    rw [levelIndex, ← hk] at hi
    simpa [zeroExtract] using hi
  have hφk : phi (zeroExtract (ρ k) x') = phi (zeroExtract (ρ k) x) := congrArg phi hvals
  have hphi : phi (zeroExtract (ρ 0) x') = phi (zeroExtract (ρ 0) x) := by
    calc
      phi (zeroExtract (ρ 0) x') = phi (zeroExtract (ρ k) x') := (hinv x' k).symm
      _ = phi (zeroExtract (ρ k) x) := hφk
      _ = phi (zeroExtract (ρ 0) x) := hinv x k
  funext i
  rw [levelIndex, levelIndex, hphi]

lemma level_preimage {phi : (ℕ → ℝ) → ℕ} {ρ : ℕ → ℕ → ℕ}
    (hinv : LevelInvariant phi ρ) (B : Set (ℕ → ℝ)) (k : ℕ) :
    levelRead phi ρ ⁻¹' B ∩ {x | phi (zeroExtract (ρ 0) x) = k} =
      zeroExtract (ρ k) ⁻¹' (B ∩ {y | phi y = k}) := by
  ext x
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨hxB, hk⟩
    have hread : levelRead phi ρ x = zeroExtract (ρ k) x := levelRead_of_eq hk
    refine ⟨?_, ?_⟩
    · rw [← hread]
      exact hxB
    · rw [hinv x k]
      exact hk
  · rintro ⟨hxB, hk⟩
    have hk0 : phi (zeroExtract (ρ 0) x) = k := by
      rw [← hinv x k]
      exact hk
    have hread : levelRead phi ρ x = zeroExtract (ρ k) x := levelRead_of_eq hk0
    refine ⟨?_, hk0⟩
    · rw [hread]
      exact hxB

/-- Injective enumerations of the coefficient `c`, split by an invariant
`ℕ`-valued functional of the selected tuple, glue to the i.i.d. shift by `c`. -/
theorem designLaw_map_level_of_const (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {beta : ℕ → ℝ} {c : ℝ} {phi : (ℕ → ℝ) → ℕ} (hphi : Measurable phi)
    {ρ : ℕ → ℕ → ℕ} (hinv : LevelInvariant phi ρ)
    (hinj : ∀ k, Function.Injective (ρ k)) (hc : ∀ k i, beta (ρ k i) = c) :
    (designLaw beta v s w).map (levelRead phi ρ) =
      iidReal (shiftedLaplaceGaussMixtureLaw c v s w) := by
  have hmeas := measurable_levelRead hphi ρ
  apply Measure.ext
  intro B hB
  let piece : ℕ → Set (ℕ → ℝ) := fun k => {x | phi (zeroExtract (ρ 0) x) = k}
  have hφ0 : Measurable (fun x => phi (zeroExtract (ρ 0) x)) :=
    hphi.comp (measurable_zeroExtract (ρ 0))
  have hpiece : ∀ k, MeasurableSet (piece k) := by
    intro k
    have hEq : piece k = (fun x => phi (zeroExtract (ρ 0) x)) ⁻¹' {k} := by
      ext x
      simp [piece]
    rw [hEq]
    exact hφ0 (measurableSet_singleton k)
  have hBk : ∀ k, MeasurableSet (B ∩ {y : ℕ → ℝ | phi y = k}) := by
    intro k
    have hEq : {y : ℕ → ℝ | phi y = k} = phi ⁻¹' {k} := by
      ext y
      simp
    rw [hEq]
    exact hB.inter (hphi (measurableSet_singleton k))
  have hpush : ∀ k, (designLaw beta v s w).map (zeroExtract (ρ k)) =
      iidReal (shiftedLaplaceGaussMixtureLaw c v s w) :=
    fun k => designLaw_map_constExtract hv hs hpos hw (hinj k) (fun i => hc k i)
  rw [Measure.map_apply hmeas hB]
  have hunion : levelRead phi ρ ⁻¹' B = ⋃ k, levelRead phi ρ ⁻¹' B ∩ piece k := by
    ext x
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_inter_iff, piece, Set.mem_ofPred_eq]
    constructor
    · intro hx
      exact ⟨phi (zeroExtract (ρ 0) x), hx, rfl⟩
    · rintro ⟨_, hx, _⟩
      exact hx
  have hdisj : Pairwise (Disjoint on fun k => levelRead phi ρ ⁻¹' B ∩ piece k) := by
    intro a b hab
    unfold Function.onFun
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_inter_iff, piece, Set.mem_ofPred_eq] at hx hx'
    exact hab (hx.2.symm.trans hx'.2)
  have hmeasPiece : ∀ k, MeasurableSet (levelRead phi ρ ⁻¹' B ∩ piece k) :=
    fun k => (hmeas hB).inter (hpiece k)
  have hsplit : (designLaw beta v s w) (levelRead phi ρ ⁻¹' B) =
      ∑' k, iidReal (shiftedLaplaceGaussMixtureLaw c v s w)
        (B ∩ {y : ℕ → ℝ | phi y = k}) := by
    rw [hunion, measure_iUnion hdisj hmeasPiece]
    refine tsum_congr fun k => ?_
    rw [show levelRead phi ρ ⁻¹' B ∩ piece k =
        zeroExtract (ρ k) ⁻¹' (B ∩ {y | phi y = k}) from level_preimage hinv B k]
    rw [← Measure.map_apply (measurable_zeroExtract (ρ k)) (hBk k), hpush k]
  rw [hsplit]
  have hdisjY : Pairwise (Disjoint on fun k => B ∩ {y : ℕ → ℝ | phi y = k}) := by
    intro a b hab
    unfold Function.onFun
    rw [Set.disjoint_left]
    intro y hy hy'
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq] at hy hy'
    exact hab (hy.2.symm.trans hy'.2)
  have hunionY : (⋃ k, B ∩ {y : ℕ → ℝ | phi y = k}) = B := by
    ext y
    simp only [Set.mem_iUnion, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨_, hy, _⟩
      exact hy
    · intro hy
      exact ⟨phi y, hy, rfl⟩
  rw [← measure_iUnion hdisjY hBk, hunionY]

/-- Injective zero enumerations, split by an invariant `ℕ`-valued functional,
glue to the centered product. -/
theorem designLaw_map_level (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {beta : ℕ → ℝ} {phi : (ℕ → ℝ) → ℕ} (hphi : Measurable phi)
    {ρ : ℕ → ℕ → ℕ} (hinv : LevelInvariant phi ρ)
    (hinj : ∀ k, Function.Injective (ρ k)) (hz : ∀ k i, beta (ρ k i) = 0) :
    (designLaw beta v s w).map (levelRead phi ρ) =
      iidReal (laplaceGaussMixtureLaw v s w) := by
  have h := designLaw_map_level_of_const hv hs hpos hw hphi hinv hinj hz
  have hshift : shiftedLaplaceGaussMixtureLaw 0 v s w = laplaceGaussMixtureLaw v s w :=
    (shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw 0).2 rfl
  rw [h]
  exact congrArg iidReal hshift

/-- A common nonzero coefficient keeps the level readout off the centered product. -/
theorem levelRead_ne_centered_of_shift (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {beta : ℕ → ℝ} {c : ℝ} {phi : (ℕ → ℝ) → ℕ} (hphi : Measurable phi)
    {ρ : ℕ → ℕ → ℕ} (hinv : LevelInvariant phi ρ)
    (hinj : ∀ k, Function.Injective (ρ k)) (hc : c ≠ 0)
    (hβ : ∀ k i, beta (ρ k i) = c) :
    (designLaw beta v s w).map (levelRead phi ρ) ≠
      iidReal (laplaceGaussMixtureLaw v s w) := by
  intro hEq
  have hpush := designLaw_map_level_of_const hv hs hpos hw hphi hinv hinj hβ
  have hboth : iidReal (shiftedLaplaceGaussMixtureLaw c v s w) =
      iidReal (laplaceGaussMixtureLaw v s w) := hpush.symm.trans hEq
  haveI : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw c v s w) :=
    shiftedLaplaceGaussMixtureLaw_isProbability hs hpos hw c
  haveI : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  haveI : ∀ _j : ℕ, IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw c v s w) :=
    fun _ => inferInstance
  haveI : ∀ _j : ℕ, IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    fun _ => inferInstance
  have hL := congrArg (Measure.map (fun y : ℕ → ℝ => y 0)) hboth
  rw [iidReal,
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => shiftedLaplaceGaussMixtureLaw c v s w) 0,
    iidReal,
    Measure.infinitePi_map_eval (μ := fun _ : ℕ => laplaceGaussMixtureLaw v s w) 0] at hL
  exact hc ((shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw c).1 hL)

/-- No countable level cut is eventually centered for every coefficient vector
with infinitely many nonzeros. The constant vector `1` shifts every coordinate. -/
theorem not_forall_unbounded_level_eventually_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    (phi : (ℕ → ℝ) → ℕ) (hphi : Measurable phi) (ρ : ℕ → ℕ → ℕ → ℕ)
    (hinv : ∀ n, LevelInvariant phi (ρ n))
    (hinj : ∀ n k, Function.Injective (ρ n k)) :
    ¬ (∀ beta : ℕ → ℝ, (∀ N, ∃ j, N ≤ j ∧ beta j ≠ 0) →
        ∀ᶠ n in atTop, (designLaw beta v s w).map (levelRead phi (ρ n)) =
          iidReal (laplaceGaussMixtureLaw v s w)) := by
  intro h
  have hunb : ∀ N, ∃ j, N ≤ j ∧ (fun _ : ℕ => (1 : ℝ)) j ≠ 0 :=
    fun N => ⟨N, le_rfl, one_ne_zero⟩
  have hfeq := h (fun _ => 1) hunb
  obtain ⟨N, hN⟩ := eventually_atTop.mp hfeq
  exact levelRead_ne_centered_of_shift hv hs hpos hw hphi (hinv N) (fun k => hinj N k)
    one_ne_zero (fun _ _ => rfl) (hN N le_rfl)

/-- If every level is an injective enumeration of zeros, `convSampleNpmle`
converges in probability to the shared weights. The centered selector runs
only after the pushforward is the centered product. -/
theorem tendsto_measureReal_convSampleNpmle_of_level (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {beta : ℕ → ℝ} (phi : (ℕ → ℝ) → ℕ) (hphi : Measurable phi)
    (ρ : ℕ → ℕ → ℕ → ℕ) (hinv : ∀ n, LevelInvariant phi (ρ n))
    (hinj : ∀ n k, Function.Injective (ρ n k))
    (hz : ∀ n k i, beta (ρ n k i) = 0) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw beta v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (levelRead phi (ρ n) x)) w})
      atTop (𝓝 0) := by
  haveI : NeZero v := ⟨hv⟩
  have hcent := tendsto_measureReal_convSampleNpmle_of_pilot hv hs hpos w hw hε
  refine hcent.congr' (Eventually.of_forall fun n => ?_)
  have hpush := designLaw_map_level hv hs hpos hw hphi (hinv n) (fun k => hinj n k)
    (fun k i => hz n k i)
  let bad : Set (ℕ → ℝ) :=
    {y | ε ≤ l1On s (convSampleNpmle (v := v) s n y) w}
  have hbad : MeasurableSet bad :=
    measurableSet_convSampleNpmle_far (v := v) hs hpos n w ε
  have hpre : {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (levelRead phi (ρ n) x)) w} =
      levelRead phi (ρ n) ⁻¹' bad := rfl
  dsimp
  rw [hpre, measureReal_def, measureReal_def,
    ← Measure.map_apply (measurable_levelRead hphi (ρ n)) hbad, hpush]

lemma tuplePieceIndex_slot0_cases {phi : (ℕ → ℝ) → ℝ} {ρ0 ρ1 ρ2 : ℕ → ℕ} {x : ℕ → ℝ} :
    tuplePieceIndex phi ρ0 ρ1 ρ2 x 0 = ρ0 0 ∨
      tuplePieceIndex phi ρ0 ρ1 ρ2 x 0 = ρ1 0 ∨
        tuplePieceIndex phi ρ0 ρ1 ρ2 x 0 = ρ2 0 := by
  by_cases h0 : phi (zeroExtract ρ0 x) ≤ 0
  · left
    simp [tuplePieceIndex, h0]
  · by_cases h1 : phi (zeroExtract ρ0 x) ≤ 1
    · right
      left
      simp [tuplePieceIndex, h0, h1]
    · right
      right
      simp [tuplePieceIndex, h0, h1]

/-- An index whose slot `0` is unbounded is not a three-level cut. -/
theorem slot0_unbounded_not_tuplePiece {idx : (ℕ → ℝ) → ℕ → ℕ}
    (hunb : ∀ N : ℕ, ∃ x : ℕ → ℝ, N ≤ idx x 0)
    (phi : (ℕ → ℝ) → ℝ) (ρ0 ρ1 ρ2 : ℕ → ℕ) :
    idx ≠ tuplePieceIndex phi ρ0 ρ1 ρ2 := by
  intro hEq
  let M := max (ρ0 0) (max (ρ1 0) (ρ2 0))
  obtain ⟨x, hx⟩ := hunb (M + 1)
  have hslot : idx x 0 = tuplePieceIndex phi ρ0 ρ1 ρ2 x 0 :=
    congrFun (congrFun hEq x) 0
  have hle : tuplePieceIndex phi ρ0 ρ1 ρ2 x 0 ≤ M := by
    rcases tuplePieceIndex_slot0_cases (phi := phi) (ρ0 := ρ0) (ρ1 := ρ1) (ρ2 := ρ2) (x := x)
      with h | h | h
    · rw [h]
      exact le_max_left _ _
    · rw [h]
      exact le_trans (le_max_left _ _) (le_max_right _ _)
    · rw [h]
      exact le_trans (le_max_right _ _) (le_max_right _ _)
  have : M + 1 ≤ M := by
    calc
      M + 1 ≤ idx x 0 := hx
      _ = tuplePieceIndex phi ρ0 ρ1 ρ2 x 0 := hslot
      _ ≤ M := hle
  omega

/-- An index whose slot `0` is unbounded is not a sign split of two enumerations. -/
theorem slot0_unbounded_not_signSplit {idx : (ℕ → ℝ) → ℕ → ℕ}
    (hunb : ∀ N : ℕ, ∃ x : ℕ → ℝ, N ≤ idx x 0)
    (decide : (ℕ → ℝ) → Prop) (ρA ρB : ℕ → ℕ) :
    idx ≠ (fun x i => if decide x then ρA i else ρB i) := by
  intro hEq
  let M := max (ρA 0) (ρB 0)
  obtain ⟨x, hx⟩ := hunb (M + 1)
  have hslot : idx x 0 = (if decide x then ρA 0 else ρB 0) :=
    congrFun (congrFun hEq x) 0
  have hle : (if decide x then ρA 0 else ρB 0) ≤ M := by
    by_cases hd : decide x
    · rw [ite_eq_left hd]
      exact le_max_left _ _
    · rw [ite_eq_right hd]
      exact le_max_right _ _
  have : M + 1 ≤ M := by
    calc
      M + 1 ≤ idx x 0 := hx
      _ = (if decide x then ρA 0 else ρB 0) := hslot
      _ ≤ M := hle
  omega

/-! ## Floor of the shared odd coordinate -/

/-- Skip the labels `0` and `k + 1`. -/
def rankSkip (k t : ℕ) : ℕ :=
  if t < k then t + 1 else t + 2

/-- Slot `0` receives label `k + 1`, slot `1` receives label `0`, and the later
slots enumerate the rest. -/
def rankLabel (k i : ℕ) : ℕ :=
  if i = 0 then k + 1 else if i = 1 then 0 else rankSkip k (i - 2)

/-- The `k`-th odd enumeration. Slot `1` is always the odd index `1`. Slot `0`
is the odd index `2 k + 3`. -/
def rankEnum (k i : ℕ) : ℕ := oddSlot (rankLabel k i)

lemma rankSkip_lt (k t : ℕ) (ht : t < k) : rankSkip k t = t + 1 := by
  simp [rankSkip, ht]

lemma rankSkip_ge (k t : ℕ) (ht : ¬ t < k) : rankSkip k t = t + 2 := by
  simp [rankSkip, ht]

lemma rankSkip_ne_zero (k t : ℕ) : rankSkip k t ≠ 0 := by
  by_cases ht : t < k
  · rw [rankSkip_lt k t ht]
    omega
  · rw [rankSkip_ge k t ht]
    omega

lemma rankSkip_ne_tag (k t : ℕ) : rankSkip k t ≠ k + 1 := by
  by_cases ht : t < k
  · rw [rankSkip_lt k t ht]
    omega
  · rw [rankSkip_ge k t ht]
    omega

lemma rankSkip_injective (k : ℕ) : Function.Injective (rankSkip k) := by
  intro a b h
  by_cases ha : a < k <;> by_cases hb : b < k
  · rw [rankSkip_lt k a ha, rankSkip_lt k b hb] at h
    omega
  · rw [rankSkip_lt k a ha, rankSkip_ge k b hb] at h
    omega
  · rw [rankSkip_ge k a ha, rankSkip_lt k b hb] at h
    omega
  · rw [rankSkip_ge k a ha, rankSkip_ge k b hb] at h
    omega

lemma rankLabel_zero (k : ℕ) : rankLabel k 0 = k + 1 := by
  simp [rankLabel]

lemma rankLabel_one (k : ℕ) : rankLabel k 1 = 0 := by
  simp [rankLabel]

lemma rankLabel_ge_two (k i : ℕ) (hi : 2 ≤ i) : rankLabel k i = rankSkip k (i - 2) := by
  have h0 : i ≠ 0 := by omega
  have h1 : i ≠ 1 := by omega
  simp [rankLabel, h0, h1]

lemma rankLabel_injective (k : ℕ) : Function.Injective (rankLabel k) := by
  intro a b h
  by_cases ha0 : a = 0
  · subst ha0
    by_cases hb0 : b = 0
    · exact hb0.symm
    · rw [rankLabel_zero] at h
      by_cases hb1 : b = 1
      · subst hb1
        rw [rankLabel_one] at h
        omega
      · have hb2 : 2 ≤ b := by omega
        rw [rankLabel_ge_two k b hb2] at h
        exact absurd h.symm (rankSkip_ne_tag k (b - 2))
  · by_cases hb0 : b = 0
    · subst hb0
      rw [rankLabel_zero] at h
      by_cases ha1 : a = 1
      · subst ha1
        rw [rankLabel_one] at h
        omega
      · have ha2 : 2 ≤ a := by omega
        rw [rankLabel_ge_two k a ha2] at h
        exact absurd h (rankSkip_ne_tag k (a - 2))
    · by_cases ha1 : a = 1
      · subst ha1
        rw [rankLabel_one] at h
        by_cases hb1 : b = 1
        · subst hb1
          rfl
        · have hb2 : 2 ≤ b := by omega
          rw [rankLabel_ge_two k b hb2] at h
          exact absurd h.symm (rankSkip_ne_zero k (b - 2))
      · by_cases hb1 : b = 1
        · subst hb1
          rw [rankLabel_one] at h
          have ha2 : 2 ≤ a := by omega
          rw [rankLabel_ge_two k a ha2] at h
          exact absurd h (rankSkip_ne_zero k (a - 2))
        · have ha2 : 2 ≤ a := by omega
          have hb2 : 2 ≤ b := by omega
          rw [rankLabel_ge_two k a ha2, rankLabel_ge_two k b hb2] at h
          have hskip : a - 2 = b - 2 := rankSkip_injective k h
          omega

lemma rankEnum_injective (k : ℕ) : Function.Injective (rankEnum k) :=
  oddSlot_injective.comp (rankLabel_injective k)

lemma rankEnum_slot1 (k : ℕ) : rankEnum k 1 = 1 := by
  simp [rankEnum, rankLabel_one, oddSlot]

lemma evenSpike_rankEnum_zero (k i : ℕ) : evenSpike (rankEnum k i) = 0 := by
  have hodd : ¬ Even (rankEnum k i) := by
    rw [rankEnum]
    exact not_even_oddSlot (rankLabel k i)
  rw [evenSpike, ite_eq_right hodd]

/-- `Nat.floor` of the absolute value at slot `1`. -/
def floorAbsFun (y : ℕ → ℝ) : ℕ := Nat.floor |y 1|

lemma measurable_floorAbsFun : Measurable floorAbsFun := by
  unfold floorAbsFun
  exact Measurable.nat_floor (continuous_abs.measurable.comp (measurable_pi_apply 1))

lemma floorAbs_levelInvariant : LevelInvariant floorAbsFun rankEnum := by
  intro x k
  rw [floorAbsFun, floorAbsFun, zeroExtract, zeroExtract, rankEnum_slot1 k, rankEnum_slot1 0]

/-- The floor readout. Slot `1` is always coordinate `1`. Slot `0` runs through
`3, 5, 7, …`. -/
def floorSlotIndex (x : ℕ → ℝ) (i : ℕ) : ℕ :=
  levelIndex floorAbsFun rankEnum x i

def floorSlotRead (x : ℕ → ℝ) : ℕ → ℝ :=
  levelRead floorAbsFun rankEnum x

lemma floorSlotIndex_slot0 (x : ℕ → ℝ) :
    floorSlotIndex x 0 = 2 * (Nat.floor |x 1| + 1) + 1 := by
  have hφ : floorAbsFun (zeroExtract (rankEnum 0) x) = Nat.floor |x 1| := by
    rw [floorAbsFun, zeroExtract, rankEnum_slot1]
  rw [floorSlotIndex, levelIndex, hφ, rankEnum, rankLabel_zero, oddSlot]

lemma floorSlotIndex_slot1 (x : ℕ → ℝ) : floorSlotIndex x 1 = 1 := by
  rw [floorSlotIndex, levelIndex, rankEnum_slot1]

/-- Slot `0` is arbitrarily large as the shared coordinate grows. -/
theorem floorSlotIndex_unbounded (N : ℕ) : ∃ x : ℕ → ℝ, N ≤ floorSlotIndex x 0 := by
  let x : ℕ → ℝ := fun j => if j = 1 then (N : ℝ) else 0
  refine ⟨x, ?_⟩
  have hx1 : x 1 = (N : ℝ) := by simp [x]
  rw [floorSlotIndex_slot0, hx1, abs_of_nonneg (Nat.cast_nonneg N), Nat.floor_natCast]
  omega

theorem floorSlotIndex_not_tuplePiece (phi : (ℕ → ℝ) → ℝ) (ρ0 ρ1 ρ2 : ℕ → ℕ) :
    floorSlotIndex ≠ tuplePieceIndex phi ρ0 ρ1 ρ2 :=
  slot0_unbounded_not_tuplePiece floorSlotIndex_unbounded phi ρ0 ρ1 ρ2

theorem floorSlotIndex_not_signSplit (decide : (ℕ → ℝ) → Prop) (ρA ρB : ℕ → ℕ) :
    floorSlotIndex ≠ (fun x i => if decide x then ρA i else ρB i) :=
  slot0_unbounded_not_signSplit floorSlotIndex_unbounded decide ρA ρB

/-- One centered coordinate has positive mass on every nontrivial compact interval. -/
lemma evenSpike_coord1_Icc_pos (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {a b : ℝ} (hab : a < b) :
    0 < (designLaw evenSpike v s w) {x | x 1 ∈ Set.Icc a b} := by
  haveI : ∀ j, IsProbabilityMeasure (coeffLaw evenSpike v s w j) :=
    fun j => coeffLaw_isProbability hs hpos hw evenSpike j
  let t : ℕ → Set ℝ := fun j => if j = 1 then Set.Icc a b else Set.univ
  have hpre : {x : ℕ → ℝ | x 1 ∈ Set.Icc a b} = Set.pi (({1} : Finset ℕ) : Set ℕ) t := by
    ext x
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe]
    constructor
    · intro hx j hj
      have hj1 : j = 1 := by simpa [Finset.mem_singleton] using hj
      subst hj1
      simp [t, hx]
    · intro hx
      have hm : (1 : ℕ) ∈ ({1} : Finset ℕ) := by simp
      have hx1 := hx 1 hm
      have ht1 : t 1 = Set.Icc a b := by simp [t]
      rw [ht1] at hx1
      simpa [Set.mem_Icc] using hx1
  have hmt : ∀ j ∈ ({1} : Finset ℕ), MeasurableSet (t j) := by
    intro j hj
    have hj1 : j = 1 := by simpa using hj
    subst hj1
    simp [t]
  have he1 : evenSpike 1 = 0 := by
    simp [evenSpike, show ¬ Even (1 : ℕ) from by decide]
  have ht1 : t 1 = Set.Icc a b := by simp [t]
  have hc : 0 < coeffLaw evenSpike v s w 1 (t 1) := by
    rw [ht1, coeffLaw_eq_centered_of_zero hv hs hpos hw he1]
    exact laplaceGaussMixtureLaw_Icc_pos hv hs hpos hw hab
  rw [hpre, designLaw, Measure.infinitePi_pi (μ := coeffLaw evenSpike v s w) hmt,
    Finset.prod_singleton]
  exact hc

/-- Each value `3, 5, 7, …` of slot `0` has positive `evenSpike` mass. -/
theorem floorSlot_level_pos (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (k : ℕ) :
    0 < (designLaw evenSpike v s w)
        {x | floorSlotIndex x 0 = 2 * (k + 1) + 1} := by
  have hbox := evenSpike_coord1_Icc_pos hv hs hpos hw
    (a := (k : ℝ)) (b := (k : ℝ) + (1 : ℝ) / 2) (by linarith)
  have hsub : {x : ℕ → ℝ | x 1 ∈ Set.Icc (k : ℝ) ((k : ℝ) + (1 : ℝ) / 2)} ⊆
      {x | floorSlotIndex x 0 = 2 * (k + 1) + 1} := by
    intro x hx
    simp only [Set.mem_ofPred_eq, Set.mem_Icc] at hx ⊢
    have hnn : 0 ≤ x 1 := le_trans (Nat.cast_nonneg k) hx.1
    have habs : |x 1| = x 1 := abs_of_nonneg hnn
    have hfloor : Nat.floor |x 1| = k := by
      rw [habs, Nat.floor_eq_iff hnn]
      refine ⟨hx.1, ?_⟩
      linarith
    rw [floorSlotIndex_slot0, hfloor]
  exact lt_of_lt_of_le hbox (measure_mono hsub)

/-- Slot `0` is not almost surely any fixed index. -/
theorem floorSlotIndex_not_ae_fixed (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (ρ : ℕ) :
    ¬ ∀ᵐ x ∂(designLaw evenSpike v s w), floorSlotIndex x 0 = ρ := by
  intro h
  have hzero : (designLaw evenSpike v s w) {x : ℕ → ℝ | floorSlotIndex x 0 ≠ ρ} = 0 := by
    simpa [ae_iff] using h
  let k : ℕ := if ρ = 3 then 1 else 0
  have hne : 2 * (k + 1) + 1 ≠ ρ := by
    by_cases hρ : ρ = 3
    · have hk : k = 1 := by simp [k, hρ]
      rw [hk, hρ]
      decide
    · have hk : k = 0 := by simp [k, hρ]
      rw [hk]
      omega
  have hposk := floorSlot_level_pos hv hs hpos hw k
  have hsub : {x : ℕ → ℝ | floorSlotIndex x 0 = 2 * (k + 1) + 1} ⊆
      {x | floorSlotIndex x 0 ≠ ρ} := by
    intro x hx
    have hxeq : floorSlotIndex x 0 = 2 * (k + 1) + 1 := by
      simpa [Set.mem_ofPred_eq] using hx
    change floorSlotIndex x 0 ≠ ρ
    intro heq
    exact hne (hxeq.symm.trans heq)
  have hle : (designLaw evenSpike v s w)
      {x | floorSlotIndex x 0 = 2 * (k + 1) + 1} ≤
      (designLaw evenSpike v s w) {x | floorSlotIndex x 0 ≠ ρ} :=
    measure_mono hsub
  exact not_lt_of_ge (hle.trans (le_of_eq hzero)) hposk

/-- Sample whose slot `0` is coordinate `3`, with value `-1` there. -/
def floorLowSample (j : ℕ) : ℝ := if j = 3 then -1 else 0

/-- Sample whose slot `0` is coordinate `5`, with value `2` there. -/
def floorHighSample (j : ℕ) : ℝ := if j = 1 then 1 else if j = 5 then 2 else 0

lemma floorSlotIndex_low : floorSlotIndex floorLowSample 0 = 3 := by
  rw [floorSlotIndex_slot0]
  simp [floorLowSample, abs_zero, Nat.floor_zero]

lemma floorSlotRead_low0 : floorSlotRead floorLowSample 0 = -1 := by
  have hidx : floorSlotIndex floorLowSample 0 = 3 := floorSlotIndex_low
  change floorLowSample (floorSlotIndex floorLowSample 0) = -1
  rw [hidx]
  simp [floorLowSample]

lemma floorSlotIndex_high : floorSlotIndex floorHighSample 0 = 5 := by
  rw [floorSlotIndex_slot0]
  have h1 : floorHighSample 1 = 1 := by simp [floorHighSample]
  rw [h1, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), Nat.floor_one]

lemma floorSlotRead_high0 : floorSlotRead floorHighSample 0 = 2 := by
  have hidx : floorSlotIndex floorHighSample 0 = 5 := floorSlotIndex_high
  change floorHighSample (floorSlotIndex floorHighSample 0) = 2
  rw [hidx]
  simp [floorHighSample]

/-- The floor readout is not an anchor split: slot `0` is not one fixed coordinate. -/
theorem floorSlotRead_ne_anchorSplit (anchor : ℕ) (ρLow ρHigh : ℕ → ℕ)
    (hLow0 : ρLow 0 = anchor) (hHigh0 : ρHigh 0 = anchor) :
    floorSlotRead ≠ anchorSplitRead anchor ρLow ρHigh := by
  intro h
  have hslot : ∀ x, anchorSplitRead anchor ρLow ρHigh x 0 = x anchor := by
    intro x
    by_cases hx : x anchor ≤ 0
    · simp [anchorSplitRead, anchorSplitIndex, hx, hLow0]
    · simp [anchorSplitRead, anchorSplitIndex, hx, hHigh0]
  have hLow : floorLowSample anchor = -1 := by
    have hEq := congrFun (congrFun h floorLowSample) 0
    rw [floorSlotRead_low0, hslot] at hEq
    exact hEq.symm
  have hHigh : floorHighSample anchor = 2 := by
    have hEq := congrFun (congrFun h floorHighSample) 0
    rw [floorSlotRead_high0, hslot] at hEq
    exact hEq.symm
  have ha3 : anchor = 3 := by
    by_contra hne
    have : floorLowSample anchor = 0 := by simp [floorLowSample, hne]
    exact absurd (hLow.symm.trans this) (by norm_num)
  have ha5 : anchor = 5 := by
    by_cases h1 : anchor = 1
    · have : floorHighSample anchor = 1 := by simp [floorHighSample, h1]
      exact absurd (hHigh.symm.trans this) (by norm_num)
    · by_contra h5
      have : floorHighSample anchor = 0 := by simp [floorHighSample, h1, h5]
      exact absurd (hHigh.symm.trans this) (by norm_num)
  exact absurd (ha3.symm.trans ha5) (by decide)

/-- `floorSlotRead` is not an index readout. -/
theorem floorSlotRead_ne_indexRead (ρ : ℕ → ℕ → ℕ) (n : ℕ) :
    floorSlotRead ≠ indexRead ρ n := by
  intro h
  have hAL := congrFun (congrFun h floorLowSample) 0
  have hAH := congrFun (congrFun h floorHighSample) 0
  have hvalL : floorLowSample (ρ n 0) = -1 := by
    have hAL' : floorSlotRead floorLowSample 0 = floorLowSample (ρ n 0) := by
      simpa [indexRead, zeroExtract] using hAL
    rw [floorSlotRead_low0] at hAL'
    exact hAL'.symm
  have hvalH : floorHighSample (ρ n 0) = 2 := by
    have hAH' : floorSlotRead floorHighSample 0 = floorHighSample (ρ n 0) := by
      simpa [indexRead, zeroExtract] using hAH
    rw [floorSlotRead_high0] at hAH'
    exact hAH'.symm
  have hρ3 : ρ n 0 = 3 := by
    by_contra hne
    have : floorLowSample (ρ n 0) = 0 := by simp [floorLowSample, hne]
    exact absurd (hvalL.symm.trans this) (by norm_num)
  have hρ5 : ρ n 0 = 5 := by
    by_cases h1 : ρ n 0 = 1
    · have : floorHighSample (ρ n 0) = 1 := by simp [floorHighSample, h1]
      exact absurd (hvalH.symm.trans this) (by norm_num)
    · by_contra h5
      have : floorHighSample (ρ n 0) = 0 := by simp [floorHighSample, h1, h5]
      exact absurd (hvalH.symm.trans this) (by norm_num)
  exact absurd (hρ3.symm.trans hρ5) (by decide)

/-- The deciding coordinate is selected, so the choice is not a head-measurable
map into the complement of that head. -/
theorem floorSlot_not_headDisjoint (H : Finset ℕ) :
    ¬ ((∀ x y : ℕ → ℝ, (∀ j ∈ H, x j = y j) → ∀ i, floorSlotIndex x i = floorSlotIndex y i) ∧
        (∀ x i, floorSlotIndex x i ∉ H)) := by
  intro ⟨honly, hblock⟩
  let x0 : ℕ → ℝ := fun _ => 0
  let x1 : ℕ → ℝ := fun j => if j = 1 then 1 else 0
  have hslot1 : floorSlotIndex x0 1 = 1 := floorSlotIndex_slot1 x0
  have hnot : (1 : ℕ) ∉ H := by
    intro hmem
    exact hblock x0 1 (hslot1.symm ▸ hmem)
  have hagree : ∀ j ∈ H, x0 j = x1 j := by
    intro j hj
    have hj1 : j ≠ 1 := fun h => hnot (h ▸ hj)
    simp [x0, x1, hj1]
  have hidx := honly x0 x1 hagree 0
  have hA : floorSlotIndex x0 0 = 3 := by
    rw [floorSlotIndex_slot0]
    simp [x0, abs_zero, Nat.floor_zero]
  have hB : floorSlotIndex x1 0 = 5 := by
    rw [floorSlotIndex_slot0]
    have hx : x1 1 = 1 := by simp [x1]
    rw [hx, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1), Nat.floor_one]
  have h35 : (3 : ℕ) = 5 := by
    rw [← hA, hidx, hB]
  exact absurd h35 (by decide)

/-- The floor readout is not the `n` smallest absolute values. -/
theorem floorSlotRead_ne_smallAbsRead (N : ℕ) : floorSlotRead ≠ smallAbsRead N := by
  intro h
  have h0 := congrFun (congrFun h floorLowSample) 0
  have hidx : smallAbsIndex N 0 floorLowSample = 0 :=
    smallAbsIndex_eq_of_rank (Nat.zero_le N) (Nat.zero_le N)
      (rankCount_zero_of_zero (by simp [floorLowSample]))
  have hright : smallAbsRead N floorLowSample 0 = 0 := by
    simp [smallAbsRead, hidx, floorLowSample]
  have hneg : (-1 : ℝ) = 0 := by
    rw [← floorSlotRead_low0, h0, hright]
  exact absurd hneg (by norm_num)

/-- The same witness separates the readout from the spike-dropped block. -/
theorem floorSlotRead_ne_spikeDropRead (N : ℕ) : floorSlotRead ≠ spikeDropRead N := by
  rw [spikeDropRead_eq_smallAbsRead]
  exact floorSlotRead_ne_smallAbsRead N

/-- On `evenSpike`, the floor readout is a centered sample and `convSampleNpmle`
converges in probability to the shared weights. Every even coefficient equals `1`.
Slot `0` takes infinitely many values. -/
theorem tendsto_measureReal_convSampleNpmle_of_floorSlot (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (designLaw evenSpike v s w).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (floorSlotRead x)) w})
      atTop (𝓝 0) := by
  simpa [floorSlotRead] using
    tendsto_measureReal_convSampleNpmle_of_level (beta := evenSpike) hv hs hpos hw
      floorAbsFun measurable_floorAbsFun (fun _ => rankEnum)
      (fun _ => floorAbs_levelInvariant)
      (fun _ k => rankEnum_injective k)
      (fun _ k i => evenSpike_rankEnum_zero k i) hε

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
