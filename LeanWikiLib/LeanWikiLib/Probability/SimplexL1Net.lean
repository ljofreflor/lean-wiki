/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic
import Mathlib.Topology.Order.Compact

/-!
# Finite `ℓ¹` net of the probability simplex

On a finite index set the probability simplex is compact. The points whose
coordinates are multiples of `1 / N` and sum to `1` form a finite `ℓ¹` net:
every probability weight is within `2 (card ι - 1) / N` of one of them.

The construction puts `⌊N wᵢ⌋` on every coordinate except one, and gives the
residual mass to that coordinate. It does not use a density ratio.
-/

namespace LeanWikiLib.Probability.SimplexL1Net

open Finset Filter Set Topology
open scoped BigOperators

noncomputable section

open Classical

variable {ι : Type*} [Fintype ι]

/-- Probability weights on a finite index set. -/
def probSimplex (ι : Type*) [Fintype ι] : Set (ι → ℝ) :=
  {w | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1}

lemma isClosed_probSimplex : IsClosed (probSimplex ι) := by
  have hEq : probSimplex ι =
      (⋂ i, {w : ι → ℝ | 0 ≤ w i}) ∩ {w | ∑ i, w i = 1} := by
    ext w
    simp only [probSimplex, mem_inter_iff, mem_iInter, mem_ofPred_eq]
  rw [hEq]
  refine (isClosed_iInter fun i => isClosed_le continuous_const (continuous_apply i)).inter ?_
  exact isClosed_eq (continuous_finsetSum _ fun i _ => continuous_apply i) continuous_const

lemma probSimplex_subset_Icc : probSimplex ι ⊆ Icc 0 1 := by
  intro w hw
  refine ⟨hw.1, ?_⟩
  intro i
  calc
    w i ≤ ∑ j, w j := single_le_sum (fun j _ => hw.1 j) (mem_univ i)
    _ = 1 := hw.2

lemma isCompact_probSimplex : IsCompact (probSimplex ι) :=
  IsCompact.of_isClosed_subset isCompact_Icc isClosed_probSimplex probSimplex_subset_Icc

lemma probSimplex_nonempty [Nonempty ι] : (probSimplex ι).Nonempty := by
  let i0 : ι := Classical.arbitrary ι
  refine ⟨fun i => if i = i0 then (1 : ℝ) else 0, ?_, ?_⟩
  · intro i
    dsimp
    split_ifs <;> norm_num
  · simp [Finset.sum_ite_eq']

/-- Grid indices: maps into `{0, …, N}` whose values sum to `N`. -/
def simplexNetIdx (N : ℕ) : Finset (ι → Fin (N + 1)) :=
  (Finset.univ : Finset (ι → Fin (N + 1))).filter (fun f => ∑ i, (f i).val = N)

/-- The probability weight represented by a grid index. -/
def simplexNetWeight (N : ℕ) (f : ι → Fin (N + 1)) : ι → ℝ :=
  fun i => ((f i).val : ℝ) / (N : ℝ)

omit [Fintype ι] in
lemma simplexNetWeight_nonneg (N : ℕ) (f : ι → Fin (N + 1)) (i : ι) :
    0 ≤ simplexNetWeight N f i := by
  unfold simplexNetWeight
  positivity

lemma simplexNetWeight_mem_probSimplex {N : ℕ} (hN : 0 < N) {f : ι → Fin (N + 1)}
    (hf : f ∈ simplexNetIdx N) : simplexNetWeight N f ∈ probSimplex ι := by
  have hsum : ∑ i, (f i).val = N := (mem_filter.mp hf).2
  refine ⟨fun i => simplexNetWeight_nonneg N f i, ?_⟩
  unfold simplexNetWeight
  rw [← sum_div, ← Nat.cast_sum, hsum]
  exact div_self (Nat.cast_ne_zero.mpr hN.ne')

/-- Every probability weight is within `2 (card ι - 1) / N` in `ℓ¹` of a grid point. -/
theorem exists_simplexNet_l1 [Nonempty ι] {w : ι → ℝ}
    (hw : w ∈ probSimplex ι) {N : ℕ} (hN : 0 < N) :
    ∃ f ∈ simplexNetIdx N,
      ∑ i, |w i - simplexNetWeight N f i| ≤
        2 * ((Fintype.card ι - 1 : ℕ) : ℝ) / (N : ℝ) := by
  let i0 : ι := Classical.arbitrary ι
  let k : ι → ℕ := fun i => ⌊w i * (N : ℝ)⌋₊
  have hwNonneg : ∀ i, 0 ≤ w i := hw.1
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hkLe : ∀ i, k i ≤ N := by
    intro i
    have hwle : w i ≤ 1 := by
      calc
        w i ≤ ∑ j, w j := single_le_sum (fun j _ => hwNonneg j) (mem_univ i)
        _ = 1 := hw.2
    have hmul : w i * (N : ℝ) ≤ N := by
      calc
        w i * (N : ℝ) ≤ 1 * (N : ℝ) := mul_le_mul_of_nonneg_right hwle hNpos.le
        _ = N := one_mul _
    exact Nat.floor_le_of_le hmul
  have hsumReal : ∑ i, (k i : ℝ) ≤ (N : ℝ) := by
    calc
      ∑ i, (k i : ℝ) ≤ ∑ i, w i * (N : ℝ) := by
          refine sum_le_sum fun i _ => ?_
          exact Nat.floor_le (mul_nonneg (hwNonneg i) hNpos.le)
      _ = (∑ i, w i) * (N : ℝ) := by rw [← sum_mul]
      _ = N := by rw [hw.2, one_mul]
  have hsumNat : ∑ i, k i ≤ N := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_sum]
    exact hsumReal
  let rest : ℕ := ∑ i ∈ univ.erase i0, k i
  have hrest : rest ≤ N := by
    have hsub : univ.erase i0 ⊆ univ := erase_subset _ _
    exact le_trans (sum_le_sum_of_subset_of_nonneg hsub fun i _ _ => Nat.zero_le _) hsumNat
  let k0 : ℕ := N - rest
  have hk0 : k0 ≤ N := Nat.sub_le _ _
  let f : ι → Fin (N + 1) := fun i =>
    if i = i0 then ⟨k0, Nat.lt_succ_of_le hk0⟩ else ⟨k i, Nat.lt_succ_of_le (hkLe i)⟩
  have hfval : ∀ i, (f i).val = if i = i0 then k0 else k i := by
    intro i
    by_cases hi : i = i0
    · simp [f, hi]
    · simp [f, hi]
  have hsumf : ∑ i, (f i).val = N := by
    have hsplit : ∑ i, (f i).val =
        (f i0).val + ∑ i ∈ univ.erase i0, (f i).val := by
      rw [← add_sum_erase _ _ (Finset.mem_univ i0)]
    have hrest' : ∑ i ∈ univ.erase i0, (f i).val = rest := by
      refine sum_congr rfl fun i hi => ?_
      have hne : i ≠ i0 := (mem_erase.mp hi).1
      simp [hfval i, hne]
    have hi0 : (f i0).val = k0 := by simp [hfval]
    rw [hsplit, hi0, hrest']
    omega
  refine ⟨f, ?_, ?_⟩
  · exact mem_filter.mpr ⟨Finset.mem_univ _, hsumf⟩
  · let w' : ι → ℝ := simplexNetWeight N f
    have hw'i0 : w' i0 = (k0 : ℝ) / N := by
      simp [w', simplexNetWeight, hfval]
    have hw'ne : ∀ i, i ≠ i0 → w' i = (k i : ℝ) / N := by
      intro i hi
      simp [w', simplexNetWeight, hfval i, hi]
    have hdiffNonneg : ∀ i, i ≠ i0 → 0 ≤ w i - w' i := by
      intro i hi
      have hfloor : (k i : ℝ) ≤ w i * (N : ℝ) :=
        Nat.floor_le (mul_nonneg (hwNonneg i) hNpos.le)
      have hdiv : (k i : ℝ) / N ≤ w i := by
        rw [div_le_iff₀ hNpos]
        simpa [mul_comm] using hfloor
      linarith [hw'ne i hi]
    have hdiffLe : ∀ i, i ≠ i0 → w i - w' i ≤ 1 / (N : ℝ) := by
      intro i hi
      have hlt : w i * (N : ℝ) < (k i : ℝ) + 1 := Nat.lt_floor_add_one _
      have hdiv : w i < ((k i : ℝ) + 1) / N := by
        rwa [lt_div_iff₀ hNpos]
      have hsub : w i - (k i : ℝ) / N < 1 / (N : ℝ) := by
        have hrewrite : ((k i : ℝ) + 1) / N = (k i : ℝ) / N + 1 / (N : ℝ) := by
          rw [add_div]
        linarith
      linarith [hw'ne i hi]
    have hfmem : f ∈ simplexNetIdx N := mem_filter.mpr ⟨Finset.mem_univ _, hsumf⟩
    have hsumw' : ∑ i, w' i = 1 := (simplexNetWeight_mem_probSimplex hN hfmem).2
    have hsumDiff : ∑ i, (w i - w' i) = 0 := by
      rw [sum_sub_distrib, hw.2, hsumw', sub_self]
    have hsplit : ∑ i, (w i - w' i) =
        (w i0 - w' i0) + ∑ i ∈ univ.erase i0, (w i - w' i) := by
      rw [← add_sum_erase _ _ (Finset.mem_univ i0)]
    have hcarry : w' i0 - w i0 = ∑ i ∈ univ.erase i0, (w i - w' i) := by
      linarith [hsumDiff, hsplit]
    have hcarryNonneg : 0 ≤ w' i0 - w i0 := by
      rw [hcarry]
      exact sum_nonneg fun i hi => hdiffNonneg i (mem_erase.mp hi).1
    have hcard : (univ.erase i0).card = Fintype.card ι - 1 := by
      rw [card_erase_of_mem (Finset.mem_univ i0), card_univ]
    have hsumErase : ∑ i ∈ univ.erase i0, (w i - w' i) ≤
        ((Fintype.card ι - 1 : ℕ) : ℝ) / N := by
      have hle : ∑ i ∈ univ.erase i0, (w i - w' i) ≤
          ∑ i ∈ univ.erase i0, (1 / (N : ℝ)) := by
        refine sum_le_sum fun i hi => hdiffLe i (mem_erase.mp hi).1
      have hconst : ∑ i ∈ univ.erase i0, (1 / (N : ℝ)) =
          ((univ.erase i0).card : ℝ) * (1 / (N : ℝ)) := by
        simp [sum_const, nsmul_eq_mul]
      calc
        ∑ i ∈ univ.erase i0, (w i - w' i) ≤ ∑ i ∈ univ.erase i0, (1 / (N : ℝ)) := hle
        _ = ((univ.erase i0).card : ℝ) * (1 / (N : ℝ)) := hconst
        _ = ((Fintype.card ι - 1 : ℕ) : ℝ) / N := by
            rw [hcard]
            ring
    have hl1 : ∑ i, |w i - w' i| =
        2 * ∑ i ∈ univ.erase i0, (w i - w' i) := by
      have hsplitAbs : ∑ i, |w i - w' i| =
          |w i0 - w' i0| + ∑ i ∈ univ.erase i0, |w i - w' i| := by
        rw [← add_sum_erase _ _ (Finset.mem_univ i0)]
      have habs0 : |w i0 - w' i0| = w' i0 - w i0 := by
        rw [abs_sub_comm, abs_of_nonneg hcarryNonneg]
      have habs : ∑ i ∈ univ.erase i0, |w i - w' i| =
          ∑ i ∈ univ.erase i0, (w i - w' i) := by
        refine sum_congr rfl fun i hi => ?_
        exact abs_of_nonneg (hdiffNonneg i (mem_erase.mp hi).1)
      rw [hsplitAbs, habs0, habs, hcarry]
      ring
    rw [hl1]
    have htwo : 2 * ∑ i ∈ univ.erase i0, (w i - w' i) ≤
        2 * (((Fintype.card ι - 1 : ℕ) : ℝ) / N) := by
      gcongr
    simpa [w', mul_div] using htwo

end

end LeanWikiLib.Probability.SimplexL1Net
