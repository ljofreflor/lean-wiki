/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Additive latent block statistics and a concentration M-step

For any finite family of latent states represented by finite sets of blocks,
the expected additive complete-data statistic depends only on posterior
block-inclusion masses. The result applies to partitions without requiring
independence of block inclusions. It does not imply efficient computation
of those masses.

The scalar objective C log(x) - D x has a global maximum at C/D
when C and D are strictly positive.
-/

namespace LeanWikiLib.Probability.PartitionEMStatistics

open scoped BigOperators

variable {P B : Type*} [Fintype P] [Fintype B] [DecidableEq B]

/-- The sum of latent-state masses over the states containing a given block.
For a normalized posterior this is a block-inclusion probability. -/
noncomputable def blockInclusion (blocks : P → Finset B) (q : P → ℝ) (b : B) : ℝ :=
  ∑ p : P, if b ∈ blocks p then q p else 0

/-- Finite Fubini for additive block statistics. No independence assumption is needed. -/
theorem expected_additive_eq (blocks : P → Finset B) (q : P → ℝ) (g : B → ℝ) :
    (∑ p : P, q p * ∑ b ∈ blocks p, g b) =
      ∑ b : B, blockInclusion blocks q b * g b := by
  classical
  have h (p : P) :
      (∑ b ∈ blocks p, g b) =
        ∑ b : B, if b ∈ blocks p then g b else 0 := by
    calc
      (∑ b ∈ blocks p, g b) =
          ∑ b ∈ blocks p, if b ∈ blocks p then g b else 0 := by
        apply Finset.sum_congr rfl
        intro b hb
        simp [hb]
      _ = ∑ b : B, if b ∈ blocks p then g b else 0 := by
        apply Finset.sum_subset (Finset.subset_univ (blocks p))
        intro b _ hb
        simp [hb]
  simp only [h, blockInclusion, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro b _
  apply Finset.sum_congr rfl
  intro p _
  by_cases hb : b ∈ blocks p <;> simp [hb]

/-- Expected number of blocks equals the sum of their inclusion masses. -/
theorem expected_card_eq (blocks : P → Finset B) (q : P → ℝ) :
    (∑ p : P, q p * ((blocks p).card : ℝ)) =
      ∑ b : B, blockInclusion blocks q b := by
  simpa using expected_additive_eq blocks q (fun _ => (1 : ℝ))

/-- The concentration update maximizes the scalar EM objective globally.
Positivity of C and D is required; the boundary case C = 0 is excluded. -/
theorem concentration_mstep_max (C D x : ℝ)
    (hC : 0 < C) (hD : 0 < D) (hx : 0 < x) :
    C * Real.log x - D * x ≤
      C * Real.log (C / D) - D * (C / D) := by
  let a : ℝ := C / D
  have ha : 0 < a := div_pos hC hD
  have hDa : D * a = C := by
    dsimp [a]
    field_simp [hD.ne'] <;> ring
  have hlog : Real.log (x / a) ≤ x / a - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hx ha)
  rw [Real.log_div hx.ne' ha.ne'] at hlog
  have hm := mul_le_mul_of_nonneg_left hlog hC.le
  have hCx : C * (x / a) = D * x := by
    calc
      C * (x / a) = (D * a) * (x / a) := by rw [hDa]
      _ = D * x := by field_simp [ha.ne'] <;> ring
  change C * Real.log x - D * x ≤ C * Real.log a - D * a
  nlinarith [hm, hCx, hDa]

end LeanWikiLib.Probability.PartitionEMStatistics
