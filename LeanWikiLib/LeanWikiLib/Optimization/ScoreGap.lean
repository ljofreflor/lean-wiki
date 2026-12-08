/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.KKTMargins
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Basic
import Mathlib.Tactic

/-!
# Inactive score gaps under linear design (Theorem V analytic step)

For quadratic loss with Gram matrix `G`, if two coefficient vectors differ only
on a support `S`, then for `j ∉ S`:
`|(G (β − β*))_j| ≤ (∑_{i∈S} (G j i)^2).sqrt * ‖β_S − β*_S‖₂`.

A uniform cross-block bound `max_{j∉S} (∑_{i∈S} (G j i)^2).sqrt ≤ nK`
together with `‖β_S − β*_S‖₂ ≤ ε` yields `|Δscore_j| ≤ nK · ε`, which plugs
into `inactive_feasibility_stable_of_score_and_weight_pert`.
-/

namespace LeanWikiLib.Optimization.ScoreGap

open LeanWikiLib.Optimization.KKTMargins
open Finset Real

variable {ι : Type*} [Fintype ι]
variable [DecidableEq ι]
/-- Linear score: `score(β) = G β − z`. -/
noncomputable def linearScore (G : Matrix ι ι ℝ) (z β : ι → ℝ) : ι → ℝ :=
  fun j => (G.mulVec β) j - z j

omit [DecidableEq ι] in
theorem linearScore_sub
    (G : Matrix ι ι ℝ) (z β β' : ι → ℝ) (j : ι) :
    linearScore G z β j - linearScore G z β' j =
      (G.mulVec (β - β')) j := by
  simp [linearScore, Matrix.mulVec_sub, Pi.sub_apply]

/-- Cross-block row energy on support `S`. -/
noncomputable def crossRowNorm (G : Matrix ι ι ℝ) (S : Finset ι) (j : ι) : ℝ :=
  (∑ i ∈ S, (G j i) ^ 2).sqrt

/-- Uniform cross-Hessian / cross-Gram bound. -/
def CrossBlockBound (G : Matrix ι ι ℝ) (S : Finset ι) (nK : ℝ) : Prop :=
  ∀ j ∉ S, crossRowNorm G S j ≤ nK

/-- Restrict a vector to vanish off `S`. -/
def supportRestricted (S : Finset ι) (v : ι → ℝ) : Prop :=
  ∀ i ∉ S, v i = 0

omit [DecidableEq ι] in
theorem mulVec_eq_sum_support
    (G : Matrix ι ι ℝ) (S : Finset ι) (βdiff : ι → ℝ) (j : ι)
    (hsupp : supportRestricted S βdiff) :
    (G.mulVec βdiff) j = ∑ i ∈ S, G j i * βdiff i := by
  simp only [Matrix.mulVec, dotProduct]
  refine (sum_subset (subset_univ S) ?_).symm
  intro i _ hi
  simp [hsupp i hi]

/-- Cauchy–Schwarz on the restricted support: absolute cross action. -/
theorem abs_cross_action_le
    (G : Matrix ι ι ℝ) (S : Finset ι) (βdiff : ι → ℝ) (j : ι)
    (hsupp : supportRestricted S βdiff) :
    |(G.mulVec βdiff) j| ≤
      crossRowNorm G S j * (∑ i ∈ S, (βdiff i) ^ 2).sqrt := by
  have hmul := mulVec_eq_sum_support G S βdiff j hsupp
  rw [hmul]
  set a : ι → ℝ := fun i => G j i
  set b : ι → ℝ := fun i => βdiff i
  have hCS : (∑ i ∈ S, a i * b i) ^ 2 ≤
      (∑ i ∈ S, a i ^ 2) * ∑ i ∈ S, b i ^ 2 :=
    sum_mul_sq_le_sq_mul_sq S a b
  have habs : |∑ i ∈ S, a i * b i| ^ 2 ≤
      (∑ i ∈ S, a i ^ 2) * ∑ i ∈ S, b i ^ 2 := by
    simpa [sq_abs] using hCS
  have hG : 0 ≤ ∑ i ∈ S, a i ^ 2 := sum_nonneg fun _ _ => sq_nonneg _
  have hsqrt :
      |∑ i ∈ S, a i * b i| ≤
        (∑ i ∈ S, a i ^ 2).sqrt * (∑ i ∈ S, b i ^ 2).sqrt := by
    calc
      |∑ i ∈ S, a i * b i|
          = ((|∑ i ∈ S, a i * b i|) ^ 2).sqrt := (sqrt_sq (abs_nonneg _)).symm
      _ ≤ ((∑ i ∈ S, a i ^ 2) * ∑ i ∈ S, b i ^ 2).sqrt :=
            sqrt_le_sqrt habs
      _ = (∑ i ∈ S, a i ^ 2).sqrt * (∑ i ∈ S, b i ^ 2).sqrt :=
            sqrt_mul hG _
  simpa [crossRowNorm, a, b] using hsqrt

/-- Score gap on inactive coordinates under support-restricted coefficient gap. -/
theorem abs_linearScore_gap_le
    (G : Matrix ι ι ℝ) (z β β' : ι → ℝ) (S : Finset ι) (j : ι)
    (hsupp : supportRestricted S (β - β')) :
    |linearScore G z β j - linearScore G z β' j| ≤
      crossRowNorm G S j * (∑ i ∈ S, ((β - β') i) ^ 2).sqrt := by
  rw [linearScore_sub]
  exact abs_cross_action_le G S (β - β') j hsupp

/-- Uniform cross-block bound + ℓ₂ control ⇒ uniform inactive score gap. -/
theorem abs_linearScore_gap_le_of_crossBlock
    (G : Matrix ι ι ℝ) (z β β' : ι → ℝ) (S : Finset ι)
    (nK ε : ℝ) (j : ι) (hj : j ∉ S)
    (hsupp : supportRestricted S (β - β'))
    (hCB : CrossBlockBound G S nK)
    (hnorm : (∑ i ∈ S, ((β - β') i) ^ 2).sqrt ≤ ε) :
    |linearScore G z β j - linearScore G z β' j| ≤ nK * ε := by
  have hrow : crossRowNorm G S j ≤ nK := hCB j hj
  have hgap := abs_linearScore_gap_le G z β β' S j hsupp
  have hnn : 0 ≤ (∑ i ∈ S, ((β - β') i) ^ 2).sqrt := sqrt_nonneg _
  exact le_trans hgap (mul_le_mul hrow hnorm hnn (le_trans (sqrt_nonneg _) hrow))

/-- Plug the uniform score-gap bound into the inactive KKT stability lemma. -/
theorem inactive_feasibility_of_crossBlock_and_weight_pert
    (G : Matrix ι ι ℝ) (z βStar βHat : ι → ℝ) (S : Finset ι)
    (lamStar lamHat : ι → ℝ) (m0 nK ε : ℝ)
    (hfeas : InactiveStrictFeasible S (linearScore G z βStar) lamStar m0)
    (hsupp : supportRestricted S (βHat - βStar))
    (hCB : CrossBlockBound G S nK)
    (hnorm : (∑ i ∈ S, ((βHat - βStar) i) ^ 2).sqrt ≤ ε)
    (hδ : ∀ j ∉ S, |lamHat j - lamStar j| + nK * ε < m0)
    (hnonneg : ∀ j ∉ S, 0 ≤ lamHat j) :
    ∀ j ∉ S, |linearScore G z βHat j| ≤ lamHat j := by
  refine inactive_feasibility_stable_of_score_and_weight_pert
    S (linearScore G z βStar) (linearScore G z βHat) lamStar lamHat m0
    hfeas ?_ hnonneg
  intro j hj
  have hgap :
      |linearScore G z βHat j - linearScore G z βStar j| ≤ nK * ε :=
    abs_linearScore_gap_le_of_crossBlock G z βHat βStar S nK ε j hj
      hsupp hCB hnorm
  exact lt_of_le_of_lt
    (add_le_add_right hgap (|lamHat j - lamStar j|)) (hδ j hj)

end LeanWikiLib.Optimization.ScoreGap
