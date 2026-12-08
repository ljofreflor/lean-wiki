/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.WeightedLasso
import Mathlib.Tactic

/-!
# KKT margins for support stability (Theorem V scaffolding)

Active coefficient margin and inactive KKT margin for a reference
weighted-LASSO solution. Deterministic sufficient conditions for
support preservation under weight perturbations.

The inactive one-dimensional margin criterion is recorded here as the
separable building block. The cross-Hessian / cross-Gram bound that
controls `|scoreHat − scoreStar|` is proved for linear scores in
`LeanWikiLib.Optimization.ScoreGap`.
-/

namespace LeanWikiLib.Optimization.KKTMargins

open LeanWikiLib.Optimization
open Real Set

/-- Active margin: minimal absolute coefficient on a putative support. -/
noncomputable def activeMargin {ι : Type*} (S : Finset ι) (b : ι → ℝ) : ℝ :=
  sInf ((fun j => |b j|) '' (S : Set ι))

/-- Inactive KKT margin at a reference point: slack in the dual feasibility
constraint `|score_j| ≤ lam_j` for `j ∉ S`. -/
noncomputable def inactiveKKTMargin {ι : Type*} (S : Finset ι)
    (score lam : ι → ℝ) : ℝ :=
  sInf ((fun j => lam j - |score j|) '' ((Sᶜ : Set ι)))

/-- Inactive dual feasibility with a strict margin. -/
def InactiveStrictFeasible {ι : Type*} (S : Finset ι)
    (score lam : ι → ℝ) (m0 : ℝ) : Prop :=
  0 < m0 ∧ ∀ j ∉ S, |score j| ≤ lam j - m0

/-- If inactive weights increase (or decrease by less than the margin),
dual feasibility for zeros is preserved when scores are held fixed.
This is the pathwise inactive half of Thm V with frozen scores. -/
theorem inactive_feasibility_stable_of_margin
    {ι : Type*} (S : Finset ι) (score lamStar lamHat : ι → ℝ) (m0 : ℝ)
    (hfeas : InactiveStrictFeasible S score lamStar m0)
    (hpert : ∀ j ∉ S, |lamHat j - lamStar j| < m0)
    (hnonneg : ∀ j ∉ S, 0 ≤ lamHat j) :
    ∀ j ∉ S, |score j| ≤ lamHat j := by
  intro j hj
  have hstar : |score j| ≤ lamStar j - m0 := hfeas.2 j hj
  have hgap : |lamHat j - lamStar j| < m0 := hpert j hj
  have hge : lamStar j - m0 < lamHat j := by
    have hlow : lamStar j - |lamHat j - lamStar j| ≤ lamHat j := by
      nlinarith [le_abs_self (lamStar j - lamHat j),
        abs_sub_comm (lamHat j) (lamStar j)]
    have hstrict : lamStar j - m0 < lamStar j - |lamHat j - lamStar j| := by
      linarith [hgap]
    exact lt_of_lt_of_le hstrict hlow
  exact le_trans hstar hge.le

/-- Active-sign / magnitude packaging: if the solution operator moves by less
than the active margin, zeros cannot appear on the reference support.
Requires a Lipschitz bound on the solution map (e.g. orthogonal case). -/
theorem active_support_stable_of_lipschitz_bound
    (bStar bHat m1 err : ℝ)
    (_hm1 : 0 < m1) (hactive : m1 ≤ |bStar|)
    (herr : |bHat - bStar| ≤ err) (herrm : err < m1) :
    bHat ≠ 0 := by
  intro h0
  have : |bStar| ≤ err := by
    simpa [h0, abs_sub_comm] using herr
  exact not_lt_of_ge (le_trans hactive this) herrm

/-! ## General-design inactive half: absorb score perturbations

Cross-Hessian / design effects enter only through a score gap
`|scoreHat_j - scoreStar_j|`. The following lemma is the exact algebraic
content of Thm V's inactive inequality after bounding that gap by `δ`.
-/

/-- If the reference inactive KKT margin is `m0` and both the weight
perturbation and the score perturbation are strictly smaller than `m0`
in a compatible way (`δλ + δs < m0`), dual feasibility is preserved. -/
theorem inactive_feasibility_stable_of_score_and_weight_pert
    {ι : Type*} (S : Finset ι)
    (scoreStar scoreHat lamStar lamHat : ι → ℝ) (m0 : ℝ)
    (hfeas : InactiveStrictFeasible S scoreStar lamStar m0)
    (hδ : ∀ j ∉ S,
      |lamHat j - lamStar j| + |scoreHat j - scoreStar j| < m0)
    (_hnonneg : ∀ j ∉ S, 0 ≤ lamHat j) :
    ∀ j ∉ S, |scoreHat j| ≤ lamHat j := by
  intro j hj
  have hstar : |scoreStar j| ≤ lamStar j - m0 := hfeas.2 j hj
  have htri : |scoreHat j| ≤ |scoreStar j| + |scoreHat j - scoreStar j| := by
    calc
      |scoreHat j| = |(scoreHat j - scoreStar j) + scoreStar j| := by
        congr 1; ring
      _ ≤ |scoreHat j - scoreStar j| + |scoreStar j| := abs_add_le _ _
      _ = |scoreStar j| + |scoreHat j - scoreStar j| := by ring
  have hgap := hδ j hj
  -- lamHat > lamStar - |δλ| ≥ |sStar| + m0 - |δλ| > |sStar| + |δs|
  have hlow : lamStar j - |lamHat j - lamStar j| ≤ lamHat j := by
    nlinarith [le_abs_self (lamStar j - lamHat j),
      abs_sub_comm (lamHat j) (lamStar j)]
  have : |scoreHat j| ≤ lamStar j - m0 + |scoreHat j - scoreStar j| :=
    le_trans htri (by linarith [hstar])
  have htarget : lamStar j - m0 + |scoreHat j - scoreStar j| <
      lamStar j - |lamHat j - lamStar j| := by
    linarith [hgap]
  exact le_trans this (le_trans htarget.le hlow)

/-- Special case: zero score gap recovers the frozen-score lemma. -/
theorem inactive_feasibility_stable_of_margin'
    {ι : Type*} (S : Finset ι) (score lamStar lamHat : ι → ℝ) (m0 : ℝ)
    (hfeas : InactiveStrictFeasible S score lamStar m0)
    (hpert : ∀ j ∉ S, |lamHat j - lamStar j| < m0)
    (hnonneg : ∀ j ∉ S, 0 ≤ lamHat j) :
    ∀ j ∉ S, |score j| ≤ lamHat j := by
  refine inactive_feasibility_stable_of_score_and_weight_pert
    S score score lamStar lamHat m0 hfeas ?_ hnonneg
  intro j hj
  have h := hpert j hj
  have heq : |lamHat j - lamStar j| + |score j - score j| =
      |lamHat j - lamStar j| := by simp
  rwa [heq]

end LeanWikiLib.Optimization.KKTMargins
