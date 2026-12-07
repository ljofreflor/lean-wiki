/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.WeightedLasso
import Mathlib.Tactic

/-!
# Finite-$p$ weighted Lasso KKT ⇒ minimizer (separable packaging)

Huang & Zhang (2012), Eq. (3): under separable absolute penalty and a
coordinatewise differentiable convex potential `ψ(β) = ∑_j ψⱼ(βⱼ)`, the
scalar KKT implication lifts by summing coordinate inequalities.

General non-separable `ψ : (Fin p → ℝ) → ℝ` remains open.
-/

namespace LeanWikiLib.Optimization

open Set Real

variable {p : ℕ}

noncomputable def convexLossSep (ψj : Fin p → ℝ → ℝ) (z β : Fin p → ℝ) : ℝ :=
  ∑ j, (ψj j (β j) - β j * z j)

noncomputable def weightedLassoObjSep (ψj : Fin p → ℝ → ℝ)
    (z w : Fin p → ℝ) (lam : ℝ) (β : Fin p → ℝ) : ℝ :=
  convexLossSep ψj z β + lam * ∑ j, w j * |β j|

def WeightedLassoKKTSep (ψj' : Fin p → ℝ → ℝ) (z w : Fin p → ℝ)
    (lam : ℝ) (β : Fin p → ℝ) : Prop :=
  ∀ j, WeightedLassoKKT1D (ψj' j) (z j) (w j) lam (β j)

lemma weightedLassoObjSep_eq_sum (ψj : Fin p → ℝ → ℝ)
    (z w : Fin p → ℝ) (lam : ℝ) (γ : Fin p → ℝ) :
    weightedLassoObjSep ψj z w lam γ =
      ∑ j, weightedLassoObj1D (ψj j) (z j) (w j) lam (γ j) := by
  unfold weightedLassoObjSep convexLossSep weightedLassoObj1D convexLoss1D
  have hpen :
      lam * ∑ j, w j * |γ j| = ∑ j, lam * (w j * |γ j|) := by
    simp [Finset.mul_sum]
  rw [hpen, ← Finset.sum_add_distrib]
  congr 1
  ext j
  ring

theorem isMinOn_of_weightedLassoKKTSep
    (ψj ψj' : Fin p → ℝ → ℝ) (z w : Fin p → ℝ) (lam : ℝ) (βhat : Fin p → ℝ)
    (hconv : ∀ j, ConvexOn ℝ univ (ψj j))
    (hderiv : ∀ j x, HasDerivAt (ψj j) (ψj' j x) x)
    (hw : ∀ j, 0 ≤ w j) (hlam : 0 ≤ lam)
    (hkkt : WeightedLassoKKTSep ψj' z w lam βhat) :
    IsMinOn (weightedLassoObjSep ψj z w lam) univ βhat := by
  refine (isMinOn_iff).2 fun β _ => ?_
  have hcoord : ∀ j,
      weightedLassoObj1D (ψj j) (z j) (w j) lam (βhat j) ≤
        weightedLassoObj1D (ψj j) (z j) (w j) lam (β j) := by
    intro j
    have hmin :=
      isMinOn_of_weightedLassoKKT1D (ψj j) (ψj' j) (z j) (w j) lam (βhat j)
        (hconv j) (hderiv j) (hw j) hlam (hkkt j)
    exact (isMinOn_iff).1 hmin (β j) (mem_univ _)
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ Finset.univ) => hcoord j
  simpa [weightedLassoObjSep_eq_sum] using hsum

theorem symmetrizedBregmanSep_le_two_lam
    (ψj ψj' : Fin p → ℝ → ℝ) (z w : Fin p → ℝ) (lam : ℝ)
    (βstar βhat : Fin p → ℝ)
    (_hconv : ∀ j, ConvexOn ℝ univ (ψj j))
    (_hderiv : ∀ j x, HasDerivAt (ψj j) (ψj' j x) x)
    (hw : ∀ j, 0 ≤ w j) (hlam : 0 ≤ lam)
    (hkkt : WeightedLassoKKTSep ψj' z w lam βhat)
    (hnoise : ∀ j, |z j - ψj' j (βstar j)| ≤ w j * lam) :
    (∑ j, symmetrizedBregman (ψj' j) (βhat j) (βstar j)) ≤
      2 * lam * ∑ j, w j * |βstar j| := by
  have hcoord : ∀ j,
      symmetrizedBregman (ψj' j) (βhat j) (βstar j) ≤
        2 * lam * w j * |βstar j| :=
    fun j =>
      symmetrizedBregman_le_two_lam_weight_abs (ψj j) (ψj' j) (z j) (w j) lam
        (βstar j) (βhat j) (_hconv j) (_hderiv j) (hw j) hlam (hkkt j) (hnoise j)
  calc
    ∑ j, symmetrizedBregman (ψj' j) (βhat j) (βstar j)
        ≤ ∑ j, 2 * lam * w j * |βstar j| :=
          Finset.sum_le_sum fun j _ => hcoord j
    _ = 2 * lam * ∑ j, w j * |βstar j| := by
      simp [Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]

end LeanWikiLib.Optimization
