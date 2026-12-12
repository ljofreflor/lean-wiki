/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.GemBudgetSeparation
import LeanWikiLib.OracleLasso.EmWeightTwoPointGaussian
import Mathlib.Tactic

/-!
# Endogenous EmWeight refresh coupled to soft-threshold GEM

After a soft-threshold M-step that zeros the inactive set, the
shape-normalized two-point weights evaluated at the new magnitudes dominate
the previous inactive weights (antitone `φ`). The next soft-threshold step
under the refreshed weights is therefore a GEM certificate from any previous
iterate, via the inactive-monotone weight-refresh lemma.

This is a one-step endogenous `(β, w(|β|))` bridge. Fully coupled trajectories
with learned mixer hyperparameters `(L,H,q)` remain open.
-/

namespace OracleLasso.EmWeightGemCouple

open OracleLasso.GemBudgetSeparation
open OracleLasso.EmWeightTwoPointGaussian
open OracleLasso.MonotoneThresholdEM
open OracleLasso.EndogenousBetaMin
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open LeanWikiLib.Optimization.WeightedLassoStability
open LeanWikiLib.Optimization.SparsityBudget
open LeanWikiLib.Optimization.BregmanDeletion
open Real Finset

/-- Shape-normalized two-point weights are antitone in the magnitude argument. -/
theorem lamTwoPoint_anti_mag
    {p : ℕ} (n : ℕ) (κ t L H q : ℝ) (mag mag' : Fin p → ℝ)
    (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hle : ∀ j, mag j ≤ mag' j) :
    ∀ j, lamTwoPoint n κ t L H q mag' j ≤ lamTwoPoint n κ t L H q mag j := by
  intro j
  have hanti := twoPointWeight_anti L H q hL hLH hq
  have hφ :
      twoPointWeight L H q (mag' j) ≤ twoPointWeight L H q (mag j) :=
    hanti (hle j)
  have hφ0 := twoPointWeight_pos_at_zero L H q hL hLH hq
  dsimp [lamTwoPoint]
  have hmul :=
    mul_le_mul_of_nonneg_left hφ
      (mul_nonneg (mul_nonneg hκ (Nat.cast_nonneg n)) ht)
  exact div_le_div_of_nonneg_right hmul hφ0.le

/-- Soft-threshold zeros on `Sᶜ` ⇒ refreshed EmWeights dominate previous ones
on the inactive set. -/
theorem lamTwoPoint_ge_after_inactive_zero
    {p : ℕ} (n : ℕ) (κ t L H q : ℝ) (βold u : Fin p → ℝ) (S : Finset (Fin p))
    (hκ : 0 ≤ κ) (ht : 0 ≤ t) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hzero : ∀ j, j ∉ S → u j = 0) :
    ∀ j, j ∉ S →
      lamTwoPoint n κ t L H q (fun i => |βold i|) j ≤
        lamTwoPoint n κ t L H q (fun i => |u i|) j := by
  intro j hj
  have hu0 : |u j| = 0 := by simp [hzero j hj]
  have hφ0 := twoPointWeight_pos_at_zero L H q hL hLH hq
  have hanti := twoPointWeight_anti L H q hL hLH hq
  have hle :
      twoPointWeight L H q (|βold j|) ≤ twoPointWeight L H q 0 :=
    hanti (abs_nonneg _)
  dsimp [lamTwoPoint]
  rw [hu0]
  have hmul :=
    mul_le_mul_of_nonneg_left hle
      (mul_nonneg (mul_nonneg hκ (Nat.cast_nonneg n)) ht)
  exact div_le_div_of_nonneg_right hmul hφ0.le

/-- Under separation and an EmWeight inactive floor at the previous magnitude,
soft-threshold zeros inactives and the refreshed EmWeight soft-threshold is a
GEM certificate from that iterate. -/
theorem monotoneDeletionCertificate_emWeight_softThreshold_couple
    {p : ℕ} (n : ℕ) (κ t L H q : ℝ) (Z βold : Fin p → ℝ)
    (b : ℝ) (S : Finset (Fin p))
    (hn : 0 < n) (hκ : 0 ≤ κ) (ht : 0 ≤ t)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hsep : ExactSupportSeparation Z b S)
    (hwb : ∀ j, j ∉ S →
      b ≤ lamTwoPoint n κ t L H q (fun i => |βold i|) j / (n : ℝ)) :
    let w := lamTwoPoint n κ t L H q (fun i => |βold i|)
    let u := softThresholdMStep (n : ℝ) Z w (by exact_mod_cast hn.ne')
    let w' := lamTwoPoint n κ t L H q (fun i => |u i|)
    let u' := softThresholdMStep (n : ℝ) Z w' (by exact_mod_cast hn.ne')
    monotoneDeletionCertificate (n : ℝ) u' u (eligibleInactive u' b S)
      (auxObj (orthogonalQuadratic (n : ℝ) Z) w') := by
  intro w u w' u'
  have hw : ∀ j, 0 ≤ w j :=
    lamTwoPoint_nonneg n κ t L H q (fun i => |βold i|) hκ ht hL hLH hq
  have hw' : ∀ j, 0 ≤ w' j :=
    lamTwoPoint_nonneg n κ t L H q (fun i => |u i|) hκ ht hL hLH hq
  have hwb' : ∀ j, j ∉ S → b ≤ w j / (n : ℝ) := hwb
  have hzero : ∀ j, j ∉ S → u j = 0 :=
    softThreshold_eq_zero_of_separation_le (n : ℝ) Z w b S
      (Nat.cast_pos.mpr hn) hw hsep hwb'
  have hwle : ∀ j, j ∉ S → w j ≤ w' j :=
    lamTwoPoint_ge_after_inactive_zero n κ t L H q βold u S hκ ht hL hLH hq
      hzero
  simpa [w, u, w', u'] using
    monotoneDeletionCertificate_of_separation_softThreshold_weightRefresh
      (n : ℝ) Z w w' u b S (Nat.cast_pos.mpr hn) hw' hsep hwb' hwle

end OracleLasso.EmWeightGemCouple
