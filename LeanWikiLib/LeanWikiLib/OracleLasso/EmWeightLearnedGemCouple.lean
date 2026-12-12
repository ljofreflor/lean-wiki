/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.EmWeightGemCouple
import LeanWikiLib.OracleLasso.DataDrivenLearning
import LeanWikiLib.OracleLasso.PriorFeasibility
import Mathlib.Tactic

/-!
# Learned `(L,H,q)` EmWeight–GEM couple

Instantiate the endogenous EmWeight soft-threshold GEM couple at mixer
hyperparameters produced by data-driven learning:

* `learnHyper` (large-H feasibility embedding of `scalesFromPilots`);
* `learnNearGapHyper` (near-gap constructive certificate when `κ ≥ 2`
  and `n t² ≥ 2 log 2`).

This closes the one-step learned-`(L,H,q)` bridge into GEM. Multi-step
joint `(β, θ)` trajectories and continuous EM remain open.
-/

namespace OracleLasso.EmWeightLearnedGemCouple

open OracleLasso.EmWeightGemCouple
open OracleLasso.EmWeightTwoPointGaussian
open OracleLasso.GemBudgetSeparation
open OracleLasso.DataDrivenLearning
open OracleLasso.DataDrivenScales
open OracleLasso.PriorFeasibility
open OracleLasso.ConcreteLearning
open OracleLasso.MonotoneThresholdEM
open OracleLasso.EndogenousBetaMin
open LeanWikiLib.Optimization.SparsityBudget
open LeanWikiLib.Optimization.BregmanDeletion
open Real

/-- Feasibility-learned hypers have a strict rate gap. -/
theorem learnHyper_L_lt_H {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    (learnHyper n δ κ pilot hn hδ hκ).L <
      (learnHyper n δ κ pilot hn hδ hκ).H := by
  set c := mkCertificate (scalesFromPilots n δ κ pilot hn hδ hκ)
  exact lt_trans c.hLB (lt_trans c.hBA c.hAH)

theorem learnHyper_q_pos {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    0 < (learnHyper n δ κ pilot hn hδ hκ).q :=
  (mkCertificate (scalesFromPilots n δ κ pilot hn hδ hκ)).hq

/-- Soft-threshold GEM couple at `learnHyper` mixers. -/
theorem monotoneDeletionCertificate_learnHyper_softThreshold_couple
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ) (Z βold : Fin p → ℝ)
    (b : ℝ) (S : Finset (Fin p))
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hsep : ExactSupportSeparation Z b S)
    (hwb : ∀ j, j ∉ S →
      let θ := learnHyper n δ κ pilot hn hδ hκ
      b ≤ lamTwoPoint n κ (universalNoiseScale n p δ) θ.L θ.H θ.q
        (fun i => |βold i|) j / (n : ℝ)) :
    let θ := learnHyper n δ κ pilot hn hδ hκ
    let t := universalNoiseScale n p δ
    let w := lamTwoPoint n κ t θ.L θ.H θ.q (fun i => |βold i|)
    let u := softThresholdMStep (n : ℝ) Z w (by exact_mod_cast hn.ne')
    let w' := lamTwoPoint n κ t θ.L θ.H θ.q (fun i => |u i|)
    let u' := softThresholdMStep (n : ℝ) Z w' (by exact_mod_cast hn.ne')
    monotoneDeletionCertificate (n : ℝ) u' u (eligibleInactive u' b S)
      (auxObj (orthogonalQuadratic (n : ℝ) Z) w') := by
  intro θ t w u w' u'
  have hκ0 : (0 : ℝ) ≤ κ := le_trans (by norm_num : (0 : ℝ) ≤ 1) hκ.le
  have ht : 0 ≤ t := (universalNoiseScale_pos n p δ hn hδ).le
  have hL := learnHyper_L_pos n δ κ pilot hn hδ hκ
  have hLH := learnHyper_L_lt_H n δ κ pilot hn hδ hκ
  have hq := learnHyper_q_pos n δ κ pilot hn hδ hκ
  simpa [θ, t, w, u, w', u'] using
    monotoneDeletionCertificate_emWeight_softThreshold_couple
      n κ t θ.L θ.H θ.q Z βold b S hn hκ0 ht hL hLH hq hsep hwb

/-- Under `κ ≥ 2`, estimated scales satisfy the near-gap ratio `2 B ≤ A`. -/
theorem scalesFromPilots_nearGap_AB {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 2 ≤ κ) :
    let s := scalesFromPilots n δ κ pilot hn hδ (lt_of_lt_of_le (by norm_num) hκ)
    2 * s.B ≤ s.A := by
  intro s
  set t := universalNoiseScale n p δ
  set floor := inactivePilotFloor n δ pilot
  have ht : 0 ≤ t := (universalNoiseScale_pos n p δ hn hδ).le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hfloor : t ≤ floor := le_max_left _ _
  have h1 : (2 : ℝ) * ((n : ℝ) * t) ≤ κ * ((n : ℝ) * t) := by
    have := mul_le_mul_of_nonneg_right hκ (mul_nonneg hn0 ht)
    simpa [two_mul] using this
  have h2 : κ * ((n : ℝ) * t) ≤ κ * ((n : ℝ) * floor) := by
    have hκ0 : 0 ≤ κ := le_trans (by norm_num : (0 : ℝ) ≤ 2) hκ
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hfloor hn0) hκ0
  have : (2 : ℝ) * ((n : ℝ) * t) ≤ κ * (n : ℝ) * floor :=
    le_trans h1 (by simpa [mul_assoc] using h2)
  simpa [s, scalesFromPilots, t, floor, mul_assoc] using this

/-- Universal `B r = n t²` form of the near-gap product hypothesis. -/
theorem scalesFromPilots_nearGap_Br {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 2 ≤ κ)
    (hu : 2 * Real.log 2 ≤
      (n : ℝ) * universalNoiseScale n p δ * universalNoiseScale n p δ) :
    let s := scalesFromPilots n δ κ pilot hn hδ (lt_of_lt_of_le (by norm_num) hκ)
    2 * Real.log 2 ≤ s.B * s.r := by
  intro s
  simpa [s, scalesFromPilots, mul_assoc] using hu

/-- Near-gap certificate from estimated pilot scales. -/
noncomputable def nearGapCertFromPilots {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 2 ≤ κ)
    (hu : 2 * Real.log 2 ≤
      (n : ℝ) * universalNoiseScale n p δ * universalNoiseScale n p δ) :=
  let hκ1 : 1 < κ := lt_of_lt_of_le (by norm_num : (1 : ℝ) < 2) hκ
  let s := scalesFromPilots n δ κ pilot hn hδ hκ1
  mkNearGapCertificate s.r s.A s.B s.hr s.hB
    (scalesFromPilots_nearGap_AB n δ κ pilot hn hδ hκ)
    (scalesFromPilots_nearGap_Br n δ κ pilot hn hδ hκ hu)

/-- Near-gap hypers from estimated pilot scales under `κ ≥ 2` and
`n t² ≥ 2 log 2`. -/
noncomputable def learnNearGapHyper {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 2 ≤ κ)
    (hu : 2 * Real.log 2 ≤
      (n : ℝ) * universalNoiseScale n p δ * universalNoiseScale n p δ) :
    TwoPointHyper :=
  let c := nearGapCertFromPilots n δ κ pilot hn hδ hκ hu
  ⟨c.L, c.H, c.q⟩

theorem learnNearGapHyper_L_pos {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 2 ≤ κ)
    (hu : 2 * Real.log 2 ≤
      (n : ℝ) * universalNoiseScale n p δ * universalNoiseScale n p δ) :
    0 < (learnNearGapHyper n δ κ pilot hn hδ hκ hu).L :=
  (nearGapCertFromPilots n δ κ pilot hn hδ hκ hu).hL

theorem learnNearGapHyper_L_lt_H {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 2 ≤ κ)
    (hu : 2 * Real.log 2 ≤
      (n : ℝ) * universalNoiseScale n p δ * universalNoiseScale n p δ) :
    (learnNearGapHyper n δ κ pilot hn hδ hκ hu).L <
      (learnNearGapHyper n δ κ pilot hn hδ hκ hu).H := by
  set c := nearGapCertFromPilots n δ κ pilot hn hδ hκ hu
  exact lt_trans c.hLB (lt_trans c.hBA c.hAH)

theorem learnNearGapHyper_q_pos {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 2 ≤ κ)
    (hu : 2 * Real.log 2 ≤
      (n : ℝ) * universalNoiseScale n p δ * universalNoiseScale n p δ) :
    0 < (learnNearGapHyper n δ κ pilot hn hδ hκ hu).q :=
  (nearGapCertFromPilots n δ κ pilot hn hδ hκ hu).hq

/-- Soft-threshold GEM couple at near-gap learned hypers. -/
theorem monotoneDeletionCertificate_learnNearGap_softThreshold_couple
    {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ) (Z βold : Fin p → ℝ)
    (b : ℝ) (S : Finset (Fin p))
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 2 ≤ κ)
    (hu : 2 * Real.log 2 ≤
      (n : ℝ) * universalNoiseScale n p δ * universalNoiseScale n p δ)
    (hsep : ExactSupportSeparation Z b S)
    (hwb : ∀ j, j ∉ S →
      let θ := learnNearGapHyper n δ κ pilot hn hδ hκ hu
      b ≤ lamTwoPoint n κ (universalNoiseScale n p δ) θ.L θ.H θ.q
        (fun i => |βold i|) j / (n : ℝ)) :
    let θ := learnNearGapHyper n δ κ pilot hn hδ hκ hu
    let t := universalNoiseScale n p δ
    let w := lamTwoPoint n κ t θ.L θ.H θ.q (fun i => |βold i|)
    let u := softThresholdMStep (n : ℝ) Z w (by exact_mod_cast hn.ne')
    let w' := lamTwoPoint n κ t θ.L θ.H θ.q (fun i => |u i|)
    let u' := softThresholdMStep (n : ℝ) Z w' (by exact_mod_cast hn.ne')
    monotoneDeletionCertificate (n : ℝ) u' u (eligibleInactive u' b S)
      (auxObj (orthogonalQuadratic (n : ℝ) Z) w') := by
  intro θ t w u w' u'
  have hκ0 : (0 : ℝ) ≤ κ := le_trans (by norm_num : (0 : ℝ) ≤ 2) hκ
  have ht : 0 ≤ t := (universalNoiseScale_pos n p δ hn hδ).le
  have hL := learnNearGapHyper_L_pos n δ κ pilot hn hδ hκ hu
  have hLH := learnNearGapHyper_L_lt_H n δ κ pilot hn hδ hκ hu
  have hq := learnNearGapHyper_q_pos n δ κ pilot hn hδ hκ hu
  simpa [θ, t, w, u, w', u'] using
    monotoneDeletionCertificate_emWeight_softThreshold_couple
      n κ t θ.L θ.H θ.q Z βold b S hn hκ0 ht hL hLH hq hsep hwb

end OracleLasso.EmWeightLearnedGemCouple
