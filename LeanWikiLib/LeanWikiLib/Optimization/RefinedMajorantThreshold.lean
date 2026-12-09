/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.LaplaceTransform.ActivationCostTwoPoint
import LeanWikiLib.Analysis.LaplaceTransform.Weight
import LeanWikiLib.Optimization.IntrinsicThreshold
import LeanWikiLib.Optimization.MonotoneMagnitudeIterate
import Mathlib.Tactic

/-!
# Two-point refined majorant → intrinsic threshold

Connect two-point activation identities (`g = KL`, refined majorant
`M(t|s) = w(s)t + g(s)1_{t>0}`) to the intrinsic hard/soft operator.

For magnitudes `z ≥ 0`, curvature `a > 0`, and frozen contact `s`,

```
T_a(z,s) =
  0,                 if z ≤ w(s)/a + √(2 g(s)/a),
  z - w(s)/a,        otherwise.
```

Ties select zero (`intrinsicHardSoft`).

A strictly positive intrinsic update under frozen `(w,g)` and fixed pilot `Z`
strictly beats the objective at zero. Re-evaluating the same frozen map at the
same pilot is definitionally idempotent, so the support cannot flicker under a
literal replay of the same step. Recalibrated contacts and hyperparameter
updates are not covered here.

Once the active branch is selected, the soft magnitude equals `|Z| - w(s)/a`,
which is the frozen-weight instance of `magnitudeStep`.
-/

set_option maxHeartbeats 400000

namespace LeanWikiLib.Optimization.RefinedMajorantThreshold

open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.ActivationCostTwoPoint
open LeanWikiLib.Optimization.IntrinsicThreshold
open LeanWikiLib.Optimization.MonotoneMagnitudeIterate
open Real

/-- Intrinsic absolute threshold at two-point contact `s`. -/
noncomputable def twoPointAbsThreshold (L H q a s : ℝ) : ℝ :=
  intrinsicAbsThreshold a (twoPointWeight L H q s) (twoPointActivationCost L H q s)

/-- Soft magnitude candidate (no L0 gate). -/
noncomputable def twoPointSoftMagnitude (L H q a z s : ℝ) : ℝ :=
  |softCandidate a (twoPointWeight L H q s) z|

/-- Magnitude hard/soft map with frozen two-point weights at contact `s`. -/
noncomputable def twoPointMagnitudeHardSoft (L H q a z s : ℝ) : ℝ :=
  |intrinsicHardSoft a (twoPointWeight L H q s) (twoPointActivationCost L H q s) z|

theorem twoPointWeight_nonneg_of_le
    (L H q t : ℝ) (hL : 0 < L) (hH : L ≤ H) (hq : 0 < q) :
    0 ≤ twoPointWeight L H q t := by
  have hHpos : 0 < H := lt_of_lt_of_le hL hH
  have hw := twoPointWeight_eq_L_add L H q t hL hHpos hq
  have hρ := (twoPointRho_pos L H q t hL hHpos hq).le
  have hgap : 0 ≤ H - L := sub_nonneg.mpr hH
  have : 0 ≤ (H - L) * twoPointRho L H q t := mul_nonneg hgap hρ
  linarith [hw, hL.le]

theorem twoPointAbsThreshold_eq
    (L H q a s : ℝ) :
    twoPointAbsThreshold L H q a s =
      twoPointWeight L H q s / a +
        sqrt (2 * twoPointActivationCost L H q s / a) :=
  rfl

/-- On the positive soft branch, the magnitude update is ordinary soft-threshold. -/
theorem twoPointMagnitudeHardSoft_eq_soft_of_abs_gt
    (L H q a z s : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q)
    (ha : 0 < a) (hw : 0 ≤ twoPointWeight L H q s)
    (hgt : twoPointAbsThreshold L H q a s < |z|) :
    twoPointMagnitudeHardSoft L H q a z s =
      twoPointSoftMagnitude L H q a z s := by
  have hg := twoPointActivationCost_nonneg L H q s hL hH hq
  have h :=
    intrinsicHardSoft_eq_soft_of_abs_gt a (twoPointWeight L H q s)
      (twoPointActivationCost L H q s) z ha hw hg
      (by simpa [twoPointAbsThreshold] using hgt)
  simp [twoPointMagnitudeHardSoft, twoPointSoftMagnitude, h.2]

/-- Below the intrinsic threshold, the magnitude map returns zero. -/
theorem twoPointMagnitudeHardSoft_eq_zero_of_abs_le
    (L H q a z s : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q)
    (ha : 0 < a) (hw : 0 ≤ twoPointWeight L H q s)
    (hle : |z| ≤ twoPointAbsThreshold L H q a s) :
    twoPointMagnitudeHardSoft L H q a z s = 0 := by
  have hg := twoPointActivationCost_nonneg L H q s hL hH hq
  have h :=
    intrinsicHardSoft_eq_zero_of_abs_le a (twoPointWeight L H q s)
      (twoPointActivationCost L H q s) z ha hw hg
      (by simpa [twoPointAbsThreshold] using hle)
  simp [twoPointMagnitudeHardSoft, h]

/-- Strict objective improvement over zero after a positive intrinsic update. -/
theorem intrinsicObj_soft_lt_zero_of_pos_update
    (a w g Z : ℝ) (_ha : 0 < a) (_hw : 0 ≤ w) (_hg : 0 ≤ g)
    (hpos : intrinsicHardSoft a w g Z ≠ 0) :
    intrinsicObj a w g Z (intrinsicHardSoft a w g Z) <
      intrinsicObj a w g Z 0 := by
  set u := softCandidate a w Z
  by_cases hu0 : u = 0
  · have : intrinsicHardSoft a w g Z = 0 :=
      intrinsicHardSoft_of_soft_zero a w g Z hu0
    exact (hpos this).elim
  · by_cases hbeats : intrinsicObj a w g Z u < intrinsicObj a w g Z 0
    · have hhs : intrinsicHardSoft a w g Z = u :=
        intrinsicHardSoft_of_soft_beats a w g Z hbeats
      simpa [hhs] using hbeats
    · have : intrinsicHardSoft a w g Z = 0 := by
        dsimp [intrinsicHardSoft]
        rw [ite_eq_right_iff]
        exact fun h => (hbeats h).elim
      exact (hpos this).elim

/-- If the intrinsic update is nonzero, it equals the soft candidate and strictly
beats zero. The frozen map at the same pilot is a function of `Z` only, so a
literal replay cannot change the support decision. -/
theorem intrinsicHardSoft_pos_beats_zero
    (a w g Z : ℝ) (ha : 0 < a) (hw : 0 ≤ w) (hg : 0 ≤ g)
    (hpos : intrinsicHardSoft a w g Z ≠ 0) :
    intrinsicHardSoft a w g Z = softCandidate a w Z ∧
      intrinsicObj a w g Z (intrinsicHardSoft a w g Z) <
        intrinsicObj a w g Z 0 := by
  refine ⟨?_, intrinsicObj_soft_lt_zero_of_pos_update a w g Z ha hw hg hpos⟩
  set u := softCandidate a w Z
  by_cases hu0 : u = 0
  · exact (hpos (intrinsicHardSoft_of_soft_zero a w g Z hu0)).elim
  · by_cases hbeats : intrinsicObj a w g Z u < intrinsicObj a w g Z 0
    · exact intrinsicHardSoft_of_soft_beats a w g Z hbeats
    · refine (hpos ?_).elim
      dsimp [intrinsicHardSoft]
      rw [ite_eq_right_iff]
      exact fun h => (hbeats h).elim

/-- Positive intrinsic update ⇒ soft magnitude equals `|Z| - w/a`. -/
theorem twoPointMagnitudeHardSoft_eq_sub_of_abs_gt
    (L H q a z s : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q)
    (ha : 0 < a) (hw : 0 ≤ twoPointWeight L H q s)
    (hgt : twoPointAbsThreshold L H q a s < |z|) :
    twoPointMagnitudeHardSoft L H q a z s =
      |z| - twoPointWeight L H q s / a := by
  have hg := twoPointActivationCost_nonneg L H q s hL hH hq
  have hsoft :=
    intrinsicHardSoft_eq_soft_of_abs_gt a (twoPointWeight L H q s)
      (twoPointActivationCost L H q s) z ha hw hg
      (by simpa [twoPointAbsThreshold] using hgt)
  have habs :=
    (softCandidate_abs_eq a (twoPointWeight L H q s) z ha hw hsoft.1).2
  simp [twoPointMagnitudeHardSoft, hsoft.2, habs]

/-- Interface to `magnitudeStep` on the active branch with frozen weight at `s`.
Note the step uses the fixed weight value `w(s)`, not a varying contact. -/
theorem twoPointMagnitudeHardSoft_eq_magnitudeStep_const
    (L H q a z s : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q)
    (ha : 0 < a) (hw : 0 ≤ twoPointWeight L H q s) (hz : 0 ≤ z)
    (hgt : twoPointAbsThreshold L H q a s < z) :
    twoPointMagnitudeHardSoft L H q a z s =
      magnitudeStep (fun _ => twoPointWeight L H q s) a z s := by
  have habs : |z| = z := abs_of_nonneg hz
  have hgt' : twoPointAbsThreshold L H q a s < |z| := by simpa [habs] using hgt
  have hsub :=
    twoPointMagnitudeHardSoft_eq_sub_of_abs_gt L H q a z s hL hH hq ha hw hgt'
  have hpos : 0 ≤ z - twoPointWeight L H q s / a := by
    have : twoPointWeight L H q s / a ≤ twoPointAbsThreshold L H q a s := by
      simp only [twoPointAbsThreshold, intrinsicAbsThreshold]
      linarith [sqrt_nonneg (2 * twoPointActivationCost L H q s / a)]
    linarith
  -- LHS = z - w/a; RHS = max(0, z - w/a)
  simp only [magnitudeStep, hsub, habs, max_eq_right hpos]

/-- Threshold rewritten via `g = ρ - t w`. -/
theorem twoPointAbsThreshold_eq_penalty_form
    (L H q a t : ℝ) (_hL : 0 < L) (_hH : 0 < H) (_hq : 0 < q) :
    twoPointAbsThreshold L H q a t =
      twoPointWeight L H q t / a +
        sqrt (2 * (twoPointPenalty L H q t - t * twoPointWeight L H q t) / a) := by
  simp [twoPointAbsThreshold, intrinsicAbsThreshold, twoPointActivationCost]

end LeanWikiLib.Optimization.RefinedMajorantThreshold
