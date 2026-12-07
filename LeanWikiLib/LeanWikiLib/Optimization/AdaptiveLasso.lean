/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.SoftThreshold
import Mathlib.Tactic

/-!
# Adaptive / weighted ℓ₁ proximal map (Zou 2006 template)

Project-neutral fragment of Zou’s adaptive LASSO and Armagan–Dunson–Lee GDP(OS):
coordinate soft-thresholding with positive weights. Full oracle asymptotics remain
outside the shared library; this file records the scalar proximal identity used by
one-step weighted LASSO schemes.
-/

namespace LeanWikiLib.Optimization

/-- Weighted soft-threshold: proximal map of `λ w |·|` for weight `w ≥ 0`. -/
noncomputable def weightedSoftThreshold (lam w y : ℝ) : ℝ :=
  softThreshold (lam * w) y

lemma weightedSoftThreshold_eq (lam w y : ℝ) :
    weightedSoftThreshold lam w y = softThreshold (lam * w) y :=
  rfl

/-- GDP(OS)-style ridge-floored adaptive weight `1 / (|β| + η)`. -/
noncomputable def ridgeFlooredWeight (η β : ℝ) : ℝ :=
  1 / (|β| + η)

lemma ridgeFlooredWeight_pos (η β : ℝ) (hη : 0 < η) :
    0 < ridgeFlooredWeight η β :=
  div_pos one_pos (add_pos_of_nonneg_of_pos (abs_nonneg _) hη)

/-- Abstract selection-oracle predicate: recovered support matches the true support. -/
def OracleSelection {ι : Type*} (β βhat : ι → ℝ) : Prop :=
  {j : ι | βhat j ≠ 0} = {j : ι | β j ≠ 0}

/-- Adaptive LASSO / GDP(OS) weight form matches Zou’s pilot-powered weights when
`γ = 1` and the pilot is ridge-floored rather than truncated at zero. -/
lemma ridgeFlooredWeight_eq_inv_add (η β : ℝ) :
    ridgeFlooredWeight η β = (|β| + η)⁻¹ := by
  simp [ridgeFlooredWeight, one_div]

/-- Weighted soft-threshold minimizes `½(y-x)² + (λ w)|x|` for `λ ≥ 0`, `w ≥ 0`. -/
theorem weightedSoftThreshold_is_minimizer (lam w y : ℝ) (hlam : 0 ≤ lam)
    (hw : 0 ≤ w) (x : ℝ) :
    softThresholdObj (lam * w) y (weightedSoftThreshold lam w y) ≤
      softThresholdObj (lam * w) y x := by
  simpa [weightedSoftThreshold] using
    softThreshold_is_minimizer (lam * w) y (mul_nonneg hlam hw) x

/-- GDP(OS) one-step coordinate map with ridge-floored adaptive weight. -/
noncomputable def gdpOsCoordinate (lam η β0 y : ℝ) : ℝ :=
  weightedSoftThreshold lam (ridgeFlooredWeight η β0) y

theorem gdpOsCoordinate_is_minimizer (lam η β0 y : ℝ) (hlam : 0 ≤ lam)
    (hη : 0 < η) (x : ℝ) :
    softThresholdObj (lam * ridgeFlooredWeight η β0) y (gdpOsCoordinate lam η β0 y) ≤
      softThresholdObj (lam * ridgeFlooredWeight η β0) y x :=
  weightedSoftThreshold_is_minimizer lam (ridgeFlooredWeight η β0) y hlam
    (ridgeFlooredWeight_pos η β0 hη).le x

end LeanWikiLib.Optimization
