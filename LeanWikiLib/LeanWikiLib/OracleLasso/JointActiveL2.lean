/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Analysis.Normed.FinMaxToEuclidean
import Mathlib.Tactic

/-!
# Joint active `ℓ²` bridge from uniform coordinate bounds

If a fixed-cardinality active vector satisfies a uniform coordinate abs bound
`≤ ε/√s`, then the Euclidean norm is `≤ ε`, by
`‖v‖₂ ≤ √s · max_j |v_j|` (`FinMaxToEuclidean`).

This is the deterministic packaging step toward joint `N_s(0,I_s)`
calibrated-prior normality. Apply it pathwise on the event
`∀ j ∈ S, √n |β̂_j − Z_j| ≤ ε/√s` already controlled by
`tendsto_prob_active_emIter_sqrt_sub_pilot_zero_of_betaMin_floor`.
-/

namespace OracleLasso.JointActiveL2

open LeanWikiLib.Analysis.Normed.FinMaxToEuclidean

/-- Deterministic lift: coordinate max ≤ ε/√s ⇒ Euclidean ≤ ε (for `s > 0`). -/
theorem euclideanNorm_le_of_max_le_div_sqrt
    {s : ℕ} (hs : 0 < s) {v : Fin s → ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    (h : ∀ j, |v j| ≤ ε / Real.sqrt (s : ℝ)) :
    euclideanNorm v ≤ ε := by
  have hs0 : 0 < Real.sqrt (s : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
  have := euclideanNorm_le_of_forall_abs_le (div_nonneg hε hs0.le) h
  calc
    euclideanNorm v ≤ Real.sqrt (s : ℝ) * (ε / Real.sqrt (s : ℝ)) := this
    _ = ε := by field_simp [hs0.ne']

/-- Scaled form: if `√n |v_j| ≤ δ` for all active coordinates, then
`√n ‖v‖₂ ≤ √s · δ`. -/
theorem sqrt_n_euclidean_le_of_forall_sqrt_n_abs_le
    {s : ℕ} (hs : 0 < s) (n : ℝ) (hn : 0 < n)
    {v : Fin s → ℝ} {δ : ℝ} (hδ : 0 ≤ δ)
    (h : ∀ j, Real.sqrt n * |v j| ≤ δ) :
    Real.sqrt n * euclideanNorm v ≤ Real.sqrt (s : ℝ) * δ := by
  have hs0 : 0 < Real.sqrt (s : ℝ) :=
    Real.sqrt_pos.mpr (Nat.cast_pos.mpr hs)
  have hn0 : 0 < Real.sqrt n := Real.sqrt_pos.mpr hn
  have hcoord : ∀ j, |v j| ≤ δ / Real.sqrt n := by
    intro j
    have := h j
    exact (le_div_iff₀ hn0).mpr (by linarith)
  have hε : 0 ≤ δ / Real.sqrt n := div_nonneg hδ hn0.le
  have := euclideanNorm_le_of_forall_abs_le hε hcoord
  have hmul := mul_le_mul_of_nonneg_left this hn0.le
  calc
    Real.sqrt n * euclideanNorm v ≤ Real.sqrt n * (Real.sqrt (s : ℝ) * (δ / Real.sqrt n)) :=
      hmul
    _ = Real.sqrt (s : ℝ) * δ := by field_simp [hn0.ne']

end OracleLasso.JointActiveL2
