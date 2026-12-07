/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Double-Pareto / log penalty

From Polson–Scott (2015), Example (double-Pareto), and Armagan–Dunson–Lee GDP:
`φ(t) = γ log(a + t)` has derivative `γ/(a+t)`, the EM / one-step weight.

`def:log-penalty`
-/

namespace LeanWikiLib.Shrinkage

/-- Log / double-Pareto penalty `φ(t;γ,a) = γ log(a + t)`. -/
noncomputable def logPenalty (γ a t : ℝ) : ℝ :=
  γ * Real.log (a + t)

/-- Closed-form weight / derivative factor `γ/(a+t)`. -/
noncomputable def logPenaltyWeight (γ a t : ℝ) : ℝ :=
  γ * (a + t)⁻¹

lemma logPenaltyWeight_eq_div (γ a t : ℝ) :
    logPenaltyWeight γ a t = γ / (a + t) := by
  simp [logPenaltyWeight, div_eq_mul_inv]

lemma log_add_hasDerivAt (a t : ℝ) (hden : a + t ≠ 0) :
    HasDerivAt (fun u : ℝ => Real.log (a + u)) (a + t)⁻¹ t := by
  have hinner : HasDerivAt (fun u : ℝ => a + u) (1 : ℝ) t :=
    (hasDerivAt_id t).const_add a
  simpa using hinner.log hden

/-- Derivative of the log-penalty equals the closed-form weight. -/
theorem logPenalty_hasDerivAt (γ a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    HasDerivAt (fun u : ℝ => logPenalty γ a u) (logPenaltyWeight γ a t) t := by
  have hden : a + t ≠ 0 := by nlinarith
  have hlog := log_add_hasDerivAt a t hden
  simpa [logPenalty, logPenaltyWeight] using hlog.const_mul γ

theorem logPenalty_deriv (γ a t : ℝ) (ha : 0 < a) (ht : 0 ≤ t) :
    deriv (fun u : ℝ => logPenalty γ a u) t = logPenaltyWeight γ a t :=
  (logPenalty_hasDerivAt γ a t ha ht).deriv

/-- Armagan–Dunson–Lee GDP EM weight form. -/
theorem gdpStyleWeight_hasDerivAt
    (α η σ t : ℝ) (hη : 0 < η) (hσ : 0 < σ) (ht : 0 ≤ t) :
    HasDerivAt (fun u : ℝ => logPenalty (α + 1) (σ * η) u)
      (logPenaltyWeight (α + 1) (σ * η) t) t :=
  logPenalty_hasDerivAt (α + 1) (σ * η) t (mul_pos hσ hη) ht

end LeanWikiLib.Shrinkage
