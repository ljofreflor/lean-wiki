/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.ConcaveEnvelope
import LeanWikiLib.Shrinkage.LogPenalty
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-!
# Log-penalty concave envelope (Polson–Scott Example / GDP)

For `φ(t) = γ log(a + t)` with `γ > 0`, `a > 0`, the first-order condition
`λ = φ'(t) = γ/(a+t)` inverts to `t = γ/λ - a` on `λ ∈ (0, γ/a]`, and the
concave conjugate evaluates to
```
φ⋆(λ) = γ - γ log(γ/λ) - a λ    (for 0 < λ ≤ γ/a).
```
Rearrangement yields the envelope identity
```
φ(t) = λ t - φ⋆(λ)    at    λ = γ/(a+t).
```
This is the scalar duality used by Polson–Scott Thm. 2 in the double-Pareto / GDP case.
-/

namespace LeanWikiLib.Shrinkage

open Real

/-- Candidate dual rate attached to the log-penalty: `λ(t) = γ/(a+t)`. -/
noncomputable def logPenaltyDualRate (γ a t : ℝ) : ℝ :=
  γ / (a + t)

lemma logPenaltyDualRate_pos (γ a t : ℝ) (hγ : 0 < γ) (ha : 0 < a) (ht : 0 ≤ t) :
    0 < logPenaltyDualRate γ a t :=
  div_pos hγ (by nlinarith)

/-- Explicit concave conjugate of the log-penalty along the dual curve. -/
noncomputable def logPenaltyConjugateOnCurve (γ a lam : ℝ) : ℝ :=
  γ - γ * log (γ / lam) - a * lam

/-- Envelope identity on the dual curve: `φ(t) = λ(t)·t - φ⋆(λ(t))`. -/
theorem logPenalty_envelope_on_dual_curve
    (γ a t : ℝ) (hγ : 0 < γ) (ha : 0 < a) (ht : 0 ≤ t) :
    let lam := logPenaltyDualRate γ a t
    logPenalty γ a t = lam * t - logPenaltyConjugateOnCurve γ a lam := by
  intro lam
  have hden : a + t ≠ 0 := by nlinarith
  have hlam : lam = γ / (a + t) := rfl
  have hlam_pos : 0 < lam := logPenaltyDualRate_pos γ a t hγ ha ht
  -- Expand both sides.
  simp only [logPenalty, logPenaltyConjugateOnCurve, logPenaltyDualRate, hlam]
  -- Goal: γ log(a+t) = (γ/(a+t)) t - (γ - γ log(γ / (γ/(a+t))) - a (γ/(a+t)))
  have hquot : γ / (γ / (a + t)) = a + t := by field_simp [hγ.ne', hden]
  calc
    γ * log (a + t)
        = γ * log (a + t) := rfl
    _ = (γ / (a + t)) * t -
          (γ - γ * log (a + t) - a * (γ / (a + t))) := by
            field_simp [hden]
            ring
    _ = (γ / (a + t)) * t -
          (γ - γ * log (γ / (γ / (a + t))) - a * (γ / (a + t))) := by
            rw [hquot]

/-- Consistency: the dual rate equals the log-penalty weight / derivative. -/
theorem logPenaltyDualRate_eq_weight (γ a t : ℝ) :
    logPenaltyDualRate γ a t = logPenaltyWeight γ a t := by
  simp [logPenaltyDualRate, logPenaltyWeight, div_eq_mul_inv]

/-- On the dual curve, `t` attains the dual objective value `φ⋆_curve(λ)`. -/
theorem logPenalty_attains_conjugate_on_curve
    (γ a t : ℝ) (hγ : 0 < γ) (ha : 0 < a) (ht : 0 ≤ t) :
    logPenaltyDualRate γ a t * t - logPenalty γ a t =
      logPenaltyConjugateOnCurve γ a (logPenaltyDualRate γ a t) := by
  linarith [logPenalty_envelope_on_dual_curve γ a t hγ ha ht]

end LeanWikiLib.Shrinkage
