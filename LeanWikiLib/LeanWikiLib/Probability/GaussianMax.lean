/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Gaussian maximum inactive-pilot identities

Probabilistic claim (pending): under orthogonal unit-noise Gaussian design,
`n Tₙ² / (2 log pₙ) →ₚ 1` for `Tₙ = max_{j∉S} |β̃ₙⱼ|`.

Verified: algebraic EV identities used by the impossibility exponent.
-/

namespace LeanWikiLib.Probability.GaussianMax

open Filter Real

/-- Extreme-value marker: `n T² / (2 log p) → 1`. -/
def ExtremeValueMarker (n : ℕ → ℕ) (p : ℕ → ℕ) (T : ℕ → ℝ) : Prop :=
  Tendsto (fun k : ℕ =>
    (n k : ℝ) * (T k) ^ 2 / (2 * Real.log ((max (p k) 2 : ℕ) : ℝ)))
    atTop (nhds 1)

/-- Deterministic sandwich: `(log p)/n ≤ T² ≤ 3 (log p)/n`. -/
structure ExtremeValueBounds (n p : ℕ) (T : ℝ) where
  Tpos : 0 < T
  lower : Real.log ((max p 2 : ℕ) : ℝ) / (n : ℝ) ≤ T ^ 2
  upper : T ^ 2 ≤ 3 * Real.log ((max p 2 : ℕ) : ℝ) / (n : ℝ)

/-- If `n T² = 2 log p` and `p > 1`, then `p · (n T) · e^{−n T²} = n T / p`. -/
theorem p_nT_exp_of_exactEV
    (n p T : ℝ) (hp : 1 < p) (hEV : n * T ^ 2 = 2 * Real.log p) :
    p * (n * T) * exp (-n * T ^ 2) = n * T / p := by
  have hp0 : 0 < p := lt_trans Real.zero_lt_one hp
  have hpow : p ^ 2 ≠ 0 := pow_ne_zero 2 hp0.ne'
  have hexp : exp (-(2 * Real.log p)) = 1 / p ^ 2 := by
    have hlog : Real.log (1 / p ^ 2) = -(2 * Real.log p) := by
      rw [Real.log_div (by norm_num : (1 : ℝ) ≠ 0) hpow, Real.log_one, Real.log_pow]
      ring
    rw [← hlog, exp_log (by positivity)]
  have hneg : -n * T ^ 2 = -(n * T ^ 2) := by ring
  calc
    p * (n * T) * exp (-n * T ^ 2)
        = p * (n * T) * exp (-(n * T ^ 2)) := by rw [hneg]
    _ = p * (n * T) * exp (-(2 * Real.log p)) := by rw [hEV]
    _ = p * (n * T) * (1 / p ^ 2) := by rw [hexp]
    _ = n * T / p := by field_simp [hp0.ne']

theorem p_mul_nT_exp_of_exactEV
    (n p T : ℝ) (hp : 1 < p) (hEV : n * T ^ 2 = 2 * Real.log p) :
    p * n * T * exp (-n * T ^ 2) = n * T / p := by
  convert p_nT_exp_of_exactEV n p T hp hEV using 1
  ring

/-- From exact EV: `(n T)² = 2 n log p`. -/
theorem nT_sq_of_exactEV
    (n p T : ℝ) (hEV : n * T ^ 2 = 2 * Real.log p) :
    (n * T) ^ 2 = n * (2 * Real.log p) := by
  calc
    (n * T) ^ 2 = n ^ 2 * T ^ 2 := by ring
    _ = n * (n * T ^ 2) := by ring
    _ = n * (2 * Real.log p) := by rw [hEV]

/-- Lower EV bound ⇒ `log p ≤ n T²`. -/
theorem log_le_n_mul_Tsq_of_bounds
    (n p : ℕ) (T : ℝ) (hn : 0 < n) (h : ExtremeValueBounds n p T) :
    Real.log ((max p 2 : ℕ) : ℝ) ≤ (n : ℝ) * T ^ 2 := by
  have := (div_le_iff₀ (Nat.cast_pos.mpr hn)).mp h.lower
  simpa [mul_comm] using this

end LeanWikiLib.Probability.GaussianMax
