/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Statistics.OraclePenaltyConditions
import Mathlib.Tactic

/-!
# High-dimensional oracle weight conditions

Fixed-`p` rates use `√n`. With diverging `pₙ`, inactive weights typically need
`√(n log pₙ)` from uniform score concentration (Zhao–Yu / Huang–Ma–Zhang /
Fan–Lv).

Candidate sufficient rates for total-likelihood weights `w_{n,j}`:

* Active: `w / √n →ₚ 0` on `S`
* Inactive: `w / √(n log pₙ) →ₚ ∞` off `S`

Not universally necessary. Distinct from oracle inequalities.
-/

namespace LeanWikiLib.Statistics

open Filter Real

/-- Inactive HD rate with uniform `√(log p)` factor. -/
def WeightOracleSparseHD (W : EmWeightSeq) (p : ℕ → ℕ) : Prop :=
  ∀ M : ℝ, 0 < M →
    Tendsto (fun n : ℕ =>
      sInf ((fun t : ℝ => W.w n t) '' Set.Icc 0 (M / (n : ℝ).sqrt)) /
        ((n : ℝ).sqrt * (Real.log ((max (p n) 2 : ℕ) : ℝ)).sqrt))
      atTop atTop

/-- Combined high-dimensional weight oracle package. -/
def WeightOracleConditionHD (W : EmWeightSeq) (p : ℕ → ℕ) : Prop :=
  WeightOracleUnbiased W ∧ WeightOracleSparseHD W p

/-- `√(n log p) = √n · √(log p)`. -/
theorem sqrt_mul_log_eq (n p : ℕ) :
    ((n : ℝ) * Real.log ((max p 2 : ℕ) : ℝ)).sqrt =
      (n : ℝ).sqrt * (Real.log ((max p 2 : ℕ) : ℝ)).sqrt := by
  exact Real.sqrt_mul (Nat.cast_nonneg n) (Real.log ((max p 2 : ℕ) : ℝ))

/-- Uniform lower bound on the HD log factor. -/
theorem log_max_two_sqrt_pos (p : ℕ) :
    0 < (Real.log ((max p 2 : ℕ) : ℝ)).sqrt := by
  have hlt : (1 : ℝ) < ((max p 2 : ℕ) : ℝ) := by
    exact_mod_cast (lt_of_lt_of_le (by decide : (1 : ℕ) < 2) (le_max_right p 2))
  exact Real.sqrt_pos.mpr (Real.log_pos hlt)

/-- Rewriting identity for comparing fixed-`p` and HD inactive rates. -/
theorem weight_div_sqrt_eq_log_mul_hd
    (a : ℝ) (n p : ℕ) :
    a / (n : ℝ).sqrt =
      (Real.log ((max p 2 : ℕ) : ℝ)).sqrt *
        (a / ((n : ℝ).sqrt * (Real.log ((max p 2 : ℕ) : ℝ)).sqrt)) := by
  have hsq := (log_max_two_sqrt_pos p).ne'
  field_simp [hsq]

end LeanWikiLib.Statistics
