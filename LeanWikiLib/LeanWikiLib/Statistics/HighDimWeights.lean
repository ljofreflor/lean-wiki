/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Statistics.OraclePenaltyConditions
import Mathlib.Tactic

/-!
# High-dimensional oracle weight conditions

Fixed-`p` rates use `√n`. With diverging `pₙ`, inactive pilots under Gaussian
orthogonal design have magnitude of order `√(log pₙ / n)`, not `n⁻¹ᐟ²`.

## Uniform pilot rate

A general inactive neighborhood radius `ρₙ` (e.g. `c √(log pₙ / n)`) replaces
the fixed-`p` window `M/√n`.

Candidate sufficient inactive condition for a **deterministic** weight function:

```
wₙ(c √(log pₙ / n)) / √(n log pₙ) → ∞    ∀ c > 0.
```

Random weights from estimated hyperparameters require a separate stochastic
formulation.
-/

namespace LeanWikiLib.Statistics

open Filter Real

/-- Gaussian-orthogonal inactive pilot scale: `√(log p / n)`. -/
noncomputable def gaussianOrthPilotScale (n p : ℕ) : ℝ :=
  (Real.log ((max p 2 : ℕ) : ℝ) / (n : ℝ)).sqrt

/-- General uniform inactive pilot radius sequence `ρₙ`. -/
abbrev PilotRadiusSeq := ℕ → ℝ

/-- Inactive HD weight condition at a general pilot radius `ρₙ`:
`inf_{0≤t≤ρₙ} wₙ(t) / √(n log pₙ) → ∞`. -/
def WeightOracleSparseAtRadius (W : EmWeightSeq) (p : ℕ → ℕ)
    (ρ : PilotRadiusSeq) : Prop :=
  Tendsto (fun n : ℕ =>
    sInf ((fun t : ℝ => W.w n t) '' Set.Icc 0 (ρ n)) /
      ((n : ℝ).sqrt * (Real.log ((max (p n) 2 : ℕ) : ℝ)).sqrt))
    atTop atTop

/-- Candidate Gaussian-orthogonal inactive condition: for every `c > 0`,
weights evaluated on `[0, c √(log p/n)]` outpace `√(n log p)`. -/
def WeightOracleSparseGaussianOrth (W : EmWeightSeq) (p : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, 0 < c →
    WeightOracleSparseAtRadius W p
      (fun n => c * gaussianOrthPilotScale n (p n))

/-- Legacy fixed-`p` style HD condition (neighborhood `M/√n`). Prefer
`WeightOracleSparseGaussianOrth` under diverging `p`. -/
def WeightOracleSparseHD (W : EmWeightSeq) (p : ℕ → ℕ) : Prop :=
  ∀ M : ℝ, 0 < M →
    WeightOracleSparseAtRadius W p (fun n => M / (n : ℝ).sqrt)

/-- Combined high-dimensional weight oracle package (Gaussian-orthogonal). -/
def WeightOracleConditionHD (W : EmWeightSeq) (p : ℕ → ℕ) : Prop :=
  WeightOracleUnbiased W ∧ WeightOracleSparseGaussianOrth W p

/-- Pointwise evaluation form used in impossibility arguments:
`w(c √(log p/n)) / √(n log p) → ∞` for each `c > 0` (deterministic `w`). -/
def WeightAtGaussianOrthScaleDiverges (w : ℕ → ℝ → ℝ) (p : ℕ → ℕ) : Prop :=
  ∀ c : ℝ, 0 < c →
    Tendsto (fun n : ℕ =>
      w n (c * gaussianOrthPilotScale n (p n)) /
        ((n : ℝ).sqrt * (Real.log ((max (p n) 2 : ℕ) : ℝ)).sqrt))
      atTop atTop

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

/-- Identity: `√(log p / n) = √(log p) / √n` for `n > 0`. -/
theorem gaussianOrthPilotScale_eq (n p : ℕ) (hn : 0 < n) :
    gaussianOrthPilotScale n p =
      (Real.log ((max p 2 : ℕ) : ℝ)).sqrt / (n : ℝ).sqrt := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  simp only [gaussianOrthPilotScale]
  exact Real.sqrt_div (Real.log_nonneg <| by
      exact_mod_cast (le_trans (by decide : (1 : ℕ) ≤ 2) (le_max_right p 2))) n

/-- Rewriting identity for comparing fixed-`p` and HD inactive rates. -/
theorem weight_div_sqrt_eq_log_mul_hd
    (a : ℝ) (n p : ℕ) :
    a / (n : ℝ).sqrt =
      (Real.log ((max p 2 : ℕ) : ℝ)).sqrt *
        (a / ((n : ℝ).sqrt * (Real.log ((max p 2 : ℕ) : ℝ)).sqrt)) := by
  have hsq := (log_max_two_sqrt_pos p).ne'
  field_simp [hsq]

end LeanWikiLib.Statistics
