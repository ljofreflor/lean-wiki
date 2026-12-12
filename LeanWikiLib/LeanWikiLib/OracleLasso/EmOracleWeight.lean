/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Shrinkage.EmWeight
import LeanWikiLib.Shrinkage.InversePrior
import LeanWikiLib.Statistics.OraclePenaltyConditions
import Mathlib.Tactic

/-!
# Project EM oracle weights (total-likelihood form)

Candidate one-step / EM weight from a Laplace-rate mixer `π_θ`:
```
w(t;θ) = (∫ λ² e^{-t λ} dπ_θ) / (∫ λ e^{-t λ} dπ_θ).
```

Johnson normalized penalty: `q_n = w_n / n` (see LeanWiki `OraclePenaltyConditions`).

Gamma-on-`λ` is an optional closed-form benchmark only — not the research target.
Griffin NEG (Gamma-on-`λ²`) is a distinct hierarchy and is not used here.
-/

namespace OracleLasso

open LeanWikiLib.Shrinkage
open LeanWikiLib.Shrinkage.InversePrior
open LeanWikiLib.Statistics
open Filter

/-- Project EM weight for a Gamma-on-`λ` mixer (benchmark only). -/
noncomputable abbrev gammaOracleWeight (α η t : ℝ) : ℝ :=
  gammaEmWeight α η t

theorem gammaOracleWeight_eq
    (α η t : ℝ) (hα : 0 < α) (hη : 0 < η) (ht : 0 ≤ t) :
    gammaOracleWeight α η t = (α + 1) / (η + t) :=
  gammaEmWeight_eq α η t hα hη ht

theorem gammaOracleWeight_eq_logPenalty
    (α η t : ℝ) (hα : 0 < α) (hη : 0 < η) (ht : 0 ≤ t) :
    gammaOracleWeight α η t = logPenaltyWeight (α + 1) η t :=
  gammaEmWeight_eq_logPenaltyWeight α η t hα hη ht

theorem gammaOracleWeight_lt_of_large
    (α η t ε : ℝ) (hα : 0 < α) (hη : 0 < η) (hε : 0 < ε)
    (ht : (α + 1) / ε - η < t) (ht0 : 0 ≤ t) :
    gammaOracleWeight α η t < ε :=
  gammaEmWeight_lt_of_large α η t ε hα hη hε ht ht0

/-- Normalized Johnson penalty from a Gamma total-likelihood weight sequence
`w_n(t)=(α_n+1)/(η_n+t)`, i.e. `q_n = w_n/n`. -/
noncomputable def gammaEmWeightSeq
    (α η : ℕ → ℝ) (hα1 : ∀ n, 0 ≤ α n + 1) (hη : ∀ n, 0 < η n) :
    EmWeightSeq where
  w := fun n t => (α n + 1) / (η n + t)
  nonneg := fun n t ht =>
    div_nonneg (hα1 n) (add_nonneg (hη n).le ht)

noncomputable def gammaJohnsonQ
    (α η : ℕ → ℝ) (hα1 : ∀ n, 0 ≤ α n + 1) (hη : ∀ n, 0 < η n) :
    PenaltyDerivSeq :=
  normalizedPenaltyOfWeight (gammaEmWeightSeq α η hα1 hη)
    (fun n t => -((α n + 1) / n) / (η n + t) ^ 2)

/-- Corrected C.2(b) criterion for the *normalized* Gamma penalty
`q_n = w_n/n`: need `√n · (w_n/(n · denom)) = w_n/(√n · denom) → ∞`, i.e.
`(α_n+1) / (√n (η_n + M/√n)) → ∞`. -/
theorem gammaJohnson_oracleSparse_of_rates
    (α η : ℕ → ℝ) (hα1 : ∀ n, 0 ≤ α n + 1) (hη : ∀ n, 0 < η n)
    (hdiv : ∀ M : ℝ, 0 < M →
      Tendsto (fun n : ℕ =>
        (n : ℝ).sqrt *
          (((α n + 1) / (n : ℝ)) / (η n + M / (n : ℝ).sqrt))) atTop atTop)
    (M : ℝ) (hM : 0 < M) :
    Tendsto (fun n : ℕ =>
      (n : ℝ).sqrt * sInf ((fun t : ℝ =>
        (logPenaltyDerivSeq_of_pos (fun n => (α n + 1) / n) η
          (fun n => div_nonneg (hα1 n) (Nat.cast_nonneg n)) hη).q n t) ''
            Set.Icc 0 (M / (n : ℝ).sqrt)))
      atTop atTop :=
  logPenalty_oracleSparse_of_lower
    (fun n => (α n + 1) / n) η
    (fun n => div_nonneg (hα1 n) (Nat.cast_nonneg n)) hη hdiv M hM

/-- Active weight rate ⇒ Johnson `OracleUnbiased` for `q = w/n`. -/
theorem gamma_weight_implies_johnson_unbiased
    (α η : ℕ → ℝ) (hα1 : ∀ n, 0 ≤ α n + 1) (hη : ∀ n, 0 < η n)
    (hw : WeightOracleUnbiased (gammaEmWeightSeq α η hα1 hη)) :
    OracleUnbiased (gammaJohnsonQ α η hα1 hη) :=
  johnson_active_of_weight _ _ hw

end OracleLasso
