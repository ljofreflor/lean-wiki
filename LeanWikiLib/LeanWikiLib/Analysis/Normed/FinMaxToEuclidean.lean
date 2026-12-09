/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-!
# Euclidean norm controlled by coordinate max on `Fin s`

For a fixed finite dimension `s` and `v : Fin s → ℝ`,

```
‖v‖₂ ≤ √s · max_j |v j|.
```

This is the deterministic bridge from uniform coordinate `o_p(1)` bounds to an
`ℓ²` `o_p(1)` bound on a support of fixed cardinality.
-/

namespace LeanWikiLib.Analysis.Normed.FinMaxToEuclidean

open Real Finset

/-- Euclidean (`ℓ²`) norm of a finite real vector. -/
noncomputable def euclideanNorm {s : ℕ} (v : Fin s → ℝ) : ℝ :=
  Real.sqrt (∑ j : Fin s, (v j) ^ 2)

theorem euclideanNorm_nonneg {s : ℕ} (v : Fin s → ℝ) :
    0 ≤ euclideanNorm v :=
  sqrt_nonneg _

theorem euclideanNorm_sq {s : ℕ} (v : Fin s → ℝ) :
    (euclideanNorm v) ^ 2 = ∑ j : Fin s, (v j) ^ 2 :=
  sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)

/-- If every coordinate is ≤ ε in absolute value, then
`‖v‖₂ ≤ √s · ε`. -/
theorem euclideanNorm_le_of_forall_abs_le {s : ℕ} {v : Fin s → ℝ} {ε : ℝ}
    (hε : 0 ≤ ε) (h : ∀ j, |v j| ≤ ε) :
    euclideanNorm v ≤ Real.sqrt (s : ℝ) * ε := by
  have hterm : ∀ j, (v j) ^ 2 ≤ ε ^ 2 := by
    intro j
    calc
      (v j) ^ 2 = |v j| ^ 2 := (sq_abs (v j)).symm
      _ ≤ ε ^ 2 := pow_le_pow_left₀ (abs_nonneg _) (h j) 2
  have hsum : ∑ j : Fin s, (v j) ^ 2 ≤ (s : ℝ) * ε ^ 2 := by
    calc
      ∑ j : Fin s, (v j) ^ 2 ≤ ∑ _j : Fin s, ε ^ 2 :=
        sum_le_sum fun j _ => hterm j
      _ = (s : ℝ) * ε ^ 2 := by simp [nsmul_eq_mul]
  have hs0 : 0 ≤ (s : ℝ) := Nat.cast_nonneg _
  -- √(∑ v²) ≤ √(s ε²) = √s · ε
  have : euclideanNorm v ≤ Real.sqrt ((s : ℝ) * ε ^ 2) := by
    simp only [euclideanNorm]
    exact sqrt_le_sqrt hsum
  calc
    euclideanNorm v ≤ Real.sqrt ((s : ℝ) * ε ^ 2) := this
    _ = Real.sqrt (s : ℝ) * Real.sqrt (ε ^ 2) := by
          rw [sqrt_mul hs0]
    _ = Real.sqrt (s : ℝ) * ε := by
          rw [sqrt_sq hε]

end LeanWikiLib.Analysis.Normed.FinMaxToEuclidean
