/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.BregmanDeletion
import Mathlib.Tactic

/-!
# Sparsity budgets for monotone deletion

Improvement budget `G = q(β_old) − q(u)` and deletion cost certificates for
generalized EM updates that hard-threshold an exact M-step candidate.
-/

namespace LeanWikiLib.Optimization.SparsityBudget

open LeanWikiLib.Optimization.BregmanDeletion

/-- Improvement available relative to an exact M-step minimizer `u`. -/
noncomputable def improvementBudget {ι : Type*} [Fintype ι]
    (q : (ι → ℝ) → ℝ) (βold u : ι → ℝ) : ℝ :=
  q βold - q u

/-- Orthogonal deletion cost of zeroing coordinates selected by `J`. -/
noncomputable def orthogonalDeletionCost {ι : Type*} [Fintype ι]
    (n : ℝ) (u : ι → ℝ) (J : ι → Prop) [DecidablePred J] : ℝ :=
  (n / 2) * ∑ j, (if J j then (u j) ^ 2 else 0)

/-- Monotone acceptance: deletion cost must not exceed the improvement budget. -/
def monotoneDeletionCertificate {ι : Type*} [Fintype ι]
    (n : ℝ) (u βold : ι → ℝ) (J : ι → Prop) [DecidablePred J]
    (q : (ι → ℝ) → ℝ) : Prop :=
  orthogonalDeletionCost n u J ≤ improvementBudget q βold u

/-- Sufficient-improvement certificate with fraction `η ∈ (0,1]`. -/
def sufficientImprovementCertificate {ι : Type*} [Fintype ι]
    (n η : ℝ) (u βold : ι → ℝ) (J : ι → Prop) [DecidablePred J]
    (q : (ι → ℝ) → ℝ) : Prop :=
  orthogonalDeletionCost n u J ≤ (1 - η) * improvementBudget q βold u

/-- Re-export: orthogonal KKT deletion cost identity. -/
theorem orthogonal_cost_eq_objective_gap
    {ι : Type*} [Fintype ι]
    (n : ℝ) (Z w u : ι → ℝ) (J : ι → Prop) [DecidablePred J]
    (hkkt : WeightedAbsKKT (orthogonalQuadraticGrad n Z) w u)
    (hJ : ∀ j, J j → u j ≠ 0) :
    orthogonalDeletionCost n u J =
      weightedAbsObj (orthogonalQuadratic n Z) w (deleteCoords J u) -
        weightedAbsObj (orthogonalQuadratic n Z) w u := by
  simpa [orthogonalDeletionCost] using
    (orthogonal_deletion_cost n Z w u J hkkt hJ).symm

end LeanWikiLib.Optimization.SparsityBudget
