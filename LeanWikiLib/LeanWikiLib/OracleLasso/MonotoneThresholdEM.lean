/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Optimization.MonotoneThresholding
import LeanWikiLib.Optimization.BregmanDeletion
import LeanWikiLib.Optimization.SparsityBudget
import LeanWikiLib.Optimization.GreedyCardinality
import Mathlib.Tactic

/-!
# Monotone adaptive thresholding EM (project packaging)

Wraps LeanWiki GEM / Bregman deletion / sparsity-budget results for the
coefficient-specific weighted-LASSO EM auxiliary

`Q_k(β) = −f_n(β) − Σⱼ wⱼ⁽ᵏ⁾ |βⱼ| + C_k`

(equivalently minimize `q_k = f_n + Σ w|·|`).

**Scope.** Algorithmic monotonicity and orthogonal deletion identities.
Statistical oracle recovery of `Sₙ` is not claimed from monotonicity alone.
-/

namespace OracleLasso.MonotoneThresholdEM

open LeanWikiLib.Optimization.MonotoneThresholding
open LeanWikiLib.Optimization.BregmanDeletion
open LeanWikiLib.Optimization.SparsityBudget
open LeanWikiLib.Optimization.GreedyCardinality

/-- EM auxiliary as a weighted absolute objective (negative of `Q` up to `C_k`). -/
noncomputable def auxObj {ι : Type*} [Fintype ι]
    (f : (ι → ℝ) → ℝ) (w : ι → ℝ) : (ι → ℝ) → ℝ :=
  weightedAbsObj f w

/-- Accepted hard-thresholded M-step under auxiliary monotonicity. -/
def AcceptMonotone {ι : Type*} [Fintype ι]
    (q : (ι → ℝ) → ℝ) (βold βnew : ι → ℝ) : Prop :=
  AcceptedThresholdedUpdate q βold βnew

/-- Sufficient-improvement acceptance with safeguard `η ∈ (0,1]`. -/
def AcceptSufficient {ι : Type*} [Fintype ι]
    (q : (ι → ℝ) → ℝ) (η : ℝ) (βold u βnew : ι → ℝ) : Prop :=
  SufficientImprovementUpdate q η βold u βnew

/-- Orthogonal deletion cost identity for the EM auxiliary. -/
theorem orthogonal_em_deletion_cost
    {ι : Type*} [Fintype ι]
    (n : ℝ) (Z w u : ι → ℝ) (J : ι → Prop) [DecidablePred J]
    (hkkt : WeightedAbsKKT (orthogonalQuadraticGrad n Z) w u)
    (hJ : ∀ j, J j → u j ≠ 0) :
    auxObj (orthogonalQuadratic n Z) w (deleteCoords J u) -
        auxObj (orthogonalQuadratic n Z) w u =
      orthogonalDeletionCost n u J :=
  orthogonal_deletion_cost n Z w u J hkkt hJ

/-- Monotone deletion certificate ↔ cost ≤ improvement budget. -/
theorem orthogonal_em_monotone_iff
    {ι : Type*} [Fintype ι]
    (n : ℝ) (Z w u βold : ι → ℝ) (J : ι → Prop) [DecidablePred J]
    (hkkt : WeightedAbsKKT (orthogonalQuadraticGrad n Z) w u)
    (hJ : ∀ j, J j → u j ≠ 0) :
    let q := auxObj (orthogonalQuadratic n Z) w
    q (deleteCoords J u) ≤ q βold ↔
      orthogonalDeletionCost n u J ≤ improvementBudget q βold u := by
  intro q
  have h := orthogonal_monotone_deletion_iff n Z w u βold J hkkt hJ
  -- Unfold lets from the library statement.
  simpa [q, auxObj, orthogonalDeletionCost, improvementBudget] using h

/-- GEM: accepted update does not decrease the marginal objective. -/
theorem em_objective_nondecreasing
    (F Q : ℝ → ℝ) (βold βnew : ℝ)
    (hgem : GemInequality F Q βold βnew)
    (hacc : Q βold ≤ Q βnew) :
    F βold ≤ F βnew :=
  gem_nondecreasing_of_accepted F Q βold βnew hgem hacc

/-- Telescoping sufficient-improvement bound. -/
theorem em_eta_sum_bound
    (η : ℝ) (F G : ℕ → ℝ) (N : ℕ)
    (hstep : ∀ k, k < N → F (k + 1) - F k ≥ η * G k) :
    η * ∑ k ∈ Finset.range N, G k ≤ F N - F 0 :=
  eta_sum_G_le_telescope η F G N hstep

/-- Magnitude / deletion-cost order agreement for endogenous thresholds. -/
theorem endogenous_order_agrees (n a b : ℝ) (hn : 0 ≤ n)
    (h : |a| ≤ |b|) :
    (n / 2) * a ^ 2 ≤ (n / 2) * b ^ 2 :=
  cost_mono_of_abs_mono n a b hn h

end OracleLasso.MonotoneThresholdEM
