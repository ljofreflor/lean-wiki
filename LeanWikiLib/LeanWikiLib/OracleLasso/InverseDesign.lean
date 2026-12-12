/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Shrinkage.InversePrior
import LeanWikiLib.Statistics.OraclePenaltyConditions
import LeanWikiLib.Optimization.WeightedLasso
import Mathlib.Tactic

/-!
# Distribution-agnostic inverse prior design

Primary research track: construct proper Laplace-rate mixing measures whose
induced weights satisfy Johnson C.2 after data-driven hyperparameter estimation.
Do **not** assume a Gamma prior.

Uses LeanWiki Bernstein–Widder / ExpMixture bridges and the corrected
`q_n = w_n / n` oracle conditions.
-/

namespace OracleLasso.InverseDesign

open LeanWikiLib.Shrinkage.InversePrior
open LeanWikiLib.Statistics
open LeanWikiLib.Optimization
open LeanWikiLib.Analysis.CompletelyMonotone

/-- Candidate total-likelihood weight class: any nonnegative `w_n`. -/
abbrev WeightFamily := EmWeightSeq

/-- Admissible weight family for oracle asymptotics (Johnson via `q = w/n`). -/
def SatisfiesWeightOracle (W : WeightFamily) : Prop :=
  WeightOracleUnbiased W ∧ WeightOracleSparse W

/-- If weights satisfy the total-likelihood oracle rates, the normalized Johnson
penalty is unbiased (C.2(a₁)). -/
theorem johnson_unbiased_of_weight_oracle
    (W : WeightFamily) (qDeriv : ℕ → ℝ → ℝ)
    (h : SatisfiesWeightOracle W) :
    OracleUnbiased (johnsonQOfWeight W qDeriv) :=
  johnson_active_of_weight W qDeriv h.1

/-- Bernstein route: a Bernstein penalty envelope yields some Laplace representing
measure (existence only; properness and weight oracle rates are separate). -/
theorem exists_laplace_measure_of_bernstein
    {φ : ℝ → ℝ} (hφ : TauCeti.IsBernsteinFunction φ) :
    ∃ μ : MeasureTheory.Measure NNReal,
      TauCeti.RepresentsLaplace μ fun t => Real.exp (-φ t) :=
  exists_laplace_of_bernstein_penalty hφ

/-- Scalar orthogonal one-step: soft-threshold with a frozen nonnegative weight
is a global minimizer of the weighted quadratic objective (Huang–Zhang / Zou–Li
packaging). Hyperparameter learning is not used here — only the KKT half. -/
theorem one_step_quadratic_isMinOn
    (z w : ℝ) (hw : 0 ≤ w) :
    IsMinOn (weightedLassoObj1D quadraticPotential z w 1) Set.univ
      (softThreshold w z) := by
  simpa using isMinOn_weightedLasso_quadratic z w 1 hw (by norm_num)

/-- Research obligation marker: recover a proper rate measure from a Bernstein
penalty whose induced `w_n` under a concrete learning rule `T` satisfies
`SatisfiesWeightOracle`. No Gamma assumption. -/
def InverseDesignGoal (φ : ℝ → ℝ) (W : WeightFamily) : Prop :=
  TauCeti.IsBernsteinFunction φ ∧ SatisfiesWeightOracle W

end OracleLasso.InverseDesign
