/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.CompletelyMonotone.BernsteinWidder
import LeanWikiLib.Analysis.CompletelyMonotone.ExpMixture
import LeanWikiLib.Shrinkage.EmWeight
import LeanWikiLib.Statistics.OraclePenaltyConditions
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-!
# Inverse prior design via Laplace transforms (distribution-agnostic)

Given a candidate positive weight function `w` (total-likelihood EM / one-step
weight), recover admissible mixing measures on Laplace rates without assuming a
Gamma (or any named) family.

Pipeline (glm-oracle research question):
1. Prescribe a Laplace transform moment `m` (or integrate a candidate `w`).
2. Require `m` completely monotone (Bernstein–Widder) so
   `m(t) = ∫ e^{-t λ} dμ(λ)` for a finite measure `μ` on `ℝ≥0`.
3. Recover a proper rate prior from `μ` (no atom at 0; moment bounds).
4. Check induced `w_n` under data-driven hyperparameters against Johnson C.2
   via `q_n = w_n / n`.

Gamma appears only as an optional closed-form benchmark.
-/

namespace LeanWikiLib.Shrinkage.InversePrior

open LeanWikiLib.Statistics
open LeanWikiLib.Analysis.CompletelyMonotone

/-- Formal EM / one-step weight as minus log-derivative of a positive moment. -/
noncomputable def weightOfMoment (m : ℝ → ℝ) (t : ℝ) : ℝ :=
  - deriv (fun u => Real.log (m u)) t

/-- Algebraic identity: if `(log m)' = -w` then `weightOfMoment m = w`. -/
theorem weightOfMoment_eq_of_hasDerivAt
    (m w : ℝ → ℝ) (t : ℝ)
    (hderiv : HasDerivAt (fun u => Real.log (m u)) (-w t) t) :
    weightOfMoment m t = w t := by
  simp only [weightOfMoment, hderiv.deriv]
  ring

/-- Gamma benchmark (not a preferred family). -/
theorem gamma_weight_matches_closed_form
    (α η t : ℝ) (hα : 0 < α) (hη : 0 < η) (ht : 0 ≤ t) :
    gammaEmWeight α η t = (α + 1) / (η + t) :=
  gammaEmWeight_eq α η t hα hη ht

/-- Bernstein packaging: if `φ` is Bernstein then `e^{-φ}` is a Laplace
transform (distribution-agnostic existence of a representing measure). -/
theorem exists_laplace_of_bernstein_penalty
    {φ : ℝ → ℝ} (hφ : TauCeti.IsBernsteinFunction φ) :
    ∃ μ : MeasureTheory.Measure NNReal,
      TauCeti.RepresentsLaplace μ fun t => Real.exp (-φ t) :=
  exists_representsLaplace_exp_neg_of_bernstein hφ

/-- Bridge to Johnson: total-likelihood weights normalize by `n`. -/
noncomputable def johnsonQOfWeight (W : EmWeightSeq) (qDeriv : ℕ → ℝ → ℝ) :
    PenaltyDerivSeq :=
  normalizedPenaltyOfWeight W qDeriv

theorem johnson_active_of_weight
    (W : EmWeightSeq) (qDeriv : ℕ → ℝ → ℝ)
    (hw : WeightOracleUnbiased W) :
    OracleUnbiased (johnsonQOfWeight W qDeriv) :=
  oracleUnbiased_of_weight W qDeriv hw

theorem weight_active_of_johnson
    (W : EmWeightSeq) (qDeriv : ℕ → ℝ → ℝ)
    (hq : OracleUnbiased (johnsonQOfWeight W qDeriv)) :
    WeightOracleUnbiased W :=
  weightOracleUnbiased_of_normalized W qDeriv hq

end LeanWikiLib.Shrinkage.InversePrior
