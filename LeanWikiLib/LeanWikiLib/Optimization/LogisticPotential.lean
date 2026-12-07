/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Scalar logistic GLM potential (Huang–Zhang §2 example)

Authority: Huang & Zhang (2012), arXiv:1112.6363 — logistic loss potential
`ψ(β) = log(1 + e^β)` with
`ψ'(β) = e^β/(1+e^β)` and Hessian `ψ''(β) = e^β/(1+e^β)² > 0`.

Vector design Hessians `Xᵀ W(β) X` remain blocked (matrix calculus packaging).
-/

namespace LeanWikiLib.Optimization

open Real Set Filter

/-- Softplus / Bernoulli log-partition in the natural parameter. -/
noncomputable def logisticPotential (β : ℝ) : ℝ :=
  log (1 + exp β)

/-- Logistic mean / sigmoid. -/
noncomputable def logisticMean (β : ℝ) : ℝ :=
  exp β / (1 + exp β)

/-- Logistic variance / Hessian factor. -/
noncomputable def logisticHessian (β : ℝ) : ℝ :=
  exp β / (1 + exp β) ^ 2

lemma one_add_exp_pos (β : ℝ) : 0 < 1 + exp β :=
  add_pos_of_pos_of_nonneg one_pos (exp_nonneg _)

lemma hasDerivAt_logisticPotential (β : ℝ) :
    HasDerivAt logisticPotential (logisticMean β) β := by
  have hden : 1 + exp β ≠ 0 := (one_add_exp_pos β).ne'
  have h :
      HasDerivAt (fun y => log (1 + exp y)) (exp β / (1 + exp β)) β :=
    ((hasDerivAt_exp β).const_add (1 : ℝ)).log hden
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

lemma hasDerivAt_logisticMean (β : ℝ) :
    HasDerivAt logisticMean (logisticHessian β) β := by
  have hnum := hasDerivAt_exp β
  have hden := (hasDerivAt_exp β).const_add (1 : ℝ)
  have hden_ne : 1 + exp β ≠ 0 := (one_add_exp_pos β).ne'
  have hquot :
      HasDerivAt (fun t => exp t / (1 + exp t))
        ((exp β * (1 + exp β) - exp β * exp β) / (1 + exp β) ^ 2) β :=
    hnum.div hden hden_ne
  have hsimp :
      (exp β * (1 + exp β) - exp β * exp β) / (1 + exp β) ^ 2 =
        logisticHessian β := by
    simp [logisticHessian]
    field_simp
    ring
  have h := hquot.congr_deriv hsimp
  exact h.congr_of_eventuallyEq (Eventually.of_forall fun _ => rfl)

theorem deriv_logisticPotential (β : ℝ) :
    deriv logisticPotential β = logisticMean β :=
  (hasDerivAt_logisticPotential β).deriv

theorem deriv_logisticMean (β : ℝ) :
    deriv logisticMean β = logisticHessian β :=
  (hasDerivAt_logisticMean β).deriv

theorem iteratedDeriv_two_logisticPotential (β : ℝ) :
    deriv^[2] logisticPotential β = logisticHessian β := by
  change deriv (deriv logisticPotential) β = logisticHessian β
  have h1 : deriv logisticPotential = logisticMean :=
    funext deriv_logisticPotential
  rw [h1, deriv_logisticMean]

theorem logisticHessian_nonneg (β : ℝ) : 0 ≤ logisticHessian β :=
  div_nonneg (exp_nonneg _) (sq_nonneg _)

theorem logisticHessian_pos (β : ℝ) : 0 < logisticHessian β :=
  div_pos (exp_pos _) (pow_pos (one_add_exp_pos β) 2)

theorem logisticHessian_le_one_div_four (β : ℝ) :
    logisticHessian β ≤ (1 : ℝ) / 4 := by
  set σ := logisticMean β
  have hrewrite : logisticHessian β = σ * (1 - σ) := by
    simp [σ, logisticMean, logisticHessian]
    field_simp
    ring
  have hmax : σ * (1 - σ) ≤ (1 : ℝ) / 4 := by
    have : 0 ≤ (2 * σ - 1) ^ 2 := sq_nonneg _
    nlinarith
  exact hrewrite.symm ▸ hmax

theorem convexOn_logisticPotential : ConvexOn ℝ univ logisticPotential := by
  refine convexOn_of_deriv2_nonneg' (convex_univ) ?_ ?_ ?_
  · intro x _
    exact (hasDerivAt_logisticPotential x).differentiableAt.differentiableWithinAt
  · intro x _
    have h : DifferentiableAt ℝ (deriv logisticPotential) x := by
      have : deriv logisticPotential = logisticMean := funext deriv_logisticPotential
      rw [this]
      exact (hasDerivAt_logisticMean x).differentiableAt
    exact h.differentiableWithinAt
  · intro x _
    rw [iteratedDeriv_two_logisticPotential]
    exact logisticHessian_nonneg x

end LeanWikiLib.Optimization
