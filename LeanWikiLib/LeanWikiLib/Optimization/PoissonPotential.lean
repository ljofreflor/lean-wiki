/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Scalar log-linear / Poisson GLM potential (Huang–Zhang §2)

`ψ(β) = e^β` with `ψ' = ψ'' = e^β > 0`, hence strictly convex.
-/

namespace LeanWikiLib.Optimization

open Real Set

noncomputable def poissonPotential : ℝ → ℝ :=
  exp

lemma hasDerivAt_poissonPotential (β : ℝ) :
    HasDerivAt poissonPotential (exp β) β :=
  hasDerivAt_exp β

theorem deriv_poissonPotential (β : ℝ) :
    deriv poissonPotential β = exp β :=
  (hasDerivAt_poissonPotential β).deriv

theorem iteratedDeriv_two_poissonPotential (β : ℝ) :
    deriv^[2] poissonPotential β = exp β := by
  change deriv (deriv poissonPotential) β = exp β
  have h1 : deriv poissonPotential = exp := funext deriv_poissonPotential
  rw [h1]
  exact (hasDerivAt_exp β).deriv

theorem convexOn_poissonPotential : ConvexOn ℝ univ poissonPotential := by
  refine convexOn_of_deriv2_nonneg' convex_univ ?_ ?_ ?_
  · intro x _
    exact (hasDerivAt_poissonPotential x).differentiableAt.differentiableWithinAt
  · intro x _
    have : deriv poissonPotential = exp := funext deriv_poissonPotential
    rw [this]
    exact (hasDerivAt_exp x).differentiableAt.differentiableWithinAt
  · intro x _
    rw [iteratedDeriv_two_poissonPotential]
    exact (exp_pos x).le

end LeanWikiLib.Optimization
