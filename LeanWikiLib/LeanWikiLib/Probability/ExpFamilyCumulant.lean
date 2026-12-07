/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.LogisticPotential
import LeanWikiLib.Optimization.PoissonPotential
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Tactic

/-!
# Exponential tilting / cumulant derivative identities (Wainwright–Jordan)

Authority: Wainwright & Jordan, *Found. Trends Mach. Learn.* (2008) / Berkeley TR 649,
§3.2: for a cumulant (log-partition) `A`,
`∇A(θ) = E_θ[φ]` and `∇²A ⪰ 0`.

Here we record the scalar natural-parameter identities already proved for logistic
and Poisson GLM potentials (the building blocks of GLM exponential tilting), and
the elementary finite Bernoulli/Poisson facts linking means to `A'`.

Full finite-dimensional exponential-family Hessian PSD for arbitrary sufficient
statistics remains open (needs dominated differentiation under the integral /
finite-sum packaging).
-/

namespace LeanWikiLib.Probability.ExpFamilyCumulant

open Real LeanWikiLib.Optimization

/-- Bernoulli log-partition in the natural parameter equals `logisticPotential`. -/
noncomputable abbrev bernoulliCumulant : ℝ → ℝ :=
  logisticPotential

/-- Poisson log-partition in the natural parameter equals `poissonPotential`. -/
noncomputable abbrev poissonCumulant : ℝ → ℝ :=
  poissonPotential

theorem hasDerivAt_bernoulliCumulant (θ : ℝ) :
    HasDerivAt bernoulliCumulant (logisticMean θ) θ :=
  hasDerivAt_logisticPotential θ

theorem hasDerivAt_poissonCumulant (θ : ℝ) :
    HasDerivAt poissonCumulant (exp θ) θ :=
  hasDerivAt_poissonPotential θ

/-- Cumulant second derivative (Bernoulli variance) is nonnegative. -/
theorem bernoulliCumulant_deriv2_nonneg (θ : ℝ) :
    0 ≤ logisticHessian θ :=
  logisticHessian_nonneg θ

/-- Cumulant second derivative (Poisson variance) is positive. -/
theorem poissonCumulant_deriv2_pos (θ : ℝ) :
    0 < exp θ :=
  exp_pos θ

theorem convexOn_bernoulliCumulant : ConvexOn ℝ Set.univ bernoulliCumulant :=
  convexOn_logisticPotential

theorem convexOn_poissonCumulant : ConvexOn ℝ Set.univ poissonCumulant :=
  convexOn_poissonPotential

/-- Mean–parameter map for Bernoulli tilting: `A'(θ) = σ(θ) ∈ (0,1)`. -/
theorem bernoulliMean_mem_Ioo (θ : ℝ) :
    logisticMean θ ∈ Set.Ioo 0 1 := by
  refine ⟨div_pos (exp_pos _) (one_add_exp_pos θ), ?_⟩
  exact (div_lt_one (one_add_exp_pos θ)).2 (lt_add_of_pos_left _ one_pos)

end LeanWikiLib.Probability.ExpFamilyCumulant
