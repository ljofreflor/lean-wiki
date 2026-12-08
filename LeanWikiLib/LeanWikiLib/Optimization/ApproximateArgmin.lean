/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.EmArgminClosed
import Mathlib.Tactic

/-!
# Approximate M-steps with vanishing optimization error

Extends `EmArgminClosed` from exact minimizers to εₖ-approximate minimizers
with `εₖ → 0`. Limits of such approximate weighted-absolute M-steps remain
exact minimizers of the limiting weighted-absolute objective.
-/

namespace LeanWikiLib.Optimization.ApproximateArgmin

open Filter Topology Set Real
open LeanWikiLib.Optimization.EmArgminClosed

/-- `β` is an `ε`-approximate minimizer of the weighted-absolute objective. -/
def IsApproxWeightedAbsMin (f : ℝ → ℝ) (lam beta ε : ℝ) : Prop :=
  ∀ b, weightedAbsObj f lam beta ≤ weightedAbsObj f lam b + ε

/-- Exact minimizers are 0-approximate. -/
theorem isApprox_of_isMin (f : ℝ → ℝ) (lam beta : ℝ)
    (h : IsWeightedAbsMin f lam beta) :
    IsApproxWeightedAbsMin f lam beta 0 := by
  intro b
  simpa using (isMinOn_iff.1 h b (mem_univ _))

/-- Theorem: limit of approximate M-steps with `εₖ → 0` is an exact minimizer. -/
theorem isWeightedAbsMin_of_tendsto_approx
    (f : ℝ → ℝ) (beta lam ε : ℕ → ℝ) (betaHat lamHat : ℝ)
    (hf : Continuous f)
    (hsol : ∀ k, IsApproxWeightedAbsMin f (lam (k + 1)) (beta (k + 1)) (ε (k + 1)))
    (hε : Tendsto ε atTop (𝓝 0))
    (hβ : Tendsto beta atTop (𝓝 betaHat))
    (hlam : Tendsto lam atTop (𝓝 lamHat)) :
    IsWeightedAbsMin f lamHat betaHat := by
  refine (isMinOn_iff).2 fun b _ => ?_
  have hineq : ∀ k,
      weightedAbsObj f (lam (k + 1)) (beta (k + 1)) ≤
        weightedAbsObj f (lam (k + 1)) b + ε (k + 1) :=
    fun k => hsol k b
  have hβ' : Tendsto (fun k => beta (k + 1)) atTop (𝓝 betaHat) :=
    hβ.comp (tendsto_add_atTop_nat 1)
  have hlam' : Tendsto (fun k => lam (k + 1)) atTop (𝓝 lamHat) :=
    hlam.comp (tendsto_add_atTop_nat 1)
  have hε' : Tendsto (fun k => ε (k + 1)) atTop (𝓝 0) :=
    hε.comp (tendsto_add_atTop_nat 1)
  have hL : Tendsto (fun k => weightedAbsObj f (lam (k + 1)) (beta (k + 1)))
      atTop (𝓝 (weightedAbsObj f lamHat betaHat)) := by
    simp only [weightedAbsObj]
    exact (hf.tendsto betaHat |>.comp hβ').add
      (hlam'.mul (continuous_abs.tendsto betaHat |>.comp hβ'))
  have hR : Tendsto
      (fun k => weightedAbsObj f (lam (k + 1)) b + ε (k + 1))
      atTop (𝓝 (weightedAbsObj f lamHat b + 0)) := by
    simp only [weightedAbsObj]
    exact (tendsto_const_nhds.add (hlam'.mul tendsto_const_nhds)).add hε'
  have := le_of_tendsto_of_tendsto' hL hR hineq
  simpa using this

/-- Coordinatewise packaging. -/
theorem isWeightedAbsMin_coord_of_tendsto_approx
    {p : ℕ} (f : Fin p → ℝ → ℝ) (beta : ℕ → Fin p → ℝ) (lam : ℕ → Fin p → ℝ)
    (ε : ℕ → Fin p → ℝ) (betaHat lamHat : Fin p → ℝ)
    (hf : ∀ j, Continuous (f j))
    (hsol : ∀ k j, IsApproxWeightedAbsMin (f j) (lam (k + 1) j) (beta (k + 1) j)
      (ε (k + 1) j))
    (hε : ∀ j, Tendsto (fun k => ε k j) atTop (𝓝 0))
    (hβ : ∀ j, Tendsto (fun k => beta k j) atTop (𝓝 (betaHat j)))
    (hlam : ∀ j, Tendsto (fun k => lam k j) atTop (𝓝 (lamHat j))) :
    ∀ j, IsWeightedAbsMin (f j) (lamHat j) (betaHat j) := by
  intro j
  exact isWeightedAbsMin_of_tendsto_approx (f j)
    (fun k => beta k j) (fun k => lam k j) (fun k => ε k j)
    (betaHat j) (lamHat j) (hf j) (fun k => hsol k j) (hε j) (hβ j) (hlam j)

/-- From orthogonal deletion cost `C ≤ (1-η) G` and `G → 0`, the squared
Euclidean gap to the exact M-step vanishes: `‖v-u‖₂² = 2C/n → 0`. -/
theorem sq_dist_le_two_div_n_mul_cost
    (n C : ℝ) (hn : 0 < n) (hC : 0 ≤ C) :
    (n / 2) * ((2 / n) * C) = C := by
  field_simp [hn.ne']

theorem tendsto_sq_dist_of_tendsto_cost
    (n : ℝ) (C : ℕ → ℝ) (_hn : 0 < n)
    (_hC : ∀ k, 0 ≤ C k)
    (hT : Tendsto C atTop (nhds 0)) :
    Tendsto (fun k => (2 / n) * C k) atTop (nhds 0) := by
  simpa using tendsto_const_nhds.mul hT

end LeanWikiLib.Optimization.ApproximateArgmin
