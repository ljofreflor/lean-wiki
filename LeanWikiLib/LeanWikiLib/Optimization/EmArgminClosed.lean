/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Topology.Basic
import Mathlib.Topology.Order.Basic
import Mathlib.Tactic

/-!
# Closedness of weighted absolute argmin under converging weights

If each iterate `beta_{k+1}` minimizes `f(.) + lam_{k+1} |·|` and
`(beta_k, lam_k) → (betaHat, lamHat)` with `f` continuous, then `betaHat`
minimizes `f(.) + lamHat |·|`.

Pathwise deterministic core of EM fixed-point freezing. Does **not** imply
statistical exogeneity of `lamHat`.
-/

namespace LeanWikiLib.Optimization.EmArgminClosed

open Filter Topology Set Real

noncomputable def weightedAbsObj (f : ℝ → ℝ) (lam beta : ℝ) : ℝ :=
  f beta + lam * |beta|

def IsWeightedAbsMin (f : ℝ → ℝ) (lam beta : ℝ) : Prop :=
  IsMinOn (weightedAbsObj f lam) univ beta

/-- Theorem I (scalar): limit of exact weighted-abs M-steps is a minimizer
for the limiting weight. -/
theorem isWeightedAbsMin_of_tendsto
    (f : ℝ → ℝ) (beta lam : ℕ → ℝ) (betaHat lamHat : ℝ)
    (hf : Continuous f)
    (hsol : ∀ k, IsWeightedAbsMin f (lam (k + 1)) (beta (k + 1)))
    (hbeta : Tendsto beta atTop (𝓝 betaHat))
    (hlam : Tendsto lam atTop (𝓝 lamHat)) :
    IsWeightedAbsMin f lamHat betaHat := by
  refine (isMinOn_iff).2 fun b _ => ?_
  have hineq : ∀ k,
      weightedAbsObj f (lam (k + 1)) (beta (k + 1)) ≤
        weightedAbsObj f (lam (k + 1)) b :=
    fun k => (isMinOn_iff).1 (hsol k) b (mem_univ _)
  have hbeta' : Tendsto (fun k => beta (k + 1)) atTop (𝓝 betaHat) :=
    hbeta.comp (tendsto_add_atTop_nat 1)
  have hlam' : Tendsto (fun k => lam (k + 1)) atTop (𝓝 lamHat) :=
    hlam.comp (tendsto_add_atTop_nat 1)
  have hL : Tendsto (fun k => weightedAbsObj f (lam (k + 1)) (beta (k + 1)))
      atTop (𝓝 (weightedAbsObj f lamHat betaHat)) := by
    simp only [weightedAbsObj]
    exact (hf.tendsto betaHat |>.comp hbeta').add
      (hlam'.mul (continuous_abs.tendsto betaHat |>.comp hbeta'))
  have hR : Tendsto (fun k => weightedAbsObj f (lam (k + 1)) b)
      atTop (𝓝 (weightedAbsObj f lamHat b)) := by
    simp only [weightedAbsObj]
    exact tendsto_const_nhds.add (hlam'.mul tendsto_const_nhds)
  exact le_of_tendsto_of_tendsto' hL hR hineq

theorem isWeightedAbsMin_coord_of_tendsto
    {p : ℕ} (f : Fin p → ℝ → ℝ) (beta : ℕ → Fin p → ℝ) (lam : ℕ → Fin p → ℝ)
    (betaHat lamHat : Fin p → ℝ)
    (hf : ∀ j, Continuous (f j))
    (hsol : ∀ k j, IsWeightedAbsMin (f j) (lam (k + 1) j) (beta (k + 1) j))
    (hbeta : ∀ j, Tendsto (fun k => beta k j) atTop (𝓝 (betaHat j)))
    (hlam : ∀ j, Tendsto (fun k => lam k j) atTop (𝓝 (lamHat j))) :
    ∀ j, IsWeightedAbsMin (f j) (lamHat j) (betaHat j) := by
  intro j
  exact isWeightedAbsMin_of_tendsto (f j) (fun k => beta k j) (fun k => lam k j)
    (betaHat j) (lamHat j) (hf j) (fun k => hsol k j) (hbeta j) (hlam j)

end LeanWikiLib.Optimization.EmArgminClosed
