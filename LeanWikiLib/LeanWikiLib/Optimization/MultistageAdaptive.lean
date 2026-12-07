/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.WeightedLasso
import LeanWikiLib.Shrinkage.LogPenalty
import Mathlib.Tactic

/-!
# Multistage adaptive reweighting (Huang–Zhang §4 / Fan–Xue–Zou LLA)

Authority: Huang & Zhang (2012) multistage adaptive Lasso; Fan, Xue & Zou
(2014), arXiv:1210.5992 — one-step local linear approximation.

Deterministic weight update `wⱼ ← ρ̇_λ(|β̂ⱼ|)` and fixed-point characterization
when the current estimator already equals the oracle support pattern.

Probabilistic “strong oracle” guarantees remain blocked (HD concentration).
-/

namespace LeanWikiLib.Optimization

open Set

/-- Local linear approximation weight from a penalty derivative at the current
estimate (Zou–Li / Huang–Zhang multistage step). -/
noncomputable def llaWeight (ρ' : ℝ → ℝ) (βhat : ℝ) : ℝ :=
  ρ' |βhat|

/-- One multistage step: reweighted 1D weighted Lasso objective. -/
noncomputable abbrev multistageObj1D (ψ : ℝ → ℝ) (z lam : ℝ) (ρ' : ℝ → ℝ)
    (βhat β : ℝ) : ℝ :=
  weightedLassoObj1D ψ z (llaWeight ρ' βhat) lam β

/-- If `βhat` already satisfies KKT for its own LLA weights, it is a fixed point
of the multistage map (minimizer of the reweighted problem). -/
theorem isMinOn_multistage_of_selfKKT
    (ψ ψ' : ℝ → ℝ) (z lam βhat : ℝ) (ρ' : ℝ → ℝ)
    (hconv : ConvexOn ℝ univ ψ) (hderiv : ∀ x, HasDerivAt ψ (ψ' x) x)
    (hw : 0 ≤ llaWeight ρ' βhat) (hlam : 0 ≤ lam)
    (hkkt : WeightedLassoKKT1D ψ' z (llaWeight ρ' βhat) lam βhat) :
    IsMinOn (multistageObj1D ψ z lam ρ' βhat) univ βhat :=
  isMinOn_of_weightedLassoKKT1D ψ ψ' z (llaWeight ρ' βhat) lam βhat
    hconv hderiv hw hlam hkkt

end LeanWikiLib.Optimization
