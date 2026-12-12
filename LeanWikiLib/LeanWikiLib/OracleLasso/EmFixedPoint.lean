/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Optimization.EmArgminClosed
import LeanWikiLib.Optimization.WeightedLassoStability
import Mathlib.Tactic

/-!
# EM fixed-point freezing (Theorem I) and orthogonal support transfer

A convergent sequence of exact weighted-LASSO M-steps yields a limit that
solves the weighted-LASSO problem for the realized final weights.

Pathwise / deterministic. Does **not** establish statistical independence,
weight concentration, or oracle properties.
-/

namespace OracleLasso.EmFixedPoint

open LeanWikiLib.Optimization.EmArgminClosed
open LeanWikiLib.Optimization.WeightedLassoStability
open Filter Topology

theorem em_limit_is_weighted_abs_min
    (f : ℝ → ℝ) (beta lam : ℕ → ℝ) (betaHat lamHat : ℝ)
    (hf : Continuous f)
    (hsol : ∀ k, IsWeightedAbsMin f (lam (k + 1)) (beta (k + 1)))
    (hbeta : Tendsto beta atTop (𝓝 betaHat))
    (hlam : Tendsto lam atTop (𝓝 lamHat)) :
    IsWeightedAbsMin f lamHat betaHat :=
  isWeightedAbsMin_of_tendsto f beta lam betaHat lamHat hf hsol hbeta hlam

theorem endogenous_support_stable
    (n lamStar lamHat Z : ℝ) (hn : 0 < n)
    (hStar : 0 ≤ lamStar) (hHat : 0 ≤ lamHat)
    (hmargin : abs (lamHat - lamStar) < selectionMargin n lamStar Z) :
    (orthogonalMap n lamHat Z = 0 ↔ orthogonalMap n lamStar Z = 0) :=
  support_stable_of_margin n lamStar lamHat Z hn hStar hHat hmargin

theorem endogenous_orthogonal_lipschitz
    (n lam mu Z : ℝ) (hn : 0 < n) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    |orthogonalMap n lam Z - orthogonalMap n mu Z| ≤ |lam - mu| / n :=
  orthogonalMap_lipschitz n lam mu Z hn hlam hmu

theorem endogenous_plugin_bound
    (n lamHat lamStar Z : ℝ) (hn : 0 < n) (hHat : 0 ≤ lamHat) (hStar : 0 ≤ lamStar) :
    √n * |orthogonalMap n lamHat Z - orthogonalMap n lamStar Z| ≤
      |lamHat - lamStar| / √n :=
  quadratic_plugin_bound n lamHat lamStar Z hn hHat hStar

end OracleLasso.EmFixedPoint
