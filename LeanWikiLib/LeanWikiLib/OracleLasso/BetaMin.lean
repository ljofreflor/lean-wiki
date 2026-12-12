/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Optimization.WeightedLassoStability
import Mathlib.Tactic

/-!
# Beta-min with endogenous regularization (Theorem VI, orthogonal)

Sufficient condition for no false negatives:
`|beta0| > lamHat/n + |Z - beta0|`.
-/

namespace OracleLasso.BetaMin

open LeanWikiLib.Optimization.WeightedLassoStability
open Real

private lemma abs_le_abs_add_err (Z beta0 : ℝ) :
    |beta0| ≤ |Z| + |Z - beta0| := by
  have : |beta0| = |(beta0 - Z) + Z| := by ring_nf
  rw [this]
  calc
    |(beta0 - Z) + Z| ≤ |beta0 - Z| + |Z| := abs_add_le _ _
    _ = |Z - beta0| + |Z| := by rw [abs_sub_comm]
    _ = |Z| + |Z - beta0| := by ring

theorem no_false_neg_of_beta_min
    (n lamHat Z beta0 : ℝ) (hn : 0 < n) (hlam : 0 ≤ lamHat)
    (hmin : |beta0| > lamHat / n + |Z - beta0|) :
    orthogonalMap n lamHat Z ≠ 0 := by
  have htri := abs_le_abs_add_err Z beta0
  have hthr : lamHat / n < |Z| := by linarith [hmin, htri]
  intro h0
  have hle : n * abs Z ≤ lamHat :=
    (orthogonalMap_eq_zero_iff n lamHat Z hn hlam).mp h0
  have : |Z| ≤ lamHat / n := by
    have : |Z| * n ≤ lamHat := by simpa [mul_comm, abs] using hle
    exact (le_div_iff₀ hn).mpr this
  exact not_lt_of_ge this hthr

theorem no_false_neg_of_signal_gap
    (n lamHat Z beta0 : ℝ) (hn : 0 < n) (hlam : 0 ≤ lamHat)
    (hgap : |beta0| - |Z - beta0| > lamHat / n) :
    orthogonalMap n lamHat Z ≠ 0 := by
  apply no_false_neg_of_beta_min n lamHat Z beta0 hn hlam
  linarith

theorem support_matches_reference_of_margin
    (n lamStar lamHat Z : ℝ) (hn : 0 < n)
    (hStar : 0 ≤ lamStar) (hHat : 0 ≤ lamHat)
    (hmargin : abs (lamHat - lamStar) < selectionMargin n lamStar Z) :
    (orthogonalMap n lamHat Z = 0 ↔ orthogonalMap n lamStar Z = 0) :=
  support_stable_of_margin n lamStar lamHat Z hn hStar hHat hmargin

end OracleLasso.BetaMin
