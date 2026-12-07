/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# Generalized double Pareto density

Formalization target: `def:gdp` from Armagan–Dunson–Lee (2013),
*Generalized double Pareto shrinkage*, Statistica Sinica 23(1):119–143.

Authority: native arXiv LaTeX `gdp_final.tex` Eq. (2.1).
-/

namespace LeanWikiLib.Shrinkage.GDP

/-- Generalized double Pareto density on `ℝ`
(`def:gdp`, Armagan–Dunson–Lee 2013, Eq. (2.1)).

For scale `ξ > 0` and shape `α > 0`,
`f(θ | ξ, α) = (1/(2ξ)) (1 + |θ|/(α ξ))^(-(α+1))`. -/
noncomputable def density (ξ α θ : ℝ) : ℝ :=
  (1 / (2 * ξ)) * (1 + |θ| / (α * ξ)) ^ (-(α + 1))

lemma density_nonneg (ξ α θ : ℝ) (hξ : 0 < ξ) (hα : 0 < α) :
    0 ≤ density ξ α θ := by
  have hden : 0 < 2 * ξ := mul_pos (by norm_num) hξ
  have hbase : 0 ≤ 1 + |θ| / (α * ξ) := by
    have : 0 ≤ |θ| / (α * ξ) :=
      div_nonneg (abs_nonneg _) (mul_nonneg hα.le hξ.le)
    linarith
  exact mul_nonneg (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hden.le)
    (Real.rpow_nonneg hbase _)

lemma density_pos (ξ α θ : ℝ) (hξ : 0 < ξ) (hα : 0 < α) :
    0 < density ξ α θ := by
  have hden : 0 < 2 * ξ := mul_pos (by norm_num) hξ
  have hbase : 0 < 1 + |θ| / (α * ξ) := by
    have : 0 ≤ |θ| / (α * ξ) :=
      div_nonneg (abs_nonneg _) (mul_nonneg hα.le hξ.le)
    linarith
  exact mul_pos (div_pos (by norm_num) hden) (Real.rpow_pos_of_pos hbase _)

lemma density_even (ξ α θ : ℝ) :
    density ξ α (-θ) = density ξ α θ := by
  simp [density, abs_neg]

/-- Standard double Pareto: `ξ = α = 1`, so
`f(θ) = (1/2) (1+|θ|)^(-2)`. -/
lemma density_standard (θ : ℝ) :
    density 1 1 θ = (1 / 2) * (1 + |θ|) ^ (-(2 : ℝ)) := by
  unfold density
  simp [show -(1 + 1 : ℝ) = (-2 : ℝ) by ring]

end LeanWikiLib.Shrinkage.GDP
