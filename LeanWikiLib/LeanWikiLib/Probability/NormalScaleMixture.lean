/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Normal scale mixtures (Andrews–Mallows 1974)

`def:normal-scale-mixture-ratio`: the integrand in Eq. (2.1) for the
representation `X = Z/V` with `Z ~ N(0,1)` independent of `V > 0`.

The full characterization theorem
(`thm:andrews-mallows-characterization`) requires Bernstein–Widder and is
recorded in the wiki; it is not claimed verified here.
-/

namespace LeanWikiLib.Probability

open Real

/-- Integrand of Andrews–Mallows (2.1):
`(2π)^{-1/2} · v · exp(-½ v² x²)` for `v > 0`.
This is the `N(0, 1/v²)` density evaluated at `x`, times the Jacobian factor
appearing in the Stieltjes integral against `G`. -/
noncomputable def normalScaleMixtureKernel (v x : ℝ) : ℝ :=
  (2 * π)⁻¹.sqrt * v * exp (-(1 / 2) * v ^ 2 * x ^ 2)

/-- Alias matching the wiki density-formula name for the integrand of (2.1). -/
noncomputable abbrev normalScaleMixtureDensity (v x : ℝ) : ℝ :=
  normalScaleMixtureKernel v x

lemma normalScaleMixtureKernel_even (v x : ℝ) :
    normalScaleMixtureKernel v (-x) = normalScaleMixtureKernel v x := by
  simp [normalScaleMixtureKernel]

lemma normalScaleMixtureKernel_nonneg (v x : ℝ) (hv : 0 ≤ v) :
    0 ≤ normalScaleMixtureKernel v x := by
  have hπ : 0 ≤ (2 * π)⁻¹.sqrt := Real.sqrt_nonneg _
  have hexp : 0 ≤ exp (-(1 / 2) * v ^ 2 * x ^ 2) := (exp_pos _).le
  exact mul_nonneg (mul_nonneg hπ hv) hexp

lemma normalScaleMixtureKernel_pos (v x : ℝ) (hv : 0 < v) :
    0 < normalScaleMixtureKernel v x := by
  have hπ : 0 < (2 * π)⁻¹.sqrt := by
    refine Real.sqrt_pos.mpr ?_
    have : 0 < (2 * π)⁻¹ := by
      have h2π : 0 < 2 * π := by positivity
      exact inv_pos.mpr h2π
    exact this
  exact mul_pos (mul_pos hπ hv) (exp_pos _)

/-- Laplace example mixer density on `v > 0` from Andrews–Mallows §4.2:
`G'(v) = v⁻³ exp(-1/(2 v²))`.
(Then `(2 V²)⁻¹` is exponential and `X = Z/V` is Laplace.) -/
noncomputable def laplaceMixerDensity (v : ℝ) : ℝ :=
  (v⁻¹) ^ 3 * exp (-((1 / 2) * (v⁻¹) ^ 2))

lemma laplaceMixerDensity_eq (v : ℝ) :
    laplaceMixerDensity v = (v ^ 3)⁻¹ * exp (-(2 * v ^ 2)⁻¹) := by
  simp only [laplaceMixerDensity]
  by_cases hv : v = 0
  · subst hv
    simp
  · field_simp [hv]

/-- Complete monotonicity of `y ↦ f(√y)` is the Andrews–Mallows criterion
(`def:completely-monotone` restricted to the positive ray after the square-root
change of variables). -/
def isAndrewsMallowsCandidate (f : ℝ → ℝ) : Prop :=
  ∀ (n : ℕ) (y : ℝ), 0 < y →
    0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun t : ℝ => f (sqrt t)) y

end LeanWikiLib.Probability
