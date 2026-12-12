/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Probability.LaplaceMixtureIdentifiability

/-!
# Population identification of an arbitrary finite Laplace-rate mixer

The marginal density of a coefficient drawn from a finite mixture of Laplace
laws is `y ↦ ∑ w_λ (λ/2) exp(-λ |y|)`. Distinct real exponentials are linearly
independent, so this density determines the weights on every finite set of
positive rates. Two finitely supported mixers that induce the same density are
the same function, whether or not the supports were known to coincide.

The slowest rate is visible in the tail: scaling by `exp(α t)` sends the
density to `0` for `α` below that rate, to the atom's weighted mass at the
rate, and to `+∞` above it when the weights are nonnegative and that atom
carries positive mass.

This is the population half of NPMLE consistency for an arbitrary finite
mixing law. It is not convergence in probability of a sample maximizer.
The comparison `max_λ f_λ / min_λ f_λ ≍ exp((λ_max − λ_min)|x|)` need not be
integrable when the rate grid is wider than one octave, so that Lipschitz
majorant does not give a uniform law of large numbers on every finite grid.
The orthogonal regression observation is a Gaussian convolution of this
marginal. That convolved kernel is identified in `NpmleGaussConv`.
-/

namespace OracleLasso.NpmleFiniteMixture

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real Filter Finset
open scoped Topology

/-- Arbitrary finite positive-rate mixers with the same Laplace marginal density
agree at every rate. -/
theorem arbitraryFiniteLaplaceMixer_identified (s t : Finset ℝ) (w z : ℝ → ℝ)
    (hw0 : ∀ lam, lam ∉ s → w lam = 0) (hz0 : ∀ lam, lam ∉ t → z lam = 0)
    (hpos : ∀ lam ∈ s ∪ t, 0 < lam)
    (hEq : ∀ y, finiteLaplaceMixtureDensity s w y = finiteLaplaceMixtureDensity t z y) :
    ∀ lam, w lam = z lam :=
  finiteLaplaceMixture_weight_unique_support s t w z hw0 hz0 hpos hEq

/-- On one fixed finite grid of positive rates, the marginal density determines
the weights. -/
theorem fixedGrid_weights_identified (s : Finset ℝ) (w w' : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam)
    (hEq : ∀ y : ℝ, finiteLaplaceMixtureDensity s w y = finiteLaplaceMixtureDensity s w' y) :
    ∀ lam ∈ s, w lam = w' lam :=
  finiteLaplaceMixtureDensity_weight_unique s w w' hpos hEq

/-- Below the slowest rate, exponential scaling of the marginal density vanishes. -/
theorem scaled_density_vanishes_below_slowest (s : Finset ℝ) (w : ℝ → ℝ) {lam0 α : ℝ}
    (hlam0 : lam0 ∈ s) (hmin : ∀ lam ∈ s, lam0 ≤ lam) (hα : α < lam0) :
    Tendsto (fun t : ℝ => exp (α * t) * finiteLaplaceMixtureDensity s w t) atTop (𝓝 0) :=
  tendsto_scaled_below_slowest s w hlam0 hmin hα

/-- At the slowest rate, exponential scaling recovers that atom's weighted mass. -/
theorem slowest_rate_mass_from_tail (s : Finset ℝ) (w : ℝ → ℝ) {lam0 : ℝ}
    (hlam0 : lam0 ∈ s) (hmin : ∀ lam ∈ s, lam0 ≤ lam) :
    Tendsto (fun t : ℝ => exp (lam0 * t) * finiteLaplaceMixtureDensity s w t) atTop
      (𝓝 (w lam0 * (lam0 / 2))) :=
  tendsto_scaled_slowest_rate s w hlam0 hmin

/-- Above the slowest rate, nonnegative weights with positive mass there send
the scaled density to infinity. -/
theorem scaled_density_diverges_above_slowest (s : Finset ℝ) (w : ℝ → ℝ) {lam0 α : ℝ}
    (hlam0 : lam0 ∈ s) (hmin : ∀ lam ∈ s, lam0 ≤ lam) (hα : lam0 < α)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : ∀ lam ∈ s, 0 ≤ w lam) (hw0 : 0 < w lam0) :
    Tendsto (fun t : ℝ => exp (α * t) * finiteLaplaceMixtureDensity s w t) atTop atTop :=
  tendsto_scaled_above_slowest s w hlam0 hmin hα hpos hw hw0

end OracleLasso.NpmleFiniteMixture
