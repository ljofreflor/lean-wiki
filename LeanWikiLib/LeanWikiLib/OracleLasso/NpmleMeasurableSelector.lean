/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Probability.LaplaceMixtureMeasurableArgmax

/-!
# Measurable sample NPMLE on a finite Laplace grid

`sampleNpmle` selects one maximizer of the empirical log-likelihood. The
selection minimizes `∑ wᵢ²` among maximizers. It is obtained as a double limit:
a lexicographic argmax on a finite `ℓ¹` net of a strictly concave penalized
criterion, then the penalty `1/(m+1) ∑ wᵢ²` sent to zero. The penalty is only
a tie-break.

The selected weight is a sample maximizer, each coordinate is a measurable
function of the sample, and the event that it lies at `ℓ¹` distance at least
`ε` from a population maximizer is measurable. Its probability tends to `0`
whenever the population maximizer is unique in `ℓ¹`. Under the well-specified
finite mixture that uniqueness is the Gibbs theorem.

The argument does not integrate `exp((λ_max − λ_min)|x|)` and does not use
`(H − L)² / (4n) < 1`. Uniqueness remains a hypothesis when the marginal is
not the finite mixture. The set of all far maximizers is still controlled
only as an outer measure.
-/

namespace OracleLasso.NpmleMeasurableSelector

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory Filter
open scoped Topology

/-- The quadratic-penalty selector is a sample NPMLE. -/
theorem sampleNpmle_is_maximizer (s : Finset ℝ) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ) :
    IsSampleMax s n x (sampleNpmle s n x) :=
  sampleNpmle_isSampleMax hs hpos n x

/-- Each coordinate of the selector is a measurable function of the sample. -/
theorem measurable_sampleNpmle (s : Finset ℝ) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (lam : ℝ) :
    Measurable fun x : ℕ → ℝ => sampleNpmle s n x lam :=
  LeanWikiLib.Probability.LaplaceMixtureIdentifiability.measurable_sampleNpmle hs hpos n lam

/-- Samples whose selected NPMLE is at least `ε` from `w*` form a measurable set. -/
theorem measurable_sampleNpmle_far (s : Finset ℝ) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (wstar : ℝ → ℝ) (ε : ℝ) :
    MeasurableSet {x : ℕ → ℝ | ε ≤ l1On s (sampleNpmle s n x) wstar} :=
  measurableSet_sampleNpmle_far hs hpos n wstar ε

/-- The selected maximizer lies in every `ℓ¹` ball of the unique population
maximizer, in probability. -/
theorem sampleNpmle_close_in_probability {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (s : Finset ℝ) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (habs : Integrable (fun y : ℝ => |y|) Q) (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar)
    (hmax : ∀ w, isProbWeight s w → popLogLik Q s w ≤ popLogLik Q s wstar)
    (hunique : ∀ w, isProbWeight s w → popLogLik Q s w = popLogLik Q s wstar →
      l1On s w wstar = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal Q).real
        {x | ε ≤ l1On s (sampleNpmle s n x) wstar})
      atTop (𝓝 0) :=
  tendsto_measureReal_sampleNpmle_far hs hpos habs wstar hwstar hmax hunique hε

/-- The same convergence when the marginal is the finite Laplace mixture of `w*`. -/
theorem sampleNpmle_close_in_probability_of_wellSpecified (s : Finset ℝ)
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (laplaceMixtureLaw s wstar)).real
        {x | ε ≤ l1On s (sampleNpmle s n x) wstar})
      atTop (𝓝 0) :=
  tendsto_measureReal_sampleNpmle_far_of_wellSpecified hs hpos wstar hwstar hε

end OracleLasso.NpmleMeasurableSelector
