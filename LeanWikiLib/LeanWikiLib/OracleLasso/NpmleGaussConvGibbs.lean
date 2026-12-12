/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureMeasurableArgmax

/-!
# Convolved population maximizer and measurable sample selector

`sampleNpmle` maximizes the unconvolved Laplace density. Under a Gaussian
convolution that criterion does not have the true mixing weight as its unique
maximizer. The criterion here is the average of
`log (finiteLaplaceGaussMixture v s w)`.

Gibbs' inequality makes the true weight the unique maximizer of that integral
under `laplaceGaussMixtureLaw`. `convSampleNpmle` selects one maximizer of the
corresponding empirical average. Its coordinates are measurable, the far event
is measurable, and that event has probability tending to `0` under the pilot
kernel.

The argument does not integrate `exp((λ_max − λ_min)|x|)` and does not use
`(H − L)² / (4n) < 1`.
-/

namespace OracleLasso.NpmleGaussConvGibbs

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory Filter
open scoped Topology NNReal

/-- Under the convolved true mixture, every other probability weight has
smaller or equal population log-likelihood. -/
theorem convPopulationLogLik_le {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {wstar w : ℝ → ℝ}
    (hwstar : isProbWeight s wstar) (hw : isProbWeight s w) :
    convPopLogLik v (laplaceGaussMixtureLaw v s wstar) s w ≤
      convPopLogLik v (laplaceGaussMixtureLaw v s wstar) s wstar :=
  convPopLogLik_le_of_wellSpecified hv hs hpos hwstar hw

/-- Equal convolved population log-likelihoods force `ℓ¹` distance zero. -/
theorem convPopulationMaximizer_l1_unique {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {wstar w : ℝ → ℝ}
    (hwstar : isProbWeight s wstar) (hw : isProbWeight s w)
    (heq : convPopLogLik v (laplaceGaussMixtureLaw v s wstar) s w =
      convPopLogLik v (laplaceGaussMixtureLaw v s wstar) s wstar) :
    l1On s w wstar = 0 :=
  l1On_eq_zero_of_convPopLogLik_eq hv hs hpos hwstar hw heq

/-- The convolved population log-likelihood separates probability weights by `ℓ¹`. -/
theorem convPopLogLik_eq_iff {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {wstar w : ℝ → ℝ}
    (hwstar : isProbWeight s wstar) (hw : isProbWeight s w) :
    convPopLogLik v (laplaceGaussMixtureLaw v s wstar) s w =
      convPopLogLik v (laplaceGaussMixtureLaw v s wstar) s wstar ↔
        l1On s w wstar = 0 :=
  convPopLogLik_eq_iff_l1On_eq_zero hv hs hpos hwstar hw

/-- Outer measure of samples that admit a far convolved maximizer, under the pilot. -/
theorem convSampleMax_close_in_probability_of_pilot {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (laplaceGaussMixtureLaw v s wstar)).real
        {x | ∃ w, IsConvSampleMax v s n x w ∧ ε ≤ l1On s w wstar})
      atTop (𝓝 0) :=
  tendsto_measureReal_exists_farConvMax_of_pilot hv hs hpos wstar hwstar hε

/-- The quadratic-penalty selector is a maximizer of the convolved empirical criterion. -/
theorem convSampleNpmle_is_maximizer {v : ℝ≥0} [NeZero v] {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (x : ℕ → ℝ) :
    IsConvSampleMax v s n x (convSampleNpmle (v := v) s n x) :=
  convSampleNpmle_isSampleMax hs hpos n x

/-- Each coordinate of the convolved selector is a measurable function of the sample. -/
theorem measurable_convSampleNpmle {v : ℝ≥0} [NeZero v] {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (lam : ℝ) :
    Measurable fun x : ℕ → ℝ => convSampleNpmle (v := v) s n x lam :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.measurable_convSampleNpmle hs hpos n lam

/-- Samples whose selected convolved NPMLE is at least `ε` from `w*` form a measurable set. -/
theorem measurable_convSampleNpmle_far {v : ℝ≥0} [NeZero v] {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (wstar : ℝ → ℝ) (ε : ℝ) :
    MeasurableSet {x : ℕ → ℝ | ε ≤ l1On s (convSampleNpmle (v := v) s n x) wstar} :=
  measurableSet_convSampleNpmle_far hs hpos n wstar ε

/-- The selected convolved maximizer lies in every `ℓ¹` ball of a unique population
maximizer, in probability. -/
theorem convSampleNpmle_close_in_probability {v : ℝ≥0} [NeZero v] {s : Finset ℝ}
    {Q : Measure ℝ} [IsProbabilityMeasure Q] (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (habs : Integrable (fun y : ℝ => |y|) Q)
    (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar)
    (hmax : ∀ w, isProbWeight s w → convPopLogLik v Q s w ≤ convPopLogLik v Q s wstar)
    (hunique : ∀ w, isProbWeight s w →
      convPopLogLik v Q s w = convPopLogLik v Q s wstar → l1On s w wstar = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal Q).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n x) wstar})
      atTop (𝓝 0) :=
  tendsto_measureReal_convSampleNpmle_far hs hpos habs wstar hwstar hmax hunique hε

/-- Under the pilot convolution, the selector converges in probability to the true weights. -/
theorem convSampleNpmle_close_in_probability_of_pilot {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (laplaceGaussMixtureLaw v s wstar)).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n x) wstar})
      atTop (𝓝 0) :=
  tendsto_measureReal_convSampleNpmle_of_pilot hv hs hpos wstar hwstar hε

end OracleLasso.NpmleGaussConvGibbs
