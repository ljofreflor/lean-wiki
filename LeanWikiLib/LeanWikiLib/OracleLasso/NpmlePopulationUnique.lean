/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Probability.LaplaceMixturePopulationGibbs

/-!
# Uniqueness of the population NPMLE on a finite Laplace grid

When the observations are drawn from a probability weight `w*` on the same
finite grid of positive Laplace rates, Gibbs' inequality makes `w*` a maximizer
of the population log-likelihood. Equal values force the mixture densities to
agree, and a finite Laplace mixture is determined by its density, so the `ℓ¹`
distance is zero.

That discharges the uniqueness hypothesis of the sample-consistency theorem.
The argument does not integrate `exp((λ_max − λ_min)|x|)` and does not use
`(H − L)² / (4n) < 1`. The sample conclusion remains an outer-measure bound.
-/

namespace OracleLasso.NpmlePopulationUnique

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory Filter
open scoped Topology

/-- Under the true mixture, every other probability weight has smaller or equal
population log-likelihood. -/
theorem populationLogLik_le (s : Finset ℝ) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {wstar w : ℝ → ℝ} (hwstar : isProbWeight s wstar) (hw : isProbWeight s w) :
    popLogLik (laplaceMixtureLaw s wstar) s w ≤
      popLogLik (laplaceMixtureLaw s wstar) s wstar :=
  popLogLik_le_of_wellSpecified hs hpos hwstar hw

/-- Equal population log-likelihoods under the true mixture force `ℓ¹` distance zero. -/
theorem populationMaximizer_l1_unique (s : Finset ℝ) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {wstar w : ℝ → ℝ}
    (hwstar : isProbWeight s wstar) (hw : isProbWeight s w)
    (heq : popLogLik (laplaceMixtureLaw s wstar) s w =
      popLogLik (laplaceMixtureLaw s wstar) s wstar) :
    l1On s w wstar = 0 :=
  l1On_eq_zero_of_popLogLik_eq hs hpos hwstar hw heq

/-- The population log-likelihood separates probability weights exactly by `ℓ¹`. -/
theorem popLogLik_eq_iff (s : Finset ℝ) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {wstar w : ℝ → ℝ} (hwstar : isProbWeight s wstar) (hw : isProbWeight s w) :
    popLogLik (laplaceMixtureLaw s wstar) s w =
      popLogLik (laplaceMixtureLaw s wstar) s wstar ↔
        l1On s w wstar = 0 :=
  popLogLik_eq_iff_l1On_eq_zero hs hpos hwstar hw

/-- Sample NPMLE consistency for a well-specified finite Laplace mixture.
The bad set is measured by outer measure. -/
theorem sampleMax_close_in_probability_of_wellSpecified (s : Finset ℝ)
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (laplaceMixtureLaw s wstar)).real
        {x | ∃ w, IsSampleMax s n x w ∧ ε ≤ l1On s w wstar})
      atTop (𝓝 0) :=
  tendsto_measureReal_exists_farSampleMax_of_wellSpecified hs hpos wstar hwstar hε

end OracleLasso.NpmlePopulationUnique
