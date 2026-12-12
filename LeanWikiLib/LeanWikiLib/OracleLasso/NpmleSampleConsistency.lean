/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Probability.LaplaceMixtureUniformLLN

/-!
# Sample NPMLE consistency on a finite Laplace-rate grid

On the probability simplex of a finite rate grid, every weight is within
`2 (card − 1) / N` in `ℓ¹` of a net point. The empirical log-likelihood and the
truncated envelope obey the strong law. The envelope is of order `λ_max |x|`.

If the population log-likelihood has a unique maximizer, the outer measure of
the samples that admit a maximizer at `ℓ¹` distance at least `ε` from it tends
to `0`. Uniqueness is a hypothesis of this theorem. When the marginal is the
mixture of a probability weight on the same grid, that hypothesis is
`tendsto_measureReal_exists_farSampleMax_of_wellSpecified`. The argument does not integrate
`exp((λ_max − λ_min)|x|)` and does not use `(H − L)² / (4n) < 1`.
-/

namespace OracleLasso.NpmleSampleConsistency

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Probability.SimplexL1Net
open MeasureTheory Filter
open scoped Topology

/-- Finite `ℓ¹` net of the probability simplex. -/
theorem simplex_l1_net {ι : Type*} [Fintype ι] [Nonempty ι] {w : ι → ℝ}
    (hw : w ∈ probSimplex ι) {N : ℕ} (hN : 0 < N) :
    ∃ f ∈ simplexNetIdx N,
      ∑ i, |w i - simplexNetWeight N f i| ≤
        2 * ((Fintype.card ι - 1 : ℕ) : ℝ) / (N : ℝ) :=
  exists_simplexNet_l1 hw hN

/-- Strong law for the empirical log-likelihood at one weight. -/
theorem empiricalLog_slln {s : Finset ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hs : s.Nonempty) (w : ℝ → ℝ) (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w)
    (habs : Integrable (fun y : ℝ => |y|) Q) :
    ∀ᵐ x ∂(iidReal Q), Tendsto (fun n : ℕ => empiricalLogAvg s w n x) atTop
      (𝓝 (popLogLik Q s w)) :=
  ae_tendsto_empiricalLog hs w hpos hw habs

/-- Strong law for the truncated envelope. -/
theorem empiricalTrunc_slln {s : Finset ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (M : ℝ)
    (habs : Integrable (fun y : ℝ => |y|) Q) :
    ∀ᵐ x ∂(iidReal Q), Tendsto (fun n : ℕ => empiricalTruncAvg s hs M n x) atTop
      (𝓝 (popTrunc Q s hs M)) :=
  ae_tendsto_empiricalTrunc hs hpos M habs

/-- Off the `ℓ¹` ball about a unique population maximizer, the population
criterion drops by a fixed amount. -/
theorem popLogLik_gap_of_unique {s : Finset ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (habs : Integrable (fun y : ℝ => |y|) Q) (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar)
    (hmax : ∀ w, isProbWeight s w → popLogLik Q s w ≤ popLogLik Q s wstar)
    (hunique : ∀ w, isProbWeight s w → popLogLik Q s w = popLogLik Q s wstar →
      l1On s w wstar = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ w, isProbWeight s w → ε ≤ l1On s w wstar →
      popLogLik Q s w ≤ popLogLik Q s wstar - η :=
  exists_popLogLik_gap hs hpos habs wstar hwstar hmax hunique hε

/-- If the population log-likelihood has a unique maximizer, every sample
maximizer is close to it in probability. The conclusion is an outer-measure
bound: the set of samples that admit a far maximizer need not be measurable. -/
theorem sampleMax_close_in_probability {s : Finset ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (habs : Integrable (fun y : ℝ => |y|) Q) (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar)
    (hmax : ∀ w, isProbWeight s w → popLogLik Q s w ≤ popLogLik Q s wstar)
    (hunique : ∀ w, isProbWeight s w → popLogLik Q s w = popLogLik Q s wstar →
      l1On s w wstar = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal Q).real
        {x | ∃ w, IsSampleMax s n x w ∧ ε ≤ l1On s w wstar})
      atTop (𝓝 0) :=
  tendsto_measureReal_exists_farSampleMax hs hpos habs wstar hwstar hmax hunique hε

end OracleLasso.NpmleSampleConsistency
