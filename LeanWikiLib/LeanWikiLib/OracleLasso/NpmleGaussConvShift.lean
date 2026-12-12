/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureShift

/-!
# Likelihood of rate weights in a shifted orthogonal pilot

`laplaceGaussMixtureLaw` is the pilot law only at a zero coefficient. Its
barycenter is `0`. At a coefficient `μ` the pilot is the translate of that law,
and the barycenter is `μ`. A nonzero coefficient is therefore not the centered
law. Subtracting `μ` restores it.

The population integral of `log (finiteLaplaceGaussMixture v s w (· - μ))`
against the shifted law is the centered population log-likelihood. Gibbs'
inequality and `ℓ¹` uniqueness transfer. `convSampleNpmle`, applied to the
sample centered by `μ`, maximizes the shifted empirical criterion and converges
in probability to the mixing weights.

The argument does not integrate `exp((λ_max − λ_min)|x|)` and does not use
`(H − L)² / (4n) < 1`.
-/

namespace OracleLasso.NpmleGaussConvShift

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory Filter
open scoped Topology NNReal

/-- The barycenter of the centered convolution is zero. -/
theorem centeredPilot_mean_zero {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) :
    ∫ y, y ∂(laplaceGaussMixtureLaw v s w) = 0 :=
  integral_id_laplaceGaussMixtureLaw hv hs hpos hw

/-- The barycenter of the pilot at coefficient `μ` is `μ`. -/
theorem shiftedPilot_mean_eq_coeff {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (μ : ℝ) :
    ∫ y, y ∂(shiftedLaplaceGaussMixtureLaw μ v s w) = μ :=
  integral_id_shiftedLaplaceGaussMixtureLaw hv hs hpos hw μ

/-- The centered law is the pilot law if and only if the coefficient is zero. -/
theorem shiftedPilotLaw_eq_centered_iff {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (μ : ℝ) :
    shiftedLaplaceGaussMixtureLaw μ v s w = laplaceGaussMixtureLaw v s w ↔ μ = 0 :=
  shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw μ

/-- The shifted pilot is Lebesgue measure with the translated convolved density. -/
theorem shiftedPilotLaw_eq_withDensity {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (μ : ℝ) :
    shiftedLaplaceGaussMixtureLaw μ v s w =
      (MeasureTheory.volume : Measure ℝ).withDensity fun z =>
        ENNReal.ofReal (finiteLaplaceGaussMixture v s w (z - μ)) :=
  shiftedLaplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw μ

/-- A known coefficient does not change identification of the rate weights. -/
theorem shiftedPilot_weight_unique {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hpos : ∀ lam ∈ s, 0 < lam) {w w' : ℝ → ℝ} (μ : ℝ)
    (hEq : ∀ z, finiteLaplaceGaussMixture v s w (z - μ) =
      finiteLaplaceGaussMixture v s w' (z - μ)) :
    ∀ lam ∈ s, w lam = w' lam :=
  shiftedLaplaceGaussMixture_weight_unique hv hpos μ hEq

/-- Equal shifted pilot laws have the same coefficient and the same weights. -/
theorem shiftedPilotLaw_identifies {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {μ μ' : ℝ} {w w' : ℝ → ℝ}
    (hw : isProbWeight s w) (hw' : isProbWeight s w')
    (h : shiftedLaplaceGaussMixtureLaw μ v s w = shiftedLaplaceGaussMixtureLaw μ' v s w') :
    μ = μ' ∧ ∀ lam ∈ s, w lam = w' lam :=
  shiftedLaplaceGaussMixtureLaw_injective hv hs hpos hw hw' h

/-- Under the shifted true pilot, every other probability weight has smaller or
equal population log-likelihood. -/
theorem shiftedPopulationLogLik_le {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {wstar w : ℝ → ℝ}
    (hwstar : isProbWeight s wstar) (hw : isProbWeight s w) (μ : ℝ) :
    shiftedConvPopLogLik μ v (shiftedLaplaceGaussMixtureLaw μ v s wstar) s w ≤
      shiftedConvPopLogLik μ v (shiftedLaplaceGaussMixtureLaw μ v s wstar) s wstar :=
  shiftedConvPopLogLik_le_of_wellSpecified hv hs hpos hwstar hw μ

/-- Equal shifted population log-likelihoods force `ℓ¹` distance zero. -/
theorem shiftedPopulationMaximizer_l1_unique {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {wstar w : ℝ → ℝ}
    (hwstar : isProbWeight s wstar) (hw : isProbWeight s w) (μ : ℝ)
    (heq : shiftedConvPopLogLik μ v (shiftedLaplaceGaussMixtureLaw μ v s wstar) s w =
      shiftedConvPopLogLik μ v (shiftedLaplaceGaussMixtureLaw μ v s wstar) s wstar) :
    l1On s w wstar = 0 :=
  l1On_eq_zero_of_shiftedConvPopLogLik_eq hv hs hpos hwstar hw μ heq

/-- The shifted population log-likelihood separates probability weights by `ℓ¹`. -/
theorem shiftedPopLogLik_eq_iff {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {wstar w : ℝ → ℝ}
    (hwstar : isProbWeight s wstar) (hw : isProbWeight s w) (μ : ℝ) :
    shiftedConvPopLogLik μ v (shiftedLaplaceGaussMixtureLaw μ v s wstar) s w =
        shiftedConvPopLogLik μ v (shiftedLaplaceGaussMixtureLaw μ v s wstar) s wstar ↔
      l1On s w wstar = 0 :=
  shiftedConvPopLogLik_eq_iff_l1On_eq_zero hv hs hpos hwstar hw μ

/-- Centering by the coefficient turns the convolved selector into a maximizer
of the shifted empirical log-likelihood. -/
theorem centeredNpmle_is_shifted_maximizer {v : ℝ≥0} [NeZero v] {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (μ : ℝ) (n : ℕ) (x : ℕ → ℝ) :
    IsShiftedConvSampleMax μ v s n x
      (convSampleNpmle (v := v) s n (centerPilot μ x)) :=
  convSampleNpmle_isShiftedSampleMax hs hpos μ n x

/-- After centering by the true coefficient, the selector converges in probability
to the mixing weights. -/
theorem shiftedSampleNpmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (wstar : ℝ → ℝ)
    (hwstar : isProbWeight s wstar) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (centerPilot μ x)) wstar})
      atTop (𝓝 0) := by
  have : NeZero v := ⟨hv⟩
  exact tendsto_measureReal_convSampleNpmle_of_shift hv hs hpos wstar hwstar μ hε

end OracleLasso.NpmleGaussConvShift
