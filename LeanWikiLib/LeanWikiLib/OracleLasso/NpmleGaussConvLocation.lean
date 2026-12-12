/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureLocation

/-!
# Sample-mean centering of one shifted orthogonal pilot

`tendsto_measureReal_convSampleNpmle_of_shift` subtracts the true coefficient.
The sample mean of i.i.d. replicates from that one coefficient is a measurable
estimator of it. Subtracting the sample mean still sends `convSampleNpmle` to
the mixing weights in probability.

The image of that centering lies on the sum-zero hyperplane, so the argument
does not call the known-location theorem at a nonzero coefficient. One
observation centered by itself is not the centered law. The average of two
sample means from distinct coefficients converges to their midpoint, which is
neither coefficient.

The argument does not integrate `exp((λ_max − λ_min)|x|)` and does not use
`(H − L)² / (4n) < 1`.
-/

namespace OracleLasso.NpmleGaussConvLocation

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory Filter
open scoped Topology NNReal

/-- On a slab, the convolved log-density is Lipschitz in the location. -/
theorem convLog_location_lipschitz {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {M z z' : ℝ} (hz : |z| ≤ M) (hz' : |z'| ≤ M) :
    |Real.log (finiteLaplaceGaussMixture v s w z) -
        Real.log (finiteLaplaceGaussMixture v s w z')| ≤
      convLocConst v s hs M * |z - z'| :=
  abs_convLog_location_le hv hs hpos hw hz hz'

/-- A common shift of size at most `1` changes the empirical criterion by the
slab Lipschitz constant times that size, plus a multiple of the truncated envelope. -/
theorem empirical_shift_modulus {v : ℝ≥0} (hv : v ≠ 0) {n : ℕ} (hn : 0 < n)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {M : ℝ} (hM : 1 < M) {δ : ℝ} (hδ : |δ| ≤ 1)
    (x : ℕ → ℝ) :
    |convEmp v s w n (shiftSample δ x) - convEmp v s w n x| ≤
      convLocConst v s hs M * |δ| +
        (2 + 1 / (M - 1)) * convEmpTrunc v s hs (M - 1) n x :=
  convEmp_shift_abs_sub hv hn hs hpos hw hM hδ x

/-- The sample mean of the centered convolution converges almost surely to `0`. -/
theorem sampleMean_tendsto_zero {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) :
    ∀ᵐ x ∂(iidReal (laplaceGaussMixtureLaw v s w)),
      Tendsto (fun n => sampleMean n x) atTop (𝓝 0) :=
  ae_tendsto_sampleMean_centered hv hs hpos hw

/-- The sample mean of replicates from one coefficient converges almost surely to that coefficient. -/
theorem sampleMean_tendsto_coeff {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (μ : ℝ) :
    ∀ᵐ x ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)),
      Tendsto (fun n => sampleMean n x) atTop (𝓝 μ) :=
  ae_tendsto_sampleMean_shifted hv hs hpos hw μ

/-- Residuals after subtracting the sample mean sum to zero. -/
theorem centerByMean_sum_zero {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, centerByMean n x i = 0 :=
  sum_range_centerByMean hn x

/-- One observation centered by itself is not a draw from the centered law. -/
theorem one_observation_center_not_iid {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) :
    (iidReal (laplaceGaussMixtureLaw v s w)).map (centerByMean 1) ≠
      iidReal (laplaceGaussMixtureLaw v s w) :=
  not_map_centerByMean_one_eq_iid hv hs hpos hw

/-- Centering at the average of two coefficients restores the centered law
if and only if the coefficients agree. -/
theorem center_at_pooled_barycenter_eq_centered_iff {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (μ μ' : ℝ) :
    (shiftedLaplaceGaussMixtureLaw μ v s w).map (fun y => y - (μ + μ') / 2) =
        laplaceGaussMixtureLaw v s w ↔ μ = μ' :=
  center_at_pooledBarycenter_eq_centered_iff hv hs hpos hw μ μ'

/-- The midpoint of two distinct coefficients is neither coefficient. -/
theorem pooled_barycenter_ne_left {μ μ' : ℝ} (hμ : μ ≠ μ') : (μ + μ') / 2 ≠ μ :=
  pooledBarycenter_ne_left hμ

theorem pooled_barycenter_ne_right {μ μ' : ℝ} (hμ : μ ≠ μ') : (μ + μ') / 2 ≠ μ' :=
  pooledBarycenter_ne_right hμ

/-- The average of two sample means converges to the average of the two coefficients. -/
theorem pooledSampleMean_tendsto_barycenter {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (μ μ' : ℝ) :
    ∀ᵐ x ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)),
      ∀ᵐ x' ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w)),
        Tendsto (fun n => (sampleMean n x + sampleMean n x') / 2) atTop
          (𝓝 ((μ + μ') / 2)) :=
  ae_tendsto_pooledSampleMean hv hs hpos hw μ μ'

theorem not_tendsto_pooledSampleMean_left {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {μ μ' : ℝ} (hμ : μ ≠ μ') :
    ∀ᵐ x ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)),
      ∀ᵐ x' ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w)),
        ¬ Tendsto (fun n => (sampleMean n x + sampleMean n x') / 2) atTop (𝓝 μ) :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.not_tendsto_pooledSampleMean_left
    hv hs hpos hw hμ

theorem not_tendsto_pooledSampleMean_right {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {μ μ' : ℝ} (hμ : μ ≠ μ') :
    ∀ᵐ x ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)),
      ∀ᵐ x' ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w)),
        ¬ Tendsto (fun n => (sampleMean n x + sampleMean n x') / 2) atTop (𝓝 μ') :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.not_tendsto_pooledSampleMean_right
    hv hs hpos hw hμ

/-- After centering replicates of one coefficient by their sample mean,
`convSampleNpmle` converges in probability to the mixing weights. -/
theorem estimatedCenter_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (wstar : ℝ → ℝ)
    (hwstar : isProbWeight s wstar) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (centerByMean n x)) wstar})
      atTop (𝓝 0) :=
  tendsto_measureReal_convSampleNpmle_of_sampleMean hv hs hpos wstar hwstar μ hε

end OracleLasso.NpmleGaussConvLocation
