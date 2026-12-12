/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureSplit

/-!
# Split-sample location for one replicate of one coefficient

`centerByMean` reads the observation it centers. `splitPilot n` is the mean of
coordinates `n, …, 2n − 1`, so it does not read the held-out block
`0, …, n − 1`. Those coordinates are further replicates of the same
coefficient, not a different active `β⁰_j`.

One held-out residual, centered by that pilot, converges in distribution to a
centered draw. `convSampleNpmle` on the held-out block converges in probability
to the mixing weights. The argument rebuilds the finite-net strong law on the
centered law and transports it by `splitCenter_centerPilot`. It does not call
`tendsto_measureReal_convSampleNpmle_of_pilot` at a nonzero coefficient.

A single coordinate does not converge to the coefficient. Centering one
observation by the sample mean of a different coefficient produces the
convolution shifted by the gap of the two coefficients, which is the centered
law only when the coefficients agree.

The argument does not integrate `exp((λ_max − λ_min)|x|)` and does not use
`(H − L)² / (4n) < 1`.
-/

namespace OracleLasso.NpmleGaussConvSplit

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology NNReal

/-- Changing a held-out coordinate does not change the split pilot. -/
theorem splitPilot_ignores_heldOut {n i : ℕ} (hi : i < n) (x : ℕ → ℝ) (a : ℝ) :
    splitPilot n (Function.update x i a) = splitPilot n x :=
  splitPilot_update_head hi x a

/-- The split pilot is not the held-out coordinate. -/
theorem splitPilot_not_heldOut_coord {n : ℕ} (hn : 0 < n) :
    ¬ ∀ x : ℕ → ℝ, splitPilot n x = x 0 :=
  not_splitPilot_eq_coord hn

/-- The split location of one observation is not self-centering. -/
theorem heldOut_ne_self_center :
    heldOut 1 (Function.update (fun _ : ℕ => (0 : ℝ)) 0 1) ≠
      centerByMean 1 (Function.update (fun _ : ℕ => (0 : ℝ)) 0 1) 0 :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.heldOut_ne_self_center

/-- The split pilot of the centered convolution converges almost surely to `0`. -/
theorem splitPilot_tendsto_zero {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) :
    ∀ᵐ x ∂(iidReal (laplaceGaussMixtureLaw v s w)),
      Tendsto (fun n => splitPilot n x) atTop (𝓝 0) :=
  ae_tendsto_splitPilot_centered hv hs hpos hw

/-- The split pilot of one coefficient converges almost surely to that coefficient. -/
theorem splitPilot_tendsto_coeff {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (μ : ℝ) :
    ∀ᵐ x ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)),
      Tendsto (fun n => splitPilot n x) atTop (𝓝 μ) :=
  ae_tendsto_splitPilot_shifted hv hs hpos hw μ

/-- The pilot error tends to zero in probability. -/
theorem splitPilot_error_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)).real
        {x | ε ≤ |splitPilot n x - μ|}) atTop (𝓝 0) :=
  tendsto_measureReal_splitPilot_away hv hs hpos hw μ hε

/-- One coordinate, held fixed as the sample size grows, does not converge to the coefficient. -/
theorem oneCoord_not_consistent_location {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (μ : ℝ) (i : ℕ) :
    ¬ ∀ᵐ x ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)),
        Tendsto (fun _ : ℕ => x i) atTop (𝓝 μ) :=
  not_ae_const_coord_tendsto_coeff hv hs hpos hw μ i

/-- Subtracting the coefficient from one coordinate restores the centered law. -/
theorem heldOut_limit_law_centered {v : ℝ≥0} {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) :
    (iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)).map (fun x => x 0 - μ) =
      laplaceGaussMixtureLaw v s w :=
  map_coord_sub_coeff hs hpos hw μ

/-- One held-out replicate, centered by the split pilot of the same coefficient,
converges in distribution to a centered draw. -/
theorem heldOut_tendstoInDistribution_centered {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (μ : ℝ)
    [IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w)] :
    TendstoInDistribution (fun n : ℕ => heldOut n) atTop (fun x : ℕ → ℝ => x 0 - μ)
      (fun _ : ℕ => iidReal (shiftedLaplaceGaussMixtureLaw μ v s w))
      (iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)) :=
  tendstoInDistribution_heldOut_splitPilot hv hs hpos hw μ

/-- Centering one observation by another coefficient produces the convolution
shifted by the gap of the two coefficients. -/
theorem crossHeldOut_limit_law_gap {v : ℝ≥0} {s : Finset ℝ} (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ μ' : ℝ) :
    ((iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)).prod
        (iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w))).map
      (fun p => p.1 0 - μ') =
      shiftedLaplaceGaussMixtureLaw (μ - μ') v s w :=
  map_crossHeldOut_limit hs hpos hw μ μ'

/-- A pilot from a different coefficient does not restore the centered law. -/
theorem crossHeldOut_limit_ne_centered {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) {μ μ' : ℝ} (hμ : μ ≠ μ') :
    ((iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)).prod
        (iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w))).map
      (fun p => p.1 0 - μ') ≠
      laplaceGaussMixtureLaw v s w :=
  LeanWikiLib.Probability.LaplaceGaussianConvolution.crossHeldOut_limit_ne_centered
    hv hs hpos hw hμ

/-- Centering one observation by the sample mean of a different coefficient
converges in distribution to the convolution shifted by `μ − μ'`. -/
theorem crossHeldOut_tendstoInDistribution_gap {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (hw : isProbWeight s w) (μ μ' : ℝ)
    [IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w)]
    [IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ' v s w)] :
    TendstoInDistribution (fun n : ℕ => crossHeldOut n) atTop
      (fun p : (ℕ → ℝ) × (ℕ → ℝ) => p.1 0 - μ')
      (fun _ : ℕ => (iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)).prod
        (iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w)))
      ((iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)).prod
        (iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w))) :=
  tendstoInDistribution_crossHeldOut hv hs hpos hw μ μ'

/-- After centering the held-out block by the split pilot, `convSampleNpmle`
converges in probability to the mixing weights. -/
theorem splitCenter_npmle_close_in_probability {v : ℝ≥0} (hv : v ≠ 0) {s : Finset ℝ}
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (wstar : ℝ → ℝ)
    (hwstar : isProbWeight s wstar) (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (splitCenter n x)) wstar})
      atTop (𝓝 0) :=
  tendsto_measureReal_convSampleNpmle_of_splitPilot hv hs hpos wstar hwstar μ hε

end OracleLasso.NpmleGaussConvSplit
