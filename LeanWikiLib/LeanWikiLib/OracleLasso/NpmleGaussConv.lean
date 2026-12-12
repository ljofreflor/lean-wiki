/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Probability.LaplaceGaussianConvolution
import LeanWikiLib.Probability.LaplaceGaussianConvolutionTail

/-!
# Identification of a finite Laplace mixer after Gaussian convolution

The orthogonal pilot marginal is the Laplace mixture convolved with `N(0, v)`,
`v > 0`. Completing the square leaves the exponential tail `exp(-λ z)` with
prefactor `exp(v λ² / 2)`. On any finite set of positive rates, that convolved
density determines the weights, including when the two supports are not known
to coincide.

This is population identification of the pilot kernel. It is not convergence
in probability of a sample NPMLE.
-/

namespace OracleLasso.NpmleGaussConv

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open Filter
open Finset
open scoped Topology NNReal

/-- On one fixed finite grid of positive rates, the Gaussian convolution
determines the weights. -/
theorem fixedGrid_gaussConv_weights_identified (v : ℝ≥0) (s : Finset ℝ) (w w' : ℝ → ℝ)
    (hv : v ≠ 0) (hpos : ∀ lam ∈ s, 0 < lam)
    (hEq : ∀ z, finiteLaplaceGaussMixture v s w z = finiteLaplaceGaussMixture v s w' z) :
    ∀ lam ∈ s, w lam = w' lam :=
  finiteLaplaceGaussMixture_weight_unique s w w' hv hpos hEq

/-- Two finitely supported positive-rate mixers that induce the same Gaussian
convolution agree at every rate. -/
theorem arbitraryFiniteLaplaceMixer_gaussConv_identified
    (v : ℝ≥0) (s t : Finset ℝ) (w z : ℝ → ℝ) (hv : v ≠ 0)
    (hw0 : ∀ lam, lam ∉ s → w lam = 0) (hz0 : ∀ lam, lam ∉ t → z lam = 0)
    (hpos : ∀ lam ∈ s ∪ t, 0 < lam)
    (hEq : ∀ y, finiteLaplaceGaussMixture v s w y = finiteLaplaceGaussMixture v t z y) :
    ∀ lam, w lam = z lam :=
  finiteLaplaceGauss_weight_unique_support s t w z hv hw0 hz0 hpos hEq

/-- Below the slowest rate, scaling the convolved density sends it to `0`. -/
theorem scaled_gaussConv_vanishes_below_slowest (v : ℝ≥0) {lam α : ℝ}
    (hv : v ≠ 0) (hlam : 0 < lam) (hα : α < lam) :
    Filter.Tendsto (fun z : ℝ => Real.exp (α * z) * laplaceGaussConv v lam z)
      Filter.atTop (nhds 0) :=
  tendsto_scaled_conv_below hv hlam hα

/-- At a component rate, scaling the convolved density recovers
`(λ/2) exp(v λ² / 2)`. -/
theorem scaled_gaussConv_at_rate (v : ℝ≥0) {lam : ℝ} (hv : v ≠ 0) (hlam : 0 < lam) :
    Filter.Tendsto (fun z : ℝ => Real.exp (lam * z) * laplaceGaussConv v lam z)
      Filter.atTop (nhds ((lam / 2) * Real.exp ((v : ℝ) * lam ^ 2 / 2))) :=
  tendsto_scaled_conv_at hv hlam

/-- Above the component rate, scaling the convolved density sends it to `+∞`. -/
theorem scaled_gaussConv_diverges_above_rate (v : ℝ≥0) {lam α : ℝ}
    (hv : v ≠ 0) (hlam : 0 < lam) (hα : lam < α) :
    Filter.Tendsto (fun z : ℝ => Real.exp (α * z) * laplaceGaussConv v lam z)
      Filter.atTop Filter.atTop :=
  tendsto_scaled_conv_above hv hlam hα

/-- Above the slowest rate, a nonnegative mixer with positive mass there sends
the scaled convolved density to `+∞`. -/
theorem scaled_gaussMixture_diverges_above_slowest (v : ℝ≥0) (s : Finset ℝ) (w : ℝ → ℝ)
    {lam0 α : ℝ} (hv : v ≠ 0) (hlam0 : lam0 ∈ s) (hmin : ∀ lam ∈ s, lam0 ≤ lam)
    (hα : lam0 < α) (hpos : ∀ lam ∈ s, 0 < lam) (hw : ∀ lam ∈ s, 0 ≤ w lam)
    (hw0 : 0 < w lam0) :
    Filter.Tendsto (fun z : ℝ => Real.exp (α * z) * finiteLaplaceGaussMixture v s w z)
      Filter.atTop Filter.atTop :=
  tendsto_scaled_gaussMixture_above s w hv hlam0 hmin hα hpos hw hw0

end OracleLasso.NpmleGaussConv
