/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Probability.LaplaceGaussianConvolutionMisspec

/-!
# The unconvolved NPMLE criterion is misspecified for the Gaussian pilot

`sampleNpmle` maximizes the average log of the Laplace mixture density.
On the grid `{1, 3}`, with equal weights and an independent `N(0, 100)`,
the pure slow rate has strictly larger population log-likelihood than the
true weight. The true mixing weight is therefore not a maximizer, and
`sampleNpmle_close_in_probability` does not send the selector to those weights.

The comparison integrates a bounded log-density ratio. It does not integrate
`exp((λ_max − λ_min)|x|)` and does not use `(H − L)² / (4n) < 1`.
-/

namespace OracleLasso.NpmleGaussConvMisspec

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability

/-- Under the Gaussian convolution of the equal mixture on `{1, 3}`, the pure
slow rate beats the true weight for the unconvolved population log-likelihood. -/
theorem slowRate_beats_trueWeight_under_gaussConv :
    popLogLik misspecLaw misspecGrid misspecTrue <
      popLogLik misspecLaw misspecGrid misspecSlow :=
  popLogLik_lt_slow_of_gaussConv

/-- The true mixing weight is not the unique population maximizer of the
unconvolved log-likelihood under its Gaussian convolution. -/
theorem not_unique_popLogLik_maximizer_under_gaussConv :
    isProbWeight misspecGrid misspecTrue ∧ isProbWeight misspecGrid misspecSlow ∧
      0 < l1On misspecGrid misspecSlow misspecTrue ∧
      popLogLik misspecLaw misspecGrid misspecTrue <
        popLogLik misspecLaw misspecGrid misspecSlow :=
  not_popLogLik_unique_maximizer_of_gaussConv

end OracleLasso.NpmleGaussConvMisspec
