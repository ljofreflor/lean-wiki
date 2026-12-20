# Normal–Laplace likelihood ratio

[Issue #5](https://github.com/ljofreflor/lean-wiki/issues/5) · [Kernel prerequisites](https://github.com/ljofreflor/lean-wiki/pull/39)

Module `LeanWikiLib.Probability.NormalLaplaceJensen` at e56ec71f00469f40da5f4e9a3e0e9abca5576045. All declarations below belong to `LeanWikiLib.Probability.LaplaceGaussianConvolution`.

For real n > 0, rate λ > 0 and z real, let φ be the centered Gaussian density with variance 1/n and let K be its convolution with the centered Laplace rate density.

1. `integral_sq_mul_laplaceRateKernel` evaluates the second moment as 2/λ² by reducing the even integral to the positive half-line and applying the Gamma integral. `integrable_sq_mul_laplaceRateKernel` follows because a nonzero Bochner integral implies integrability.
2. `gaussianPDFReal_shift_invSampleSize` writes φ(z−y) as φ(z) exp(q), with q = nzy − ny²/2.
3. `normalLaplaceKernel_jensen_mul` integrates the supporting tangent exp(m)(1 + q − m) at m = −n/λ². Its integral against the Laplace density is exp(m) by normalization and the first two moments. The original convolution gives integrability on the upper side.
4. `normalLaplaceKernel_jensen` divides by φ(z) > 0 to obtain K(z,λ)/φ(z) ≥ exp(−n/λ²).
5. `normalLaplaceKernel_witness_log` gives log((1/n) K(z,L) + (1−1/n) K(z,n)) ≥ log φ(z) − 3/n for n ≥ 2 and L > 0.

The [audit](../../LeanWikiLib/LeanWikiLib/AxiomAuditNormalLaplaceJensen.lean) at b0b895f807af177e0b5a1e0da5edd88d1bf51138 returned only propext, Classical.choice and Quot.sound locally for each declaration. See the delivery PR for remote checks.

The finite sum over null observations, uniform signal bound and hyperprior contribution remain to assemble the objective comparison. Learning rates, support recovery and active normality are separate obligations.
