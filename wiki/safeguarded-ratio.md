# Safeguarded fractional iteration

Refs #50. LeanWikiLib.Optimization.SafeguardedRatio at 2cc1cc3138b33014108cc881adb94fb66e890e55.
The parametric residual is due to W. Dinkelbach (1967), [On Nonlinear Fractional Programming](https://doi.org/10.1287/mnsc.13.7.492).

Start with a positive lower bound q₀ on the attained optimum R of N/D.
Assume N ≤ M and D ≥ 1. At step k compare the proposed residual N − qₖ D
to that of an optimizer, allowing a nonnegative error eₖ tending to zero.
Update q by taking the greater of its old value and the proposed ratio.

- `residual_of_perturbation` bounds the error by a one-sided perturbation advantage plus solver tolerance.
- `gap_bound` gives q₀(R − qₖ) ≤ (M + eₖ)(qₖ₊₁ − qₖ) + q₀ eₖ.
- `scores` gives convergence of both the running maximum and raw ratios.
- `identified_limit` transfers convergence using a subsequence criterion.
- `adaptive` combines the results and gives strict positivity whenever eₖ < q₀.

The subsequence criterion and optimizer existence must be proved for each application.
An adaptive score alone does not imply small error. No differentiability in the observations is assumed or concluded.

All five declarations compiled and passed the local transitive audit. Remote verification tracked on the linked PR.
