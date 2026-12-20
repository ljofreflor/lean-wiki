# Poisson mixture selection on a finite count window

Refs #5. Analytical proof developed for the variational prior question.
Source and audit revision `6fa1da91a35a7a916a96ca09f76672e72be358c4`. Local build and audit passed. Remote status tracked in the associated PR.

## Criterion and scope

Maximize the sum, over j = 0 through m with unit weights, of log integrals of exp(-x) x^j against a probability law on nonnegative real rates. Dropping j! changes the objective by a constant. The finite count window is a design choice. This is not the likelihood of a Poisson model conditioned on truncation. The theorem does not prescribe a reference measure or a rate grid. Positive finite predictive integrals are required.

## Dependency chain

Namespace `LeanWikiLib.Probability.PoissonMixtureSelection`.

1. `box_max` maximizes the continuous product of predictions on probability laws over [0,m+1]. A point mass at one witnesses positivity.
2. `tail_bound`, `score_of_segments` and `stationary` give the global first-order score certificate by clipping and testing atomic directions.
3. `equality_case` forces equal predictions and almost sure score contact for any equally good competitor. `contacts` applies Rolle repeatedly to a polynomial minus a multiple of exp. `gap_contacts` yields at most m+1 possible atoms. `measure_unique` identifies their masses by Vandermonde inversion.
4. `exists_unique_prior` gives existence and uniqueness among all valid laws on the nonnegative ray. `half_unique` identifies the point mass at 1/2 for m=1.
5. `step_exists` and `run_exists` ensure trajectories exist. At each iteration maximize likelihood jointly over the new rate and the step in [0,1]. `cluster_certificate` passes the atomic comparison to any cluster point. `common_limit` gives the same weak limit from every positive-likelihood start supported in [0,m+1].

This algorithm may add support. No convergence result for multiplicative EM, growing count windows, or model-independent objective prior follows. The prior can be degenerate.
