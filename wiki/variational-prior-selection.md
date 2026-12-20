# Moment-constrained Laplace prior selection

Refs #5. Original analytical argument. Proof and audit revision `93552802efa0e02c6ca5f9f99930e606cdc21fc7`.
Local targeted build and audit passed. Remote validation is tracked on the PR.

## Formal statements

* `LeanWikiLib.Optimization.SimplexSelection.unique_min`, `run_exists`, `gap_rate`, `tendsto_min`.
* `LeanWikiLib.OracleLasso.VariationalPrior.exists_grid`, `unique_prior`, `from_any_start`, `weight_regions`, `support_bias`, `active_limit`, `measurable_success`, `gaussian_selection`.

On a fixed finite grid of positive rates, choose the mass vector minimizing the collision probability sum of squared masses. This is a modeling choice depending on the grid. Repeating a rate changes the criterion. On a fixed simplex it also minimizes squared distance to uniform weights.

For a budget C and pilot magnitude t, use the signed moment
`sum_i w_i l_i (l_i - C) exp((C-l_i)t)`. Each summand is nonincreasing. Its sum has the sign of the tilted EM weight minus C. Require nonnegative score at (A,r) and nonpositive score at (B,d). The feasible simplex is compact and convex. For 0 < r < d and 0 < B < A a two-rate grid exists by OracleMomentProblem. An arbitrary prescribed grid still needs feasibility.

The midpoint identity gives uniqueness. A linear minimizer on the feasible set exists at each iteration. Frank–Wolfe with step 2/(k+2) reduces the energy gap to at most 8/(k+2) independently of the feasible start or tie choices. This bound concerns optimization on a fixed grid.

For Z = beta + independent N(0,1/n) noise use one soft threshold with penalty w(|Z|)/n. Assume p tends to infinity, n positive, p at least two and eventually

* r at least sqrt(2(1+delta) log(p)/n) for fixed delta > 0,
* n r ≤ A, B < n d and every nonzero magnitude at least r+d.

The simultaneous Gaussian noise bound gives exact support with probability tending to one for **any** deterministic feasible weights, even before optimization converges. Active shrinkage on the separated region is bounded by B/n, hence negligible at root-n scale if B/sqrt(n) tends to zero.

## Scope

No response enters the criterion when grids and budgets are fixed in advance. This does not prove that data-dependent EM forgets its initialization, uniqueness over continuous measures, Poisson mixture convergence, joint active asymptotic normality or general-design oracle properties. The choice of the budgets and the signal condition remain explicit. The audit module prints all 32 declarations.
