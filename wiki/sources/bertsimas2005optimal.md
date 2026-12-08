# Bertsimas–Popescu (2005): Optimal inequalities via convex optimization

- Bertsimas, D. & Popescu, I. (2005). Optimal inequalities in probability theory:
  a convex optimization approach. *SIAM J. Optim.* 15(3):780–804.
  DOI [10.1137/S1052623401399903](https://doi.org/10.1137/S1052623401399903)
- Local PDF: `sources/arxiv/bertsimas2005optimal.pdf` (MIT author copy)
- Status: acquired; partial digest

## Abstract claim

Tight bounds on `P(X ∈ S)` given up to `k`th-order **polynomial** moments, via
semidefinite / convex optimization. Extremal distributions characterized;
complexity results (NP-hard for large `k`).

## Role for glm-oracle

Supplies primal–dual / extremal-measure intuition for generalized moment
problems. **Not directly transferable**: our oracle kernels are
`λ(λ−C) e^{-tλ}` (exponential), not polynomials. SDP representability of
polynomial moment cones does not automatically apply.

Use as:

* conceptual duality template (primal over measures / dual over test functions);
* reminder that extremal measures for finitely many moment constraints are
  discrete;
* warning against claiming SDP algorithms for the inverse-prior class without
  a representability proof.

## Formalization frontier

- Dual certificates for exponential-kernel moment inequalities.
- Relationship to Winkler extreme points under inequality constraints.
- Do **not** import polynomial SDP results as axioms for `𝒜(r,d,A,B)`.
