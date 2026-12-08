# Theorem: nonempty finite-sample inverse prior class

## Statement

For every `0 < r < d` and `0 < B < A < ∞` there exists a probability measure
`π` on `(0,∞)` such that the Laplace-rate EM weight
`w_π(t) = m₂(t)/m₁(t)` satisfies

```
w_π(r) ≥ A,    w_π(d) ≤ B.
```

A two-point measure with rates `0 < L < B < A < H` and odds
`q = π({H})/π({L})` is a feasibility witness whenever
`qLo(L,H,A,r) ≤ q ≤ qHi(L,H,B,d)`, and these bounds are compatible for all
sufficiently large `H`.

## Lean

- LeanWiki: `LeanWikiLib.Analysis.LaplaceTransform.Weight`
  (`weight_ge_iff_moment`, `twoPoint_odds_lower`, `twoPoint_odds_upper`)
- glm-oracle: `GlmOracle.PriorFeasibility.admissible_nonempty`

## Status

Proved (algebraic / two-point certificate). Measure-theoretic packaging of
general `π` and extreme-point uniqueness remain open.

## Novelty note

Finite-sample feasibility of oracle weight scales as a generalized moment
problem appears original relative to Zhang Bernstein (prescribed sequences)
and Polson–Scott (envelope duality). Literature audit ongoing
(Winkler / Lindsay / Bertsimas–Popescu).
