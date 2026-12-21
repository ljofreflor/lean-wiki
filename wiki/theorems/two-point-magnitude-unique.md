# Theorem: Two-point magnitude fixed points under a tilted-variance bound

**Stable ID:** `thm:two-point-magnitude-unique`

## Statement

Let `φ` be the two-point EM weight with rates `0 < L ≤ H` and weight `q > 0`, and let `Var` be its size-biased variance, so `φ' = -Var`. For curvature `n > 0` and `0 < lo ≤ hi`, if

```
(q H / L) exp(-(H-L) lo) (H-L)² < n,
```

then `Var(t) < n` for every `t ≥ lo`. The residual `t ↦ t + φ(t)/n` is strictly increasing on `[lo, hi]`, and

```
F_z(t) = max(0, z - φ(t)/n)
```

has at most one fixed point in `[lo, hi]`. The same bound makes two active fixed points of the frozen orthogonal step

```
β ↦ softThreshold(φ(|β|)/n, Z)
```

coincide when both magnitudes lie in that interval.

If `Var < n` throughout `(0, z)`, the least fixed point obtained by iterating from `0` equals the greatest fixed point obtained by iterating from `z`. The Popoviciu gap `(H-L)²/(4n) < 1` is one sufficient condition for that global comparison. It is not required for the interval statement.

## Lean

Proved, no `sorry`:

- `LeanWikiLib.Optimization.TwoPointMagnitudeUnique.eq_of_magnitudeStep_twoPoint_fixed_of_expGap`
- `LeanWikiLib.Optimization.TwoPointMagnitudeUnique.eq_of_orthogonalMap_twoPoint_fixed_of_expGap`
- `LeanWikiLib.Optimization.TwoPointMagnitudeUnique.leastMagnitudeLimit_eq_greatest_twoPoint_of_var_lt`
- `LeanWikiLib.Optimization.TwoPointMagnitudeUnique.leastMagnitudeLimit_eq_greatest_twoPoint_of_gap`
- `GlmOracle.FrozenMagnitudeUnique.eq_of_emCoordTwoPoint_fixed_of_expGap`

Axiom audit: `propext`, `Classical.choice`, `Quot.sound`.

## Notes

An arbitrary antitone weight can have distinct least and greatest fixed points. Re-estimated `(L, H, q)` and a joint `(β, θ)` map without an A-window are not this theorem. The exponential tilt has not been checked on the oracle-scale active slab.
