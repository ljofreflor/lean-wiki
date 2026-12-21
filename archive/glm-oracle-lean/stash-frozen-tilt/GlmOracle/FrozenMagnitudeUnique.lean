/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import GlmOracle.EmContractivity
import LeanWikiLib.Optimization.TwoPointMagnitudeUnique
import Mathlib.Tactic

/-!
# Frozen coordinate fixed points under an exponential tilt

`emCoordTwoPoint` is the frozen two-point EM coordinate step. On an interval
of magnitudes where the exponential tilt of the size-biased variance lies
strictly below `n`, that step has at most one active fixed point.
`(H−L)²/(4n) < 1` is not required.

The same variance bound makes the least and greatest fixed points of the
monotone magnitude iteration agree; that statement is
`leastMagnitudeLimit_eq_greatest_twoPoint_of_var_lt`. Adaptive re-estimation
of `(L,H,q)` and the window-free joint `(β, θ)` map are not this theorem.
-/

namespace GlmOracle.FrozenMagnitudeUnique

open GlmOracle.EmContractivity
open LeanWikiLib.Optimization.TwoPointMagnitudeUnique
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open Real Set

theorem emCoordTwoPoint_eq_orthogonalMap
    (n L H q β Z : ℝ) :
    emCoordTwoPoint n L H q β Z =
      LeanWikiLib.Optimization.WeightedLassoStability.orthogonalMap n
        (twoPointWeight L H q |β|) Z := by
  rfl

/-- Active fixed points of the frozen coordinate step are unique past an
exponential-tilt threshold. -/
theorem eq_of_emCoordTwoPoint_fixed_of_expGap
    (n L H q Z lo hi β β' : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hH : 0 < H) (hLH : L ≤ H) (hq : 0 < q)
    (hlo0 : 0 ≤ lo) (hlo : 0 < lo)
    (hgap : (q * H / L) * exp (-(H - L) * lo) * (H - L) ^ 2 < n)
    (hβ : |β| ∈ Icc lo hi) (hβ' : |β'| ∈ Icc lo hi)
    (hfix : emCoordTwoPoint n L H q β Z = β)
    (hfix' : emCoordTwoPoint n L H q β' Z = β') :
    (0 ≤ Z → twoPointWeight L H q |β| < n * Z →
        twoPointWeight L H q |β'| < n * Z → β = β') ∧
    (Z < 0 → twoPointWeight L H q |β| < n * |Z| →
        twoPointWeight L H q |β'| < n * |Z| → β = β') :=
  eq_of_orthogonalMap_twoPoint_fixed_of_expGap n L H q Z lo hi β β'
    hn hL hH hLH hq hlo0 hlo hgap hβ hβ' hfix hfix'

end GlmOracle.FrozenMagnitudeUnique
