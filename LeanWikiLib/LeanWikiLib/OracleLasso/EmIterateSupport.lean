/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.EmContractivity
import LeanWikiLib.OracleLasso.EmWeightBridge
import LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
import Mathlib.Tactic

/-!
# Fixed-pilot EM iterates → eventual support identification

Packages Banach convergence of the orthogonal two-point coordinate map
(`EmContractivity`) with the weight-bridge transfer (`EmWeightBridge`).

Under `(H−L)²/(4n) < 1` and a positive selection margin at the fixed-point
weight, soft-threshold support of the endogenous weights eventually matches
the fixed-point support.

This is **algorithmic** pathwise identification for fixed pilot `Z` and fixed
mixer `(L,H,q)`. It is not statistical concentration of learned hyperparameters.
-/

namespace OracleLasso.EmIterateSupport

open OracleLasso.EmContractivity
open OracleLasso.EmWeightBridge
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open LeanWikiLib.Optimization.WeightedLassoStability
open Filter Topology Real

/-- Fixed point of the orthogonal two-point EM coordinate map. -/
noncomputable def emCoordFixedPoint
    (n L H q Z : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hcontr : (H - L) ^ 2 / (4 * n) < 1) : ℝ :=
  ContractingWith.fixedPoint
    (fun β => emCoordTwoPoint n L H q β Z)
    (emCoordTwoPoint_contractingWith n L H q Z hn hL hLH hq hcontr)

/-- EM coordinate iterates from an initialization. -/
noncomputable def emCoordIterate
    (n L H q Z β0 : ℝ) (k : ℕ) : ℝ :=
  (fun β => emCoordTwoPoint n L H q β Z)^[k] β0

theorem tendsto_emCoordIterate
    (n L H q Z : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hcontr : (H - L) ^ 2 / (4 * n) < 1) (β0 : ℝ) :
    Tendsto (emCoordIterate n L H q Z β0) atTop
      (𝓝 (emCoordFixedPoint n L H q Z hn hL hLH hq hcontr)) := by
  unfold emCoordIterate emCoordFixedPoint
  exact tendsto_emCoord_iterate n L H q Z hn hL hLH hq hcontr β0

theorem weightOfCoef_nonneg
    (L H q β : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) :
    0 ≤ weightOfCoef L H q β :=
  le_trans hL.le (twoPointWeight_ge_min L H q (abs β) hL hLH.le hq)

/-- Eventual support equality along EM coordinate iterates (fixed `Z`). -/
theorem eventually_support_eq_of_emCoord_contraction
    (n L H q Z β0 : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hcontr : (H - L) ^ 2 / (4 * n) < 1)
    (hpos :
      0 < selectionMargin n
        (weightOfCoef L H q (emCoordFixedPoint n L H q Z hn hL hLH hq hcontr))
        Z) :
    ∀ᶠ k in atTop,
      (orthogonalMap n
          (weightOfCoef L H q (emCoordIterate n L H q Z β0 k)) Z = 0 ↔
        orthogonalMap n
          (weightOfCoef L H q
            (emCoordFixedPoint n L H q Z hn hL hLH hq hcontr)) Z = 0) := by
  set βStar := emCoordFixedPoint n L H q Z hn hL hLH hq hcontr
  have hβ : Tendsto (emCoordIterate n L H q Z β0) atTop (𝓝 βStar) :=
    tendsto_emCoordIterate n L H q Z hn hL hLH hq hcontr β0
  -- Specialize the Fin 1 packaging of EmWeightBridge
  have hpack :=
    eventually_support_eq_of_coef_tendsto (p := 1) n L H q
      (fun k _ => emCoordIterate n L H q Z β0 k)
      (fun _ => βStar) (fun _ => Z) hn hL hLH hq
      (fun _ => weightOfCoef_nonneg L H q βStar hL hLH hq)
      (fun _ _ => weightOfCoef_nonneg L H q _ hL hLH hq)
      (fun _ => hβ) (fun _ => hpos)
  exact hpack.mono fun k hk => hk (0 : Fin 1)

end OracleLasso.EmIterateSupport
