/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
import LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
import LeanWikiLib.Optimization.WeightedLassoStability
import Mathlib.Topology.MetricSpace.Contracting
import Mathlib.Tactic

/-!
# Local Lipschitz of the orthogonal EM coordinate map

For a two-point mixer, the map
`β ↦ softThreshold(w(|β|)/n, Z)`
is Lipschitz in `β` with constant `(H-L)²/(4n)`, for fixed pilot `Z`.

When `(H-L)²/(4n) < 1`, this coordinate M-step is a contraction in `β`
(fixed `Z`). This does **not** prove contractivity of the full hierarchical
EM coupling `(β, θ)`; it is a local dynamical bound usable for Thm VIII.
-/

namespace OracleLasso.EmContractivity

open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
open LeanWikiLib.Optimization.WeightedLassoStability
open Filter Topology Real

/-- Orthogonal EM coordinate update with two-point EM weight. -/
noncomputable def emCoordTwoPoint (n L H q β Z : ℝ) : ℝ :=
  orthogonalMap n (twoPointWeight L H q (abs β)) Z

theorem emCoordTwoPoint_lipschitz
    (n L H q Z : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (β1 β2 : ℝ) :
    |emCoordTwoPoint n L H q β1 Z - emCoordTwoPoint n L H q β2 Z| ≤
      ((H - L) ^ 2 / (4 * n)) * |β1 - β2| := by
  have hH : 0 < H := lt_trans hL hLH
  set w1 := twoPointWeight L H q (abs β1)
  set w2 := twoPointWeight L H q (abs β2)
  have hw1 : 0 ≤ w1 := le_trans hL.le
    (twoPointWeight_ge_min L H q (abs β1) hL hLH.le hq)
  have hw2 : 0 ≤ w2 := le_trans hL.le
    (twoPointWeight_ge_min L H q (abs β2) hL hLH.le hq)
  have hmap :
      |orthogonalMap n w1 Z - orthogonalMap n w2 Z| ≤ |w1 - w2| / n :=
    orthogonalMap_lipschitz n w1 w2 Z hn hw1 hw2
  have hwt :
      |w1 - w2| ≤ ((H - L) ^ 2 / 4) * |abs β1 - abs β2| :=
    twoPointWeight_lipschitz L H q hL hLH hq (abs β1) (abs β2)
  have habs : |abs β1 - abs β2| ≤ |β1 - β2| := abs_abs_sub_abs_le_abs_sub _ _
  have hcomb : |w1 - w2| / n ≤ ((H - L) ^ 2 / (4 * n)) * |β1 - β2| := by
    have : |w1 - w2| ≤ ((H - L) ^ 2 / 4) * |β1 - β2| :=
      le_trans hwt (mul_le_mul_of_nonneg_left habs (by positivity))
    have hn0 : 0 < n := hn
    calc
      |w1 - w2| / n ≤ (((H - L) ^ 2 / 4) * |β1 - β2|) / n :=
        div_le_div_of_nonneg_right this hn0.le
      _ = ((H - L) ^ 2 / (4 * n)) * |β1 - β2| := by ring
  simp only [emCoordTwoPoint, w1, w2] at hmap ⊢
  exact le_trans hmap hcomb

/-- When the Lipschitz constant is `< 1`, the coordinate map is a strict
contraction in the `β`-argument (fixed pilot `Z`). -/
theorem emCoordTwoPoint_is_contraction
    (n L H q Z : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hcontr : (H - L) ^ 2 / (4 * n) < 1) :
    ∃ K, 0 ≤ K ∧ K < 1 ∧
      ∀ β1 β2,
        |emCoordTwoPoint n L H q β1 Z - emCoordTwoPoint n L H q β2 Z| ≤
          K * |β1 - β2| :=
  ⟨(H - L) ^ 2 / (4 * n), by positivity, hcontr,
    fun β1 β2 => emCoordTwoPoint_lipschitz n L H q Z hn hL hLH hq β1 β2⟩

/-- Lipschitz constant of the orthogonal two-point EM coordinate map. -/
noncomputable def emCoordLip (n L H : ℝ) (hn : 0 < n) : NNReal :=
  ⟨(H - L) ^ 2 / (4 * n),
    div_nonneg (sq_nonneg _)
      (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hn.le)⟩

theorem emCoordTwoPoint_contractingWith
    (n L H q Z : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hcontr : (H - L) ^ 2 / (4 * n) < 1) :
    ContractingWith (emCoordLip n L H hn)
      (fun β => emCoordTwoPoint n L H q β Z) := by
  refine ⟨?_, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
  · -- Goal is `emCoordLip < (1 : NNReal)`
    refine (NNReal.coe_lt_one).2 ?_
    dsimp [emCoordLip]
    exact hcontr
  · simp only [Real.dist_eq, emCoordLip]
    exact emCoordTwoPoint_lipschitz n L H q Z hn hL hLH hq x y

/-- Banach fixed point: EM coordinate iterates converge (fixed pilot `Z`). -/
theorem tendsto_emCoord_iterate
    (n L H q Z : ℝ) (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hcontr : (H - L) ^ 2 / (4 * n) < 1) (β0 : ℝ) :
    Tendsto (fun k => (fun β => emCoordTwoPoint n L H q β Z)^[k] β0)
      atTop (𝓝 (ContractingWith.fixedPoint
        (fun β => emCoordTwoPoint n L H q β Z)
        (emCoordTwoPoint_contractingWith n L H q Z hn hL hLH hq hcontr))) :=
  (emCoordTwoPoint_contractingWith n L H q Z hn hL hLH hq hcontr).tendsto_iterate_fixedPoint
    β0

end OracleLasso.EmContractivity
