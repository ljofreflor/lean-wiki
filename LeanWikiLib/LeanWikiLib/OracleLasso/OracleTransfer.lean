/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Optimization.WeightedLassoStability
import LeanWikiLib.Optimization.KKTMargins
import Mathlib.Tactic

/-!
# Uniform soft-threshold support transfer (orthogonal separable core)

Deterministic statement: there is a nonempty open region of weight vectors
around a reference `lamStar` on which every weighted soft-threshold map
recovers the same support as `lamStar`.

**Scope.** Orthogonal / separable soft-threshold support equality only. This is
not multivariate general-design selection consistency, not asymptotic
normality, and not by itself statistical oracle recovery of
`Sₙ = {j : β⁰ⱼ ≠ 0}` unless the reference support equals `Sₙ`.

No independence between weights and scores is assumed. Probabilistic
membership of endogenous EM weights in this region remains open.
-/

namespace OracleLasso.OracleTransfer

open LeanWikiLib.Optimization.WeightedLassoStability
open LeanWikiLib.Optimization.KKTMargins
open Real

/-- Coordinatewise selection-margin ball around a reference weight. -/
def AdmissibleWeightRegion {p : ℕ} (n : ℝ) (lamStar Z : Fin p → ℝ) : Set (Fin p → ℝ) :=
  { lam | ∀ j, abs (lam j - lamStar j) < selectionMargin n (lamStar j) (Z j) }

/-- The reference weight itself lies in the region whenever every coordinate
has a strictly positive selection margin. -/
theorem lamStar_mem_admissible
    {p : ℕ} (n : ℝ) (lamStar Z : Fin p → ℝ)
    (hpos : ∀ j, 0 < selectionMargin n (lamStar j) (Z j)) :
    lamStar ∈ AdmissibleWeightRegion n lamStar Z := by
  intro j
  simpa [abs_zero] using hpos j

/-- Uniform support transfer: every weight in the admissible region produces
the same soft-threshold support as the reference (orthogonal design). -/
theorem support_eq_of_mem_admissible
    {p : ℕ} (n : ℝ) (lamStar lamHat Z : Fin p → ℝ)
    (hn : 0 < n)
    (hStar : ∀ j, 0 ≤ lamStar j) (hHat : ∀ j, 0 ≤ lamHat j)
    (hmem : lamHat ∈ AdmissibleWeightRegion n lamStar Z) :
    ∀ j, (orthogonalMap n (lamHat j) (Z j) = 0 ↔
          orthogonalMap n (lamStar j) (Z j) = 0) := by
  intro j
  exact support_stable_of_margin n (lamStar j) (lamHat j) (Z j)
    hn (hStar j) (hHat j) (hmem j)

/-- Combined active/inactive certificate (separable Thm V + VII):
if the reference has positive selection margins and the endogenous weight
stays inside the admissible region, the full support vector is preserved. -/
theorem full_support_stable_in_region
    {p : ℕ} (n : ℝ) (lamStar lamHat Z : Fin p → ℝ)
    (hn : 0 < n)
    (hStar : ∀ j, 0 ≤ lamStar j) (hHat : ∀ j, 0 ≤ lamHat j)
    (hmem : lamHat ∈ AdmissibleWeightRegion n lamStar Z) :
    (fun j => orthogonalMap n (lamHat j) (Z j) = 0) =
      (fun j => orthogonalMap n (lamStar j) (Z j) = 0) := by
  funext j
  exact propext (support_eq_of_mem_admissible n lamStar lamHat Z hn hStar hHat hmem j)

/-- Active coordinates: if `|B(lamStar)| ≥ m1 > 0` and the Lipschitz gap is
`< m1`, the perturbed map stays nonzero. -/
theorem active_coords_stable_of_lipschitz
    (n lamStar lamHat Z m1 : ℝ) (hn : 0 < n)
    (hStar : 0 ≤ lamStar) (hHat : 0 ≤ lamHat)
    (hm1 : 0 < m1)
    (hactive : m1 ≤ |orthogonalMap n lamStar Z|)
    (hpert : abs (lamHat - lamStar) / n < m1) :
    orthogonalMap n lamHat Z ≠ 0 := by
  have herr :
      |orthogonalMap n lamHat Z - orthogonalMap n lamStar Z| ≤
        abs (lamHat - lamStar) / n :=
    orthogonalMap_lipschitz n lamHat lamStar Z hn hHat hStar
  exact active_support_stable_of_lipschitz_bound
    (orthogonalMap n lamStar Z) (orthogonalMap n lamHat Z) m1
    (abs (lamHat - lamStar) / n) hm1 hactive herr hpert

end OracleLasso.OracleTransfer
