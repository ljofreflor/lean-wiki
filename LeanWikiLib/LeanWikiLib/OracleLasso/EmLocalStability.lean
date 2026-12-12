/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
import LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
import Mathlib.Tactic

/-!
# Local EM contraction from tilted variance

For the orthogonal magnitude update
`F_Z(t) = [|Z| − w(t)/n]₊`
with two-point mixer weight `w`, on the region where the update is strictly
positive one has
`F_Z'(t) = Var_t(λ) / n`.

Local contraction holds when this derivative is `< 1` in an invariant
neighborhood — a local dynamical condition, **not** requiring the global
Popoviciu certificate `(H−L)²/(4n) < 1` as necessary.
-/

namespace OracleLasso.EmLocalStability

open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
open Real

/-- Positive soft-threshold magnitude map (active branch). -/
noncomputable def activeMagnitudeUpdate (n : ℝ) (wZ : ℝ) (absZ : ℝ) : ℝ :=
  absZ - wZ / n

/-- On the active branch, the update derivative equals `-w'/n`. -/
theorem hasDerivAt_activeMagnitudeUpdate_of_weight
    (n : ℝ) (absZ : ℝ) (w : ℝ → ℝ) (w' t : ℝ)
    (hn : n ≠ 0) (hw : HasDerivAt w w' t) :
    HasDerivAt (fun s => activeMagnitudeUpdate n (w s) absZ) (-w' / n) t := by
  have hdiv : HasDerivAt (fun s => w s / n) (w' / n) t := hw.div_const n
  simpa [activeMagnitudeUpdate, sub_eq_add_neg, neg_div] using
    (HasDerivAt.const_sub absZ hdiv)

/-- Two-point specialization: `F_Z'(t) = Var_t / n` on the active branch. -/
theorem hasDerivAt_activeMagnitudeUpdate_twoPoint
    (n L H q absZ t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    HasDerivAt
      (fun s => activeMagnitudeUpdate n (twoPointWeight L H q s) absZ)
      (twoPointSizeBiasedVar L H q t / n) t := by
  have hw := hasDerivAt_twoPointWeight L H q t hL hH hq
  have h := hasDerivAt_activeMagnitudeUpdate_of_weight n absZ
    (twoPointWeight L H q) (-twoPointSizeBiasedVar L H q t) t hn.ne' hw
  convert h using 1
  ring

/-- Local contraction certificate: tilted variance strictly below `n`. -/
def LocalContractionCertificate (n L H q t : ℝ) : Prop :=
  twoPointSizeBiasedVar L H q t < n

theorem localContraction_iff_slope_lt_one
    (n L H q t : ℝ) (hn : 0 < n)
    (hvar : 0 ≤ twoPointSizeBiasedVar L H q t) :
    LocalContractionCertificate n L H q t ↔
      |twoPointSizeBiasedVar L H q t / n| < 1 := by
  have habs : |twoPointSizeBiasedVar L H q t / n| =
      twoPointSizeBiasedVar L H q t / n :=
    abs_of_nonneg (div_nonneg hvar hn.le)
  constructor
  · intro h
    have : twoPointSizeBiasedVar L H q t / n < 1 := (div_lt_one hn).mpr h
    simpa [habs] using this
  · intro h
    have : twoPointSizeBiasedVar L H q t / n < 1 := by
      simpa [habs] using h
    exact (div_lt_one hn).mp this

/-- Popoviciu gap bound is a **sufficient** route to `Var < n`, not necessary. -/
theorem localContraction_of_popoviciu_gap
    (n L H q t : ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hgap : (H - L) ^ 2 / (4 * n) < 1) :
    LocalContractionCertificate n L H q t := by
  have hH : 0 < H := lt_trans hL hLH
  have hbound :=
    twoPointSizeBiasedVar_le_quarter_gap_sq L H q t hL hH hq
  have hdiv : twoPointSizeBiasedVar L H q t / n ≤ (H - L) ^ 2 / (4 * n) := by
    calc
      twoPointSizeBiasedVar L H q t / n
          ≤ ((H - L) ^ 2 / 4) / n :=
            div_le_div_of_nonneg_right hbound hn.le
      _ = (H - L) ^ 2 / (4 * n) := by ring
  have hlt : twoPointSizeBiasedVar L H q t / n < 1 := lt_of_le_of_lt hdiv hgap
  exact (div_lt_one hn).mp hlt

end OracleLasso.EmLocalStability
