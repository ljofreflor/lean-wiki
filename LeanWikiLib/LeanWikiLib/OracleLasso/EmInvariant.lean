/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Optimization.SoftThreshold
import Mathlib.Tactic

/-!
# Deterministic EM invariant-region lemma

Coordinate update under orthogonal design:
```
β⁺ = SoftThreshold(β̃, w(|β|)/n).
```
Conditional obstruction: if weights stay `≤ n·(T/2)`, the interval `[T/2, T]`
is invariant for an inactive coordinate with pilot magnitude `T`.
-/

namespace OracleLasso.EmInvariant

open LeanWikiLib.Optimization
open Real

noncomputable def emCoord (n w betaTilde : ℝ) : ℝ :=
  softThreshold (w / n) betaTilde

theorem not_zero_of_weight_lt_nT
    (n w T : ℝ) (hn : 0 < n) (hw : 0 ≤ w) (hT : 0 ≤ T)
    (hlt : w < n * T) :
    emCoord n w T ≠ 0 := by
  intro h0
  have h := (softThreshold_eq_zero_iff (w / n) T (div_nonneg hw hn.le)).mp
    (by simpa [emCoord] using h0)
  have : T ≤ w / n := by simpa [abs_of_nonneg hT] using h
  have : n * T ≤ w := by
    simpa [mul_comm] using (le_div_iff₀ hn).mp this
  exact not_lt_of_ge this hlt

theorem magnitude_ge_half_of_weight_le
    (n w T : ℝ) (hn : 0 < n) (hw : 0 ≤ w) (hT : 0 < T)
    (hle : w ≤ n * (T / 2)) :
    T / 2 ≤ |emCoord n w T| := by
  have hThr : w / n ≤ T / 2 :=
    (div_le_iff₀ hn).mpr (by simpa [mul_comm] using hle)
  have hpos : w / n < T := lt_of_le_of_lt hThr (half_lt_self hT)
  have hsoft : softThreshold (w / n) T = T - w / n :=
    softThreshold_of_pos (w / n) T hpos
  have habs : |emCoord n w T| = T - w / n := by
    simp only [emCoord, hsoft, abs_of_nonneg (sub_nonneg.mpr hpos.le)]
  rw [habs]
  linarith [hThr]

theorem invariant_half_interval
    (n w T : ℝ) (hn : 0 < n) (hw : 0 ≤ w) (hT : 0 < T)
    (hle : w ≤ n * (T / 2)) :
    T / 2 ≤ |emCoord n w T| ∧ |emCoord n w T| ≤ T := by
  refine ⟨magnitude_ge_half_of_weight_le n w T hn hw hT hle, ?_⟩
  have hThr : w / n ≤ T / 2 :=
    (div_le_iff₀ hn).mpr (by simpa [mul_comm] using hle)
  have hpos : w / n < T := lt_of_le_of_lt hThr (half_lt_self hT)
  have hsoft : softThreshold (w / n) T = T - w / n :=
    softThreshold_of_pos (w / n) T hpos
  have habs : |emCoord n w T| = T - w / n := by
    simp only [emCoord, hsoft, abs_of_nonneg (sub_nonneg.mpr hpos.le)]
  rw [habs]
  exact sub_le_self T (div_nonneg hw hn.le)

/-! Escape routes (must break at least one hypothesis): larger learned weights,
stronger pilots, intermediate mixture scales, continuous mixers with singular
weights at 0, or EB objectives distinct from joint EM. -/

end OracleLasso.EmInvariant
