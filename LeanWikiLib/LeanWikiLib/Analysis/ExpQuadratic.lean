/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Monotonicity of `x ↦ x² exp(−t x)` on `[2/t, ∞)`
-/

namespace LeanWikiLib.Analysis.ExpQuadratic

open Real

noncomputable def expQuad (t x : ℝ) : ℝ :=
  x ^ 2 * exp (-t * x)

/-- For `t > 0` and `2/t ≤ x ≤ y`, one has `y² e^{−t y} ≤ x² e^{−t x}`. -/
theorem expQuad_anti_on_ray
    (t x y : ℝ) (ht : 0 < t) (hx : 2 / t ≤ x) (hxy : x ≤ y) :
    expQuad t y ≤ expQuad t x := by
  have hx0 : 0 < x := lt_of_lt_of_le (div_pos (by norm_num : (0 : ℝ) < 2) ht) hx
  have htx : 2 ≤ t * x := by
    have := (div_le_iff₀ ht).mp hx
    simpa [mul_comm] using this
  set z := y / x
  have hz1 : 1 ≤ z := (one_le_div hx0).mpr hxy
  have hz0 : 0 < z := lt_of_lt_of_le zero_lt_one hz1
  have hratio :
      expQuad t y / expQuad t x = z ^ 2 * exp (-(t * x) * (z - 1)) := by
    simp only [expQuad, z]
    have hxne : x ≠ 0 := hx0.ne'
    have hex : exp (-t * x) ≠ 0 := exp_ne_zero _
    have hexp :
        exp (-t * y) = exp (-t * x) * exp (-t * (y - x)) := by
      rw [← exp_add]; ring_nf
    rw [hexp]
    field_simp [hxne, hex]
  have hgoal : z ^ 2 * exp (-(t * x) * (z - 1)) ≤ 1 := by
    by_cases hzEq : z = 1
    · simp [hzEq]
    · have hlog : log z ≤ z - 1 := log_le_sub_one_of_pos hz0
      have h2log : 2 * log z ≤ 2 * (z - 1) :=
        mul_le_mul_of_nonneg_left hlog (by norm_num)
      have h2le : 2 * (z - 1) ≤ (t * x) * (z - 1) :=
        mul_le_mul_of_nonneg_right htx (sub_nonneg.mpr hz1)
      have hcomb : 2 * log z ≤ (t * x) * (z - 1) := le_trans h2log h2le
      have hlogsq : log (z ^ 2) ≤ (t * x) * (z - 1) := by
        have : log (z ^ 2) = 2 * log z := by
          simp [log_pow]
        rw [this]; exact hcomb
      have hz2pos : 0 < z ^ 2 := sq_pos_of_pos hz0
      have hexp' : z ^ 2 ≤ exp ((t * x) * (z - 1)) :=
        (log_le_iff_le_exp hz2pos).mp hlogsq
      have : z ^ 2 * exp (-(t * x) * (z - 1)) ≤
          exp ((t * x) * (z - 1)) * exp (-(t * x) * (z - 1)) :=
        mul_le_mul_of_nonneg_right hexp' (exp_pos _).le
      simpa [← exp_add] using this
  have hxpos : 0 < expQuad t x := by
    simp only [expQuad]
    exact mul_pos (sq_pos_of_pos hx0) (exp_pos _)
  exact (div_le_one hxpos).mp (by rw [hratio]; exact hgoal)

theorem expQuad_le_of_ge
    (T H a : ℝ) (hT : 0 < T) (ha : 2 / T ≤ a) (hHa : a ≤ H) :
    H ^ 2 * exp (-H * T) ≤ a ^ 2 * exp (-a * T) := by
  simpa [expQuad, mul_comm T] using expQuad_anti_on_ray T a H hT ha hHa

end LeanWikiLib.Analysis.ExpQuadratic
