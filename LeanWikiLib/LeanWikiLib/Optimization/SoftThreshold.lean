/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Tactic

/-!
# Soft-thresholding operator

From Polson–Scott (2015), Eq. (3): the proximal map of `lam |·|` is
soft-thresholding (`def:soft-threshold`).
-/

namespace LeanWikiLib.Optimization

/-- Soft-thresholding operator, defined piecewise:
`S(y;lam) = y-lam` if `y>lam`, `y+lam` if `y<-lam`, else `0`. -/
noncomputable def softThreshold (lam y : ℝ) : ℝ :=
  if y > lam then y - lam
  else if y < -lam then y + lam
  else 0

/-- Objective `½(y-x)² + lam|x|`. -/
noncomputable def softThresholdObj (lam y x : ℝ) : ℝ :=
  (1 / 2) * (y - x) ^ 2 + lam * |x|

lemma softThreshold_of_le (lam y : ℝ) (h₁ : y ≤ lam) (h₂ : -lam ≤ y) :
    softThreshold lam y = 0 := by
  simp [softThreshold, not_lt.mpr h₁, not_lt.mpr h₂]

lemma softThreshold_of_pos (lam y : ℝ) (h : lam < y) :
    softThreshold lam y = y - lam := by
  simp [softThreshold, h]

lemma softThreshold_of_neg (lam y : ℝ) (hlam : 0 ≤ lam) (h : y < -lam) :
    softThreshold lam y = y + lam := by
  have hnot : ¬ y > lam := by linarith
  simp [softThreshold, hnot, h]

lemma abs_sub_self_nonneg (x : ℝ) : 0 ≤ |x| - x := by
  linarith [le_abs_self x]

lemma abs_add_self_nonneg (x : ℝ) : 0 ≤ |x| + x := by
  linarith [neg_le_abs x]

lemma softThresholdObj_min_zero (lam y x : ℝ) (_hlam : 0 ≤ lam) (h : |y| ≤ lam) :
    softThresholdObj lam y 0 ≤ softThresholdObj lam y x := by
  -- Use `-|y||x| ≤ -y x`, so the objective is at least
  -- `½ x² - |y||x| + lam|x| = ½ x² + (lam-|y|)|x| ≥ 0` above `½ y²`.
  have hyx : -(|y| * |x|) ≤ -(y * x) := by
    simpa [abs_mul] using neg_le_neg (le_abs_self (y * x))
  have hyx' : -(|y| * |x|) ≤ -y * x := by
    simpa [mul_neg, neg_mul] using hyx
  have hlower :
      (1 / 2) * x ^ 2 - |y| * |x| + lam * |x| ≤
        (1 / 2) * x ^ 2 - y * x + lam * |x| := by linarith [hyx']
  have hnonneg : 0 ≤ (1 / 2) * x ^ 2 + (lam - |y|) * |x| :=
    add_nonneg (by positivity) (mul_nonneg (sub_nonneg.mpr h) (abs_nonneg _))
  have hform : (1 / 2) * x ^ 2 - |y| * |x| + lam * |x| =
      (1 / 2) * x ^ 2 + (lam - |y|) * |x| := by ring
  simp [softThresholdObj]
  nlinarith [hlower, hnonneg, hform]

lemma softThresholdObj_min_pos (lam y x : ℝ) (h : lam < y) (hlam : 0 ≤ lam) :
    softThresholdObj lam y (y - lam) ≤ softThresholdObj lam y x := by
  set s := y - lam
  have hspos : 0 < s := by linarith
  have hexp :
      softThresholdObj lam y x - softThresholdObj lam y s =
        (1 / 2) * ((y - x) ^ 2 - (y - s) ^ 2) + lam * (|x| - s) := by
    simp [softThresholdObj, abs_of_pos hspos]; ring
  have hy_s : y - s = lam := by simp [s]
  have hquad :
      (1 / 2) * ((y - x) ^ 2 - (y - s) ^ 2) =
        (s - x) * (y - s) + (1 / 2) * (s - x) ^ 2 := by ring
  have hdiff :
      softThresholdObj lam y x - softThresholdObj lam y s =
        (1 / 2) * (s - x) ^ 2 + lam * (|x| - x) := by
    rw [hexp, hquad, hy_s]; ring
  have : 0 ≤ softThresholdObj lam y x - softThresholdObj lam y s := by
    rw [hdiff]
    exact add_nonneg (by positivity) (mul_nonneg hlam (abs_sub_self_nonneg x))
  linarith

lemma softThresholdObj_min_neg (lam y x : ℝ) (h : y < -lam) (hlam : 0 ≤ lam) :
    softThresholdObj lam y (y + lam) ≤ softThresholdObj lam y x := by
  set s := y + lam
  have hsneg : s < 0 := by linarith
  have hexp :
      softThresholdObj lam y x - softThresholdObj lam y s =
        (1 / 2) * ((y - x) ^ 2 - (y - s) ^ 2) + lam * (|x| - |s|) := by
    simp [softThresholdObj]; ring
  have hsabs : |s| = -s := abs_of_neg hsneg
  have hy_s : y - s = -lam := by ring
  have hquad :
      (1 / 2) * ((y - x) ^ 2 - (y - s) ^ 2) =
        (s - x) * (y - s) + (1 / 2) * (s - x) ^ 2 := by ring
  have hdiff :
      softThresholdObj lam y x - softThresholdObj lam y s =
        (1 / 2) * (s - x) ^ 2 + lam * (|x| + x) := by
    rw [hexp, hquad, hy_s, hsabs]; ring
  have : 0 ≤ softThresholdObj lam y x - softThresholdObj lam y s := by
    rw [hdiff]
    exact add_nonneg (by positivity) (mul_nonneg hlam (abs_add_self_nonneg x))
  linarith

/-- Soft-threshold vanishes iff `|y| ≤ lam` (for `lam ≥ 0`). -/
theorem softThreshold_eq_zero_iff (lam y : ℝ) (hlam : 0 ≤ lam) :
    softThreshold lam y = 0 ↔ |y| ≤ lam := by
  constructor
  · intro h
    by_cases hpos : lam < y
    · rw [softThreshold_of_pos lam y hpos] at h; linarith
    · by_cases hneg : y < -lam
      · rw [softThreshold_of_neg lam y hlam hneg] at h; linarith
      · exact abs_le.mpr ⟨le_of_not_gt hneg, le_of_not_gt hpos⟩
  · intro h
    have h₁ : y ≤ lam := (abs_le.mp h).2
    have h₂ : -lam ≤ y := (abs_le.mp h).1
    exact softThreshold_of_le lam y h₁ h₂

/-- Soft-threshold never increases absolute magnitude (`lam ≥ 0`). -/
theorem abs_softThreshold_le (lam y : ℝ) (hlam : 0 ≤ lam) :
    |softThreshold lam y| ≤ |y| := by
  by_cases hpos : lam < y
  · have hy : 0 ≤ y := le_trans hlam hpos.le
    rw [softThreshold_of_pos lam y hpos, abs_of_nonneg (sub_nonneg.mpr hpos.le),
      abs_of_nonneg hy]
    linarith
  · by_cases hneg : y < -lam
    · have hy : y < 0 := lt_of_lt_of_le hneg (neg_nonpos.mpr hlam)
      rw [softThreshold_of_neg lam y hlam hneg, abs_of_neg (by linarith),
        abs_of_neg hy]
      linarith
    · have h₁ : y ≤ lam := le_of_not_gt hpos
      have h₂ : -lam ≤ y := le_of_not_gt hneg
      rw [softThreshold_of_le lam y h₁ h₂, abs_zero]
      exact abs_nonneg _

/-- Soft-thresholding minimizes `½(y-x)² + lam|x|` for `lam ≥ 0`. -/
theorem softThreshold_is_minimizer (lam y : ℝ) (hlam : 0 ≤ lam) (x : ℝ) :
    softThresholdObj lam y (softThreshold lam y) ≤ softThresholdObj lam y x := by
  by_cases hpos : lam < y
  · rw [softThreshold_of_pos lam y hpos]
    exact softThresholdObj_min_pos lam y x hpos hlam
  · by_cases hneg : y < -lam
    · rw [softThreshold_of_neg lam y hlam hneg]
      exact softThresholdObj_min_neg lam y x hneg hlam
    · have h₁ : y ≤ lam := le_of_not_gt hpos
      have h₂ : -lam ≤ y := le_of_not_gt hneg
      have habs : |y| ≤ lam := abs_le.mpr ⟨h₂, h₁⟩
      rw [softThreshold_of_le lam y h₁ h₂]
      exact softThresholdObj_min_zero lam y x hlam habs

/-- When `|y| ≤ lam`, the pilot-to-zero gap is `lam|y| − ½ y²`. -/
theorem softThresholdObj_pilot_gap_of_le
    (lam y : ℝ) (_hlam : 0 ≤ lam) (_h : |y| ≤ lam) :
    softThresholdObj lam y y - softThresholdObj lam y 0 =
      lam * |y| - (1 / 2) * y ^ 2 := by
  unfold softThresholdObj
  ring

/-- Nonnegativity of the inactive pilot-to-zero gap under `|y| ≤ lam`. -/
theorem softThresholdObj_pilot_gap_of_le_nonneg
    (lam y : ℝ) (hlam : 0 ≤ lam) (h : |y| ≤ lam) :
    0 ≤ softThresholdObj lam y y - softThresholdObj lam y 0 := by
  rw [softThresholdObj_pilot_gap_of_le lam y hlam h]
  have hy2 : y ^ 2 ≤ lam * |y| := by
    have : |y| ^ 2 ≤ lam * |y| := by
      have h1 : |y| ≤ lam := h
      nlinarith [abs_nonneg y]
    simpa [sq_abs] using this
  nlinarith

/-- Stronger inactive surplus: `gap ≥ ½ lam |y|` when `|y| ≤ lam`. -/
theorem softThresholdObj_pilot_gap_of_le_ge_half
    (lam y : ℝ) (hlam : 0 ≤ lam) (h : |y| ≤ lam) :
    (1 / 2) * lam * |y| ≤
      softThresholdObj lam y y - softThresholdObj lam y 0 := by
  rw [softThresholdObj_pilot_gap_of_le lam y hlam h]
  have hy2 : y ^ 2 ≤ lam * |y| := by
    have : |y| ^ 2 ≤ lam * |y| := by nlinarith [abs_nonneg y, h]
    simpa [sq_abs] using this
  nlinarith

/-- Active pilot-to-soft gap when `y > lam ≥ 0`: equals `½ lam²`. -/
theorem softThresholdObj_pilot_gap_of_pos
    (lam y : ℝ) (hlam : 0 ≤ lam) (h : lam < y) :
    softThresholdObj lam y y -
        softThresholdObj lam y (softThreshold lam y) =
      (1 / 2) * lam ^ 2 := by
  rw [softThreshold_of_pos lam y h]
  have hypos : 0 ≤ y := le_trans hlam (le_of_lt h)
  have hspos : 0 ≤ y - lam := sub_nonneg.mpr (le_of_lt h)
  unfold softThresholdObj
  simp [abs_of_nonneg hypos, abs_of_nonneg hspos]
  ring

/-- Active gap is nonnegative. -/
theorem softThresholdObj_pilot_gap_of_pos_nonneg
    (lam y : ℝ) (hlam : 0 ≤ lam) (h : lam < y) :
    0 ≤ softThresholdObj lam y y -
      softThresholdObj lam y (softThreshold lam y) := by
  rw [softThresholdObj_pilot_gap_of_pos lam y hlam h]
  positivity

/-- Symmetric active gap for `y < -lam`. -/
theorem softThresholdObj_pilot_gap_of_neg
    (lam y : ℝ) (hlam : 0 ≤ lam) (h : y < -lam) :
    softThresholdObj lam y y -
        softThresholdObj lam y (softThreshold lam y) =
      (1 / 2) * lam ^ 2 := by
  rw [softThreshold_of_neg lam y hlam h]
  have hyneg : y ≤ 0 := le_of_lt (lt_of_lt_of_le h (neg_nonpos.mpr hlam))
  have hsneg : y + lam ≤ 0 := by linarith
  unfold softThresholdObj
  simp [abs_of_nonpos hyneg, abs_of_nonpos hsneg]
  ring

theorem softThresholdObj_pilot_gap_of_neg_nonneg
    (lam y : ℝ) (hlam : 0 ≤ lam) (h : y < -lam) :
    0 ≤ softThresholdObj lam y y -
      softThresholdObj lam y (softThreshold lam y) := by
  rw [softThresholdObj_pilot_gap_of_neg lam y hlam h]
  positivity

/-- Unified: pilot-to-soft-threshold gap is always nonnegative for `lam ≥ 0`. -/
theorem softThresholdObj_pilot_gap_nonneg
    (lam y : ℝ) (hlam : 0 ≤ lam) :
    0 ≤ softThresholdObj lam y y -
      softThresholdObj lam y (softThreshold lam y) := by
  by_cases hpos : lam < y
  · exact softThresholdObj_pilot_gap_of_pos_nonneg lam y hlam hpos
  · by_cases hneg : y < -lam
    · exact softThresholdObj_pilot_gap_of_neg_nonneg lam y hlam hneg
    · have habs : |y| ≤ lam := abs_le.mpr ⟨le_of_not_gt hneg, le_of_not_gt hpos⟩
      have hy0 : softThreshold lam y = 0 :=
        (softThreshold_eq_zero_iff lam y hlam).mpr habs
      simpa [hy0] using softThresholdObj_pilot_gap_of_le_nonneg lam y hlam habs

end LeanWikiLib.Optimization
