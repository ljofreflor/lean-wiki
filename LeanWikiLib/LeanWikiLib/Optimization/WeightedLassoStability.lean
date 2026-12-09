/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.SoftThreshold
import LeanWikiLib.Optimization.WeightedLasso
import Mathlib.Tactic

/-!
# Stability of weighted-LASSO solution operators

* Soft-threshold is 1-Lipschitz in the threshold.
* Orthogonal quadratic `B(lam) = softThreshold(lam/n, Z)` is Lipschitz in `lam`.
* Support preservation under strict selection margins (orthogonal design).
* Pathwise statements for arbitrary (possibly endogenous) weights.
-/

namespace LeanWikiLib.Optimization.WeightedLassoStability

open LeanWikiLib.Optimization
open Real

/-! ## Soft-threshold Lipschitz in the threshold -/

theorem softThreshold_lipschitz_threshold (y a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    |softThreshold a y - softThreshold b y| ≤ |a - b| := by
  wlog hab : a ≤ b generalizing a b
  · simpa [abs_sub_comm] using this b a hb ha (le_of_not_ge hab)
  have hdiff : |a - b| = b - a := by
    rw [abs_of_nonpos (sub_nonpos.mpr hab)]; ring
  by_cases hyb : |y| ≤ b
  · by_cases hya : |y| ≤ a
    · rw [(softThreshold_eq_zero_iff a y ha).mpr hya,
        (softThreshold_eq_zero_iff b y hb).mpr hyb]
      simp
    · have hb0 : softThreshold b y = 0 :=
        (softThreshold_eq_zero_iff b y hb).mpr hyb
      rw [hb0, sub_zero]
      have habs : a < |y| := lt_of_not_ge hya
      rcases le_or_gt 0 y with hy0 | hy0
      · have hypos : a < y := by rwa [abs_of_nonneg hy0] at habs
        rw [softThreshold_of_pos a y hypos, abs_of_nonneg (sub_nonneg.mpr hypos.le)]
        have : y ≤ b := (abs_le.mp hyb).2
        linarith
      · have hyneg : y < -a := by
          have : a < -y := by rwa [abs_of_neg hy0] at habs
          linarith
        rw [softThreshold_of_neg a y ha hyneg]
        have hs : y + a ≤ 0 := by linarith
        rw [abs_of_nonpos hs]
        have : -b ≤ y := (abs_le.mp hyb).1
        linarith
  · have habs_gt : b < |y| := lt_of_not_ge hyb
    rcases le_or_gt 0 y with hy0 | hy0
    · have hyb' : b < y := by rwa [abs_of_nonneg hy0] at habs_gt
      have hya' : a < y := lt_of_le_of_lt hab hyb'
      rw [softThreshold_of_pos a y hya', softThreshold_of_pos b y hyb']
      -- |(y - a) - (y - b)| = |b - a| = b - a = |a - b|
      have h1 : (y - a) - (y - b) = b - a := by ring
      rw [h1, abs_of_nonneg (sub_nonneg.mpr hab), hdiff]
    · have hyb' : y < -b := by
        have : b < -y := by rwa [abs_of_neg hy0] at habs_gt
        linarith
      have hya' : y < -a := lt_of_lt_of_le hyb' (neg_le_neg hab)
      rw [softThreshold_of_neg a y ha hya', softThreshold_of_neg b y hb hyb']
      have h1 : (y + a) - (y + b) = a - b := by ring
      rw [h1, hdiff]

/-! ## Orthogonal quadratic solution operator -/

noncomputable def orthogonalMap (n lam Z : ℝ) : ℝ :=
  softThreshold (lam / n) Z

/-- Orthogonal soft-threshold never exceeds the absolute pilot. -/
theorem abs_orthogonalMap_le
    (n lam Z : ℝ) (hn : 0 < n) (hlam : 0 ≤ lam) :
    |orthogonalMap n lam Z| ≤ |Z| := by
  simpa [orthogonalMap] using
    abs_softThreshold_le (lam / n) Z (div_nonneg hlam hn.le)

theorem orthogonalMap_lipschitz
    (n lam mu Z : ℝ) (hn : 0 < n) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    |orthogonalMap n lam Z - orthogonalMap n mu Z| ≤ |lam - mu| / n := by
  have ha : 0 ≤ lam / n := div_nonneg hlam hn.le
  have hb : 0 ≤ mu / n := div_nonneg hmu hn.le
  have h := softThreshold_lipschitz_threshold Z (lam / n) (mu / n) ha hb
  have hdiv : |lam / n - mu / n| = |lam - mu| / n := by
    rw [← sub_div, abs_div, abs_of_pos hn]
  simpa [orthogonalMap, hdiv] using h

/-- Selection margin relative to the soft-threshold decision boundary. -/
noncomputable def selectionMargin (n lam Z : ℝ) : ℝ :=
  abs (n * abs Z - lam)

theorem orthogonalMap_eq_zero_iff
    (n lam Z : ℝ) (hn : 0 < n) (hlam : 0 ≤ lam) :
    orthogonalMap n lam Z = 0 ↔ n * abs Z ≤ lam := by
  have hthr : 0 ≤ lam / n := div_nonneg hlam hn.le
  constructor
  · intro h0
    have hle : abs Z ≤ lam / n :=
      (softThreshold_eq_zero_iff (lam / n) Z hthr).mp (by simpa [orthogonalMap] using h0)
    have : abs Z * n ≤ lam := (le_div_iff₀ hn).mp hle
    simpa [mul_comm] using this
  · intro hle
    have : abs Z ≤ lam / n := by
      have : abs Z * n ≤ lam := by simpa [mul_comm] using hle
      exact (le_div_iff₀ hn).mpr this
    exact (softThreshold_eq_zero_iff (lam / n) Z hthr).mpr this

/-- Exact support stability under a strict selection margin.
Pathwise; no independence between `Z` and the weights. -/
theorem support_stable_of_margin
    (n lamStar lamHat Z : ℝ) (hn : 0 < n)
    (hStar : 0 ≤ lamStar) (hHat : 0 ≤ lamHat)
    (hmargin : abs (lamHat - lamStar) < selectionMargin n lamStar Z) :
    (orthogonalMap n lamHat Z = 0 ↔ orthogonalMap n lamStar Z = 0) := by
  set u : ℝ := n * abs Z
  have hΔ : abs (lamHat - lamStar) < abs (u - lamStar) := by
    simpa [selectionMargin, u] using hmargin
  have hge : lamStar - abs (lamHat - lamStar) ≤ lamHat := by
    nlinarith [le_abs_self (lamStar - lamHat), abs_sub_comm lamHat lamStar]
  have hleBound : lamHat ≤ lamStar + abs (lamHat - lamStar) := by
    nlinarith [le_abs_self (lamHat - lamStar)]
  rw [orthogonalMap_eq_zero_iff n lamHat Z hn hHat,
    orthogonalMap_eq_zero_iff n lamStar Z hn hStar]
  constructor
  · intro hhat
    by_contra hstar
    have hstar' : lamStar < u := by
      simpa [u, not_le] using hstar
    have hmar : abs (u - lamStar) = u - lamStar := abs_of_pos (sub_pos.mpr hstar')
    have hgap : lamStar + abs (lamHat - lamStar) < u := by
      rw [hmar] at hΔ; linarith
    have : lamHat < u := lt_of_le_of_lt hleBound hgap
    exact not_le_of_gt (by simpa [u] using this) hhat
  · intro hstar
    by_contra hhat
    have hstar' : u ≤ lamStar := by simpa [u] using hstar
    have hhat' : lamHat < u := by
      simpa [u, not_le] using hhat
    have hmar : abs (u - lamStar) = lamStar - u := by
      rw [abs_of_nonpos (sub_nonpos.mpr hstar')]; ring
    have hgap : u < lamStar - abs (lamHat - lamStar) := by
      rw [hmar] at hΔ; linarith
    exact not_lt_of_ge (le_trans hgap.le hge) hhat'

/-! ## Scalar strong-convexity Lipschitz bound (quadratic special case) -/

theorem quadratic_weighted_lipschitz
    (n lam mu Z : ℝ) (hn : 0 < n) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) :
    |orthogonalMap n lam Z - orthogonalMap n mu Z| ≤ |lam - mu| / n :=
  orthogonalMap_lipschitz n lam mu Z hn hlam hmu

/-- Scaling identity used in plug-in transfer: `√n / n = 1 / √n`. -/
theorem sqrt_div_n (n : ℝ) (hn : 0 < n) : √n / n = 1 / √n := by
  have hn0 : 0 < √n := Real.sqrt_pos.mpr hn
  have hsq : √n * √n = n := Real.mul_self_sqrt hn.le
  refine (div_eq_iff (ne_of_gt hn)).mpr ?_
  -- √n = (1 / √n) * n
  calc
    √n = √n * 1 := (mul_one _).symm
    _ = √n * (√n / √n) := by rw [div_self hn0.ne']
    _ = (√n * √n) / √n := by ring
    _ = n / √n := by rw [hsq]
    _ = (1 / √n) * n := by ring

/-- Deterministic plug-in bound: `√n`-scaled estimator gap ≤ weight gap / `√n`. -/
theorem quadratic_plugin_bound
    (n lamHat lamStar Z : ℝ) (hn : 0 < n) (hHat : 0 ≤ lamHat) (hStar : 0 ≤ lamStar) :
    √n * |orthogonalMap n lamHat Z - orthogonalMap n lamStar Z| ≤
      |lamHat - lamStar| / √n := by
  have h := orthogonalMap_lipschitz n lamHat lamStar Z hn hHat hStar
  have hn0 : 0 ≤ √n := Real.sqrt_nonneg n
  have hstep :
      √n * |orthogonalMap n lamHat Z - orthogonalMap n lamStar Z| ≤
        √n * (|lamHat - lamStar| / n) :=
    mul_le_mul_of_nonneg_left h hn0
  have hrew : √n * (|lamHat - lamStar| / n) = |lamHat - lamStar| / √n := by
    calc
      √n * (|lamHat - lamStar| / n) = |lamHat - lamStar| * (√n / n) := by ring
      _ = |lamHat - lamStar| * (1 / √n) := by rw [sqrt_div_n n hn]
      _ = |lamHat - lamStar| / √n := by ring
  exact hstep.trans (le_of_eq hrew)

end LeanWikiLib.Optimization.WeightedLassoStability
