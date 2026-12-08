/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Tactic

/-!
# Prior sensitivity via `w' = -Var`

Local Lipschitz control of EM weights under coefficient perturbations,
using the size-biased tilted variance bound for two-point mixers:

`0 ≤ Var_t(λ) ≤ (H - L)² / 4`, hence `|w(t₁) - w(t₂)| ≤ ((H-L)²/4) |t₁ - t₂|`.
-/

namespace LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity

open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open Real Set

private noncomputable def tiltA (L t : ℝ) : ℝ := L * exp (-L * t)
private noncomputable def tiltB (H q t : ℝ) : ℝ := q * H * exp (-H * t)

theorem twoPointSizeBiasedVar_eq_bernoulli
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointSizeBiasedVar L H q t =
      (tiltA L t / (tiltA L t + tiltB H q t)) *
        (tiltB H q t / (tiltA L t + tiltB H q t)) * (H - L) ^ 2 := by
  have hm1pos := twoPointM1_pos L H q t hL hH hq
  have hm1ne := hm1pos.ne'
  have hdisc := twoPoint_moment_discriminant L H q t
  have hexp : exp (-L * t) * exp (-H * t) = exp (-(L + H) * t) := by
    rw [← exp_add]; congr 1; ring
  have hab :
      tiltA L t * tiltB H q t * (H - L) ^ 2 =
        L * H * (H - L) ^ 2 * q * exp (-(L + H) * t) := by
    simp only [tiltA, tiltB]
    calc
      L * exp (-L * t) * (q * H * exp (-H * t)) * (H - L) ^ 2
          = L * H * q * (H - L) ^ 2 * (exp (-L * t) * exp (-H * t)) := by ring
      _ = L * H * q * (H - L) ^ 2 * exp (-(L + H) * t) := by rw [hexp]
      _ = L * H * (H - L) ^ 2 * q * exp (-(L + H) * t) := by ring
  have hm1 : twoPointM1 L H q t = tiltA L t + tiltB H q t := by
    simp [twoPointM1, tiltA, tiltB]
  rw [twoPoint_var_as_quot L H q t hL hH hq, hdisc, ← hab, hm1]
  field_simp [hm1ne]

theorem twoPointSizeBiasedVar_le_quarter_gap_sq
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointSizeBiasedVar L H q t ≤ (H - L) ^ 2 / 4 := by
  set a : ℝ := tiltA L t
  set b : ℝ := tiltB H q t
  have ha : 0 < a := by dsimp [a, tiltA]; positivity
  have hb : 0 < b := by dsimp [b, tiltB]; positivity
  have hab : 0 < a + b := add_pos ha hb
  rw [twoPointSizeBiasedVar_eq_bernoulli L H q t hL hH hq]
  change (a / (a + b)) * (b / (a + b)) * (H - L) ^ 2 ≤ (H - L) ^ 2 / 4
  have hprod : (a / (a + b)) * (b / (a + b)) ≤ (1 : ℝ) / 4 := by
    have h4 : 4 * (a * b) ≤ (a + b) ^ 2 := by nlinarith [sq_nonneg (a - b)]
    have hden : 0 < (a + b) ^ 2 := sq_pos_of_pos hab
    have : a * b / (a + b) ^ 2 ≤ (1 : ℝ) / 4 := by
      rw [div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 4)]
      linarith
    convert this using 1
    field_simp
  have hnn : 0 ≤ (H - L) ^ 2 := sq_nonneg _
  calc
    (a / (a + b)) * (b / (a + b)) * (H - L) ^ 2
        ≤ ((1 : ℝ) / 4) * (H - L) ^ 2 :=
          mul_le_mul_of_nonneg_right hprod hnn
    _ = (H - L) ^ 2 / 4 := by ring

/-- Local Lipschitz constant of the two-point EM weight. -/
theorem twoPointWeight_lipschitz
    (L H q : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (t1 t2 : ℝ) :
    |twoPointWeight L H q t1 - twoPointWeight L H q t2| ≤
      ((H - L) ^ 2 / 4) * |t1 - t2| := by
  have hH : 0 < H := lt_trans hL hLH
  wlog hlt : t1 < t2 generalizing t1 t2
  · rcases lt_trichotomy t1 t2 with h | h | h
    · exact this t1 t2 h
    · simp [h]
    · simpa [abs_sub_comm] using this t2 t1 h
  have hcont : ContinuousOn (fun u => twoPointWeight L H q u) (Icc t1 t2) :=
    fun t _ => (hasDerivAt_twoPointWeight L H q t hL hH hq).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun u => twoPointWeight L H q u) (Ioo t1 t2) :=
    fun t _ => (hasDerivAt_twoPointWeight L H q t hL hH hq).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hslope⟩ :=
    exists_deriv_eq_slope (fun u => twoPointWeight L H q u) hlt hcont hdiff
  have hc' : deriv (fun u => twoPointWeight L H q u) c =
      -twoPointSizeBiasedVar L H q c :=
    twoPointWeight_deriv L H q c hL hH hq
  have hbound : |deriv (fun u => twoPointWeight L H q u) c| ≤ (H - L) ^ 2 / 4 := by
    rw [hc', abs_neg, abs_of_nonneg (twoPointSizeBiasedVar_nonneg L H q c hL hH hq)]
    exact twoPointSizeBiasedVar_le_quarter_gap_sq L H q c hL hH hq
  have hne : t2 - t1 ≠ 0 := sub_ne_zero.mpr hlt.ne'
  have hmul :
      twoPointWeight L H q t2 - twoPointWeight L H q t1 =
        deriv (fun u => twoPointWeight L H q u) c * (t2 - t1) :=
    (div_eq_iff hne).mp hslope.symm
  have hrew :
      |twoPointWeight L H q t2 - twoPointWeight L H q t1| =
        |deriv (fun u => twoPointWeight L H q u) c| * |t2 - t1| := by
    rw [hmul, abs_mul]
  rw [abs_sub_comm, hrew, abs_sub_comm t1 t2]
  exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)

/-- Stability restriction linking coefficient error to selection margin. -/
theorem weight_pert_lt_margin_of_coeff_pert
    (L H q t ε Δ : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (_hε : 0 ≤ ε)
    (hrest : ((H - L) ^ 2 / 4) * ε < Δ) :
    ∀ t', |t' - t| ≤ ε →
      |twoPointWeight L H q t' - twoPointWeight L H q t| < Δ := by
  intro t' ht'
  have hlip := twoPointWeight_lipschitz L H q hL hLH hq t' t
  have : ((H - L) ^ 2 / 4) * |t' - t| ≤ ((H - L) ^ 2 / 4) * ε :=
    mul_le_mul_of_nonneg_left ht' (by positivity)
  exact lt_of_le_of_lt (hlip.trans this) hrest

end LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
