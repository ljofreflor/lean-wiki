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

/-! ## Tilted local variance (bypass global Popoviciu)

`Var = π_L π_H (H−L)² ≤ π_H (H−L)²`, and the high-rate tilt mass
`π_H ≤ (q H / L) exp(-(H−L) t)` for `t ≥ 0`. When `H t → ∞` this is far
sharper than `(H−L)²/4` and is the intended route past the large-H EmWeight
obstruction.
-/

/-- Bernoulli form yields `Var ≤ π_H (H−L)²`. -/
theorem twoPointSizeBiasedVar_le_tiltB_mul_gap_sq
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointSizeBiasedVar L H q t ≤
      (tiltB H q t / (tiltA L t + tiltB H q t)) * (H - L) ^ 2 := by
  set a : ℝ := tiltA L t
  set b : ℝ := tiltB H q t
  have ha : 0 < a := by dsimp [a, tiltA]; positivity
  have hb : 0 < b := by dsimp [b, tiltB]; positivity
  have hab : 0 < a + b := add_pos ha hb
  rw [twoPointSizeBiasedVar_eq_bernoulli L H q t hL hH hq]
  change (a / (a + b)) * (b / (a + b)) * (H - L) ^ 2 ≤
    (b / (a + b)) * (H - L) ^ 2
  have hπL : a / (a + b) ≤ 1 :=
    div_le_one_of_le₀ (by linarith) hab.le
  have hmul : (a / (a + b)) * (b / (a + b)) ≤ b / (a + b) := by
    have := mul_le_mul_of_nonneg_right hπL (div_nonneg hb.le hab.le)
    simpa using this
  exact mul_le_mul_of_nonneg_right hmul (sq_nonneg _)

/-- High-rate tilt mass bound for `t ≥ 0`. -/
theorem tiltB_div_sum_le_exp_gap
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) (ht : 0 ≤ t)
    (hLH : L ≤ H) :
    tiltB H q t / (tiltA L t + tiltB H q t) ≤
      (q * H / L) * exp (-(H - L) * t) := by
  set a : ℝ := tiltA L t
  set b : ℝ := tiltB H q t
  have ha : 0 < a := by dsimp [a, tiltA]; positivity
  have hb : 0 < b := by dsimp [b, tiltB]; positivity
  have hab : 0 < a + b := add_pos ha hb
  -- b/(a+b) ≤ b/a
  have hle : b / (a + b) ≤ b / a :=
    div_le_div_of_nonneg_left hb.le ha (by linarith)
  have hba : b / a = (q * H / L) * exp (-(H - L) * t) := by
    dsimp [a, b, tiltA, tiltB]
    have hexp : exp (-H * t) / exp (-L * t) = exp (-(H - L) * t) := by
      rw [div_eq_iff (exp_pos _).ne', ← exp_add]
      congr 1; ring
    calc
      (q * H * exp (-H * t)) / (L * exp (-L * t))
          = (q * H / L) * (exp (-H * t) / exp (-L * t)) := by
            field_simp [hL.ne']
      _ = (q * H / L) * exp (-(H - L) * t) := by rw [hexp]
  exact hle.trans hba.le

/-- Tilted variance bound combining the two estimates. -/
theorem twoPointSizeBiasedVar_le_exp_gap
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) (ht : 0 ≤ t)
    (hLH : L ≤ H) :
    twoPointSizeBiasedVar L H q t ≤
      (q * H / L) * exp (-(H - L) * t) * (H - L) ^ 2 := by
  have h1 := twoPointSizeBiasedVar_le_tiltB_mul_gap_sq L H q t hL hH hq
  have h2 := tiltB_div_sum_le_exp_gap L H q t hL hH hq ht hLH
  have hnn : 0 ≤ (H - L) ^ 2 := sq_nonneg _
  exact le_trans h1 (mul_le_mul_of_nonneg_right h2 hnn)

/-- Mean-value Lip on an interval using a uniform tilted-variance bound. -/
theorem twoPointWeight_lipschitz_of_var_bound
    (L H q : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (t1 t2 M : ℝ) (hM : 0 ≤ M)
    (hvar : ∀ t, t ∈ Icc (min t1 t2) (max t1 t2) →
      twoPointSizeBiasedVar L H q t ≤ M) :
    |twoPointWeight L H q t1 - twoPointWeight L H q t2| ≤ M * |t1 - t2| := by
  have hH : 0 < H := lt_trans hL hLH
  rcases lt_trichotomy t1 t2 with hlt | heq | hgt
  · have hcont : ContinuousOn (fun u => twoPointWeight L H q u) (Icc t1 t2) :=
      fun t _ => (hasDerivAt_twoPointWeight L H q t hL hH hq).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun u => twoPointWeight L H q u) (Ioo t1 t2) :=
      fun t _ =>
        (hasDerivAt_twoPointWeight L H q t hL hH hq).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ :=
      exists_deriv_eq_slope (fun u => twoPointWeight L H q u) hlt hcont hdiff
    have hc' : deriv (fun u => twoPointWeight L H q u) c =
        -twoPointSizeBiasedVar L H q c :=
      twoPointWeight_deriv L H q c hL hH hq
    have hcI : c ∈ Icc (min t1 t2) (max t1 t2) := by
      simp [min_eq_left hlt.le, max_eq_right hlt.le]
      exact ⟨hc.1.le, hc.2.le⟩
    have hbound : |deriv (fun u => twoPointWeight L H q u) c| ≤ M := by
      rw [hc', abs_neg, abs_of_nonneg (twoPointSizeBiasedVar_nonneg L H q c hL hH hq)]
      exact hvar c hcI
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
  · simp [heq]
  · have hcont : ContinuousOn (fun u => twoPointWeight L H q u) (Icc t2 t1) :=
      fun t _ => (hasDerivAt_twoPointWeight L H q t hL hH hq).continuousAt.continuousWithinAt
    have hdiff : DifferentiableOn ℝ (fun u => twoPointWeight L H q u) (Ioo t2 t1) :=
      fun t _ =>
        (hasDerivAt_twoPointWeight L H q t hL hH hq).differentiableAt.differentiableWithinAt
    obtain ⟨c, hc, hslope⟩ :=
      exists_deriv_eq_slope (fun u => twoPointWeight L H q u) hgt hcont hdiff
    have hc' : deriv (fun u => twoPointWeight L H q u) c =
        -twoPointSizeBiasedVar L H q c :=
      twoPointWeight_deriv L H q c hL hH hq
    have hcI : c ∈ Icc (min t1 t2) (max t1 t2) := by
      simp [min_eq_right hgt.le, max_eq_left hgt.le]
      exact ⟨hc.1.le, hc.2.le⟩
    have hbound : |deriv (fun u => twoPointWeight L H q u) c| ≤ M := by
      rw [hc', abs_neg, abs_of_nonneg (twoPointSizeBiasedVar_nonneg L H q c hL hH hq)]
      exact hvar c hcI
    have hne : t1 - t2 ≠ 0 := sub_ne_zero.mpr hgt.ne'
    have hmul :
        twoPointWeight L H q t1 - twoPointWeight L H q t2 =
          deriv (fun u => twoPointWeight L H q u) c * (t1 - t2) :=
      (div_eq_iff hne).mp hslope.symm
    have hrew :
        |twoPointWeight L H q t1 - twoPointWeight L H q t2| =
          |deriv (fun u => twoPointWeight L H q u) c| * |t1 - t2| := by
      rw [hmul, abs_mul]
    rw [hrew]
    exact mul_le_mul_of_nonneg_right hbound (abs_nonneg _)

/-- On `[0, τ]`, tilted Var is bounded by the exp-gap envelope at 0
(monotonicity of the envelope in `t` for `H ≥ L`). -/
theorem twoPointSizeBiasedVar_le_exp_gap_on_Icc_zero
    (L H q τ t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q)
    (hLH : L ≤ H) (_hτ : 0 ≤ τ) (ht : t ∈ Icc 0 τ) :
    twoPointSizeBiasedVar L H q t ≤
      (q * H / L) * (H - L) ^ 2 := by
  have ht0 : 0 ≤ t := ht.1
  have h := twoPointSizeBiasedVar_le_exp_gap L H q t hL hH hq ht0 hLH
  have hexp : exp (-(H - L) * t) ≤ 1 := by
    have harg : -(H - L) * t ≤ 0 := by
      have : 0 ≤ (H - L) * t := mul_nonneg (sub_nonneg.mpr hLH) ht0
      linarith
    exact exp_le_one_iff.mpr harg
  have : (q * H / L) * exp (-(H - L) * t) * (H - L) ^ 2 ≤
      (q * H / L) * (H - L) ^ 2 := by
    have : (q * H / L) * exp (-(H - L) * t) ≤ q * H / L := by
      nlinarith [hexp, div_nonneg (mul_nonneg hq.le hH.le) hL.le]
    exact mul_le_mul_of_nonneg_right this (sq_nonneg _)
  exact le_trans h this

/-- Weight increment on `[0, τ]` under the tilted envelope at its worst point
(t = 0): `|φ(τ) − φ(0)| ≤ (q H / L) (H − L)² τ`. -/
theorem twoPointWeight_diff_le_exp_gap_at_zero
    (L H q τ : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (hτ : 0 ≤ τ) :
    |twoPointWeight L H q τ - twoPointWeight L H q 0| ≤
      (q * H / L) * (H - L) ^ 2 * τ := by
  have hH : 0 < H := lt_trans hL hLH
  set α := H - L
  have hM : 0 ≤ (q * H / L) * α ^ 2 := by positivity
  have hlip :=
    twoPointWeight_lipschitz_of_var_bound L H q hL hLH hq τ 0
      ((q * H / L) * α ^ 2) hM (fun t ht => by
        have ht' : t ∈ Icc 0 τ := by
          simpa [min_eq_right hτ, max_eq_left hτ] using ht
        have hvar := twoPointSizeBiasedVar_le_exp_gap L H q t hL hH hq ht'.1 hLH.le
        have hexp : exp (-α * t) ≤ 1 := by
          have : -α * t ≤ 0 := by
            have hα : 0 ≤ α := le_of_lt (sub_pos.mpr hLH)
            nlinarith [ht'.1, hα]
          exact exp_le_one_iff.mpr this
        have : (q * H / L) * exp (-α * t) * α ^ 2 ≤ (q * H / L) * α ^ 2 := by
          have h1 : (q * H / L) * exp (-α * t) ≤ q * H / L := by
            nlinarith [hexp, div_nonneg (mul_nonneg hq.le hH.le) hL.le]
          exact mul_le_mul_of_nonneg_right h1 (sq_nonneg _)
        exact le_trans (by simpa [α] using hvar) this)
  simpa [α, abs_sub_comm, abs_of_nonneg hτ] using hlip

/-- Global nonnegative tilted Lip: for `t₁,t₂ ≥ 0`,
`|φ(t₁)−φ(t₂)| ≤ (q H / L)(H−L)² |t₁−t₂|`. -/
theorem twoPointWeight_diff_le_tilted
    (L H q t1 t2 : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (ht1 : 0 ≤ t1) (ht2 : 0 ≤ t2) :
    |twoPointWeight L H q t1 - twoPointWeight L H q t2| ≤
      (q * H / L) * (H - L) ^ 2 * |t1 - t2| := by
  have hH : 0 < H := lt_trans hL hLH
  set α := H - L
  set M := (q * H / L) * α ^ 2
  have hM : 0 ≤ M := by positivity
  have hlip :=
    twoPointWeight_lipschitz_of_var_bound L H q hL hLH hq t1 t2 M hM
      (fun t ht => by
        have ht0 : 0 ≤ t := le_trans (le_min ht1 ht2) ht.1
        have hvar :=
          twoPointSizeBiasedVar_le_exp_gap L H q t hL hH hq ht0 hLH.le
        have hexp : exp (-α * t) ≤ 1 := by
          have : -α * t ≤ 0 := by
            have hα : 0 ≤ α := le_of_lt (sub_pos.mpr hLH)
            nlinarith [ht0, hα]
          exact exp_le_one_iff.mpr this
        have : (q * H / L) * exp (-α * t) * α ^ 2 ≤ M := by
          have h1 : (q * H / L) * exp (-α * t) ≤ q * H / L := by
            nlinarith [hexp, div_nonneg (mul_nonneg hq.le hH.le) hL.le]
          simpa [M, α] using mul_le_mul_of_nonneg_right h1 (sq_nonneg α)
        exact le_trans (by simpa [α] using hvar) this)
  simpa [M, α] using hlip

end LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
