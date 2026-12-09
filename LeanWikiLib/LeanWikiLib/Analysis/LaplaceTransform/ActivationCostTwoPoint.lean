/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Analysis.LaplaceTransform.Weight
import LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
import LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Tactic

/-!
# Two-point Laplace activation cost and KL identities

For `m(t) = twoPointM1 L H q t = L e^{-L t} + q H e^{-H t}`,

```
ρ(t) = -log(m(t)/m(0)) = log(m(0)/m(t)),
h(t) = twoPointRho L H q t = q H e^{-H t}/m(t),
w(t) = twoPointWeight L H q t = L + (H-L) h(t),
g(t) = ρ(t) - t w(t).
```

The Bernoulli KL between responsibilities equals `g`. Derivatives: `ρ'=w`,
`g'=t Var`. Nonnegativity of `g` on `[0,∞)` follows from KL ≥ 0.

The refined majorant uses the activation indicator:
`M(t|s) = w(s) t + g(s) 1_{t>0}`.
-/

set_option maxHeartbeats 800000

namespace LeanWikiLib.Analysis.LaplaceTransform.ActivationCostTwoPoint

open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
open Real Set

/-- Marginal Laplace moment ratio penalty. -/
noncomputable def twoPointPenalty (L H q t : ℝ) : ℝ :=
  -log (twoPointM1 L H q t / twoPointM1 L H q 0)

/-- Activation / L0 surcharge `g(t) = ρ(t) - t w(t)`. -/
noncomputable def twoPointActivationCost (L H q t : ℝ) : ℝ :=
  twoPointPenalty L H q t - t * twoPointWeight L H q t

/-- Bernoulli KL between tilted high-rate responsibilities. -/
noncomputable def twoPointResponsibilityKL (L H q t : ℝ) : ℝ :=
  let p := twoPointRho L H q t
  let p0 := twoPointRho L H q 0
  p * log (p / p0) + (1 - p) * log ((1 - p) / (1 - p0))

/-- Refined majorant `M(t|s) = w(s) t + g(s) 1_{t>0}`. -/
noncomputable def twoPointRefinedMajorant (L H q s t : ℝ) : ℝ :=
  twoPointWeight L H q s * t +
    (if 0 < t then twoPointActivationCost L H q s else 0)

/-- Continuous surrogate without the indicator (valid majorant for all `t` when `g(s)≥0`). -/
noncomputable def twoPointContinuousMajorant (L H q s t : ℝ) : ℝ :=
  twoPointWeight L H q s * t + twoPointActivationCost L H q s

@[simp] theorem twoPointPenalty_zero
    (L H q : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointPenalty L H q 0 = 0 := by
  have hm : twoPointM1 L H q 0 / twoPointM1 L H q 0 = 1 :=
    div_self (twoPointM1_pos L H q 0 hL hH hq).ne'
  simp [twoPointPenalty, hm, log_one]

@[simp] theorem twoPointActivationCost_zero
    (L H q : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointActivationCost L H q 0 = 0 := by
  simp [twoPointActivationCost, twoPointPenalty_zero L H q hL hH hq]

theorem twoPointPenalty_eq_log_ratio
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointPenalty L H q t =
      log (twoPointM1 L H q 0 / twoPointM1 L H q t) := by
  have hm := (twoPointM1_pos L H q t hL hH hq).ne'
  have hm0 := (twoPointM1_pos L H q 0 hL hH hq).ne'
  simp only [twoPointPenalty]
  rw [log_div hm hm0, neg_sub, ← log_div hm0 hm]

theorem twoPointPenalty_eq_majorant (L H q t : ℝ) :
    twoPointPenalty L H q t =
      twoPointWeight L H q t * t + twoPointActivationCost L H q t := by
  simp [twoPointActivationCost]; ring

theorem twoPointContinuousMajorant_exact_at_contact (L H q s : ℝ) :
    twoPointContinuousMajorant L H q s s = twoPointPenalty L H q s :=
  (twoPointPenalty_eq_majorant L H q s).symm

/-! ## Responsibility bounds and complements -/

theorem twoPointRho_pos
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    0 < twoPointRho L H q t := by
  rw [twoPointRho_eq L H q t hL hH hq]
  positivity

theorem twoPointRho_lt_one
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointRho L H q t < 1 := by
  rw [twoPointRho_eq L H q t hL hH hq]
  have hden : 0 < L * exp ((H - L) * t) + q * H := by positivity
  rw [div_lt_one hden]
  have : 0 < L * exp ((H - L) * t) := by positivity
  linarith

theorem twoPointRho_eq_num_over_m1
    (L H q t : ℝ) :
    twoPointRho L H q t = q * H * exp (-H * t) / twoPointM1 L H q t := by
  simp [twoPointRho, twoPointM1]

theorem one_sub_twoPointRho
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    1 - twoPointRho L H q t =
      L * exp (-L * t) / twoPointM1 L H q t := by
  have hm := (twoPointM1_pos L H q t hL hH hq).ne'
  have hr := twoPointRho_eq_num_over_m1 L H q t
  have hnum :
      twoPointM1 L H q t - q * H * exp (-H * t) = L * exp (-L * t) := by
    simp [twoPointM1]
  calc
    1 - twoPointRho L H q t
        = 1 - q * H * exp (-H * t) / twoPointM1 L H q t := by rw [hr]
    _ = (twoPointM1 L H q t - q * H * exp (-H * t)) / twoPointM1 L H q t := by
          field_simp [hm]
    _ = L * exp (-L * t) / twoPointM1 L H q t := by rw [hnum]

/-! ## Log-ratio identities -/

theorem log_twoPointRho_ratio
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    log (twoPointRho L H q t / twoPointRho L H q 0) =
      twoPointPenalty L H q t - H * t := by
  have hm := fun u => twoPointM1_pos L H q u hL hH hq
  have hρt := twoPointRho_eq_num_over_m1 L H q t
  have hρ0 : twoPointRho L H q 0 = q * H / twoPointM1 L H q 0 := by
    simp [twoPointRho_eq_num_over_m1, exp_zero]
  have hqH : 0 < q * H := mul_pos hq hH
  have hratio :
      twoPointRho L H q t / twoPointRho L H q 0 =
        (twoPointM1 L H q 0 / twoPointM1 L H q t) * exp (-H * t) := by
    rw [hρt, hρ0]
    field_simp [(hm 0).ne', (hm t).ne', hqH.ne']
  have hpos_m : 0 < twoPointM1 L H q 0 / twoPointM1 L H q t :=
    div_pos (hm 0) (hm t)
  rw [hratio, log_mul hpos_m.ne' (exp_pos _).ne', log_exp,
    twoPointPenalty_eq_log_ratio L H q t hL hH hq]
  ring

theorem log_one_sub_twoPointRho_ratio
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    log ((1 - twoPointRho L H q t) / (1 - twoPointRho L H q 0)) =
      twoPointPenalty L H q t - L * t := by
  have hm := fun u => twoPointM1_pos L H q u hL hH hq
  have h1t := one_sub_twoPointRho L H q t hL hH hq
  have h10 := one_sub_twoPointRho L H q 0 hL hH hq
  have hratio :
      (1 - twoPointRho L H q t) / (1 - twoPointRho L H q 0) =
        (twoPointM1 L H q 0 / twoPointM1 L H q t) * exp (-L * t) := by
    rw [h1t, h10]
    simp only [mul_zero, exp_zero]
    field_simp [(hm 0).ne', (hm t).ne', hL.ne']
  have hpos_m : 0 < twoPointM1 L H q 0 / twoPointM1 L H q t :=
    div_pos (hm 0) (hm t)
  rw [hratio, log_mul hpos_m.ne' (exp_pos _).ne', log_exp,
    twoPointPenalty_eq_log_ratio L H q t hL hH hq]
  ring

/-- Core identity: `g(t) = KL(q_t ‖ q_0)`. -/
theorem twoPointActivationCost_eq_responsibilityKL
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointActivationCost L H q t = twoPointResponsibilityKL L H q t := by
  have hlogH := log_twoPointRho_ratio L H q t hL hH hq
  have hlogL := log_one_sub_twoPointRho_ratio L H q t hL hH hq
  have hw := twoPointWeight_eq_L_add L H q t hL hH hq
  have hw' :
      twoPointWeight L H q t =
        twoPointRho L H q t * H + (1 - twoPointRho L H q t) * L := by
    rw [hw]; ring
  simp only [twoPointActivationCost, twoPointResponsibilityKL]
  rw [hlogH, hlogL, hw']
  ring

private theorem bernoulliKL_term_nonneg
    (p q : ℝ) (hp : 0 < p) (hq : 0 < q) :
    0 ≤ p * log (p / q) + q - p := by
  have hlog : log (p / q) ≥ 1 - q / p := by
    have h1 : log (q / p) ≤ q / p - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hq hp)
    have : log (q / p) = -log (p / q) := by
      rw [log_div hq.ne' hp.ne', log_div hp.ne' hq.ne']; ring
    linarith [this ▸ h1]
  have hmul := mul_le_mul_of_nonneg_left hlog hp.le
  have hsimp : p * (1 - q / p) = p - q := by field_simp [hp.ne']
  linarith [hmul, hsimp]

/-- Nonnegativity of activation cost via Bernoulli KL ≥ 0. -/
theorem twoPointActivationCost_nonneg
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    0 ≤ twoPointActivationCost L H q t := by
  rw [twoPointActivationCost_eq_responsibilityKL L H q t hL hH hq]
  set p := twoPointRho L H q t
  set p0 := twoPointRho L H q 0
  have hp1 : 0 < p := twoPointRho_pos L H q t hL hH hq
  have hp2 : p < 1 := twoPointRho_lt_one L H q t hL hH hq
  have hq1 : 0 < p0 := twoPointRho_pos L H q 0 hL hH hq
  have hq2 : p0 < 1 := twoPointRho_lt_one L H q 0 hL hH hq
  have hterm1 := bernoulliKL_term_nonneg p p0 hp1 hq1
  have hterm2 := bernoulliKL_term_nonneg (1 - p) (1 - p0)
    (sub_pos.mpr hp2) (sub_pos.mpr hq2)
  have : 0 ≤ p * log (p / p0) + (1 - p) * log ((1 - p) / (1 - p0)) := by
    linarith [hterm1, hterm2]
  simpa [twoPointResponsibilityKL, p, p0] using this

/-! ## Bregman / two-tilt KL identity -/

/-- Relative KL between two tilts:
`KL(q_s ‖ q_t) = ρ(s) + (t − s) w(s) − ρ(t)`. -/
theorem twoPointResponsibilityKL_bregman
    (L H q s t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    let hs := twoPointRho L H q s
    let ht := twoPointRho L H q t
    hs * log (hs / ht) + (1 - hs) * log ((1 - hs) / (1 - ht)) =
      twoPointPenalty L H q s + (t - s) * twoPointWeight L H q s -
        twoPointPenalty L H q t := by
  dsimp
  set hs := twoPointRho L H q s
  set ht := twoPointRho L H q t
  set h0 := twoPointRho L H q 0
  have hlogH_s := log_twoPointRho_ratio L H q s hL hH hq
  have hlogH_t := log_twoPointRho_ratio L H q t hL hH hq
  have hlogL_s := log_one_sub_twoPointRho_ratio L H q s hL hH hq
  have hlogL_t := log_one_sub_twoPointRho_ratio L H q t hL hH hq
  have hpos_s : 0 < hs := twoPointRho_pos L H q s hL hH hq
  have hpos_t : 0 < ht := twoPointRho_pos L H q t hL hH hq
  have hlt_s : hs < 1 := twoPointRho_lt_one L H q s hL hH hq
  have hlt_t : ht < 1 := twoPointRho_lt_one L H q t hL hH hq
  have h0pos : 0 < h0 := twoPointRho_pos L H q 0 hL hH hq
  have hratioH :
      log (hs / ht) =
        (twoPointPenalty L H q s - H * s) - (twoPointPenalty L H q t - H * t) := by
    have heq : hs / ht = (hs / h0) / (ht / h0) := by field_simp [h0pos.ne']
    have hpos1 : 0 < hs / h0 := div_pos hpos_s h0pos
    have hpos2 : 0 < ht / h0 := div_pos hpos_t h0pos
    rw [heq, log_div hpos1.ne' hpos2.ne']
    have hs_log : log (hs / h0) = twoPointPenalty L H q s - H * s := by
      simpa [hs, h0] using hlogH_s
    have ht_log : log (ht / h0) = twoPointPenalty L H q t - H * t := by
      simpa [ht, h0] using hlogH_t
    linarith [hs_log, ht_log]
  have hratioL :
      log ((1 - hs) / (1 - ht)) =
        (twoPointPenalty L H q s - L * s) - (twoPointPenalty L H q t - L * t) := by
    set c0 := 1 - h0
    have h1s : 0 < 1 - hs := sub_pos.mpr hlt_s
    have h1t : 0 < 1 - ht := sub_pos.mpr hlt_t
    have hc0 : 0 < c0 := by
      simpa [c0, h0] using sub_pos.mpr (twoPointRho_lt_one L H q 0 hL hH hq)
    have heq : (1 - hs) / (1 - ht) = ((1 - hs) / c0) / ((1 - ht) / c0) := by
      field_simp [hc0.ne']
    have hpos1 : 0 < (1 - hs) / c0 := div_pos h1s hc0
    have hpos2 : 0 < (1 - ht) / c0 := div_pos h1t hc0
    rw [heq, log_div hpos1.ne' hpos2.ne']
    have hs_log : log ((1 - hs) / c0) = twoPointPenalty L H q s - L * s := by
      simpa [hs, h0, c0] using hlogL_s
    have ht_log : log ((1 - ht) / c0) = twoPointPenalty L H q t - L * t := by
      simpa [ht, h0, c0] using hlogL_t
    linarith [hs_log, ht_log]
  have hw := twoPointWeight_eq_L_add L H q s hL hH hq
  have hw' : twoPointWeight L H q s = hs * H + (1 - hs) * L := by
    rw [hw]; ring
  rw [hratioH, hratioL, hw']
  ring

/-! ## Derivatives `ρ' = w` and `g' = t Var` -/

private theorem hasDerivAt_log_m
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    HasDerivAt (fun u => log (twoPointM1 L H q u))
      (-twoPointWeight L H q t) t := by
  have hmpos := twoPointM1_pos L H q t hL hH hq
  have hm1 := hasDerivAt_twoPointM1 L H q t
  have hcomp :
      HasDerivAt (log ∘ twoPointM1 L H q)
        ((twoPointM1 L H q t)⁻¹ * (-twoPointM2 L H q t)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_log hmpos.ne') hm1
  have hval :
      (twoPointM1 L H q t)⁻¹ * (-twoPointM2 L H q t) =
        -twoPointWeight L H q t := by
    simp [twoPointWeight, emWeightOfMoments, div_eq_inv_mul]
  rwa [hval] at hcomp

theorem hasDerivAt_twoPointPenalty
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    HasDerivAt (twoPointPenalty L H q) (twoPointWeight L H q t) t := by
  have hm0 := twoPointM1_pos L H q 0 hL hH hq
  have hfun :
      (fun u => twoPointPenalty L H q u) =
        fun u => log (twoPointM1 L H q 0) - log (twoPointM1 L H q u) := by
    funext u
    have hm := twoPointM1_pos L H q u hL hH hq
    rw [twoPointPenalty_eq_log_ratio L H q u hL hH hq, log_div hm0.ne' hm.ne']
  have hsub :=
    (hasDerivAt_const t (log (twoPointM1 L H q 0))).sub
      (hasDerivAt_log_m L H q t hL hH hq)
  have hsub' :
      HasDerivAt (fun u => log (twoPointM1 L H q 0) - log (twoPointM1 L H q u))
        (twoPointWeight L H q t) t := by
    convert hsub using 1
    ring
  rwa [← hfun] at hsub'

theorem hasDerivAt_twoPointActivationCost
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    HasDerivAt (twoPointActivationCost L H q)
      (t * twoPointSizeBiasedVar L H q t) t := by
  have hρ := hasDerivAt_twoPointPenalty L H q t hL hH hq
  have hw := hasDerivAt_twoPointWeight L H q t hL hH hq
  have hfun :
      (fun u => twoPointActivationCost L H q u) =
        fun u => twoPointPenalty L H q u - u * twoPointWeight L H q u := rfl
  have hmul' :
      HasDerivAt (fun u => u * twoPointWeight L H q u)
        (twoPointWeight L H q t - t * twoPointSizeBiasedVar L H q t) t := by
    have hprod := (hasDerivAt_id (t : ℝ)).mul hw
    convert hprod using 1
    · rfl
    · simp [id]; ring
  have hgoal :
      HasDerivAt (fun u => twoPointPenalty L H q u - u * twoPointWeight L H q u)
        (t * twoPointSizeBiasedVar L H q t) t := by
    convert hρ.sub hmul' using 1
    ring
  rwa [← hfun] at hgoal

theorem twoPointWeight_deriv_eq_neg_var
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    deriv (fun u => twoPointWeight L H q u) t =
      -twoPointSizeBiasedVar L H q t :=
  twoPointWeight_deriv L H q t hL hH hq

/-- Strict positivity of `g` for `t > 0` when `L ≠ H`, via MVT and
`Var = (m₁ m₃ - m₂²)/m₁² > 0`. -/
theorem twoPointActivationCost_pos_of_ne
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q)
    (hne : L ≠ H) (ht : 0 < t) :
    0 < twoPointActivationCost L H q t := by
  have hcont : ContinuousOn (twoPointActivationCost L H q) (Icc 0 t) := by
    intro u _
    exact (hasDerivAt_twoPointActivationCost L H q u hL hH hq).continuousAt.continuousWithinAt
  have hdiff : DifferentiableOn ℝ (twoPointActivationCost L H q) (Ioo 0 t) := by
    intro u _
    exact (hasDerivAt_twoPointActivationCost L H q u hL hH hq).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc, hMVT⟩ :=
    exists_deriv_eq_slope (twoPointActivationCost L H q) ht hcont hdiff
  have hderivc := (hasDerivAt_twoPointActivationCost L H q c hL hH hq).deriv
  have hslope :
      (twoPointActivationCost L H q t - twoPointActivationCost L H q 0) / t =
        c * twoPointSizeBiasedVar L H q c := by
    have h := hMVT
    simp only [sub_zero] at h
    exact h.symm.trans hderivc
  have hsub :
      twoPointActivationCost L H q t =
        t * (c * twoPointSizeBiasedVar L H q c) := by
    have hz := twoPointActivationCost_zero L H q hL hH hq
    have h := congrArg (fun z => z * t) hslope
    field_simp [ht.ne'] at h
    linarith [h, hz]
  have hvar_pos : 0 < twoPointSizeBiasedVar L H q c := by
    rw [twoPoint_var_as_quot L H q c hL hH hq]
    have hm := twoPointM1_pos L H q c hL hH hq
    have hnum : 0 < twoPointM1 L H q c * twoPointM3 L H q c - twoPointM2 L H q c ^ 2 := by
      rw [twoPoint_moment_discriminant]
      have hgap : 0 < (H - L) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hne.symm)
      positivity
    exact div_pos hnum (pow_pos hm 2)
  have hpos : 0 < t * (c * twoPointSizeBiasedVar L H q c) :=
    mul_pos ht (mul_pos hc.1 hvar_pos)
  rwa [hsub]

/-! ## Refined majorant inequalities -/

theorem twoPointContinuousMajorant_ge_penalty
    (L H q s t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointPenalty L H q t ≤ twoPointContinuousMajorant L H q s t := by
  have hKL := twoPointResponsibilityKL_bregman L H q s t hL hH hq
  dsimp at hKL
  set hs := twoPointRho L H q s
  set ht := twoPointRho L H q t
  have hp1 : 0 < hs := twoPointRho_pos L H q s hL hH hq
  have hp2 : hs < 1 := twoPointRho_lt_one L H q s hL hH hq
  have hq1 : 0 < ht := twoPointRho_pos L H q t hL hH hq
  have hq2 : ht < 1 := twoPointRho_lt_one L H q t hL hH hq
  have hterm1 := bernoulliKL_term_nonneg hs ht hp1 hq1
  have hterm2 := bernoulliKL_term_nonneg (1 - hs) (1 - ht)
    (sub_pos.mpr hp2) (sub_pos.mpr hq2)
  have hKLnn :
      0 ≤ hs * log (hs / ht) + (1 - hs) * log ((1 - hs) / (1 - ht)) := by
    linarith [hterm1, hterm2]
  have hB :
      0 ≤ twoPointPenalty L H q s + (t - s) * twoPointWeight L H q s -
        twoPointPenalty L H q t := by
    rw [← hKL]; exact hKLnn
  have hw_expand :
      twoPointPenalty L H q s + (t - s) * twoPointWeight L H q s =
        twoPointWeight L H q s * t + twoPointActivationCost L H q s := by
    simp [twoPointActivationCost]; ring
  have : twoPointPenalty L H q t ≤
      twoPointWeight L H q s * t + twoPointActivationCost L H q s := by
    linarith [hB, hw_expand]
  simpa [twoPointContinuousMajorant] using this

theorem twoPointRefinedMajorant_ge_penalty
    (L H q s t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q)
    (_hs0 : 0 ≤ s) (ht0 : 0 ≤ t) :
    twoPointPenalty L H q t ≤ twoPointRefinedMajorant L H q s t := by
  by_cases ht : 0 < t
  · have hge := twoPointContinuousMajorant_ge_penalty L H q s t hL hH hq
    simpa [twoPointRefinedMajorant, twoPointContinuousMajorant, ht] using hge
  · have ht' : t = 0 := le_antisymm (le_of_not_gt ht) ht0
    subst ht'
    simp [twoPointRefinedMajorant, twoPointPenalty_zero L H q hL hH hq]

theorem twoPointRefinedMajorant_exact_at_contact
    (L H q s : ℝ) (_hL : 0 < L) (_hH : 0 < H) (_hq : 0 < q) (hs : 0 < s) :
    twoPointRefinedMajorant L H q s s = twoPointPenalty L H q s := by
  simp [twoPointRefinedMajorant, hs, twoPointActivationCost]
  ring

theorem twoPointRefinedMajorant_at_zero
    (L H q s : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointRefinedMajorant L H q s 0 = twoPointPenalty L H q 0 := by
  simp [twoPointRefinedMajorant, twoPointPenalty_zero L H q hL hH hq]

end LeanWikiLib.Analysis.LaplaceTransform.ActivationCostTwoPoint
