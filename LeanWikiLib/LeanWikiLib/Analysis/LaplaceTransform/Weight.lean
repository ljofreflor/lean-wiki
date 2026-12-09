/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# EM weight from Laplace-rate mixing measures

Working definition of the hierarchical EM weight via tilted moments:
```
w(t) = m₂(t) / m₁(t),
m₁(t) = ∫ λ e^{-tλ} π(dλ),
m₂(t) = ∫ λ² e^{-tλ} π(dλ).
```
Algebraic oracle constraints ↔ generalized moment inequalities, plus the
exact two-point odds formulas used as feasibility certificates.
-/

namespace LeanWikiLib.Analysis.LaplaceTransform.Weight

open Real Set

noncomputable def emWeightOfMoments (m1 m2 : ℝ) : ℝ := m2 / m1

theorem weight_ge_iff_moment (m1 m2 A : ℝ) (hm1 : 0 < m1) :
    A ≤ emWeightOfMoments m1 m2 ↔ 0 ≤ m2 - A * m1 := by
  simp only [emWeightOfMoments]
  rw [le_div_iff₀ hm1]
  constructor <;> intro h <;> linarith

theorem weight_le_iff_moment (m1 m2 B : ℝ) (hm1 : 0 < m1) :
    emWeightOfMoments m1 m2 ≤ B ↔ m2 - B * m1 ≤ 0 := by
  simp only [emWeightOfMoments]
  rw [div_le_iff₀ hm1]
  constructor <;> intro h <;> linarith

theorem moment2_eq_weight_mul_moment1 (m1 m2 : ℝ) (hm1 : m1 ≠ 0) :
    m2 = emWeightOfMoments m1 m2 * m1 := by
  simp only [emWeightOfMoments]; field_simp [hm1]

/-! ## Two-point mixers (feasibility witnesses) -/

noncomputable def twoPointM1 (L H q t : ℝ) : ℝ :=
  L * exp (-L * t) + q * H * exp (-H * t)

noncomputable def twoPointM2 (L H q t : ℝ) : ℝ :=
  L ^ 2 * exp (-L * t) + q * H ^ 2 * exp (-H * t)

noncomputable def twoPointWeight (L H q t : ℝ) : ℝ :=
  emWeightOfMoments (twoPointM1 L H q t) (twoPointM2 L H q t)

theorem twoPointM1_pos
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    0 < twoPointM1 L H q t := by
  simp only [twoPointM1]; positivity

theorem twoPoint_lin_eq (L H q t C : ℝ) :
    twoPointM2 L H q t - C * twoPointM1 L H q t =
      L * (L - C) * exp (-L * t) + q * H * (H - C) * exp (-H * t) := by
  simp only [twoPointM1, twoPointM2]; ring

theorem twoPoint_weight_ge_iff
    (L H q t A : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    A ≤ twoPointWeight L H q t ↔
      0 ≤ L * (L - A) * exp (-L * t) + q * H * (H - A) * exp (-H * t) := by
  have hm1 := twoPointM1_pos L H q t hL hH hq
  simp only [twoPointWeight]
  rw [weight_ge_iff_moment _ _ _ hm1, twoPoint_lin_eq]

theorem twoPoint_weight_le_iff
    (L H q t B : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointWeight L H q t ≤ B ↔
      L * (L - B) * exp (-L * t) + q * H * (H - B) * exp (-H * t) ≤ 0 := by
  have hm1 := twoPointM1_pos L H q t hL hH hq
  simp only [twoPointWeight]
  rw [weight_le_iff_moment _ _ _ hm1, twoPoint_lin_eq]

/-- Algebraic identity for the odds threshold. -/
theorem odds_threshold_eq
    (L H C t : ℝ) (hH : H ≠ 0) (hHC : H - C ≠ 0) :
    (-(L * (L - C) * exp (-L * t))) / (H * (H - C) * exp (-H * t)) =
      (L * (C - L) / (H * (H - C))) * exp ((H - L) * t) := by
  have hexH : exp (-H * t) ≠ 0 := exp_ne_zero _
  have hexp :
      exp (-L * t) / exp (-H * t) = exp ((H - L) * t) := by
    rw [div_eq_iff hexH, ← exp_add]; ring_nf
  calc
    (-(L * (L - C) * exp (-L * t))) / (H * (H - C) * exp (-H * t))
        = (L * (C - L) * exp (-L * t)) / (H * (H - C) * exp (-H * t)) := by ring
    _ = (L * (C - L) / (H * (H - C))) * (exp (-L * t) / exp (-H * t)) := by
          field_simp [hH, hHC, hexH]
    _ = (L * (C - L) / (H * (H - C))) * exp ((H - L) * t) := by rw [hexp]

/-- Exact odds lower bound: `w(r) ≥ A` with `L < A < H`. -/
theorem twoPoint_odds_lower
    (L H q r A : ℝ)
    (hL : 0 < L) (hH : 0 < H) (hq : 0 < q)
    (hLA : L < A) (hAH : A < H) :
    A ≤ twoPointWeight L H q r ↔
      (L * (A - L) / (H * (H - A))) * exp ((H - L) * r) ≤ q := by
  have hiff := twoPoint_weight_ge_iff L H q r A hL hH hq
  have hHAm : 0 < H - A := sub_pos.mpr hAH
  have hposDen : 0 < H * (H - A) * exp (-H * r) :=
    mul_pos (mul_pos hH hHAm) (exp_pos _)
  have hthr := odds_threshold_eq L H A r hH.ne' hHAm.ne'
  constructor
  · intro hw
    have hlin := hiff.mp hw
    have hmove :
        -(L * (L - A) * exp (-L * r)) ≤
          q * (H * (H - A) * exp (-H * r)) := by linarith
    have hdiv :
        (-(L * (L - A) * exp (-L * r))) / (H * (H - A) * exp (-H * r)) ≤ q :=
      (div_le_iff₀ hposDen).mpr hmove
    rw [hthr] at hdiv
    exact hdiv
  · intro hqge
    refine hiff.mpr ?_
    have hdiv :
        (-(L * (L - A) * exp (-L * r))) / (H * (H - A) * exp (-H * r)) ≤ q := by
      rwa [← hthr] at hqge
    have := (div_le_iff₀ hposDen).mp hdiv
    linarith

/-- Exact odds upper bound: `w(d) ≤ B` with `L < B < H`. -/
theorem twoPoint_odds_upper
    (L H q d B : ℝ)
    (hL : 0 < L) (hH : 0 < H) (hq : 0 < q)
    (hLB : L < B) (hBH : B < H) :
    twoPointWeight L H q d ≤ B ↔
      q ≤ (L * (B - L) / (H * (H - B))) * exp ((H - L) * d) := by
  have hiff := twoPoint_weight_le_iff L H q d B hL hH hq
  have hHBm : 0 < H - B := sub_pos.mpr hBH
  have hposDen : 0 < H * (H - B) * exp (-H * d) :=
    mul_pos (mul_pos hH hHBm) (exp_pos _)
  have hthr := odds_threshold_eq L H B d hH.ne' hHBm.ne'
  constructor
  · intro hw
    have hlin := hiff.mp hw
    have hmove :
        q * (H * (H - B) * exp (-H * d)) ≤
          -(L * (L - B) * exp (-L * d)) := by linarith
    have hdiv :
        q ≤ (-(L * (L - B) * exp (-L * d))) / (H * (H - B) * exp (-H * d)) :=
      (le_div_iff₀ hposDen).mpr hmove
    rw [hthr] at hdiv
    exact hdiv
  · intro hqup
    refine hiff.mpr ?_
    have hdiv :
        q ≤ (-(L * (L - B) * exp (-L * d))) / (H * (H - B) * exp (-H * d)) := by
      rwa [← hthr] at hqup
    have := (le_div_iff₀ hposDen).mp hdiv
    linarith

/-! ## Monotonicity (endpoint reduction) -/

/-- Responsibility of the high rate under the size-biased tilt. -/
noncomputable def twoPointRho (L H q t : ℝ) : ℝ :=
  (q * H * exp (-H * t)) / (L * exp (-L * t) + q * H * exp (-H * t))

theorem twoPointWeight_eq_L_add
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointWeight L H q t = L + (H - L) * twoPointRho L H q t := by
  have hm1 := twoPointM1_pos L H q t hL hH hq
  simp only [twoPointWeight, emWeightOfMoments, twoPointM1, twoPointM2, twoPointRho]
  field_simp [hm1.ne']
  ring

theorem twoPointRho_eq
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointRho L H q t =
      (q * H) / (L * exp ((H - L) * t) + q * H) := by
  have hm1 : L * exp (-L * t) + q * H * exp (-H * t) ≠ 0 :=
    (twoPointM1_pos L H q t hL hH hq).ne'
  have he : exp (H * t) ≠ 0 := exp_ne_zero _
  have hmul : (q * H * exp (-H * t)) * exp (H * t) = q * H := by
    have : exp (-H * t) * exp (H * t) = 1 := by
      rw [← exp_add, show -H * t + H * t = (0 : ℝ) by ring, exp_zero]
    calc
      (q * H * exp (-H * t)) * exp (H * t)
          = q * H * (exp (-H * t) * exp (H * t)) := by ring
      _ = q * H * 1 := by rw [this]
      _ = q * H := by ring
  have hden :
      (L * exp (-L * t) + q * H * exp (-H * t)) * exp (H * t) =
        L * exp ((H - L) * t) + q * H := by
    have h1 : exp (-L * t) * exp (H * t) = exp ((H - L) * t) := by
      rw [← exp_add, show -L * t + H * t = (H - L) * t by ring]
    have h2 : exp (-H * t) * exp (H * t) = 1 := by
      rw [← exp_add, show -H * t + H * t = (0 : ℝ) by ring, exp_zero]
    calc
      (L * exp (-L * t) + q * H * exp (-H * t)) * exp (H * t)
          = L * (exp (-L * t) * exp (H * t)) +
              q * H * (exp (-H * t) * exp (H * t)) := by ring
      _ = L * exp ((H - L) * t) + q * H * 1 := by rw [h1, h2]
      _ = L * exp ((H - L) * t) + q * H := by ring
  simp only [twoPointRho]
  calc
    (q * H * exp (-H * t)) / (L * exp (-L * t) + q * H * exp (-H * t))
        = ((q * H * exp (-H * t)) * exp (H * t)) /
            ((L * exp (-L * t) + q * H * exp (-H * t)) * exp (H * t)) := by
          field_simp [hm1, he]
    _ = (q * H) / (L * exp ((H - L) * t) + q * H) := by rw [hmul, hden]

theorem twoPointRho_nonneg
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    0 ≤ twoPointRho L H q t := by
  rw [twoPointRho_eq L H q t hL hH hq]
  exact div_nonneg (mul_nonneg hq.le hH.le) (by positivity)

theorem twoPointRho_le_one
    (L H q t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) :
    twoPointRho L H q t ≤ 1 := by
  rw [twoPointRho_eq L H q t hL hH hq]
  have hden : 0 < L * exp ((H - L) * t) + q * H := by positivity
  rw [div_le_one hden]
  have : 0 ≤ L * exp ((H - L) * t) := by positivity
  linarith

/-- Fixed-`L` weight difference controlled by high-rate gap and responsibility
gap: `|Δw| ≤ |ΔH| + max(H−L,H'−L)·|Δρ|`. -/
theorem twoPointWeight_abs_sub_le
    (L H q H' q' t : ℝ)
    (hL : 0 < L) (hH : L < H) (hH' : L < H') (hq : 0 < q) (hq' : 0 < q') :
    |twoPointWeight L H q t - twoPointWeight L H' q' t| ≤
      |H - H'| +
        max (H - L) (H' - L) *
          |twoPointRho L H q t - twoPointRho L H' q' t| := by
  have hHpos : 0 < H := lt_trans hL hH
  have hH'pos : 0 < H' := lt_trans hL hH'
  have hw := twoPointWeight_eq_L_add L H q t hL hHpos hq
  have hw' := twoPointWeight_eq_L_add L H' q' t hL hH'pos hq'
  have hρ0 := twoPointRho_nonneg L H q t hL hHpos hq
  have hρ1 := twoPointRho_le_one L H q t hL hHpos hq
  set ρ := twoPointRho L H q t
  set ρ' := twoPointRho L H' q' t
  have hdecomp :
      (H - L) * ρ - (H' - L) * ρ' = (H - H') * ρ + (H' - L) * (ρ - ρ') := by
    ring
  have hgap' : 0 ≤ H' - L := sub_nonneg.mpr hH'.le
  have hmax : (H' - L) ≤ max (H - L) (H' - L) := le_max_right _ _
  have hle :
      |(H - L) * ρ - (H' - L) * ρ'| ≤
        |H - H'| + max (H - L) (H' - L) * |ρ - ρ'| := by
    have h1 :
        |(H - H') * ρ + (H' - L) * (ρ - ρ')| ≤
          |H - H'| * |ρ| + (H' - L) * |ρ - ρ'| := by
      calc
        |(H - H') * ρ + (H' - L) * (ρ - ρ')|
            ≤ |(H - H') * ρ| + |(H' - L) * (ρ - ρ')| := abs_add_le _ _
        _ = |H - H'| * |ρ| + |H' - L| * |ρ - ρ'| := by
              simp [abs_mul]
        _ = |H - H'| * |ρ| + (H' - L) * |ρ - ρ'| := by
              simp [abs_of_nonneg hgap']
    have h2 :
        |H - H'| * |ρ| + (H' - L) * |ρ - ρ'| ≤
          |H - H'| + max (H - L) (H' - L) * |ρ - ρ'| := by
      have hρabs : |ρ| ≤ 1 := abs_le.mpr ⟨by linarith [hρ0], hρ1⟩
      have hA : |H - H'| * |ρ| ≤ |H - H'| := by
        simpa using mul_le_mul_of_nonneg_left hρabs (abs_nonneg _)
      have hB : (H' - L) * |ρ - ρ'| ≤ max (H - L) (H' - L) * |ρ - ρ'| :=
        mul_le_mul_of_nonneg_right hmax (abs_nonneg _)
      linarith [hA, hB]
    calc
      |(H - L) * ρ - (H' - L) * ρ'|
          = |(H - H') * ρ + (H' - L) * (ρ - ρ')| := by rw [hdecomp]
      _ ≤ |H - H'| * |ρ| + (H' - L) * |ρ - ρ'| := h1
      _ ≤ |H - H'| + max (H - L) (H' - L) * |ρ - ρ'| := h2
  have hww :
      |twoPointWeight L H q t - twoPointWeight L H' q' t| =
        |(H - L) * ρ - (H' - L) * ρ'| := by
    rw [hw, hw']
    -- `|L + a - (L + b)| = |a - b|`
    simp [ρ, ρ', add_sub_add_left_eq_sub]
  exact hww ▸ hle

/-- At fixed `(L,H,t)`, responsibility is Lipschitz in the odds `q`:
`|Δρ| ≤ (H / (L e^{(H−L)t})) · |Δq|`. -/
theorem twoPointRho_abs_sub_le_of_q
    (L H q q' t : ℝ) (hL : 0 < L) (hH : 0 < H) (hq : 0 < q) (hq' : 0 < q') :
    |twoPointRho L H q t - twoPointRho L H q' t| ≤
      (H / (L * Real.exp ((H - L) * t))) * |q - q'| := by
  set D : ℝ := L * Real.exp ((H - L) * t)
  have hD : 0 < D := by positivity
  have hden : 0 < D + q * H := by positivity
  have hden' : 0 < D + q' * H := by positivity
  have hρ :
      twoPointRho L H q t = (q * H) / (D + q * H) := by
    simpa [D] using twoPointRho_eq L H q t hL hH hq
  have hρ' :
      twoPointRho L H q' t = (q' * H) / (D + q' * H) := by
    simpa [D] using twoPointRho_eq L H q' t hL hH hq'
  have hdiff :
      (q * H) / (D + q * H) - (q' * H) / (D + q' * H) =
        (q * H * (D + q' * H) - (D + q * H) * (q' * H)) /
          ((D + q * H) * (D + q' * H)) :=
    div_sub_div (q * H) (q' * H) hden.ne' hden'.ne'
  have hnum :
      q * H * (D + q' * H) - (D + q * H) * (q' * H) = H * D * (q - q') := by
    ring
  have hden_ge : D * D ≤ (D + q * H) * (D + q' * H) := by
    have h1 : D ≤ D + q * H := by linarith [mul_nonneg hq.le hH.le]
    have h2 : D ≤ D + q' * H := by linarith [mul_nonneg hq'.le hH.le]
    exact mul_le_mul h1 h2 hD.le (le_trans hD.le h1)
  calc
    |twoPointRho L H q t - twoPointRho L H q' t|
        = |(q * H) / (D + q * H) - (q' * H) / (D + q' * H)| := by
          rw [hρ, hρ']
    _ = |(q * H * (D + q' * H) - (D + q * H) * (q' * H)) /
            ((D + q * H) * (D + q' * H))| := by
          rw [hdiff]
    _ = |H * D * (q - q')| / |(D + q * H) * (D + q' * H)| := by
          rw [hnum, abs_div]
    _ = (H * D * |q - q'|) / ((D + q * H) * (D + q' * H)) := by
          have hposDen : 0 < (D + q * H) * (D + q' * H) := mul_pos hden hden'
          simp [abs_mul, abs_of_nonneg hH.le, abs_of_pos hD,
            abs_of_pos hposDen]
    _ ≤ (H * D * |q - q'|) / (D * D) := by
          refine div_le_div_of_nonneg_left ?_ (mul_pos hD hD) hden_ge
          exact mul_nonneg (mul_nonneg hH.le hD.le) (abs_nonneg _)
    _ = (H / D) * |q - q'| := by
          field_simp [hD.ne']
    _ = (H / (L * Real.exp ((H - L) * t))) * |q - q'| := by
          rfl

/-- Under `t ≥ 0` and `L ≤ H`, the odds-Lipschitz constant simplifies to `H/L`. -/
theorem twoPointRho_abs_sub_le_of_q_of_nonneg_t
    (L H q q' t : ℝ) (hL : 0 < L) (hLH : L ≤ H) (hH : 0 < H)
    (hq : 0 < q) (hq' : 0 < q') (ht : 0 ≤ t) :
    |twoPointRho L H q t - twoPointRho L H q' t| ≤ (H / L) * |q - q'| := by
  have hmain := twoPointRho_abs_sub_le_of_q L H q q' t hL hH hq hq'
  have hexp : 1 ≤ Real.exp ((H - L) * t) :=
    (Real.one_le_exp_iff).mpr (mul_nonneg (sub_nonneg.mpr hLH) ht)
  have hden : L ≤ L * Real.exp ((H - L) * t) := by
    simpa using mul_le_mul_of_nonneg_left hexp hL.le
  have hfrac : H / (L * Real.exp ((H - L) * t)) ≤ H / L :=
    div_le_div_of_nonneg_left hH.le hL hden
  exact le_trans hmain (mul_le_mul_of_nonneg_right hfrac (abs_nonneg _))

/-- Mean-value bound: `|e^x − e^y| ≤ e^{max(x,y)} · |x−y|`. -/
theorem abs_exp_sub_le (x y : ℝ) :
    |Real.exp x - Real.exp y| ≤ Real.exp (max x y) * |x - y| := by
  rcases eq_or_ne x y with h | hne
  · simp [h]
  wlog hle : y ≤ x generalizing x y
  · simpa [max_comm, abs_sub_comm] using this y x hne.symm (le_of_not_ge hle)
  have hyx : y < x := lt_of_le_of_ne hle hne.symm
  obtain ⟨z, hz, hdf⟩ :=
    exists_hasDerivAt_eq_slope (f := Real.exp) (f' := fun t => Real.exp t)
      hyx continuous_exp.continuousOn fun _ _ => Real.hasDerivAt_exp _
  -- `exp x - exp y = exp z * (x - y)` with `z ∈ (y,x)`.
  have hzI : z ≤ x := (mem_Ioo.mp hz).2.le
  have hmax : z ≤ max x y := le_trans hzI (le_max_left _ _)
  have habs :
      |Real.exp x - Real.exp y| = Real.exp z * |x - y| := by
    have hne' : (x - y) ≠ 0 := sub_ne_zero.mpr hne
    have : Real.exp x - Real.exp y = Real.exp z * (x - y) := by
      -- `hdf : exp z = (exp x - exp y) / (x - y)`
      have := hdf
      field_simp [hne'] at this
      linarith
    rw [this, abs_mul, abs_of_nonneg (Real.exp_pos _).le]
  have hexp_le : Real.exp z ≤ Real.exp (max x y) := Real.exp_monotone hmax
  calc
    |Real.exp x - Real.exp y| = Real.exp z * |x - y| := habs
    _ ≤ Real.exp (max x y) * |x - y| :=
          mul_le_mul_of_nonneg_right hexp_le (abs_nonneg _)

/-- At `t = 0`, responsibility is Lipschitz in the high rate:
`|Δρ| ≤ (q/L)·|ΔH|`. -/
theorem twoPointRho_abs_sub_le_of_H_at_zero
    (L H H' q : ℝ)
    (hL : 0 < L) (hH : 0 < H) (hH' : 0 < H') (hq : 0 < q) :
    |twoPointRho L H q 0 - twoPointRho L H' q 0| ≤ (q / L) * |H - H'| := by
  set den : ℝ := L + q * H
  set den' : ℝ := L + q * H'
  have hden : 0 < den := by positivity
  have hden' : 0 < den' := by positivity
  have hρ : twoPointRho L H q 0 = (q * H) / den := by
    simpa [den, Real.exp_zero] using twoPointRho_eq L H q 0 hL hH hq
  have hρ' : twoPointRho L H' q 0 = (q * H') / den' := by
    simpa [den', Real.exp_zero] using twoPointRho_eq L H' q 0 hL hH' hq
  have hdiff :
      (q * H) / den - (q * H') / den' =
        (q * H * den' - den * (q * H')) / (den * den') :=
    div_sub_div (q * H) (q * H') hden.ne' hden'.ne'
  have hnum :
      q * H * den' - den * (q * H') = q * L * (H - H') := by
    simp [den, den']; ring
  have hden_ge : L * L ≤ den * den' := by
    have h1 : L ≤ den := by linarith [mul_nonneg hq.le hH.le]
    have h2 : L ≤ den' := by linarith [mul_nonneg hq.le hH'.le]
    exact mul_le_mul h1 h2 hL.le (le_trans hL.le h1)
  calc
    |twoPointRho L H q 0 - twoPointRho L H' q 0|
        = |(q * H) / den - (q * H') / den'| := by rw [hρ, hρ']
    _ = |(q * H * den' - den * (q * H')) / (den * den')| := by rw [hdiff]
    _ = |q * L * (H - H')| / |den * den'| := by rw [hnum, abs_div]
    _ = (q * L * |H - H'|) / (den * den') := by
          have hpos : 0 < den * den' := mul_pos hden hden'
          simp [abs_mul, abs_of_nonneg hq.le, abs_of_pos hL, abs_of_pos hpos]
    _ ≤ (q * L * |H - H'|) / (L * L) := by
          refine div_le_div_of_nonneg_left ?_ (mul_pos hL hL) hden_ge
          exact mul_nonneg (mul_nonneg hq.le hL.le) (abs_nonneg _)
    _ = (q / L) * |H - H'| := by
          field_simp [hL.ne']

/-- At fixed `(L,q)` and `t ≥ 0`, responsibility is Lipschitz in `H`. -/
theorem twoPointRho_abs_sub_le_of_H
    (L H H' q t : ℝ)
    (hL : 0 < L) (hH : L < H) (hH' : L < H') (hq : 0 < q) (ht : 0 ≤ t) :
    |twoPointRho L H q t - twoPointRho L H' q t| ≤
      (q / L) * (1 + max H H' * t) *
        Real.exp ((max H H' - L) * t) * |H - H'| := by
  have hHpos : 0 < H := lt_trans hL hH
  have hH'pos : 0 < H' := lt_trans hL hH'
  set e : ℝ := Real.exp ((H - L) * t)
  set e' : ℝ := Real.exp ((H' - L) * t)
  set den : ℝ := L * e + q * H
  set den' : ℝ := L * e' + q * H'
  have he : 1 ≤ e :=
    (Real.one_le_exp_iff).mpr (mul_nonneg (sub_nonneg.mpr hH.le) ht)
  have he' : 1 ≤ e' :=
    (Real.one_le_exp_iff).mpr (mul_nonneg (sub_nonneg.mpr hH'.le) ht)
  have hden : 0 < den := by positivity
  have hden' : 0 < den' := by positivity
  have hρ : twoPointRho L H q t = (q * H) / den := by
    simpa [e, den] using twoPointRho_eq L H q t hL hHpos hq
  have hρ' : twoPointRho L H' q t = (q * H') / den' := by
    simpa [e', den'] using twoPointRho_eq L H' q t hL hH'pos hq
  have hdiff :
      (q * H) / den - (q * H') / den' =
        (q * H * den' - den * (q * H')) / (den * den') :=
    div_sub_div (q * H) (q * H') hden.ne' hden'.ne'
  have hnum :
      q * H * den' - den * (q * H') = q * L * (H * e' - H' * e) := by
    simp [den, den']; ring
  have hexp_lip :
      |e' - e| ≤ Real.exp ((max H H' - L) * t) * (|H - H'| * t) := by
    have h1 :=
      abs_exp_sub_le ((H' - L) * t) ((H - L) * t)
    have h2 : |((H' - L) * t) - ((H - L) * t)| = |H - H'| * t := by
      have : (H' - L) * t - (H - L) * t = (H' - H) * t := by ring
      rw [this, abs_mul, abs_of_nonneg ht, abs_sub_comm]
    have hmax_arg :
        max ((H' - L) * t) ((H - L) * t) ≤ (max H H' - L) * t := by
      apply max_le
      · exact mul_le_mul_of_nonneg_right
          (sub_le_sub_right (le_max_right H H') L) ht
      · exact mul_le_mul_of_nonneg_right
          (sub_le_sub_right (le_max_left H H') L) ht
    have h3 :
        Real.exp (max ((H' - L) * t) ((H - L) * t)) ≤
          Real.exp ((max H H' - L) * t) :=
      Real.exp_monotone hmax_arg
    calc
      |e' - e| ≤ Real.exp (max ((H' - L) * t) ((H - L) * t)) *
            |((H' - L) * t) - ((H - L) * t)| := h1
      _ = Real.exp (max ((H' - L) * t) ((H - L) * t)) * (|H - H'| * t) := by
            rw [h2]
      _ ≤ Real.exp ((max H H' - L) * t) * (|H - H'| * t) :=
            mul_le_mul_of_nonneg_right h3 (mul_nonneg (abs_nonneg _) ht)
  have hHe :
      |H * e' - H' * e| ≤
        (max H H' * t + 1) * Real.exp ((max H H' - L) * t) * |H - H'| := by
    have hsplit :
        |H * e' - H' * e| ≤ H * |e' - e| + e * |H - H'| := by
      have hrew : H * e' - H' * e = H * (e' - e) + (H - H') * e := by ring
      rw [hrew]
      calc
        |H * (e' - e) + (H - H') * e|
            ≤ |H * (e' - e)| + |(H - H') * e| := abs_add_le _ _
        _ = H * |e' - e| + e * |H - H'| := by
              simp [abs_mul, abs_of_nonneg hHpos.le,
                abs_of_nonneg (le_trans zero_le_one he), mul_comm]
    have he_le : e ≤ Real.exp ((max H H' - L) * t) :=
      Real.exp_monotone (mul_le_mul_of_nonneg_right
        (sub_le_sub_right (le_max_left H H') L) ht)
    have h1 : H * |e' - e| ≤
        max H H' * t * Real.exp ((max H H' - L) * t) * |H - H'| := by
      have :=
        mul_le_mul (le_max_left H H') hexp_lip (abs_nonneg _) (by positivity)
      convert this using 1 <;> ring
    have h2 : e * |H - H'| ≤
        Real.exp ((max H H' - L) * t) * |H - H'| :=
      mul_le_mul_of_nonneg_right he_le (abs_nonneg _)
    have : H * |e' - e| + e * |H - H'| ≤
        (max H H' * t + 1) * Real.exp ((max H H' - L) * t) * |H - H'| := by
      linarith [h1, h2]
    exact le_trans hsplit this
  have hden_ge : L * L ≤ den * den' := by
    have h1 : L ≤ den := by
      have hLe : L ≤ L * e := by
        simpa using mul_le_mul_of_nonneg_left he hL.le
      linarith [mul_nonneg hq.le hHpos.le]
    have h2 : L ≤ den' := by
      have hLe : L ≤ L * e' := by
        simpa using mul_le_mul_of_nonneg_left he' hL.le
      linarith [mul_nonneg hq.le hH'pos.le]
    exact mul_le_mul h1 h2 hL.le (le_trans hL.le h1)
  have hposDen : 0 < den * den' := mul_pos hden hden'
  have hnum_abs :
      |q * L * (H * e' - H' * e)| = q * L * |H * e' - H' * e| := by
    simp [abs_mul, abs_of_nonneg hq.le, abs_of_pos hL]
  have hnum_le :
      q * L * |H * e' - H' * e| ≤
        q * L * ((max H H' * t + 1) *
          Real.exp ((max H H' - L) * t) * |H - H'|) :=
    mul_le_mul_of_nonneg_left hHe (mul_nonneg hq.le hL.le)
  calc
    |twoPointRho L H q t - twoPointRho L H' q t|
        = |(q * H) / den - (q * H') / den'| := by rw [hρ, hρ']
    _ = |(q * H * den' - den * (q * H')) / (den * den')| := by rw [hdiff]
    _ = |q * L * (H * e' - H' * e)| / |den * den'| := by
          rw [hnum, abs_div]
    _ = (q * L * |H * e' - H' * e|) / (den * den') := by
          simp [hnum_abs, abs_of_pos hposDen]
    _ ≤ (q * L * |H * e' - H' * e|) / (L * L) :=
          div_le_div_of_nonneg_left
            (mul_nonneg (mul_nonneg hq.le hL.le) (abs_nonneg _))
            (mul_pos hL hL) hden_ge
    _ ≤ (q * L * ((max H H' * t + 1) *
            Real.exp ((max H H' - L) * t) * |H - H'|)) / (L * L) :=
          div_le_div_of_nonneg_right hnum_le (mul_pos hL hL).le
    _ = (q / L) * (1 + max H H' * t) *
          Real.exp ((max H H' - L) * t) * |H - H'| := by
          field_simp [hL.ne']
          ring

/-- Fixed-`q` weight hypersensitivity in the high rate (`t ≥ 0`). -/
theorem twoPointWeight_abs_sub_le_of_H
    (L H H' q t : ℝ)
    (hL : 0 < L) (hH : L < H) (hH' : L < H') (hq : 0 < q) (ht : 0 ≤ t) :
    |twoPointWeight L H q t - twoPointWeight L H' q t| ≤
      |H - H'| *
        (1 +
          max (H - L) (H' - L) * (q / L) * (1 + max H H' * t) *
            Real.exp ((max H H' - L) * t)) := by
  have hmain :=
    twoPointWeight_abs_sub_le L H q H' q t hL hH hH' hq hq
  have hρ :=
    twoPointRho_abs_sub_le_of_H L H H' q t hL hH hH' hq ht
  have hgap0 : 0 ≤ max (H - L) (H' - L) :=
    le_trans (sub_nonneg.mpr hH.le) (le_max_left _ _)
  have hfac :
      max (H - L) (H' - L) *
          |twoPointRho L H q t - twoPointRho L H' q t| ≤
        max (H - L) (H' - L) * (q / L) * (1 + max H H' * t) *
          Real.exp ((max H H' - L) * t) * |H - H'| := by
    have := mul_le_mul_of_nonneg_left hρ hgap0
    convert this using 1 <;> ring
  calc
    |twoPointWeight L H q t - twoPointWeight L H' q t|
        ≤ |H - H'| +
            max (H - L) (H' - L) *
              |twoPointRho L H q t - twoPointRho L H' q t| := hmain
    _ ≤ |H - H'| +
          max (H - L) (H' - L) * (q / L) * (1 + max H H' * t) *
            Real.exp ((max H H' - L) * t) * |H - H'| :=
          add_le_add (le_refl _) hfac
    _ = |H - H'| *
          (1 +
            max (H - L) (H' - L) * (q / L) * (1 + max H H' * t) *
              Real.exp ((max H H' - L) * t)) := by
          ring

/-- Fixed-`H` weight hypersensitivity in the odds `q`. -/
theorem twoPointWeight_abs_sub_le_of_q
    (L H q q' t : ℝ)
    (hL : 0 < L) (hH : L < H) (hq : 0 < q) (hq' : 0 < q') :
    |twoPointWeight L H q t - twoPointWeight L H q' t| ≤
      (H - L) * (H / (L * Real.exp ((H - L) * t))) * |q - q'| := by
  have hHpos : 0 < H := lt_trans hL hH
  have hw := twoPointWeight_eq_L_add L H q t hL hHpos hq
  have hw' := twoPointWeight_eq_L_add L H q' t hL hHpos hq'
  have hρ := twoPointRho_abs_sub_le_of_q L H q q' t hL hHpos hq hq'
  have hHL : 0 ≤ H - L := sub_nonneg.mpr hH.le
  calc
    |twoPointWeight L H q t - twoPointWeight L H q' t|
        = |(H - L) * twoPointRho L H q t -
            (H - L) * twoPointRho L H q' t| := by
          simp [hw, hw', add_sub_add_left_eq_sub]
    _ = (H - L) * |twoPointRho L H q t - twoPointRho L H q' t| := by
          rw [← mul_sub, abs_mul, abs_of_nonneg hHL]
    _ ≤ (H - L) * ((H / (L * Real.exp ((H - L) * t))) * |q - q'|) :=
          mul_le_mul_of_nonneg_left hρ hHL
    _ = (H - L) * (H / (L * Real.exp ((H - L) * t))) * |q - q'| := by
          ring

/-- Combine high-rate and odds hypersensitivity at fixed `L`. -/
theorem twoPointWeight_abs_sub_le_of_H_q
    (L H q H' q' t : ℝ)
    (hL : 0 < L) (hH : L < H) (hH' : L < H')
    (hq : 0 < q) (hq' : 0 < q') (ht : 0 ≤ t) :
    |twoPointWeight L H q t - twoPointWeight L H' q' t| ≤
      |H - H'| *
          (1 +
            max (H - L) (H' - L) * (q / L) * (1 + max H H' * t) *
              Real.exp ((max H H' - L) * t)) +
        (H' - L) * (H' / (L * Real.exp ((H' - L) * t))) * |q - q'| := by
  have h1 :=
    twoPointWeight_abs_sub_le_of_H L H H' q t hL hH hH' hq ht
  have h2 :=
    twoPointWeight_abs_sub_le_of_q L H' q q' t hL hH' hq hq'
  calc
    |twoPointWeight L H q t - twoPointWeight L H' q' t|
        ≤ |twoPointWeight L H q t - twoPointWeight L H' q t| +
            |twoPointWeight L H' q t - twoPointWeight L H' q' t| :=
          abs_sub_le _ _ _
    _ ≤ |H - H'| *
            (1 +
              max (H - L) (H' - L) * (q / L) * (1 + max H H' * t) *
                Real.exp ((max H H' - L) * t)) +
          (H' - L) * (H' / (L * Real.exp ((H' - L) * t))) * |q - q'| :=
          add_le_add h1 h2

theorem twoPointRho_anti
    (L H q : ℝ) (hL : 0 < L) (hH : L < H) (hq : 0 < q) :
    Antitone (twoPointRho L H q) := by
  intro t₁ t₂ ht
  have hHpos : 0 < H := lt_trans hL hH
  rw [twoPointRho_eq L H q t₁ hL hHpos hq, twoPointRho_eq L H q t₂ hL hHpos hq]
  have hHL : 0 < H - L := sub_pos.mpr hH
  have hexp : exp ((H - L) * t₁) ≤ exp ((H - L) * t₂) :=
    exp_monotone (mul_le_mul_of_nonneg_left ht hHL.le)
  have hden1 : 0 < L * exp ((H - L) * t₁) + q * H := by positivity
  have hden_le :
      L * exp ((H - L) * t₁) + q * H ≤ L * exp ((H - L) * t₂) + q * H := by
    linarith [mul_le_mul_of_nonneg_left hexp hL.le]
  -- `div_le_div_of_nonneg_left ha hc hcb` gives `a/b ≤ a/c` when `c ≤ b`.
  exact div_le_div_of_nonneg_left (mul_nonneg hq.le hHpos.le) hden1 hden_le

/-- Two-point EM weights are antitone: continuum inactive/active constraints
reduce to the endpoints under monotonicity. -/
theorem twoPointWeight_anti
    (L H q : ℝ) (hL : 0 < L) (hH : L < H) (hq : 0 < q) :
    Antitone (twoPointWeight L H q) := by
  intro t₁ t₂ ht
  have hHpos : 0 < H := lt_trans hL hH
  rw [twoPointWeight_eq_L_add L H q t₁ hL hHpos hq,
      twoPointWeight_eq_L_add L H q t₂ hL hHpos hq]
  have hHL : 0 ≤ H - L := le_of_lt (sub_pos.mpr hH)
  have hρ := twoPointRho_anti L H q hL hH hq ht
  linarith [mul_le_mul_of_nonneg_left hρ hHL]

end LeanWikiLib.Analysis.LaplaceTransform.Weight

