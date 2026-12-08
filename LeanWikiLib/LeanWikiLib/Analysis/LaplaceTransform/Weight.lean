/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Exp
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

open Real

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

