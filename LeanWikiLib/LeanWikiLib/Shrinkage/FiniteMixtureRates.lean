/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Finset.Basic
import Mathlib.Tactic

/-!
# Two-component Laplace-rate mixture

```
r(t) = ω H e^{-H t} / ((1-ω) L e^{-L t} + ω H e^{-H t}),
w(t) = L + (H − L) r(t),
r/(1−r) = (ω/(1−ω)) (H/L) exp(−(H−L)t).
```
-/

namespace LeanWikiLib.Shrinkage.FiniteMixtureRates

open Real Finset

noncomputable def responsibilityH (ω lamL lamH t : ℝ) : ℝ :=
  (ω * lamH * exp (-lamH * t)) /
    ((1 - ω) * lamL * exp (-lamL * t) + ω * lamH * exp (-lamH * t))

noncomputable def mixtureWeight (ω lamL lamH t : ℝ) : ℝ :=
  lamL + (lamH - lamL) * responsibilityH ω lamL lamH t

theorem responsibilityH_rewrite
    (ω lamL lamH t : ℝ) :
    responsibilityH ω lamL lamH t =
      (ω * lamH * exp (-(lamH - lamL) * t)) /
        ((1 - ω) * lamL + ω * lamH * exp (-(lamH - lamL) * t)) := by
  have heL : exp (-lamL * t) ≠ 0 := exp_ne_zero _
  have he :
      exp (-lamH * t) = exp (-lamL * t) * exp (-(lamH - lamL) * t) := by
    rw [← exp_add]; ring_nf
  unfold responsibilityH
  rw [he]
  field_simp [heL]

theorem responsibilityH_odds
    (ω lamL lamH t : ℝ)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hL : 0 < lamL) (hH : 0 < lamH) :
    responsibilityH ω lamL lamH t / (1 - responsibilityH ω lamL lamH t) =
      (ω / (1 - ω)) * (lamH / lamL) * exp (-(lamH - lamL) * t) := by
  rw [responsibilityH_rewrite]
  set A := ω * lamH * exp (-(lamH - lamL) * t)
  set B := (1 - ω) * lamL
  have hB : 0 < B := mul_pos (sub_pos.mpr hω1) hL
  have hA : 0 < A := by positivity
  have hden : B + A ≠ 0 := (add_pos hB hA).ne'
  have hr : A / (B + A) / (1 - A / (B + A)) = A / B := by
    have h1 : 1 - A / (B + A) = B / (B + A) := by field_simp [hden]; ring
    rw [h1]
    field_simp [hden, hB.ne']
  rw [hr]
  simp only [A, B]
  field_simp [hω0.ne', (sub_pos.mpr hω1).ne', hL.ne', hH.ne']

theorem responsibilityH_mem_Ioo
    (ω lamL lamH t : ℝ)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hL : 0 < lamL) (hH : 0 < lamH) :
    0 < responsibilityH ω lamL lamH t ∧ responsibilityH ω lamL lamH t < 1 := by
  rw [responsibilityH_rewrite]
  set A := ω * lamH * exp (-(lamH - lamL) * t)
  set B := (1 - ω) * lamL
  have hA : 0 < A := by positivity
  have hB : 0 < B := mul_pos (sub_pos.mpr hω1) hL
  exact ⟨div_pos hA (add_pos hB hA), (div_lt_one (add_pos hB hA)).mpr (by linarith)⟩

theorem mixtureWeight_le_quad
    (ω lamL lamH t : ℝ)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hL : 0 < lamL) (hHle : lamL ≤ lamH)
    (hH : 0 < lamH) :
    mixtureWeight ω lamL lamH t ≤
      lamL + (ω / (1 - ω)) * (lamH ^ 2 / lamL) * exp (-(lamH - lamL) * t) := by
  have ⟨hr0, hr1⟩ := responsibilityH_mem_Ioo ω lamL lamH t hω0 hω1 hL hH
  have h1r : 0 < 1 - responsibilityH ω lamL lamH t := sub_pos.mpr hr1
  have hodds := responsibilityH_odds ω lamL lamH t hω0 hω1 hL hH
  have hrle :
      responsibilityH ω lamL lamH t ≤
        responsibilityH ω lamL lamH t /
          (1 - responsibilityH ω lamL lamH t) := by
    rw [le_div_iff₀ h1r]
    nlinarith [sq_nonneg (responsibilityH ω lamL lamH t)]
  have hHL : 0 ≤ lamH - lamL := sub_nonneg.mpr hHle
  have hfactor : (lamH - lamL) * (lamH / lamL) ≤ lamH ^ 2 / lamL := by
    have h1 : (lamH - lamL) * lamH ≤ lamH * lamH := by nlinarith
    have : (lamH - lamL) * (lamH / lamL) = ((lamH - lamL) * lamH) / lamL := by
      field_simp [hL.ne']
    rw [this, show lamH ^ 2 / lamL = (lamH * lamH) / lamL by ring]
    exact div_le_div_of_nonneg_right h1 hL.le
  have hodds0 : 0 ≤ ω / (1 - ω) := div_nonneg hω0.le (sub_pos.mpr hω1).le
  have hexp0 : 0 ≤ exp (-(lamH - lamL) * t) := (exp_pos _).le
  have hstep :
      (lamH - lamL) * responsibilityH ω lamL lamH t ≤
        (ω / (1 - ω)) * (lamH ^ 2 / lamL) * exp (-(lamH - lamL) * t) := by
    calc
      (lamH - lamL) * responsibilityH ω lamL lamH t
          ≤ (lamH - lamL) *
              (responsibilityH ω lamL lamH t /
                (1 - responsibilityH ω lamL lamH t)) :=
            mul_le_mul_of_nonneg_left hrle hHL
      _ = (lamH - lamL) *
              ((ω / (1 - ω)) * (lamH / lamL) * exp (-(lamH - lamL) * t)) := by
            rw [hodds]
      _ = (ω / (1 - ω)) * exp (-(lamH - lamL) * t) *
              ((lamH - lamL) * (lamH / lamL)) := by ring
      _ ≤ (ω / (1 - ω)) * exp (-(lamH - lamL) * t) * (lamH ^ 2 / lamL) :=
            mul_le_mul_of_nonneg_left hfactor (mul_nonneg hodds0 hexp0)
      _ = (ω / (1 - ω)) * (lamH ^ 2 / lamL) *
              exp (-(lamH - lamL) * t) := by ring
  simp only [mixtureWeight]
  linarith [hstep]

theorem exp_shift_of_Lt_le_C
    (lamL lamH t C : ℝ) (ht : 0 ≤ t) (hC : lamL * t ≤ C) :
    exp (-(lamH - lamL) * t) ≤ Real.exp C * exp (-lamH * t) := by
  have hrewrite : -(lamH - lamL) * t = lamL * t + (-lamH * t) := by ring
  rw [hrewrite, exp_add]
  -- goal: exp(lamL t) * exp(-lamH t) ≤ exp C * exp(-lamH t)
  refine (mul_le_mul_iff_of_pos_right (exp_pos (-lamH * t))).mpr ?_
  exact exp_monotone hC

theorem mixtureWeight_le_expH
    (ω lamL lamH t C : ℝ)
    (hω0 : 0 < ω) (hω1 : ω < 1) (hL : 0 < lamL) (hHle : lamL ≤ lamH)
    (hH : 0 < lamH) (ht : 0 ≤ t) (hC : lamL * t ≤ C) :
    mixtureWeight ω lamL lamH t ≤
      lamL + (ω / (1 - ω)) * (lamH ^ 2 / lamL) * Real.exp C * exp (-lamH * t) := by
  have hmain := mixtureWeight_le_quad ω lamL lamH t hω0 hω1 hL hHle hH
  have hexp := exp_shift_of_Lt_le_C lamL lamH t C ht hC
  have hcoef : 0 ≤ (ω / (1 - ω)) * (lamH ^ 2 / lamL) :=
    mul_nonneg (div_nonneg hω0.le (sub_pos.mpr hω1).le)
      (div_nonneg (sq_nonneg _) hL.le)
  refine le_trans hmain ?_
  have : (ω / (1 - ω)) * (lamH ^ 2 / lamL) * exp (-(lamH - lamL) * t) ≤
      (ω / (1 - ω)) * (lamH ^ 2 / lamL) * Real.exp C * exp (-lamH * t) := by
    calc
      (ω / (1 - ω)) * (lamH ^ 2 / lamL) * exp (-(lamH - lamL) * t)
          ≤ (ω / (1 - ω)) * (lamH ^ 2 / lamL) * (Real.exp C * exp (-lamH * t)) :=
            mul_le_mul_of_nonneg_left hexp hcoef
      _ = (ω / (1 - ω)) * (lamH ^ 2 / lamL) * Real.exp C * exp (-lamH * t) := by
            ring
  linarith

noncomputable def ecmLambdaH (a b : ℝ) (r t : ℕ → ℝ) (S : Finset ℕ) : ℝ :=
  (a - 1 + ∑ j ∈ S, r j) / (b + ∑ j ∈ S, r j * t j)

theorem ecmLambdaH_ge_card
    (a b : ℝ) (r t : ℕ → ℝ) (S : Finset ℕ)
    (c₁ c₂ : ℝ) (hc₁ : 0 < c₁) (hc₂ : 0 < c₂)
    (hnum : c₁ * (S.card : ℝ) ≤ a - 1 + ∑ j ∈ S, r j)
    (hden : 0 < b + ∑ j ∈ S, r j * t j)
    (hdenub : b + ∑ j ∈ S, r j * t j ≤ c₂) :
    (c₁ / c₂) * (S.card : ℝ) ≤ ecmLambdaH a b r t S := by
  simp only [ecmLambdaH]
  have hnum_nonneg : 0 ≤ a - 1 + ∑ j ∈ S, r j :=
    le_trans (mul_nonneg hc₁.le (Nat.cast_nonneg _)) hnum
  have hquot :
      (a - 1 + ∑ j ∈ S, r j) / c₂ ≤
        (a - 1 + ∑ j ∈ S, r j) / (b + ∑ j ∈ S, r j * t j) :=
    div_le_div_of_nonneg_left hnum_nonneg hden hdenub
  have hnum' :
      (c₁ * (S.card : ℝ)) / c₂ ≤ (a - 1 + ∑ j ∈ S, r j) / c₂ :=
    div_le_div_of_nonneg_right hnum hc₂.le
  have hrewrite : (c₁ * (S.card : ℝ)) / c₂ = (c₁ / c₂) * (S.card : ℝ) := by
    field_simp [hc₂.ne']
  linarith [hquot, hnum', hrewrite]

noncomputable def matchingScale (n p : ℕ) : ℝ :=
  (p : ℝ) / ((n : ℝ).sqrt * (Real.log ((max p 2 : ℕ) : ℝ)).sqrt)

theorem matchingScale_eq (n p : ℕ) :
    matchingScale n p =
      (p : ℝ) / ((n : ℝ) * Real.log ((max p 2 : ℕ) : ℝ)).sqrt := by
  simp only [matchingScale]
  rw [← Real.sqrt_mul (Nat.cast_nonneg n) (Real.log ((max p 2 : ℕ) : ℝ))]

end LeanWikiLib.Shrinkage.FiniteMixtureRates
