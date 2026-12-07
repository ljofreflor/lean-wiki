/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
# GDP Fan–Li penalty calculus

Formalization targets from Armagan–Dunson–Lee (2013):

* `def:gdp-penalty` — induced log-penalty and Fan–Li bias term
* `prop:gdp-thresholding` — Prop. 3: thresholding if `η < 2 √(α+1)`
* `prop:gdp-continuity` — Prop. 4: continuity at `η = √(α+1)`

Authority: native arXiv LaTeX `gdp_final.tex` §4.2–4.3
(correcting PMC HTML OCR errors in the thresholding constants).
-/

namespace LeanWikiLib.Shrinkage.GDP

/-- GDP-induced penalty (β-dependent term):
`p(t) = (α+1) log(σ η + t)` for `t ≥ 0`. -/
noncomputable def penalty (σ α η t : ℝ) : ℝ :=
  (α + 1) * Real.log (σ * η + t)

/-- Bias term `p'(t) = (α+1)/(σ η + t)`. -/
noncomputable def penaltyDeriv (σ α η t : ℝ) : ℝ :=
  (α + 1) / (σ * η + t)

/-- Fan–Li thresholding diagnostic
`f(t) = t + σ² p'(t) = t + σ² (α+1)/(σ η + t)`. -/
noncomputable def fanLi (σ α η t : ℝ) : ℝ :=
  t + σ ^ 2 * penaltyDeriv σ α η t

lemma fanLi_eq (σ α η t : ℝ) :
    fanLi σ α η t = t + σ ^ 2 * (α + 1) / (σ * η + t) := by
  simp [fanLi, penaltyDeriv]
  ring

/-- For `u > 0` and `c ≥ 0`, `u + c/u ≥ 2 √c`. -/
lemma two_mul_sqrt_le_add_div {u c : ℝ} (hu : 0 < u) (hc : 0 ≤ c) :
    2 * Real.sqrt c ≤ u + c / u := by
  have hy : 0 ≤ c / u := div_nonneg hc hu.le
  have hsq : 0 ≤ (Real.sqrt u - Real.sqrt (c / u)) ^ 2 := sq_nonneg _
  have hsu : Real.sqrt u * Real.sqrt u = u := Real.mul_self_sqrt hu.le
  have hsy : Real.sqrt (c / u) * Real.sqrt (c / u) = c / u := Real.mul_self_sqrt hy
  have hexp : 0 ≤ u + c / u - 2 * Real.sqrt u * Real.sqrt (c / u) := by
    nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg (c / u), hsu, hsy, hsq]
  have hprod : Real.sqrt u * Real.sqrt (c / u) = Real.sqrt c := by
    rw [← Real.sqrt_mul hu.le, mul_div_cancel₀ _ hu.ne']
  nlinarith [hprod, hexp]

/-- Rewrite: `fanLi = (σ η + t) + σ²(α+1)/(σ η + t) - σ η`. -/
lemma fanLi_rewrite (σ α η t : ℝ) (hden : σ * η + t ≠ 0) :
    fanLi σ α η t =
      (σ * η + t) + σ ^ 2 * (α + 1) / (σ * η + t) - σ * η := by
  unfold fanLi penaltyDeriv
  field_simp [hden]
  ring

/-- AM-GM lower bound on `{t | σ η + t > 0}`:
`fanLi σ α η t ≥ σ (2 √(α+1) - η)`. -/
lemma fanLi_am_gm_lower_bound
    (σ α η t : ℝ) (hσ : 0 < σ) (hα : -1 < α) (ht : 0 < σ * η + t) :
    σ * (2 * Real.sqrt (α + 1) - η) ≤ fanLi σ α η t := by
  have hα1 : 0 ≤ α + 1 := by linarith
  have hc : 0 ≤ σ ^ 2 * (α + 1) := mul_nonneg (sq_nonneg σ) hα1
  have hrew := fanLi_rewrite σ α η t ht.ne'
  have hamgm :=
    two_mul_sqrt_le_add_div (u := σ * η + t) (c := σ ^ 2 * (α + 1)) ht hc
  have hsqrt : Real.sqrt (σ ^ 2 * (α + 1)) = σ * Real.sqrt (α + 1) := by
    rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ.le]
  have hstep : 2 * Real.sqrt (σ ^ 2 * (α + 1)) - σ * η ≤ fanLi σ α η t := by
    linarith [hrew, hamgm]
  rw [hsqrt] at hstep
  convert hstep using 1
  ring

/-- **Proposition 3** (`prop:gdp-thresholding`).

If `η < 2 √(α+1)`, then `fanLi σ α η t > 0` for every `t ≥ 0`
(under `σ > 0`, `α > -1`, `η > 0`).

This is Fan–Li's sufficient condition for a thresholding rule. -/
theorem fanLi_pos_of_lt_threshold
    (σ α η t : ℝ) (hσ : 0 < σ) (hα : -1 < α) (hη : 0 < η) (ht : 0 ≤ t)
    (hcond : η < 2 * Real.sqrt (α + 1)) :
    0 < fanLi σ α η t := by
  have hden : 0 < σ * η + t := by nlinarith [mul_pos hσ hη]
  have hbound := fanLi_am_gm_lower_bound σ α η t hσ hα hden
  have hpos : 0 < σ * (2 * Real.sqrt (α + 1) - η) :=
    mul_pos hσ (sub_pos.mpr hcond)
  linarith

/-- Value at the origin: `fanLi(0) = σ (α+1)/η`. -/
lemma fanLi_zero (σ α η : ℝ) (hσ : 0 < σ) (hη : 0 < η) :
    fanLi σ α η 0 = σ * (α + 1) / η := by
  unfold fanLi penaltyDeriv
  field_simp
  ring

/-- Critical-point location (unconstrained): `t* = σ (√(α+1) - η)`. -/
noncomputable def fanLiCriticalPoint (σ α η : ℝ) : ℝ :=
  σ * (Real.sqrt (α + 1) - η)

lemma fanLiCriticalPoint_eq_zero_of_continuity_param
    (σ α η : ℝ) (hη : η = Real.sqrt (α + 1)) :
    fanLiCriticalPoint σ α η = 0 := by
  simp [fanLiCriticalPoint, hη]

lemma fanLi_zero_of_continuity_param
    (σ α : ℝ) (hσ : 0 < σ) (hα : -1 < α) :
    fanLi σ α (Real.sqrt (α + 1)) 0 = σ * Real.sqrt (α + 1) := by
  have hα1 : 0 < α + 1 := by linarith
  have hηpos : 0 < Real.sqrt (α + 1) := Real.sqrt_pos.mpr hα1
  rw [fanLi_zero σ α (Real.sqrt (α + 1)) hσ hηpos]
  have hsq : (Real.sqrt (α + 1)) ^ 2 = α + 1 := Real.sq_sqrt hα1.le
  -- `σ (α+1) / √(α+1) = σ √(α+1)`
  calc
    σ * (α + 1) / Real.sqrt (α + 1)
        = σ * (Real.sqrt (α + 1)) ^ 2 / Real.sqrt (α + 1) := by rw [hsq]
    _ = σ * Real.sqrt (α + 1) := by field_simp [hηpos.ne']

/-- **Proposition 4** (`prop:gdp-continuity`), Fan–Li half.

If `η = √(α+1)`, then the Fan–Li minimum on `[0, ∞)` is attained at `0`
and equals `σ √(α+1)`. Hence the continuous-thresholding criterion holds,
and the orthonormal MAP estimator vanishes for `|β̂| ≤ σ √(α+1)`. -/
theorem fanLi_min_at_zero_of_continuity_param
    (σ α η : ℝ) (hσ : 0 < σ) (hα : -1 < α) (hη : η = Real.sqrt (α + 1)) :
    fanLi σ α η 0 = σ * Real.sqrt (α + 1) ∧
      ∀ t ≥ (0 : ℝ), fanLi σ α η 0 ≤ fanLi σ α η t := by
  have hα1 : 0 < α + 1 := by linarith
  have hηpos : 0 < η := by
    rw [hη]
    exact Real.sqrt_pos.mpr hα1
  refine ⟨?_value, ?_min⟩
  · rw [hη]
    exact fanLi_zero_of_continuity_param σ α hσ hα
  · intro t ht
    have hden : 0 < σ * η + t := by nlinarith [mul_pos hσ hηpos]
    have hbound := fanLi_am_gm_lower_bound σ α η t hσ hα hden
    -- AM-GM bound specializes to `σ √(α+1)` under `η = √(α+1)`
    have hlb : σ * (2 * Real.sqrt (α + 1) - η) = σ * Real.sqrt (α + 1) := by
      rw [hη]
      ring
    have hval : fanLi σ α η 0 = σ * Real.sqrt (α + 1) := by
      rw [hη]
      exact fanLi_zero_of_continuity_param σ α hσ hα
    linarith

/-- Closed-form continuous GDP MAP map for positive OLS estimates
(Eq. (4.3) of the paper). -/
noncomputable def continuousMapPos (σ α βhat : ℝ) : ℝ :=
  let s := σ * Real.sqrt (α + 1)
  (βhat - s + Real.sqrt (βhat ^ 2 + 2 * βhat * s - 3 * σ ^ 2 * (α + 1))) / 2

/-- Closed-form continuous GDP MAP map for negative OLS estimates. -/
noncomputable def continuousMapNeg (σ α βhat : ℝ) : ℝ :=
  let s := σ * Real.sqrt (α + 1)
  (βhat + s - Real.sqrt (βhat ^ 2 - 2 * βhat * s - 3 * σ ^ 2 * (α + 1))) / 2

/-- Continuity-parameter shorthand `s = σ √(α+1)`. -/
noncomputable def continuityScale (σ α : ℝ) : ℝ :=
  σ * Real.sqrt (α + 1)

lemma continuousMapPos_eq (σ α βhat : ℝ) :
    continuousMapPos σ α βhat =
      (βhat - continuityScale σ α +
        Real.sqrt (βhat ^ 2 + 2 * βhat * continuityScale σ α -
          3 * σ ^ 2 * (α + 1))) / 2 := by
  rfl

/-- Discriminant appearing in the positive continuous MAP formula. -/
noncomputable def continuousMapPosDisc (σ α βhat : ℝ) : ℝ :=
  βhat ^ 2 + 2 * βhat * continuityScale σ α - 3 * σ ^ 2 * (α + 1)

/-- Algebraic identity: if `β = continuousMapPos` and the discriminant is nonnegative,
then `β` solves the Fan–Li stationarity equation `fanLi σ α √(α+1) β = βhat`
(under `β > 0` and continuity parameter `η = √(α+1)`). -/
theorem continuousMapPos_fanLi_stationarity
    (σ α βhat : ℝ) (hσ : 0 < σ) (hα : -1 < α)
    (hdisc : 0 ≤ continuousMapPosDisc σ α βhat)
    (hβ : 0 < continuousMapPos σ α βhat) :
    fanLi σ α (Real.sqrt (α + 1)) (continuousMapPos σ α βhat) = βhat := by
  set s := continuityScale σ α
  set β := continuousMapPos σ α βhat
  set Δ := continuousMapPosDisc σ α βhat
  have hα1 : 0 < α + 1 := by linarith
  have hs2 : s ^ 2 = σ ^ 2 * (α + 1) := by
    simp only [s, continuityScale]
    rw [mul_pow, Real.sq_sqrt hα1.le]
  have hs_pos : 0 < s := by
    simp only [s, continuityScale]
    exact mul_pos hσ (Real.sqrt_pos.mpr hα1)
  have h2β : 2 * β = βhat - s + Real.sqrt Δ := by
    simp only [β, continuousMapPos, s, continuityScale, Δ, continuousMapPosDisc]
    ring
  have hroot : Real.sqrt Δ = 2 * β - βhat + s := by linarith [h2β]
  have hΔ : Δ = βhat ^ 2 + 2 * βhat * s - 3 * s ^ 2 := by
    simp only [Δ, continuousMapPosDisc, s, continuityScale]
    -- `3 * σ² * (α+1) = 3 * (σ √(α+1))²`
    have : (σ * Real.sqrt (α + 1)) ^ 2 = σ ^ 2 * (α + 1) := by
      rw [mul_pow, Real.sq_sqrt hα1.le]
    linarith [this]
  have hexp : (2 * β - βhat + s) ^ 2 = βhat ^ 2 + 2 * βhat * s - 3 * s ^ 2 := by
    rw [← hroot, Real.sq_sqrt hdisc, hΔ]
  -- Identity: (2β - βhat + s)² - (βhat² + 2 βhat s - 3 s²) = -4((β + s)(βhat - β) - s²).
  have hclear : (β + s) * (βhat - β) = s ^ 2 := by
    have hdiff :
        (2 * β - βhat + s) ^ 2 - (βhat ^ 2 + 2 * βhat * s - 3 * s ^ 2) =
          -4 * ((β + s) * (βhat - β) - s ^ 2) := by ring
    have hzero :
        (2 * β - βhat + s) ^ 2 - (βhat ^ 2 + 2 * βhat * s - 3 * s ^ 2) = 0 := by
      rw [hexp]; ring
    nlinarith [hdiff, hzero]
  have hden : s + β ≠ 0 := ne_of_gt (add_pos hs_pos hβ)
  have hstat : β + σ ^ 2 * (α + 1) / (s + β) = βhat := by
    have : σ ^ 2 * (α + 1) / (s + β) = βhat - β := by
      have h := hclear
      rw [hs2] at h
      field_simp [hden, add_comm β s] at h ⊢
      linarith
    linarith
  -- `fanLi` multiplies `σ²` by the quotient `(α+1)/(ση+β)`.
  simp only [fanLi, penaltyDeriv]
  have hsη : s = σ * Real.sqrt (α + 1) := rfl
  rw [← hsη]
  convert hstat using 2
  exact (mul_div_assoc (σ ^ 2) (α + 1) (s + β)).symm

end LeanWikiLib.Shrinkage.GDP
