/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.GDP.Basic
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic

/-!
# GDP as a Laplace–Gamma mixture (Prop. 1, τ-integrated form)

`prop:gdp-scale-mixture`: after integrating the Normal–Exp layer, GDP arises as a
Gamma mixture of Laplace densities. This file proves the marginalization identity
```
∫₀^∞ (rate/2) e^{-rate|θ|} · (η^α / Γ(α)) rate^{α-1} e^{-η rate} d(rate)
  = GDP(ξ = η/α, α)(θ)
```
using Mathlib's Gamma integral `integral_rpow_mul_exp_neg_mul_Ioi`.
-/

namespace LeanWikiLib.Shrinkage.GDP

open Real MeasureTheory Set
open scoped ENNReal

/-- Laplace density with rate `rate > 0`: `(rate/2) e^{-rate|θ|}`. -/
noncomputable def laplaceRateDensity (rate θ : ℝ) : ℝ :=
  (rate / 2) * exp (-rate * |θ|)

/-- Gamma(shape–rate) density on `(0, ∞)`. -/
noncomputable def gammaShapeRateDensity (α η rate : ℝ) : ℝ :=
  η ^ α / Gamma α * rate ^ (α - 1) * exp (-η * rate)

/-- Laplace–Gamma mixture integrand for GDP Prop. 1. -/
noncomputable def laplaceGammaIntegrand (α η θ rate : ℝ) : ℝ :=
  laplaceRateDensity rate θ * gammaShapeRateDensity α η rate

lemma laplaceGammaIntegrand_eq (α η θ rate : ℝ) (hrate : 0 < rate) :
    laplaceGammaIntegrand α η θ rate =
      (η ^ α / (2 * Gamma α)) * (rate ^ α * exp (-(η + |θ|) * rate)) := by
  simp only [laplaceGammaIntegrand, laplaceRateDensity, gammaShapeRateDensity]
  have hpow : rate ^ (α - 1) * rate = rate ^ α :=
    Real.rpow_add_one hrate.ne' (α - 1) ▸ by ring_nf
  calc
    (rate / 2) * exp (-rate * |θ|) *
          (η ^ α / Gamma α * rate ^ (α - 1) * exp (-η * rate))
        = (η ^ α / (2 * Gamma α)) *
            ((rate ^ (α - 1) * rate) * (exp (-rate * |θ|) * exp (-η * rate))) := by
          ring
    _ = (η ^ α / (2 * Gamma α)) * (rate ^ α * exp (-(η + |θ|) * rate)) := by
          rw [hpow, ← Real.exp_add]
          congr 3
          ring

/-- Algebraic rewrite of the GDP density at scale `ξ = η/α`. -/
lemma density_eq_eta_form (α η θ : ℝ) (hα : 0 < α) (hη : 0 < η) :
    density (η / α) α θ =
      (α * η ^ α / 2) * (η + |θ|) ^ (-(α + 1)) := by
  have hηθ : 0 < η + |θ| := by positivity
  have harg : α * (η / α) = η := by field_simp [hα.ne']
  -- Expand definitions and clear the `ξ = η/α` substitution.
  simp only [density, harg]
  have hquot : 1 + |θ| / η = (η + |θ|) / η := by field_simp [hη.ne']
  rw [hquot]
  have hpre : 1 / (2 * (η / α)) = α / (2 * η) := by field_simp [hα.ne', hη.ne']
  rw [hpre]
  -- `((η+|θ|)/η)^{-(α+1)} = (η+|θ|)^{-(α+1)} * η^{α+1}`
  have hrpow :
      ((η + |θ|) / η) ^ (-(α + 1)) =
        (η + |θ|) ^ (-(α + 1)) * η ^ (α + 1) := by
    rw [Real.div_rpow hηθ.le hη.le, Real.rpow_neg hηθ.le, Real.rpow_neg hη.le,
      div_eq_mul_inv, inv_inv, ← Real.rpow_neg hηθ.le]
  rw [hrpow]
  have hηpow : η ^ (α + 1) = η ^ α * η :=
    (Real.rpow_add hη α 1).trans (by rw [Real.rpow_one])
  rw [hηpow]
  field_simp [hη.ne']

/-- **Proposition 1** (τ-integrated form): the Laplace–Gamma mixture equals GDP. -/
theorem density_eq_laplaceGammaMixture
    (α η θ : ℝ) (hα : 0 < α) (hη : 0 < η) :
    (∫ rate in Ioi (0 : ℝ), laplaceGammaIntegrand α η θ rate) =
      density (η / α) α θ := by
  have hratePos : 0 < η + |θ| := by positivity
  have hα1 : 0 < α + 1 := by linarith
  set r : ℝ := η + |θ|
  have hr : 0 < r := hratePos
  have hintegrand :
      (fun rate : ℝ => laplaceGammaIntegrand α η θ rate) =ᶠ[ae (volume.restrict (Ioi 0))]
        fun rate : ℝ =>
          (η ^ α / (2 * Gamma α)) * (rate ^ α * exp (-(r * rate))) := by
    refine (ae_restrict_iff' measurableSet_Ioi).2 ?_
    filter_upwards with rate hpos
    rw [laplaceGammaIntegrand_eq α η θ rate hpos]
    -- Align `-(η+|θ|) * rate` with `-(r * rate)`.
    simp only [r, ← neg_mul]
  rw [integral_congr_ae hintegrand, density_eq_eta_form α η θ hα hη, integral_const_mul]
  have hint := integral_rpow_mul_exp_neg_mul_Ioi (a := α + 1) (r := r) hα1 hr
  have hint' :
      ∫ rate in Ioi (0 : ℝ), rate ^ α * exp (-(r * rate)) =
        (1 / r) ^ (α + 1) * Gamma (α + 1) := by
    convert hint using 1
    refine setIntegral_congr_fun measurableSet_Ioi fun rate _ => ?_
    rw [show (α + 1) - 1 = α by ring]
  rw [hint', Gamma_add_one hα.ne']
  have hG : Gamma α ≠ 0 := (Gamma_pos_of_pos hα).ne'
  have hinv : (1 / r) ^ (α + 1) = r ^ (-(α + 1)) := by
    rw [one_div, Real.inv_rpow hr.le, ← Real.rpow_neg hr.le]
  simp only [r] at hinv ⊢
  rw [hinv]
  field_simp [hG]

end LeanWikiLib.Shrinkage.GDP
