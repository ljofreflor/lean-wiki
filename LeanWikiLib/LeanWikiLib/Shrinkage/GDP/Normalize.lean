/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.GDP.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-!
# GDP integrates to one

`def:gdp` is a probability density: for `ξ > 0`, `α > 0`,
```
∫ θ, density ξ α θ = 1.
```
Positive-half mass `1/2` comes from the antiderivative
`-(1/2)(1 + θ/(α ξ))^(-α)`; evenness doubles it on `ℝ`.
-/

namespace LeanWikiLib.Shrinkage.GDP

open Real MeasureTheory Set Filter Topology intervalIntegral

lemma continuous_density (ξ α : ℝ) (hξ : 0 < ξ) (hα : 0 < α) :
    Continuous (fun θ => density ξ α θ) := by
  have hden : 0 < α * ξ := mul_pos hα hξ
  have hbase : Continuous fun θ : ℝ => 1 + |θ| / (α * ξ) :=
    continuous_const.add (continuous_abs.div_const _)
  have hrpow : Continuous fun θ : ℝ => (1 + |θ| / (α * ξ)) ^ (-(α + 1)) := by
    refine hbase.rpow_const fun θ => Or.inl ?_
    have hge : 0 ≤ |θ| / (α * ξ) := div_nonneg (abs_nonneg _) hden.le
    exact (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right hge)).ne'
  change Continuous fun θ => (1 / (2 * ξ)) * (1 + |θ| / (α * ξ)) ^ (-(α + 1))
  exact continuous_const.mul hrpow

/-- Antiderivative of the positive-half GDP density. -/
noncomputable def densityPosAntideriv (ξ α θ : ℝ) : ℝ :=
  -(1 / 2) * (1 + θ / (α * ξ)) ^ (-α)

lemma hasDerivAt_densityPosAntideriv (ξ α θ : ℝ) (hξ : 0 < ξ) (hα : 0 < α)
    (hθ : 0 ≤ θ) :
    HasDerivAt (fun t => densityPosAntideriv ξ α t) (density ξ α θ) θ := by
  have hden : 0 < α * ξ := mul_pos hα hξ
  have hbase : 0 < 1 + θ / (α * ξ) := by
    have : 0 ≤ θ / (α * ξ) := div_nonneg hθ hden.le
    linarith
  set c : ℝ := (α * ξ)⁻¹
  have hrew : ∀ t, 1 + t / (α * ξ) = 1 + c * t := by
    intro t; simp [c, div_eq_mul_inv, mul_comm]
  have hinner : HasDerivAt (fun t => 1 + c * t) c θ := by
    simpa using ((hasDerivAt_id θ).const_mul c).const_add (1 : ℝ)
  have hbase' : 0 < 1 + c * θ := by simpa [hrew] using hbase
  -- Derivative of `(1 + c t)^(-α)` (exponent form `-α - 1`).
  have hrpow :
      HasDerivAt (fun t => (1 + c * t) ^ (-α))
        ((-α) * (1 + c * θ) ^ (-α - 1) * c) θ := by
    convert (hasDerivAt_rpow_const (x := 1 + c * θ) (p := -α)
      (Or.inl hbase'.ne')).comp θ hinner
    rfl
  have hscale := hrpow.const_mul (-(1 / 2 : ℝ))
  have hfun :
      (fun t => densityPosAntideriv ξ α t) =
        fun t => (-(1 / 2 : ℝ)) * (1 + c * t) ^ (-α) := by
    funext t; simp [densityPosAntideriv, hrew t]
  have hval :
      (-(1 / 2 : ℝ)) * ((-α) * (1 + c * θ) ^ (-α - 1) * c) = density ξ α θ := by
    have hexp : -α - 1 = -(α + 1) := by ring
    simp only [density, abs_of_nonneg hθ, c, ← hrew θ, hexp]
    field_simp [hξ.ne', hα.ne', hden.ne']
  rw [hfun, ← hval]
  exact hscale

lemma tendsto_densityPosAntideriv_atTop (ξ α : ℝ) (hξ : 0 < ξ) (hα : 0 < α) :
    Tendsto (fun θ => densityPosAntideriv ξ α θ) atTop (𝓝 0) := by
  have hden : 0 < α * ξ := mul_pos hα hξ
  have hcoeff : Tendsto (fun θ : ℝ => 1 + θ / (α * ξ)) atTop atTop := by
    refine tendsto_atTop_add_const_left _ _ ?_
    simpa [div_eq_mul_inv] using
      tendsto_id.atTop_mul_const' (inv_pos.mpr hden)
  have hrpow := (tendsto_rpow_neg_atTop hα).comp hcoeff
  have hmul := hrpow.const_mul (-(1 / 2 : ℝ))
  have hfun :
      (fun θ => densityPosAntideriv ξ α θ) =
        fun θ => (-(1 / 2 : ℝ)) * (1 + θ / (α * ξ)) ^ (-α) := by
    funext θ; rfl
  simpa [hfun, mul_zero] using hmul

lemma densityPosAntideriv_zero (ξ α : ℝ) :
    densityPosAntideriv ξ α 0 = -(1 / 2) := by
  simp [densityPosAntideriv, zero_div, one_rpow]

/-- Positive-half mass of GDP equals `1/2`. -/
theorem integral_Ioi_density_eq_half (ξ α : ℝ) (hξ : 0 < ξ) (hα : 0 < α) :
    ∫ θ in Ioi (0 : ℝ), density ξ α θ = 1 / 2 := by
  have hderiv : ∀ θ ∈ Ici (0 : ℝ),
      HasDerivAt (fun t => densityPosAntideriv ξ α t) (density ξ α θ) θ :=
    fun θ hθ => hasDerivAt_densityPosAntideriv ξ α θ hξ hα hθ
  have hpos : ∀ θ ∈ Ioi (0 : ℝ), 0 ≤ density ξ α θ :=
    fun θ _ => density_nonneg ξ α θ hξ hα
  have hftc :=
    integral_Ioi_of_hasDerivAt_of_nonneg' (a := (0 : ℝ)) (l := (0 : ℝ))
      hderiv hpos (tendsto_densityPosAntideriv_atTop ξ α hξ hα)
  simpa [densityPosAntideriv_zero, sub_neg_eq_add, add_comm, one_div] using hftc

lemma integrableOn_Ioi_density (ξ α : ℝ) (hξ : 0 < ξ) (hα : 0 < α) :
    IntegrableOn (fun θ => density ξ α θ) (Ioi (0 : ℝ)) :=
  integrableOn_Ioi_deriv_of_nonneg' (l := (0 : ℝ))
    (fun θ hθ => hasDerivAt_densityPosAntideriv ξ α θ hξ hα hθ)
    (fun θ _ => density_nonneg ξ α θ hξ hα)
    (tendsto_densityPosAntideriv_atTop ξ α hξ hα)

/-- Symmetric finite-interval mass. -/
lemma integral_neg_to_pos_density (ξ α R : ℝ) (hξ : 0 < ξ) (hα : 0 < α)
    (_hR : 0 ≤ R) :
    ∫ θ in (-R)..R, density ξ α θ = 2 * ∫ θ in (0 : ℝ)..R, density ξ α θ := by
  have hcont := continuous_density ξ α hξ hα
  have hI₁ : IntervalIntegrable (fun θ => density ξ α θ) volume (-R) 0 :=
    hcont.intervalIntegrable _ _
  have hI₂ : IntervalIntegrable (fun θ => density ξ α θ) volume 0 R :=
    hcont.intervalIntegrable _ _
  rw [← integral_add_adjacent_intervals hI₁ hI₂]
  have hneg :
      ∫ θ in (-R)..(0 : ℝ), density ξ α θ =
        ∫ θ in (0 : ℝ)..R, density ξ α θ := by
    calc
      ∫ θ in (-R)..(0 : ℝ), density ξ α θ
          = ∫ θ in (0 : ℝ)..R, density ξ α (-θ) := by
            simp [integral_comp_neg (f := fun θ => density ξ α θ)]
      _ = ∫ θ in (0 : ℝ)..R, density ξ α θ :=
            integral_congr fun θ _ => density_even ξ α θ
  rw [hneg, two_mul]

lemma integrable_density (ξ α : ℝ) (hξ : 0 < ξ) (hα : 0 < α) :
    Integrable (fun θ => density ξ α θ) := by
  have hcont := continuous_density ξ α hξ hα
  have hIoi := integrableOn_Ioi_density ξ α hξ hα
  have habs : ∀ θ, ‖density ξ α θ‖ = density ξ α θ :=
    fun θ => Real.norm_of_nonneg (density_nonneg ξ α θ hξ hα)
  refine integrable_of_intervalIntegral_norm_tendsto (I := (1 : ℝ))
    (f := fun θ => density ξ α θ) (μ := volume)
    (a := fun R : ℝ => -R) (b := fun R : ℝ => R) (l := atTop)
    (fun R => (hcont.intervalIntegrable (-R) R).left)
    tendsto_neg_atTop_atBot tendsto_id ?_
  have hhalf :
      Tendsto (fun R : ℝ => ∫ θ in (0 : ℝ)..R, density ξ α θ) atTop (𝓝 (1 / 2)) := by
    have := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hIoi tendsto_id
    simpa [integral_Ioi_density_eq_half ξ α hξ hα] using this
  have htwo' : Tendsto (fun R : ℝ => 2 * ∫ θ in (0 : ℝ)..R, density ξ α θ) atTop (𝓝 1) := by
    convert hhalf.const_mul (2 : ℝ) using 1
    norm_num
  refine Tendsto.congr' ?_ htwo'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
  simp_rw [habs]
  exact (integral_neg_to_pos_density ξ α R hξ hα hR).symm

/-- GDP is a probability density. -/
theorem integral_density_eq_one (ξ α : ℝ) (hξ : 0 < ξ) (hα : 0 < α) :
    ∫ θ : ℝ, density ξ α θ = 1 := by
  have hint := integrable_density ξ α hξ hα
  have hint_Ioi := integrableOn_Ioi_density ξ α hξ hα
  have hto_integral :
      Tendsto (fun R : ℝ => ∫ θ in (-R)..R, density ξ α θ) atTop
        (𝓝 (∫ θ : ℝ, density ξ α θ)) :=
    intervalIntegral_tendsto_integral hint tendsto_neg_atTop_atBot tendsto_id
  have hto_one :
      Tendsto (fun R : ℝ => ∫ θ in (-R)..R, density ξ α θ) atTop (𝓝 1) := by
    have hhalf :
        Tendsto (fun R : ℝ => ∫ θ in (0 : ℝ)..R, density ξ α θ) atTop (𝓝 (1 / 2)) := by
      have := intervalIntegral_tendsto_integral_Ioi (a := (0 : ℝ)) hint_Ioi tendsto_id
      simpa [integral_Ioi_density_eq_half ξ α hξ hα] using this
    have htwo' : Tendsto (fun R : ℝ => 2 * ∫ θ in (0 : ℝ)..R, density ξ α θ) atTop (𝓝 1) := by
      convert hhalf.const_mul (2 : ℝ) using 1
      norm_num
    refine Tendsto.congr' ?_ htwo'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with R hR
    exact (integral_neg_to_pos_density ξ α R hξ hα hR).symm
  exact tendsto_nhds_unique hto_integral hto_one

end LeanWikiLib.Shrinkage.GDP
