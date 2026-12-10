/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceMixtureEquicontinuity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Moments.Basic

/-!
# Gaussian convolution of a finite Laplace mixture

The orthogonal pilot is the Laplace marginal convolved with a nondegenerate Gaussian.
Completing the square shows that a rate-`λ` Laplace density, after convolution with
`N(0, v)`, still has exponential tail `exp(-λ z)`, multiplied by the constant
`exp(v λ² / 2)`. A finite positive-rate mixer is therefore determined by the convolved
density. The argument never uses the non-integrable ratio of Laplace component densities.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ENNReal NNReal

variable {v : ℝ≥0}

/-- Density at `z` of a rate-`lam` Laplace law convolved with `N(0, v)`. -/
noncomputable def laplaceGaussConv (v : ℝ≥0) (lam z : ℝ) : ℝ :=
  ∫ y, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)

/-- Convolved marginal of a finite atomic mixer. -/
noncomputable def finiteLaplaceGaussMixture (v : ℝ≥0) (s : Finset ℝ) (w : ℝ → ℝ) (z : ℝ) : ℝ :=
  ∑ lam ∈ s, w lam * laplaceGaussConv v lam z

lemma gaussianPDFReal_zero_sub_comm (a b : ℝ) :
    gaussianPDFReal 0 v (a - b) = gaussianPDFReal 0 v (b - a) := by
  simp only [gaussianPDFReal]
  have : (a - b - 0) ^ 2 = (b - a - 0) ^ 2 := by ring
  rw [this]

lemma laplaceRateKernel_nonneg {lam y : ℝ} (hlam : 0 ≤ lam) : 0 ≤ laplaceRateKernel lam y := by
  unfold laplaceRateKernel
  positivity

set_option maxHeartbeats 800000 in
-- Completed-square `ring` proof terms exceed the default heartbeat budget.
lemma sq_complete_laplace (lam z y σ2 : ℝ) (hσ : σ2 ≠ 0) (hy : 0 ≤ y) :
    -lam * |y| - (z - y) ^ 2 / (2 * σ2) =
      -lam * z + σ2 * lam ^ 2 / 2 - (y - (z - σ2 * lam)) ^ 2 / (2 * σ2) := by
  rw [abs_of_nonneg hy]
  field_simp [hσ]
  ring

set_option maxHeartbeats 800000 in
-- Completed-square `ring` proof terms exceed the default heartbeat budget.
lemma pos_integrand_eq {lam z y : ℝ} (hv : v ≠ 0) (hy : 0 ≤ y) :
    laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) =
      (lam / 2) * exp (-lam * z + (v : ℝ) * lam ^ 2 / 2) *
        gaussianPDFReal (z - (v : ℝ) * lam) v y := by
  have hσ : (v : ℝ) ≠ 0 := by rwa [NNReal.coe_ne_zero]
  set c : ℝ := (√(2 * π * (v : ℝ)))⁻¹
  have hcdef : (√(2 * π * (v : ℝ)))⁻¹ = c := rfl
  rw [laplaceRateKernel, gaussianPDFReal, gaussianPDFReal, hcdef]
  simp only [sub_zero]
  have harg := sq_complete_laplace lam z y (v : ℝ) hσ hy
  have hc : exp (-lam * |y|) * exp (-(z - y) ^ 2 / (2 * (v : ℝ))) =
      exp (-lam * |y| - (z - y) ^ 2 / (2 * (v : ℝ))) := by
    rw [← exp_add]
    congr 1
    rw [neg_div]
    exact (sub_eq_add_neg _ _).symm
  have hs : exp (-lam * z + (v : ℝ) * lam ^ 2 / 2 -
        (y - (z - (v : ℝ) * lam)) ^ 2 / (2 * (v : ℝ))) =
      exp (-lam * z + (v : ℝ) * lam ^ 2 / 2) *
        exp (-(y - (z - (v : ℝ) * lam)) ^ 2 / (2 * (v : ℝ))) := by
    rw [sub_eq_add_neg, exp_add, neg_div]
  calc
    (lam / 2) * exp (-lam * |y|) * (c * exp (-(z - y) ^ 2 / (2 * (v : ℝ))))
        = (lam / 2) * c * (exp (-lam * |y|) * exp (-(z - y) ^ 2 / (2 * (v : ℝ)))) := by
          rw [mul_assoc, mul_left_comm (exp (-lam * |y|)) c, ← mul_assoc]
    _ = (lam / 2) * c *
          exp (-lam * z + (v : ℝ) * lam ^ 2 / 2 -
            (y - (z - (v : ℝ) * lam)) ^ 2 / (2 * (v : ℝ))) := by
          rw [hc, harg]
    _ = (lam / 2) * exp (-lam * z + (v : ℝ) * lam ^ 2 / 2) *
          (c * exp (-(y - (z - (v : ℝ) * lam)) ^ 2 / (2 * (v : ℝ)))) := by
          rw [hs, mul_assoc, mul_left_comm c (exp (-lam * z + (v : ℝ) * lam ^ 2 / 2)), ← mul_assoc]

lemma integrable_gaussShift (z : ℝ) :
    Integrable (fun y : ℝ => gaussianPDFReal 0 v (z - y)) := by
  refine ((integrable_gaussianPDFReal 0 v).comp_sub_right z).congr ?_
  filter_upwards with y
  exact gaussianPDFReal_zero_sub_comm y z

lemma measurable_laplaceGaussIntegrand (lam z : ℝ) :
    Measurable fun y : ℝ => laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) := by
  unfold laplaceRateKernel
  fun_prop

lemma integrable_laplaceGaussIntegrand {lam z : ℝ} (hlam : 0 ≤ lam) :
    Integrable (fun y : ℝ => laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) := by
  refine Integrable.mono ((integrable_gaussShift (v := v) z).const_mul (lam / 2))
    (measurable_laplaceGaussIntegrand lam z).aestronglyMeasurable ?_
  filter_upwards with y
  have hpdf : 0 ≤ gaussianPDFReal 0 v (z - y) := gaussianPDFReal_nonneg _ _ _
  have hker : 0 ≤ laplaceRateKernel lam y := laplaceRateKernel_nonneg hlam
  rw [Real.norm_of_nonneg (mul_nonneg hker hpdf),
    Real.norm_of_nonneg (mul_nonneg (div_nonneg hlam zero_le_two) hpdf)]
  exact mul_le_mul_of_nonneg_right (laplaceRateKernel_le_half hlam) hpdf

lemma laplaceGaussConv_eq_parts {lam z : ℝ} (hlam : 0 ≤ lam) :
    laplaceGaussConv v lam z =
      (∫ y in Ici 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) +
        ∫ y in Iio 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) := by
  have hint := integrable_laplaceGaussIntegrand (v := v) hlam (z := z)
  have hsplit := integral_add_compl (μ := volume) (s := Ici (0 : ℝ)) measurableSet_Ici hint
  simpa [laplaceGaussConv, compl_Ici] using hsplit.symm

lemma integral_posPart {lam z : ℝ} (hv : v ≠ 0) (_hlam : 0 ≤ lam) :
    ∫ y in Ici 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) =
      (lam / 2) * exp (-lam * z + (v : ℝ) * lam ^ 2 / 2) *
        (gaussianReal (z - (v : ℝ) * lam) v).real (Ici 0) := by
  have hEq : EqOn (fun y => laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y))
      (fun y => (lam / 2) * exp (-lam * z + (v : ℝ) * lam ^ 2 / 2) *
        gaussianPDFReal (z - (v : ℝ) * lam) v y) (Ici 0) :=
    fun y hy => pos_integrand_eq hv (mem_Ici.mp hy)
  rw [setIntegral_congr_fun measurableSet_Ici hEq, integral_const_mul]
  have hμ : (gaussianReal (z - (v : ℝ) * lam) v).real (Ici 0) =
      ∫ y in Ici 0, gaussianPDFReal (z - (v : ℝ) * lam) v y := by
    rw [measureReal_def, gaussianReal_apply_eq_integral _ hv (Ici 0), ENNReal.toReal_ofReal]
    exact integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _
  rw [hμ]

set_option maxHeartbeats 800000 in
-- Completed-square `ring` proof terms exceed the default heartbeat budget.
lemma gaussianReal_ge_le_exp (ε : ℝ) (hε : 0 ≤ ε) (hv : v ≠ 0) :
    (gaussianReal (0 : ℝ) v).real {x | ε ≤ x} ≤ exp (-(ε ^ 2) / (2 * (v : ℝ))) := by
  set μmes : Measure ℝ := gaussianReal 0 v
  set t : ℝ := ε / (v : ℝ)
  have ht : 0 ≤ t := div_nonneg hε (NNReal.coe_nonneg v)
  have hint : Integrable (fun x : ℝ => exp (t * x)) μmes :=
    integrable_exp_mul_gaussianReal (μ := 0) (v := v) t
  have hchern := measure_ge_le_exp_mul_mgf (μ := μmes) (X := id) ε ht hint
  have hmgf : mgf id μmes t = exp ((v : ℝ) * t ^ 2 / 2) := by
    have h := mgf_id_gaussianReal (μ := (0 : ℝ)) (v := v)
    simpa [μmes, zero_mul, add_zero] using congrArg (fun f : ℝ → ℝ => f t) h
  have hv0 : (0 : ℝ) < v := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  calc
    μmes.real {x | ε ≤ x} ≤ exp (-t * ε) * mgf id μmes t := hchern
    _ = exp (-t * ε) * exp ((v : ℝ) * t ^ 2 / 2) := by rw [hmgf]
    _ = exp (-t * ε + (v : ℝ) * t ^ 2 / 2) := by rw [← exp_add]
    _ = exp (-(ε ^ 2) / (2 * (v : ℝ))) := by
      simp only [t]
      congr 1
      field_simp [hv0.ne']
      ring

lemma gaussianReal_real_Iic_le_exp {μ : ℝ} (hμ : 0 ≤ μ) (hv : v ≠ 0) :
    (gaussianReal μ v).real (Iic 0) ≤ exp (-(μ ^ 2) / (2 * (v : ℝ))) := by
  have hmap : (gaussianReal μ v).map (fun x => x - μ) = gaussianReal 0 v := by
    simpa using gaussianReal_map_sub_const (μ := μ) (v := v) μ
  have hset : Iic (0 : ℝ) = (fun x => x - μ) ⁻¹' Iic (-μ) := by
    ext x
    simp only [Set.mem_preimage, Set.mem_Iic]
    constructor <;> intro h <;> linarith
  have hmeas : MeasurableSet (Iic (-μ)) := measurableSet_Iic
  have hreal : (gaussianReal μ v).real (Iic 0) =
      (gaussianReal (0 : ℝ) v).real (Iic (-μ)) := by
    rw [hset, measureReal_def, measureReal_def,
      ← Measure.map_apply (by fun_prop : Measurable fun x : ℝ => x - μ) hmeas, hmap]
  have hneg : (gaussianReal (0 : ℝ) v).real (Iic (-μ)) =
      (gaussianReal (0 : ℝ) v).real (Ici μ) := by
    have hsym : (gaussianReal (0 : ℝ) v).map (fun x => -x) = gaussianReal 0 v := by
      simpa using gaussianReal_map_neg (μ := (0 : ℝ)) (v := v)
    have hpre : Iic (-μ) = (fun x => -x) ⁻¹' Ici μ := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_Ici]
      constructor <;> intro h <;> linarith
    rw [hpre, measureReal_def, measureReal_def,
      ← Measure.map_apply (by fun_prop : Measurable fun x : ℝ => -x) measurableSet_Ici, hsym]
  rw [hreal, hneg]
  exact gaussianReal_ge_le_exp μ hμ hv

lemma tendsto_gaussianReal_Ici_atTop (hv : v ≠ 0) (c : ℝ) :
    Tendsto (fun z : ℝ => (gaussianReal (z + c) v).real (Ici (0 : ℝ))) atTop (𝓝 1) := by
  have hupper : ∀ z, (gaussianReal (z + c) v).real (Ici 0) ≤ 1 := by
    intro z
    exact measureReal_le_one
  have hlower : ∀ᶠ z in atTop,
      1 - exp (-(z + c) ^ 2 / (2 * (v : ℝ))) ≤
        (gaussianReal (z + c) v).real (Ici 0) := by
    filter_upwards [eventually_ge_atTop (-c)] with z hz
    have hμ : 0 ≤ z + c := by linarith
    have hcomp := probReal_add_probReal_compl
      (μ := gaussianReal (z + c) v) (s := Ici (0 : ℝ)) measurableSet_Ici
    have hIio : (gaussianReal (z + c) v).real (Iio 0) ≤
        (gaussianReal (z + c) v).real (Iic 0) := by
      refine ENNReal.toReal_mono (measure_ne_top _ _) ?_
      exact measure_mono (Iio_subset_Iic_self)
    have htail : (gaussianReal (z + c) v).real (Iic 0) ≤
        exp (-(z + c) ^ 2 / (2 * (v : ℝ))) :=
      gaussianReal_real_Iic_le_exp (v := v) hμ hv
    have hsub : (gaussianReal (z + c) v).real (Iio 0) ≤
        exp (-(z + c) ^ 2 / (2 * (v : ℝ))) := hIio.trans htail
    have hIci : (gaussianReal (z + c) v).real (Ici 0) =
        1 - (gaussianReal (z + c) v).real (Iio 0) := by
      have : (gaussianReal (z + c) v).real (Ici 0) +
          (gaussianReal (z + c) v).real (Iio 0) = 1 := by
        simpa [compl_Ici] using hcomp
      linarith
    linarith
  have hsq : Tendsto (fun z : ℝ => (z + c) ^ 2 / (2 * (v : ℝ))) atTop atTop := by
    have hlin : Tendsto (fun z : ℝ => z + c) atTop atTop :=
      tendsto_atTop_add_const_right _ c tendsto_id
    have hv0 : 0 < (1 : ℝ) / (2 * (v : ℝ)) := by
      have : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
      positivity
    refine ((tendsto_mul_self_atTop.comp hlin).const_mul_atTop hv0).congr fun z => ?_
    simp only [Function.comp_apply]
    ring
  have hexp : Tendsto (fun z : ℝ => exp (-(z + c) ^ 2 / (2 * (v : ℝ)))) atTop (𝓝 0) := by
    have hbot : Tendsto (fun z => -((z + c) ^ 2 / (2 * (v : ℝ)))) atTop atBot :=
      tendsto_neg_atTop_atBot.comp hsq
    exact tendsto_exp_atBot.comp (hbot.congr fun z => (neg_div _ _).symm)
  have hlowT : Tendsto (fun z : ℝ => 1 - exp (-(z + c) ^ 2 / (2 * (v : ℝ)))) atTop (𝓝 1) := by
    simpa using tendsto_const_nhds.sub hexp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlowT tendsto_const_nhds hlower
    (Eventually.of_forall hupper)

set_option maxHeartbeats 800000 in
-- Completed-square `ring` proof terms exceed the default heartbeat budget.
lemma tendsto_exp_linear_sub_sq {α σ2 : ℝ} (hσ : 0 < σ2) :
    Tendsto (fun z : ℝ => exp (α * z - z ^ 2 / (2 * σ2))) atTop (𝓝 0) := by
  have hrew : ∀ z, α * z - z ^ 2 / (2 * σ2) =
      σ2 * α ^ 2 / 2 - (z - σ2 * α) ^ 2 / (2 * σ2) := by
    intro z
    field_simp [hσ.ne']
    ring
  have hsq : Tendsto (fun z : ℝ => (z - σ2 * α) ^ 2 / (2 * σ2)) atTop atTop := by
    have hlin : Tendsto (fun z : ℝ => z - σ2 * α) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    have hcoe : 0 < (1 : ℝ) / (2 * σ2) := by positivity
    refine ((tendsto_mul_self_atTop.comp hlin).const_mul_atTop hcoe).congr fun z => ?_
    simp only [Function.comp_apply]
    ring
  have hexp : ∀ z, exp (α * z - z ^ 2 / (2 * σ2)) =
      exp (σ2 * α ^ 2 / 2) * exp (-((z - σ2 * α) ^ 2 / (2 * σ2))) := by
    intro z
    rw [hrew z, sub_eq_add_neg, exp_add]
  have hbot : Tendsto (fun z => -((z - σ2 * α) ^ 2 / (2 * σ2))) atTop atBot :=
    tendsto_neg_atTop_atBot.comp hsq
  have hconst : Tendsto (fun _ : ℝ => exp (σ2 * α ^ 2 / 2)) atTop
      (𝓝 (exp (σ2 * α ^ 2 / 2))) := tendsto_const_nhds
  have hdecay : Tendsto (fun z => exp (-((z - σ2 * α) ^ 2 / (2 * σ2)))) atTop (𝓝 0) :=
    tendsto_exp_atBot.comp hbot
  have hmul := hconst.mul hdecay
  have ht := hmul.congr fun z => (hexp z).symm
  simpa [mul_zero] using ht

set_option maxHeartbeats 800000 in
-- Completed-square `ring` proof terms exceed the default heartbeat budget.
lemma negPart_le {lam z : ℝ} (hv : v ≠ 0) (hlam : 0 < lam) (hz : 0 ≤ z) :
    ∫ y in Iio 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) ≤
      (√(2 * π * (v : ℝ)))⁻¹ / 2 * exp (-z ^ 2 / (2 * (v : ℝ))) := by
  classical
  set σ2 : ℝ := (v : ℝ)
  have hσ : 0 < σ2 := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  set pref : ℝ := (√(2 * π * σ2))⁻¹
  let g : ℝ → ℝ := fun y => (lam / 2) * pref * exp (-z ^ 2 / (2 * σ2)) * exp (lam * y)
  have hpoint : ∀ y ∈ Iio (0 : ℝ),
      laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) ≤ g y := by
    intro y hy
    have hy0 : y ≤ 0 := le_of_lt (mem_Iio.mp hy)
    have hker : laplaceRateKernel lam y = (lam / 2) * exp (lam * y) := by
      unfold laplaceRateKernel
      rw [abs_of_nonpos hy0, neg_mul_neg]
    have hsq : z ^ 2 ≤ (z - y) ^ 2 := by
      have hge : z ≤ z - y := by linarith
      exact pow_le_pow_left₀ hz hge 2
    have hexp : exp (-(z - y) ^ 2 / (2 * σ2)) ≤ exp (-z ^ 2 / (2 * σ2)) := by
      rw [exp_le_exp]
      have hden : 0 < 2 * σ2 := by positivity
      exact div_le_div_of_nonneg_right (neg_le_neg hsq) hden.le
    simp only [gaussianPDFReal, sub_zero]
    rw [hker]
    calc
      (lam / 2) * exp (lam * y) * (pref * exp (-(z - y) ^ 2 / (2 * σ2)))
          ≤ (lam / 2) * exp (lam * y) * (pref * exp (-z ^ 2 / (2 * σ2))) := by
            gcongr
      _ = g y := by
            rw [mul_assoc, mul_left_comm (exp (lam * y)) pref,
              mul_comm (exp (lam * y)) (exp (-z ^ 2 / (2 * σ2))),
              ← mul_assoc (lam / 2) pref (exp (-z ^ 2 / (2 * σ2)) * exp (lam * y)),
              ← mul_assoc ((lam / 2) * pref) (exp (-z ^ 2 / (2 * σ2))) (exp (lam * y))]
  have hgint : IntegrableOn g (Iic 0) := by
    have hexp : IntegrableOn (fun y : ℝ => exp (lam * y)) (Iic 0) :=
      integrableOn_exp_mul_Iic hlam 0
    have hconst : 0 ≤ (lam / 2) * pref * exp (-z ^ 2 / (2 * σ2)) := by positivity
    exact hexp.const_mul ((lam / 2) * pref * exp (-z ^ 2 / (2 * σ2)))
  have hfint : IntegrableOn (fun y => laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y))
      (Iio 0) :=
    (integrable_laplaceGaussIntegrand (v := v) hlam.le (z := z)).integrableOn
  have hgIio : IntegrableOn g (Iio 0) := hgint.mono_set Iio_subset_Iic_self
  have hIio : ∫ y in Iio 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) ≤
      ∫ y in Iio 0, g y :=
    setIntegral_mono_on hfint hgIio measurableSet_Iio hpoint
  have hmono : ∫ y in Iio 0, g y ≤ ∫ y in Iic 0, g y := by
    refine setIntegral_mono_set hgint ?_ ?_
    · filter_upwards with y
      positivity
    · exact Eventually.of_forall (fun _ hy => Iio_subset_Iic_self hy)
  have hcalc : ∫ y in Iic 0, g y =
      pref / 2 * exp (-z ^ 2 / (2 * σ2)) := by
    have hint : ∫ y in Iic 0, exp (lam * y) = exp (lam * 0) / lam :=
      integral_exp_mul_Iic hlam 0
    simp only [g]
    rw [integral_const_mul, hint, mul_zero, exp_zero]
    have hhalf : (lam / 2) * (1 / lam) = (1 : ℝ) / 2 := by
      rw [div_eq_mul_inv, one_div, mul_assoc, mul_left_comm lam (2⁻¹) lam⁻¹,
        mul_inv_cancel₀ hlam.ne', mul_one, ← one_div]
    calc
      (lam / 2) * pref * exp (-z ^ 2 / (2 * σ2)) * (1 / lam)
          = pref * exp (-z ^ 2 / (2 * σ2)) * ((lam / 2) * (1 / lam)) := by
            rw [mul_assoc ((lam / 2) * pref) (exp (-z ^ 2 / (2 * σ2))) (1 / lam),
              mul_comm (lam / 2) pref,
              mul_assoc pref (lam / 2) (exp (-z ^ 2 / (2 * σ2)) * (1 / lam)),
              mul_left_comm (lam / 2) (exp (-z ^ 2 / (2 * σ2))) (1 / lam),
              ← mul_assoc pref (exp (-z ^ 2 / (2 * σ2))) ((lam / 2) * (1 / lam))]
      _ = pref * exp (-z ^ 2 / (2 * σ2)) * (1 / 2) := by rw [hhalf]
      _ = pref / 2 * exp (-z ^ 2 / (2 * σ2)) := by
            rw [mul_right_comm pref (exp (-z ^ 2 / (2 * σ2))) (1 / 2), one_div, ← div_eq_mul_inv]
  exact hIio.trans (hmono.trans (le_of_eq hcalc))

set_option maxHeartbeats 800000 in
-- Completed-square `ring` proof terms exceed the default heartbeat budget.
lemma scaledPosIntegral (lam : ℝ) (hv : v ≠ 0) (hlam : 0 ≤ lam) (α z : ℝ) :
    exp (α * z) * (∫ y in Ici 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) =
      (lam / 2) * exp ((v : ℝ) * lam ^ 2 / 2) * exp ((α - lam) * z) *
        (gaussianReal (z - (v : ℝ) * lam) v).real (Ici 0) := by
  set β : ℝ := (v : ℝ) * lam ^ 2 / 2
  set p : ℝ := (gaussianReal (z - (v : ℝ) * lam) v).real (Ici 0)
  rw [integral_posPart hv hlam]
  calc
    exp (α * z) * ((lam / 2) * exp (-lam * z + β) * p)
        = (lam / 2) * (exp (α * z) * exp (-lam * z + β)) * p := by
          rw [mul_assoc (lam / 2) (exp (-lam * z + β)) p,
            mul_left_comm (exp (α * z)) (lam / 2) (exp (-lam * z + β) * p),
            ← mul_assoc (exp (α * z)) (exp (-lam * z + β)) p,
            ← mul_assoc (lam / 2) (exp (α * z) * exp (-lam * z + β)) p]
    _ = (lam / 2) * exp (α * z + (-lam * z + β)) * p := by rw [← exp_add]
    _ = (lam / 2) * exp (β + (α - lam) * z) * p := by
          congr 1
          rw [← add_assoc, add_comm (α * z) (-lam * z), ← add_mul, add_comm,
            add_comm (-lam) α, ← sub_eq_add_neg]
    _ = (lam / 2) * (exp β * exp ((α - lam) * z)) * p := by rw [exp_add]
    _ = (lam / 2) * exp β * exp ((α - lam) * z) * p := by
          rw [← mul_assoc (lam / 2) (exp β)]

set_option maxHeartbeats 800000 in
-- Completed-square `ring` proof terms exceed the default heartbeat budget.
lemma scaledPosIntegral_diag (lam : ℝ) (hv : v ≠ 0) (hlam : 0 ≤ lam) (z : ℝ) :
    exp (lam * z) * (∫ y in Ici 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) =
      ((lam / 2) * exp ((v : ℝ) * lam ^ 2 / 2)) *
        (gaussianReal (z - (v : ℝ) * lam) v).real (Ici 0) := by
  have h := scaledPosIntegral (v := v) lam hv hlam lam z
  rw [sub_self lam, zero_mul, exp_zero, mul_one] at h
  exact h

lemma tendsto_of_mul_one {f : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto f atTop (𝓝 (c * 1))) : Tendsto f atTop (𝓝 c) := by
  simpa using hf

lemma tendsto_of_mul_zero {f : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto f atTop (𝓝 (c * 0))) : Tendsto f atTop (𝓝 0) := by
  simpa using hf

lemma tendsto_of_add_zero {f : ℝ → ℝ} {c : ℝ}
    (hf : Tendsto f atTop (𝓝 (c + 0))) : Tendsto f atTop (𝓝 c) := by
  simpa using hf

set_option maxHeartbeats 800000 in
-- Completed-square `ring` proof terms exceed the default heartbeat budget.
/-- Below the component rate, scaling the convolved density sends it to `0`. -/
theorem tendsto_scaled_conv_below {lam α : ℝ} (hv : v ≠ 0) (hlam : 0 < lam) (hα : α < lam) :
    Tendsto (fun z : ℝ => exp (α * z) * laplaceGaussConv v lam z) atTop (𝓝 0) := by
  have hσ : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hprob : ∀ z, (gaussianReal (z - (v : ℝ) * lam) v).real (Ici 0) ≤ 1 :=
    fun _ => measureReal_le_one
  have hpos : Tendsto (fun z : ℝ => exp (α * z) *
      ∫ y in Ici 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) atTop (𝓝 0) := by
    set β : ℝ := (v : ℝ) * lam ^ 2 / 2
    have hrepr : ∀ z, exp (α * z) *
        ∫ y in Ici 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) =
        (lam / 2) * exp β * exp ((α - lam) * z) *
          (gaussianReal (z - (v : ℝ) * lam) v).real (Ici 0) :=
      fun z => scaledPosIntegral lam hv hlam.le α z
    have hdecay : Tendsto (fun z : ℝ => exp ((α - lam) * z)) atTop (𝓝 0) :=
      (tendsto_exp_neg_mul_atTop_nhds_zero (sub_pos.mpr hα)).congr fun z => by
        have : -(lam - α) * z = (α - lam) * z := by rw [neg_sub]
        rw [this]
    have hcoef : Tendsto (fun z : ℝ => (lam / 2) * exp β * exp ((α - lam) * z)) atTop
        (𝓝 0) := by
      exact tendsto_of_mul_zero (hdecay.const_mul ((lam / 2) * exp β))
    have hmul : Tendsto (fun z : ℝ => ((lam / 2) * exp β * exp ((α - lam) * z)) *
        (gaussianReal (z - (v : ℝ) * lam) v).real (Ici 0)) atTop (𝓝 0) := by
      refine squeeze_zero_norm (fun z => ?_) hcoef
      have hp : 0 ≤ (gaussianReal (z - (v : ℝ) * lam) v).real (Ici 0) := ENNReal.toReal_nonneg
      have hc : 0 ≤ (lam / 2) * exp β * exp ((α - lam) * z) := by positivity
      rw [Real.norm_of_nonneg (mul_nonneg hc hp)]
      exact mul_le_of_le_one_right hc (hprob z)
    exact hmul.congr fun z => (hrepr z).symm
  have hneg : Tendsto (fun z : ℝ => exp (α * z) *
      ∫ y in Iio 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) atTop (𝓝 0) := by
    have htail : Tendsto (fun z : ℝ => ((√(2 * π * (v : ℝ)))⁻¹ / 2) *
        exp (α * z - z ^ 2 / (2 * (v : ℝ)))) atTop (𝓝 0) := by
      exact tendsto_of_mul_zero
        ((tendsto_exp_linear_sub_sq (α := α) hσ).const_mul (((√(2 * π * (v : ℝ)))⁻¹ / 2)))
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    have hle := negPart_le (v := v) hv hlam hz
    have hnonneg : 0 ≤ ∫ y in Iio 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) :=
      integral_nonneg fun y => mul_nonneg (laplaceRateKernel_nonneg hlam.le)
        (gaussianPDFReal_nonneg _ _ _)
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hnonneg)]
    calc
      exp (α * z) * ∫ y in Iio 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)
          ≤ exp (α * z) * ((√(2 * π * (v : ℝ)))⁻¹ / 2 * exp (-z ^ 2 / (2 * (v : ℝ)))) := by
            exact mul_le_mul_of_nonneg_left hle (exp_pos _).le
      _ = (√(2 * π * (v : ℝ)))⁻¹ / 2 * exp (α * z - z ^ 2 / (2 * (v : ℝ))) := by
            rw [mul_left_comm (exp (α * z)), ← exp_add, sub_eq_add_neg, neg_div]
  have hpoint : ∀ z, exp (α * z) * laplaceGaussConv v lam z =
      exp (α * z) * (∫ y in Ici 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) +
        exp (α * z) * (∫ y in Iio 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) := by
    intro z
    rw [laplaceGaussConv_eq_parts (v := v) hlam.le, mul_add]
  exact tendsto_of_add_zero ((hpos.add hneg).congr fun z => (hpoint z).symm)

lemma tendsto_const_mul_atTop {f : ℝ → ℝ} {a c : ℝ}
    (hf : Tendsto f atTop (𝓝 a)) : Tendsto (fun z => c * f z) atTop (𝓝 (c * a)) :=
  hf.const_mul c

set_option maxHeartbeats 800000 in
-- Completed-square `ring` proof terms exceed the default heartbeat budget.
lemma tendsto_scaled_pos_raw (lam : ℝ) (hv : v ≠ 0) :
    Tendsto (fun z : ℝ => ((lam / 2) * exp ((v : ℝ) * lam ^ 2 / 2)) *
        (gaussianReal (z + (-(v : ℝ) * lam)) v).real (Ici 0)) atTop
      (𝓝 (((lam / 2) * exp ((v : ℝ) * lam ^ 2 / 2)) * 1)) :=
  tendsto_const_mul_atTop (a := 1)
    (c := (lam / 2) * exp ((v : ℝ) * lam ^ 2 / 2))
    (tendsto_gaussianReal_Ici_atTop (v := v) hv (-(v : ℝ) * lam))

set_option maxHeartbeats 800000 in
-- Completed-square `ring` proof terms exceed the default heartbeat budget.
/-- At the component rate, scaling recovers `λ/2 · exp(v λ² / 2)`. -/
theorem tendsto_scaled_conv_at {lam : ℝ} (hv : v ≠ 0) (hlam : 0 < lam) :
    Tendsto (fun z : ℝ => exp (lam * z) * laplaceGaussConv v lam z) atTop
      (𝓝 ((lam / 2) * exp ((v : ℝ) * lam ^ 2 / 2))) := by
  have hσ : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hpos : Tendsto (fun z : ℝ => exp (lam * z) *
      ∫ y in Ici 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) atTop
      (𝓝 ((lam / 2) * exp ((v : ℝ) * lam ^ 2 / 2))) := by
    set β : ℝ := (v : ℝ) * lam ^ 2 / 2
    have hrepr : ∀ z, exp (lam * z) *
        ∫ y in Ici 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) =
        ((lam / 2) * exp β) * (gaussianReal (z - (v : ℝ) * lam) v).real (Ici 0) :=
      fun z => scaledPosIntegral_diag lam hv hlam.le z
    exact tendsto_of_mul_one ((tendsto_scaled_pos_raw (v := v) lam hv).congr fun z => by
      have harg : z + (-(v : ℝ) * lam) = z - (v : ℝ) * lam := by
        rw [neg_mul (v : ℝ) lam]
        exact (sub_eq_add_neg z ((v : ℝ) * lam)).symm
      rw [harg]
      exact (hrepr z).symm)
  have hneg : Tendsto (fun z : ℝ => exp (lam * z) *
      ∫ y in Iio 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) atTop (𝓝 0) := by
    have htail : Tendsto (fun z : ℝ => ((√(2 * π * (v : ℝ)))⁻¹ / 2) *
        exp (lam * z - z ^ 2 / (2 * (v : ℝ)))) atTop (𝓝 0) := by
      exact tendsto_of_mul_zero
        ((tendsto_exp_linear_sub_sq (α := lam) hσ).const_mul (((√(2 * π * (v : ℝ)))⁻¹ / 2)))
    refine squeeze_zero_norm' ?_ htail
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with z hz
    have hle := negPart_le (v := v) hv hlam hz
    have hnonneg : 0 ≤ ∫ y in Iio 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) :=
      integral_nonneg fun _ => mul_nonneg (laplaceRateKernel_nonneg hlam.le)
        (gaussianPDFReal_nonneg _ _ _)
    rw [Real.norm_of_nonneg (mul_nonneg (exp_pos _).le hnonneg)]
    calc
      exp (lam * z) * ∫ y in Iio 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)
          ≤ exp (lam * z) * ((√(2 * π * (v : ℝ)))⁻¹ / 2 *
              exp (-z ^ 2 / (2 * (v : ℝ)))) := by
            exact mul_le_mul_of_nonneg_left hle (exp_pos _).le
      _ = (√(2 * π * (v : ℝ)))⁻¹ / 2 * exp (lam * z - z ^ 2 / (2 * (v : ℝ))) := by
            rw [mul_left_comm (exp (lam * z)), ← exp_add, sub_eq_add_neg, neg_div]
  have hpoint : ∀ z, exp (lam * z) * laplaceGaussConv v lam z =
      exp (lam * z) * (∫ y in Ici 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) +
        exp (lam * z) * (∫ y in Iio 0, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) := by
    intro z
    rw [laplaceGaussConv_eq_parts (v := v) hlam.le, mul_add]
  exact tendsto_of_add_zero ((hpos.add hneg).congr fun z => (hpoint z).symm)

set_option maxHeartbeats 800000 in
-- Completed-square `ring` proof terms exceed the default heartbeat budget.
/-- At the slowest rate, the convolved mixture recovers that atom, multiplied by
`exp(v λ² / 2)`. -/
theorem tendsto_scaled_gaussMixture_slowest (s : Finset ℝ) (w : ℝ → ℝ) {lam0 : ℝ}
    (hv : v ≠ 0) (hlam0 : lam0 ∈ s) (hmin : ∀ lam ∈ s, lam0 ≤ lam)
    (hpos : ∀ lam ∈ s, 0 < lam) :
    Tendsto (fun z : ℝ => exp (lam0 * z) * finiteLaplaceGaussMixture v s w z) atTop
      (𝓝 (w lam0 * ((lam0 / 2) * exp ((v : ℝ) * lam0 ^ 2 / 2)))) := by
  classical
  have hrepr : (fun z : ℝ => exp (lam0 * z) * finiteLaplaceGaussMixture v s w z) =
      fun z => w lam0 * (exp (lam0 * z) * laplaceGaussConv v lam0 z) +
        ∑ lam ∈ s.erase lam0, w lam * (exp (lam0 * z) * laplaceGaussConv v lam z) := by
    funext z
    unfold finiteLaplaceGaussMixture
    rw [Finset.mul_sum]
    calc
      ∑ lam ∈ s, exp (lam0 * z) * (w lam * laplaceGaussConv v lam z)
          = ∑ lam ∈ s, w lam * (exp (lam0 * z) * laplaceGaussConv v lam z) := by
            refine sum_congr rfl fun lam _ => ?_
            rw [mul_left_comm (exp (lam0 * z)) (w lam) (laplaceGaussConv v lam z)]
      _ = w lam0 * (exp (lam0 * z) * laplaceGaussConv v lam0 z) +
            ∑ lam ∈ s.erase lam0, w lam * (exp (lam0 * z) * laplaceGaussConv v lam z) :=
          (add_sum_erase s _ hlam0).symm
  have hmain := (tendsto_scaled_conv_at (v := v) hv (hpos lam0 hlam0)).const_mul (w lam0)
  have hrest : Tendsto (fun z : ℝ => ∑ lam ∈ s.erase lam0,
      w lam * (exp (lam0 * z) * laplaceGaussConv v lam z)) atTop (𝓝 0) := by
    refine tendsto_sum_zero ?_
    intro lam hlam
    have hlt : lam0 < lam := lt_of_le_of_ne (hmin lam (mem_of_mem_erase hlam))
      (mem_erase.mp hlam).1.symm
    have hbelow := tendsto_scaled_conv_below (v := v) hv (hpos lam (mem_of_mem_erase hlam)) hlt
    simpa [mul_zero] using hbelow.const_mul (w lam)
  have hsum := hmain.add hrest
  simpa [add_zero] using hsum.congr fun z => (congrFun hrepr z).symm

set_option maxHeartbeats 800000 in
-- Completed-square `ring` proof terms exceed the default heartbeat budget.
theorem tendsto_scaled_gaussMixture_below (s : Finset ℝ) (w : ℝ → ℝ) {lam0 α : ℝ}
    (hv : v ≠ 0) (hmin : ∀ lam ∈ s, lam0 ≤ lam) (hα : α < lam0)
    (hpos : ∀ lam ∈ s, 0 < lam) :
    Tendsto (fun z : ℝ => exp (α * z) * finiteLaplaceGaussMixture v s w z) atTop (𝓝 0) := by
  classical
  have hrepr : (fun z => exp (α * z) * finiteLaplaceGaussMixture v s w z) =
      fun z => ∑ lam ∈ s, w lam * (exp (α * z) * laplaceGaussConv v lam z) := by
    funext z
    unfold finiteLaplaceGaussMixture
    rw [Finset.mul_sum]
    refine sum_congr rfl fun lam _ => ?_
    rw [mul_left_comm (exp (α * z)) (w lam) (laplaceGaussConv v lam z)]
  refine (tendsto_sum_zero ?_).congr fun z => (congrFun hrepr z).symm
  intro lam hlam
  have hlt : α < lam := lt_of_lt_of_le hα (hmin lam hlam)
  simpa [mul_zero] using (tendsto_scaled_conv_below (v := v) hv (hpos lam hlam) hlt).const_mul (w lam)

set_option maxHeartbeats 800000 in
-- Completed-square `ring` proof terms exceed the default heartbeat budget.
/-- Coefficients of distinct convolved Laplace kernels vanish if the combination is identically zero. -/
theorem gaussConvCoeff_eq_zero {ι : Type*} [DecidableEq ι] (s : Finset ι) (lam c : ι → ℝ)
    (hv : v ≠ 0) (hlam : ∀ i ∈ s, 0 < lam i) (hinj : Set.InjOn lam s)
    (hvanish : ∀ z : ℝ, ∑ i ∈ s, c i * laplaceGaussConv v (lam i) z = 0) :
    ∀ i ∈ s, c i = 0 := by
  classical
  suffices ∀ n (s : Finset ι), s.card ≤ n → Set.InjOn lam s →
      (∀ i ∈ s, 0 < lam i) →
      (∀ z, ∑ i ∈ s, c i * laplaceGaussConv v (lam i) z = 0) →
      ∀ i ∈ s, c i = 0 by
    exact this s.card s le_rfl hinj hlam hvanish
  intro n
  induction n with
  | zero =>
      intro s hs _ _ _ i hi
      simp [card_eq_zero.mp (Nat.le_zero.mp hs)] at hi
  | succ n ih =>
      intro s hs hinj hlam hvanish i hi
      by_cases hle : s.card ≤ n
      · exact ih s hle hinj hlam hvanish i hi
      · have hcard : s.card = n + 1 := by omega
        have hsne : s.Nonempty := card_pos.mp (by omega)
        obtain ⟨i0, hi0, hmin⟩ := exists_min_image s lam hsne
        have hscaled : Tendsto (fun z : ℝ => exp (lam i0 * z) *
            ∑ j ∈ s, c j * laplaceGaussConv v (lam j) z) atTop
            (𝓝 (c i0 * ((lam i0 / 2) * exp ((v : ℝ) * lam i0 ^ 2 / 2)))) := by
          have hterms : Tendsto (fun z => ∑ j ∈ s,
              c j * (exp (lam i0 * z) * laplaceGaussConv v (lam j) z)) atTop
              (𝓝 (c i0 * ((lam i0 / 2) * exp ((v : ℝ) * lam i0 ^ 2 / 2)))) := by
            have hsplit : (fun z => ∑ j ∈ s,
                c j * (exp (lam i0 * z) * laplaceGaussConv v (lam j) z)) =
                fun z => c i0 * (exp (lam i0 * z) * laplaceGaussConv v (lam i0) z) +
                  ∑ j ∈ s.erase i0,
                    c j * (exp (lam i0 * z) * laplaceGaussConv v (lam j) z) := by
              funext z
              exact (add_sum_erase s (fun j => c j * (exp (lam i0 * z) *
                laplaceGaussConv v (lam j) z)) hi0).symm
            have hmain :=
              (tendsto_scaled_conv_at (v := v) hv (hlam i0 hi0)).const_mul (c i0)
            have hrest : Tendsto (fun z => ∑ j ∈ s.erase i0,
                c j * (exp (lam i0 * z) * laplaceGaussConv v (lam j) z)) atTop (𝓝 0) := by
              refine tendsto_sum_zero ?_
              intro j hj
              have hjmem : j ∈ s := mem_of_mem_erase hj
              have hlt : lam i0 < lam j := by
                refine lt_of_le_of_ne (hmin j hjmem) ?_
                intro heq
                exact (mem_erase.mp hj).1 (hinj hjmem hi0 heq.symm)
              simpa [mul_zero] using
                (tendsto_scaled_conv_below (v := v) hv (hlam j hjmem) hlt).const_mul (c j)
            simpa [add_zero] using (hmain.add hrest).congr fun z => (congrFun hsplit z).symm
          refine hterms.congr fun z => ?_
          rw [Finset.mul_sum]
          refine sum_congr rfl fun j _ => ?_
          ring
        have hzero : Tendsto (fun z : ℝ => exp (lam i0 * z) *
            ∑ j ∈ s, c j * laplaceGaussConv v (lam j) z) atTop (𝓝 0) := by
          refine tendsto_const_nhds.congr fun z => ?_
          rw [hvanish z, mul_zero]
        have hc0 : c i0 * ((lam i0 / 2) * exp ((v : ℝ) * lam i0 ^ 2 / 2)) = 0 :=
          tendsto_nhds_unique hscaled hzero
        have hfac : (lam i0 / 2) * exp ((v : ℝ) * lam i0 ^ 2 / 2) ≠ 0 :=
          mul_ne_zero (div_ne_zero (hlam i0 hi0).ne' two_ne_zero) (exp_ne_zero _)
        have hc0' : c i0 = 0 := (mul_eq_zero.mp hc0).resolve_right hfac
        have hvanish_erase : ∀ z, ∑ j ∈ s.erase i0, c j * laplaceGaussConv v (lam j) z = 0 := by
          intro z
          have hsum := hvanish z
          rw [← add_sum_erase s (fun j => c j * laplaceGaussConv v (lam j) z) hi0] at hsum
          rw [hc0', zero_mul, zero_add] at hsum
          exact hsum
        have hall := ih (s.erase i0)
          (by rw [card_erase_of_mem hi0, hcard]; omega)
          (hinj.mono (erase_subset i0 s))
          (fun j hj => hlam j (mem_of_mem_erase hj))
          hvanish_erase
        by_cases hii : i = i0
        · simp [hii, hc0']
        · exact hall i (mem_erase.mpr ⟨hii, hi⟩)

lemma finiteLaplaceGaussMixture_eq_on_superset {s u : Finset ℝ} (w : ℝ → ℝ)
    (hsu : s ⊆ u) (hw : ∀ lam, lam ∉ s → w lam = 0) (z : ℝ) :
    finiteLaplaceGaussMixture v u w z = finiteLaplaceGaussMixture v s w z := by
  classical
  unfold finiteLaplaceGaussMixture
  exact (sum_subset hsu (fun lam _ hnot => by simp [hw lam hnot])).symm

/-- On a fixed finite grid of positive rates, the Gaussian convolution determines the weights. -/
theorem finiteLaplaceGaussMixture_weight_unique (s : Finset ℝ) (w w' : ℝ → ℝ)
    (hv : v ≠ 0) (hpos : ∀ lam ∈ s, 0 < lam)
    (hEq : ∀ z, finiteLaplaceGaussMixture v s w z = finiteLaplaceGaussMixture v s w' z) :
    ∀ lam ∈ s, w lam = w' lam := by
  classical
  let c : ℝ → ℝ := fun lam => w lam - w' lam
  have hvanish : ∀ z, ∑ lam ∈ s, c lam * laplaceGaussConv v lam z = 0 := by
    intro z
    have hden := hEq z
    simp only [finiteLaplaceGaussMixture] at hden
    rw [← sub_eq_zero] at hden
    rw [← hden, ← sum_sub_distrib]
    refine sum_congr rfl fun lam _ => ?_
    simp only [c]
    ring
  have hlam : Set.InjOn (id : ℝ → ℝ) s := fun _ _ _ _ h => h
  have hc := gaussConvCoeff_eq_zero (v := v) s id c hv hpos hlam hvanish
  intro lam hlamS
  exact sub_eq_zero.mp (hc lam hlamS)

/-- Two finitely supported positive-rate mixers that induce the same Gaussian convolution agree. -/
theorem finiteLaplaceGauss_weight_unique_support (s t : Finset ℝ) (w z : ℝ → ℝ)
    (hv : v ≠ 0)
    (hw0 : ∀ lam, lam ∉ s → w lam = 0) (hz0 : ∀ lam, lam ∉ t → z lam = 0)
    (hpos : ∀ lam ∈ s ∪ t, 0 < lam)
    (hEq : ∀ y, finiteLaplaceGaussMixture v s w y = finiteLaplaceGaussMixture v t z y) :
    ∀ lam, w lam = z lam := by
  classical
  let u := s ∪ t
  have hsw : ∀ y, finiteLaplaceGaussMixture v u w y = finiteLaplaceGaussMixture v s w y :=
    fun y => finiteLaplaceGaussMixture_eq_on_superset w subset_union_left hw0 y
  have htz : ∀ y, finiteLaplaceGaussMixture v u z y = finiteLaplaceGaussMixture v t z y :=
    fun y => finiteLaplaceGaussMixture_eq_on_superset z subset_union_right hz0 y
  have hEqU : ∀ y, finiteLaplaceGaussMixture v u w y = finiteLaplaceGaussMixture v u z y := by
    intro y
    calc
      finiteLaplaceGaussMixture v u w y = finiteLaplaceGaussMixture v s w y := hsw y
      _ = finiteLaplaceGaussMixture v t z y := hEq y
      _ = finiteLaplaceGaussMixture v u z y := (htz y).symm
  have hon := finiteLaplaceGaussMixture_weight_unique (v := v) u w z hv hpos hEqU
  intro lam
  by_cases hlam : lam ∈ u
  · exact hon lam hlam
  · have hns : lam ∉ s := fun hs => hlam (mem_union_left t hs)
    have hnt : lam ∉ t := fun ht => hlam (mem_union_right s ht)
    simp [hw0 lam hns, hz0 lam hnt]

end LeanWikiLib.Probability.LaplaceGaussianConvolution
