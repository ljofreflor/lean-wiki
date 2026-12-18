/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureGibbsCont
import LeanWikiLib.Probability.LaplaceGaussianCF
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Normal–Laplace kernel calculus for authentic marginal MAP

Under the orthogonal Gaussian design `Z = β⁰ + ε/√n`, the hierarchical Laplace
prior of rate `λ` yields the marginal density

`K(v, λ, z) = ∫ (λ/2) e^{-λ|b|} φ_v(z - b) db = laplaceGaussConv v λ z`

with observational variance `v = 1/n`. This module records the kernel bounds used
by the authentic two-point marginal MAP argument: positivity, Gaussian and Laplace
envelopes, and multiplicative comparison of nearby rates.

These statements are design-agnostic convolution identities. They do not assume a
fixed-variance Laplace–Gaussian sampling experiment, nor do they prescribe the
learning rule for `(η, H)`.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

variable {v : ℝ≥0}

/-- Strict positivity of the convolved Laplace–Gaussian density. -/
theorem laplaceGaussConv_pos {lam z : ℝ} (hlam : 0 < lam) (hv : v ≠ 0) :
    0 < laplaceGaussConv v lam z := by
  have hbase := laplaceGaussConv_ge_exp (v := v) (lam := lam) (z := z) hlam
  have hleft : 0 < (lam / 2) * exp (-lam * (|z| + 1)) * gaussKernelMass v :=
    mul_pos (mul_pos (div_pos hlam two_pos) (exp_pos _)) (gaussKernelMass_pos hv)
  exact hleft.trans_le hbase

/-- Translation invariance of the Gaussian density integral. -/
lemma integral_gaussianPDFReal_sub_right (z : ℝ) :
    ∫ y, gaussianPDFReal 0 v (z - y) = ∫ y, gaussianPDFReal 0 v y := by
  have hmp : MeasurePreserving (fun y : ℝ => z - y) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_sub_left volume z
  have hembed : MeasurableEmbedding (fun y : ℝ => z - y) :=
    (Homeomorph.subLeft z).measurableEmbedding
  exact MeasurePreserving.integral_comp hmp hembed (gaussianPDFReal 0 v)

/-- Laplace envelope: convolution against a probability density cannot exceed `λ/2`. -/
theorem laplaceGaussConv_le_half {lam z : ℝ} (hlam : 0 ≤ lam) (hv : v ≠ 0) :
    laplaceGaussConv v lam z ≤ lam / 2 := by
  have hint := integrable_laplaceGaussIntegrand (v := v) hlam (z := z)
  have hpoint : ∀ y, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) ≤
      (lam / 2) * gaussianPDFReal 0 v (z - y) :=
    fun y => mul_le_mul_of_nonneg_right (laplaceRateKernel_le_half hlam)
      (gaussianPDFReal_nonneg _ _ _)
  have hpdfInt := (integrable_gaussShift (v := v) z).const_mul (lam / 2)
  have hle := integral_mono hint hpdfInt hpoint
  have hmass : ∫ y, gaussianPDFReal 0 v (z - y) = 1 :=
    (integral_gaussianPDFReal_sub_right (v := v) z).trans
      (integral_gaussianPDFReal_eq_one (0 : ℝ) hv)
  calc
    laplaceGaussConv v lam z
        ≤ ∫ y, (lam / 2) * gaussianPDFReal 0 v (z - y) := by
          simpa [laplaceGaussConv] using hle
    _ = (lam / 2) * ∫ y, gaussianPDFReal 0 v (z - y) := integral_const_mul _ _
    _ = (lam / 2) * 1 := by rw [hmass]
    _ = lam / 2 := mul_one _

/-- Pointwise multiplicative comparison of Laplace kernels under a rate factor. -/
lemma laplaceRateKernel_le_mul_of_le {lam lam' y : ℝ}
    (hlam : 0 < lam) (hle : lam ≤ lam') :
    laplaceRateKernel lam' y ≤ (lam' / lam) * laplaceRateKernel lam y := by
  unfold laplaceRateKernel
  have hexp : exp (-lam' * |y|) ≤ exp (-lam * |y|) := by
    rw [exp_le_exp]
    nlinarith [abs_nonneg y, hlam.le]
  have hcoe : lam' / 2 = (lam' / lam) * (lam / 2) := by
    field_simp [hlam.ne']
  have hnn : 0 ≤ lam' / lam := div_nonneg (le_trans hlam.le hle) hlam.le
  have hmul : (lam' / lam) * ((lam / 2) * exp (-lam' * |y|)) ≤
      (lam' / lam) * ((lam / 2) * exp (-lam * |y|)) :=
    mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hexp (div_nonneg hlam.le zero_le_two)) hnn
  calc
    (lam' / 2) * exp (-lam' * |y|)
        = (lam' / lam) * ((lam / 2) * exp (-lam' * |y|)) := by rw [hcoe, mul_assoc]
    _ ≤ (lam' / lam) * ((lam / 2) * exp (-lam * |y|)) := hmul
    _ = (lam' / lam) * ((lam / 2) * exp (-lam * |y|)) := rfl

/-- Multiplicative comparison when the larger rate is at most an exponential factor. -/
theorem laplaceRateKernel_le_exp_mul {lam lam' y δ : ℝ}
    (hlam : 0 < lam) (hle : lam ≤ lam') (hfac : lam' ≤ exp δ * lam) :
    laplaceRateKernel lam' y ≤ exp δ * laplaceRateKernel lam y := by
  have hmul := laplaceRateKernel_le_mul_of_le (y := y) hlam hle
  have hratio : lam' / lam ≤ exp δ := (div_le_iff₀ hlam).2 (by simpa [mul_comm] using hfac)
  have hnn : 0 ≤ laplaceRateKernel lam y := laplaceRateKernel_nonneg hlam.le
  calc
    laplaceRateKernel lam' y ≤ (lam' / lam) * laplaceRateKernel lam y := hmul
    _ ≤ exp δ * laplaceRateKernel lam y := mul_le_mul_of_nonneg_right hratio hnn

/-- Convolution inherits the multiplicative rate comparison. -/
theorem laplaceGaussConv_le_exp_mul {lam lam' z δ : ℝ}
    (hlam : 0 < lam) (hle : lam ≤ lam') (hfac : lam' ≤ exp δ * lam) :
    laplaceGaussConv v lam' z ≤ exp δ * laplaceGaussConv v lam z := by
  have hint' := integrable_laplaceGaussIntegrand (v := v) (le_trans hlam.le hle) (z := z)
  have hint := integrable_laplaceGaussIntegrand (v := v) hlam.le (z := z)
  have hpoint : ∀ y,
      laplaceRateKernel lam' y * gaussianPDFReal 0 v (z - y) ≤
        exp δ * (laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) := by
    intro y
    have hker := laplaceRateKernel_le_exp_mul (y := y) hlam hle hfac
    have hpdf : 0 ≤ gaussianPDFReal 0 v (z - y) := gaussianPDFReal_nonneg _ _ _
    calc
      laplaceRateKernel lam' y * gaussianPDFReal 0 v (z - y)
          ≤ (exp δ * laplaceRateKernel lam y) * gaussianPDFReal 0 v (z - y) :=
            mul_le_mul_of_nonneg_right hker hpdf
      _ = exp δ * (laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) := by ring
  have hleInt := integral_mono hint' (hint.const_mul (exp δ)) hpoint
  simpa [laplaceGaussConv, integral_const_mul] using hleInt

/-- Observational variance `1/n` as a nonnegative real, for `0 < n`. -/
noncomputable def invSampleSize (n : ℝ) (hn : 0 < n) : ℝ≥0 :=
  ⟨1 / n, div_nonneg zero_le_one hn.le⟩

lemma coe_invSampleSize (n : ℝ) (hn : 0 < n) : (invSampleSize n hn : ℝ) = 1 / n :=
  rfl

lemma invSampleSize_ne_zero (n : ℝ) (hn : 0 < n) : invSampleSize n hn ≠ 0 := by
  refine NNReal.coe_ne_zero.mp ?_
  change (1 / n : ℝ) ≠ 0
  exact div_ne_zero one_ne_zero hn.ne'

/-- Authentic design notation: observational variance `1/n`. -/
noncomputable def normalLaplaceKernel (n : ℝ) (hn : 0 < n) (lam z : ℝ) : ℝ :=
  laplaceGaussConv (invSampleSize n hn) lam z

theorem normalLaplaceKernel_pos {n lam z : ℝ} (hn : 0 < n) (hlam : 0 < lam) :
    0 < normalLaplaceKernel n hn lam z :=
  laplaceGaussConv_pos hlam (invSampleSize_ne_zero n hn)

theorem normalLaplaceKernel_le_half {n lam z : ℝ} (hn : 0 < n) (hlam : 0 ≤ lam) :
    normalLaplaceKernel n hn lam z ≤ lam / 2 :=
  laplaceGaussConv_le_half (v := invSampleSize n hn) hlam (invSampleSize_ne_zero n hn)

theorem normalLaplaceKernel_le_invSqrt {n lam z : ℝ} (hn : 0 < n) (hlam : 0 < lam) :
    normalLaplaceKernel n hn lam z ≤ (√(2 * π * (1 / n)))⁻¹ := by
  simpa [normalLaplaceKernel, coe_invSampleSize] using
    laplaceGaussConv_le_invSqrt (v := invSampleSize n hn) (lam := lam) (z := z) hlam

theorem normalLaplaceKernel_le_exp_mul {n lam lam' z δ : ℝ} (hn : 0 < n)
    (hlam : 0 < lam) (hle : lam ≤ lam') (hfac : lam' ≤ exp δ * lam) :
    normalLaplaceKernel n hn lam' z ≤ exp δ * normalLaplaceKernel n hn lam z :=
  laplaceGaussConv_le_exp_mul (v := invSampleSize n hn) hlam hle hfac

/-- Continuity in the observation for fixed rate. -/
theorem continuous_normalLaplaceKernel {n lam : ℝ} (hn : 0 < n) (hlam : 0 < lam) :
    Continuous (normalLaplaceKernel n hn lam) :=
  continuous_laplaceGaussConv (v := invSampleSize n hn) hlam

/-- Integrability of the odd first-moment integrand. -/
lemma integrable_mul_laplaceRateKernel {lam : ℝ} (hlam : 0 < lam) :
    Integrable fun y : ℝ => y * laplaceRateKernel lam y := by
  have hdom : Integrable fun y : ℝ => |y| * ((lam / 2) * exp (-lam * |y|)) := by
    simpa [mul_left_comm, mul_assoc] using
      (integrable_abs_mul_exp_neg_abs hlam).const_mul (lam / 2)
  refine hdom.mono' ?_ ?_
  · unfold laplaceRateKernel
    fun_prop
  · filter_upwards with y
    unfold laplaceRateKernel
    have hnn : 0 ≤ (lam / 2) * exp (-lam * |y|) := by positivity
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn]

/-- Mean zero for a centered Laplace rate density. -/
theorem integral_mul_laplaceRateKernel {lam : ℝ} (hlam : 0 < lam) :
    ∫ y, y * laplaceRateKernel lam y = 0 := by
  set f : ℝ → ℝ := fun y => y * laplaceRateKernel lam y
  have hint : Integrable f := integrable_mul_laplaceRateKernel hlam
  have hodd : f ∘ Neg.neg = -f := by
    funext y
    simp only [Function.comp_apply, Pi.neg_apply, f, laplaceRateKernel, abs_neg]
    ring
  have hmp : MeasurePreserving (Neg.neg : ℝ → ℝ) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_neg volume
  have hembed : MeasurableEmbedding (Neg.neg : ℝ → ℝ) :=
    (Homeomorph.neg ℝ).measurableEmbedding
  have hcomp := MeasurePreserving.integral_comp hmp hembed f
  -- `∫ f(-y) = ∫ f(y)`, and `f(-y) = -f(y)`, so `∫ f = -∫ f`.
  have hneg : ∫ y, f (-y) = -∫ y, f y := by
    simpa [hodd, integral_neg] using congrArg (fun g : ℝ → ℝ => ∫ y, g y) hodd
  have hsame : ∫ y, f (-y) = ∫ y, f y := by
    simpa using hcomp
  linarith

end LeanWikiLib.Probability.LaplaceGaussianConvolution
