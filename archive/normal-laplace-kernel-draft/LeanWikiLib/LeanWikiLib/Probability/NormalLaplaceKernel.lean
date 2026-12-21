/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussianCF
import LeanWikiLib.Probability.LaplaceGaussianConvolution
import LeanWikiLib.Probability.LaplaceGaussMixtureGibbs
import LeanWikiLib.Probability.LaplaceGaussMixtureGibbsCont
import Mathlib.Tactic

/-!
# Authentic observational normal–Laplace kernel

Under the orthogonal Gaussian design of the authentic hierarchical oracle
theorem, each coordinate has observational density `N(β, 1/n)`. The marginal
density of a Laplace coefficient of rate `λ` is

```
K_n(z, λ) := laplaceGaussConv (1/n) λ z
          = ∫ (λ/2) e^{-λ|b|} φ_{1/n}(z - b) db.
```

This is the **marginal learning model**, not the law of the true deterministic
coefficient experiment `Z_j = β⁰_j + ε_j/√n`.

Dependency discharged: P0-A (kernel calculus core) — positivity, Gaussian and
Laplace envelopes, continuity in `z`, multiplicative rate comparison, Gaussian
likelihood-ratio identity, and the likelihood-ratio integral representation.
-/

namespace LeanWikiLib.Probability.NormalLaplaceKernel

open LeanWikiLib.Probability.LaplaceGaussianConvolution
open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Probability.LaplaceGaussianCF
open Real MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

noncomputable section

/-- Observational variance `1/n` as an `ℝ≥0`. -/
def obsVar (n : ℝ) (hn : 0 < n) : ℝ≥0 :=
  ⟨n⁻¹, inv_nonneg.mpr hn.le⟩

lemma obsVar_ne_zero {n : ℝ} (hn : 0 < n) : obsVar n hn ≠ 0 := by
  intro h
  have : (n⁻¹ : ℝ) = 0 := congrArg (fun x : ℝ≥0 => (x : ℝ)) h
  exact (inv_ne_zero hn.ne') this

lemma obsVar_coe {n : ℝ} (hn : 0 < n) : (obsVar n hn : ℝ) = n⁻¹ := rfl

/-- Authentic normal–Laplace kernel at observational scale `1/n`. -/
def normalLaplaceKernel (n : ℝ) (hn : 0 < n) (lam z : ℝ) : ℝ :=
  laplaceGaussConv (obsVar n hn) lam z

/-- Two-point mixture density used by `J_n`. -/
def twoPointMarginal (n : ℝ) (hn : 0 < n) (L H η z : ℝ) : ℝ :=
  η * normalLaplaceKernel n hn L z + (1 - η) * normalLaplaceKernel n hn H z

lemma phiN_eq {n : ℝ} (hn : 0 < n) (z : ℝ) :
    gaussianPDFReal 0 (obsVar n hn) z =
      Real.sqrt (n / (2 * Real.pi)) * Real.exp (-n * z ^ 2 / 2) := by
  simp only [gaussianPDFReal, obsVar_coe hn, sub_zero]
  have hsqrt :
      (Real.sqrt (2 * Real.pi * n⁻¹))⁻¹ = Real.sqrt (n / (2 * Real.pi)) := by
    rw [← Real.sqrt_inv]
    congr 1
    field_simp [hn.ne']
  have hexp : -(z ^ 2) / (2 * n⁻¹) = -n * z ^ 2 / 2 := by
    field_simp [hn.ne']
  rw [hsqrt, hexp]

lemma phiN_pos {n : ℝ} (hn : 0 < n) (z : ℝ) :
    0 < gaussianPDFReal 0 (obsVar n hn) z :=
  gaussianPDFReal_pos 0 (obsVar n hn) z (obsVar_ne_zero hn)

/-- Positivity of the authentic kernel. -/
theorem normalLaplaceKernel_pos {n : ℝ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    0 < normalLaplaceKernel n hn lam z := by
  have hge := laplaceGaussConv_ge_exp (v := obsVar n hn) (lam := lam) (z := z) hlam
  have hmass := gaussKernelMass_pos (obsVar_ne_zero hn)
  have hcoef : 0 < (lam / 2) * Real.exp (-lam * (|z| + 1)) := by positivity
  exact lt_of_lt_of_le (mul_pos hcoef hmass) hge

/-- Gaussian peak envelope. -/
theorem normalLaplaceKernel_le_gaussian_peak {n : ℝ} (hn : 0 < n) {lam : ℝ}
    (hlam : 0 < lam) (z : ℝ) :
    normalLaplaceKernel n hn lam z ≤ (Real.sqrt (2 * Real.pi * (obsVar n hn : ℝ)))⁻¹ :=
  laplaceGaussConv_le_invSqrt (v := obsVar n hn) hlam

/-- Equivalent form of the Gaussian peak. -/
theorem normalLaplaceKernel_le_sqrt_n {n : ℝ} (hn : 0 < n) {lam : ℝ}
    (hlam : 0 < lam) (z : ℝ) :
    normalLaplaceKernel n hn lam z ≤ Real.sqrt (n / (2 * Real.pi)) := by
  have h := normalLaplaceKernel_le_gaussian_peak hn hlam z
  have heq : (Real.sqrt (2 * Real.pi * (obsVar n hn : ℝ)))⁻¹ =
      Real.sqrt (n / (2 * Real.pi)) := by
    rw [obsVar_coe hn, ← Real.sqrt_inv]
    congr 1
    field_simp [hn.ne']
  rwa [heq] at h

/-- Laplace peak envelope. -/
theorem normalLaplaceKernel_le_laplace_peak {n : ℝ} (hn : 0 < n) {lam : ℝ}
    (hlam : 0 < lam) (z : ℝ) :
    normalLaplaceKernel n hn lam z ≤ lam / 2 := by
  unfold normalLaplaceKernel laplaceGaussConv
  have hint := integrable_laplaceGaussIntegrand (v := obsVar n hn) hlam.le (z := z)
  have hdom : Integrable fun y =>
      (lam / 2) * gaussianPDFReal 0 (obsVar n hn) (z - y) :=
    (integrable_gaussShift (v := obsVar n hn) z).const_mul (lam / 2)
  have hpoint : ∀ y,
      laplaceRateKernel lam y * gaussianPDFReal 0 (obsVar n hn) (z - y) ≤
        (lam / 2) * gaussianPDFReal 0 (obsVar n hn) (z - y) := fun y =>
    mul_le_mul_of_nonneg_right (laplaceRateKernel_le_half hlam.le)
      (gaussianPDFReal_nonneg _ _ _)
  have hle := integral_mono hint hdom hpoint
  have h1 : ∫ y, gaussianPDFReal 0 (obsVar n hn) (z - y) = 1 := by
    have h := integral_gaussianPDFReal_eq_one (μ := 0) (hv := obsVar_ne_zero hn)
    have hmp := Measure.measurePreserving_sub_left (volume : Measure ℝ) z
    have hembed : MeasurableEmbedding (fun t : ℝ => z - t) :=
      (Homeomorph.subLeft z).measurableEmbedding
    exact (hmp.integral_comp hembed (integrable_gaussianPDFReal 0 (obsVar n hn))).trans h
  have hnorm : ∫ y, (lam / 2) * gaussianPDFReal 0 (obsVar n hn) (z - y) = lam / 2 := by
    rw [integral_const_mul, h1, mul_one]
  exact hle.trans_eq hnorm

/-- Continuity in the observation coordinate. -/
theorem continuous_normalLaplaceKernel {n : ℝ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) :
    Continuous (normalLaplaceKernel n hn lam) :=
  continuous_laplaceGaussConv (v := obsVar n hn) hlam

/-- Multiplicative comparison of kernels in the rate. -/
theorem normalLaplaceKernel_mul_le {n : ℝ} (hn : 0 < n) {lam lam' δ : ℝ}
    (hlam : 0 < lam) (_hδ : 0 ≤ δ) (hle : lam ≤ lam') (hup : lam' ≤ Real.exp δ * lam)
    (z : ℝ) :
    normalLaplaceKernel n hn lam' z ≤ Real.exp δ * normalLaplaceKernel n hn lam z := by
  have hlam' : 0 < lam' := lt_of_lt_of_le hlam hle
  unfold normalLaplaceKernel laplaceGaussConv
  have hden : ∀ y, laplaceRateKernel lam' y ≤ Real.exp δ * laplaceRateKernel lam y := by
    intro y
    simp only [laplaceRateKernel]
    have hexp : Real.exp (-lam' * |y|) ≤ Real.exp (-lam * |y|) := by
      apply Real.exp_le_exp.mpr
      have : lam * |y| ≤ lam' * |y| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)
      linarith
    have hcoef : lam' / 2 ≤ Real.exp δ * (lam / 2) := by
      nlinarith [hup, Real.exp_nonneg δ]
    nlinarith [hexp, Real.exp_nonneg (-lam * |y|)]
  have hpt : ∀ y,
      laplaceRateKernel lam' y * gaussianPDFReal 0 (obsVar n hn) (z - y) ≤
        Real.exp δ *
          (laplaceRateKernel lam y * gaussianPDFReal 0 (obsVar n hn) (z - y)) := fun y => by
    have hpdf := gaussianPDFReal_nonneg 0 (obsVar n hn) (z - y)
    have := hden y
    nlinarith
  have hint' := integrable_laplaceGaussIntegrand (v := obsVar n hn) hlam'.le (z := z)
  have hint := integrable_laplaceGaussIntegrand (v := obsVar n hn) hlam.le (z := z)
  have hmul : Integrable fun y =>
      Real.exp δ * (laplaceRateKernel lam y * gaussianPDFReal 0 (obsVar n hn) (z - y)) :=
    hint.const_mul _
  have hineq := integral_mono hint' hmul (fun y => hpt y)
  refine hineq.trans_eq ?_
  simpa using (integral_const_mul (Real.exp δ)
    (f := fun y => laplaceRateKernel lam y * gaussianPDFReal 0 (obsVar n hn) (z - y)))

/-- Pointwise Gaussian likelihood ratio identity for variance `1/n`. -/
theorem gaussian_likelihood_ratio {n : ℝ} (hn : 0 < n) (z b : ℝ) :
    gaussianPDFReal 0 (obsVar n hn) (z - b) / gaussianPDFReal 0 (obsVar n hn) z =
      Real.exp (n * z * b - n * b ^ 2 / 2) := by
  have hformz := phiN_eq hn z
  have hformzb := phiN_eq hn (z - b)
  have hsqrtpos : 0 < Real.sqrt (n / (2 * Real.pi)) :=
    Real.sqrt_pos.mpr (div_pos hn Real.two_pi_pos)
  rw [hformz, hformzb]
  have hpre :
      (Real.sqrt (n / (2 * Real.pi)) * Real.exp (-n * (z - b) ^ 2 / 2)) /
          (Real.sqrt (n / (2 * Real.pi)) * Real.exp (-n * z ^ 2 / 2)) =
        Real.exp (-n * (z - b) ^ 2 / 2) / Real.exp (-n * z ^ 2 / 2) := by
    field_simp [hsqrtpos.ne']
  rw [hpre, ← Real.exp_sub]
  congr 1
  ring

/-- Mixture multiplicative comparison in the weight. -/
theorem twoPointMarginal_mul_le {n : ℝ} (hn : 0 < n) {L H η η' δ : ℝ}
    (hL : 0 < L) (hH : L ≤ H) (hη' : 0 < η') (hη1 : η' ≤ η) (hηu : η ≤ Real.exp δ * η')
    (hηle : η ≤ 1) (hδ : 0 ≤ δ) (z : ℝ) :
    twoPointMarginal n hn L H η z ≤ Real.exp δ * twoPointMarginal n hn L H η' z := by
  unfold twoPointMarginal
  have hHpos : 0 < H := lt_of_lt_of_le hL hH
  have hkerL := (normalLaplaceKernel_pos hn hL z).le
  have hkerH := (normalLaplaceKernel_pos hn hHpos z).le
  have hexp1 : (1 : ℝ) ≤ Real.exp δ := Real.one_le_exp hδ
  have h1mη : 0 ≤ 1 - η := sub_nonneg.mpr hηle
  have h1mη' : 0 ≤ 1 - η' := le_trans h1mη (by linarith [hη1])
  have h1 : η * normalLaplaceKernel n hn L z ≤
      Real.exp δ * η' * normalLaplaceKernel n hn L z := by
    nlinarith [hηu]
  have h2 : (1 - η) * normalLaplaceKernel n hn H z ≤
      (1 - η') * normalLaplaceKernel n hn H z :=
    mul_le_mul_of_nonneg_right (by linarith [hη1]) hkerH
  have h3 : (1 - η') * normalLaplaceKernel n hn H z ≤
      Real.exp δ * ((1 - η') * normalLaplaceKernel n hn H z) :=
    le_mul_of_one_le_left (mul_nonneg h1mη' hkerH) hexp1
  calc
    η * normalLaplaceKernel n hn L z + (1 - η) * normalLaplaceKernel n hn H z
        ≤ Real.exp δ * η' * normalLaplaceKernel n hn L z +
            (1 - η') * normalLaplaceKernel n hn H z := by linarith [h1, h2]
    _ ≤ Real.exp δ * η' * normalLaplaceKernel n hn L z +
          Real.exp δ * ((1 - η') * normalLaplaceKernel n hn H z) := by linarith [h3]
    _ = Real.exp δ *
          (η' * normalLaplaceKernel n hn L z + (1 - η') * normalLaplaceKernel n hn H z) := by
          ring

/-- Likelihood-ratio representation of the kernel. -/
theorem normalLaplaceKernel_div_phi {n : ℝ} (hn : 0 < n) {lam : ℝ} (hlam : 0 < lam) (z : ℝ) :
    normalLaplaceKernel n hn lam z / gaussianPDFReal 0 (obsVar n hn) z =
      ∫ b, Real.exp (n * z * b - n * b ^ 2 / 2) * laplaceRateKernel lam b := by
  have hphi := (phiN_pos hn z).ne'
  unfold normalLaplaceKernel laplaceGaussConv
  have hdiv :
      (∫ b, laplaceRateKernel lam b * gaussianPDFReal 0 (obsVar n hn) (z - b)) /
          gaussianPDFReal 0 (obsVar n hn) z =
        ∫ b, (laplaceRateKernel lam b * gaussianPDFReal 0 (obsVar n hn) (z - b)) *
          (gaussianPDFReal 0 (obsVar n hn) z)⁻¹ := by
    rw [div_eq_mul_inv, integral_mul_const]
  rw [hdiv]
  refine integral_congr_ae (ae_of_all _ fun b => ?_)
  have hlr := gaussian_likelihood_ratio hn z b
  calc
    (laplaceRateKernel lam b * gaussianPDFReal 0 (obsVar n hn) (z - b)) *
          (gaussianPDFReal 0 (obsVar n hn) z)⁻¹
        = laplaceRateKernel lam b *
            (gaussianPDFReal 0 (obsVar n hn) (z - b) /
              gaussianPDFReal 0 (obsVar n hn) z) := by
          field_simp [hphi]
    _ = laplaceRateKernel lam b * Real.exp (n * z * b - n * b ^ 2 / 2) := by
          rw [hlr]
    _ = Real.exp (n * z * b - n * b ^ 2 / 2) * laplaceRateKernel lam b := by
          ring

end

end LeanWikiLib.Probability.NormalLaplaceKernel
