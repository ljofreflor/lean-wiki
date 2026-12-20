/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.HellingerIntegral
import LeanWikiLib.Probability.NormalLaplaceIntegral
import LeanWikiLib.Probability.NormalLaplaceJensen

/-! # Cosine separation for normal–Laplace mixtures

The null is the centered Gaussian with variance 1/n. The alternative mixes the
rate L and H convolutions with weights η and 1−η. No ordering of the rates or
strict interior condition on the mixture weight is required.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.HellingerAffinity
open MeasureTheory ProbabilityTheory Real

variable {n L H η : ℝ}

theorem gaussian_null_density (hn : 0 < n) :
    PositiveDensity (gaussianPDFReal 0 (invSampleSize n hn)) :=
  ⟨continuous_gaussianPDFReal 0, fun x => gaussianPDFReal_pos _ _ x (invSampleSize_ne_zero n hn),
    integral_gaussianPDFReal_eq_one 0 (invSampleSize_ne_zero n hn)⟩

/-- Both mixture components share the same positive Jensen floor. -/
theorem twoRate_gaussian_floor (hn : 0 < n) (hL : 0 < L) (hH : 0 < H)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) (x : ℝ) :
    gaussianPDFReal 0 (invSampleSize n hn) x * exp (-(max (n / L ^ 2) (n / H ^ 2))) ≤
      η * normalLaplaceKernel n hn L x + (1 - η) * normalLaplaceKernel n hn H x := by
  let c := max (n / L ^ 2) (n / H ^ 2)
  let b := gaussianPDFReal 0 (invSampleSize n hn) x * exp (-c)
  have lower (r : ℝ) (hr : 0 < r) (hc : n / r ^ 2 ≤ c) :
      b ≤ normalLaplaceKernel n hn r x := by
    refine le_trans ?_ (normalLaplaceKernel_jensen_mul hn hr x)
    exact mul_le_mul_of_nonneg_left
      (Real.exp_le_exp.mpr (by rw [neg_div]; exact neg_le_neg hc))
      (gaussianPDFReal_nonneg _ _ _)
  calc
    _ = η * b + (1 - η) * b := by change b = _; ring
    _ ≤ _ := add_le_add
      (mul_le_mul_of_nonneg_left (lower L hL (le_max_left _ _)) hη.1)
      (mul_le_mul_of_nonneg_left (lower H hH (le_max_right _ _)) (sub_nonneg.mpr hη.2))

theorem twoRate_positive_density (hn : 0 < n) (hL : 0 < L) (hH : 0 < H)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    PositiveDensity (fun x => η * normalLaplaceKernel n hn L x +
      (1 - η) * normalLaplaceKernel n hn H x) := by
  refine ⟨(continuous_const.mul (continuous_normalLaplaceKernel hn hL)).add
    (continuous_const.mul (continuous_normalLaplaceKernel hn hH)), ?_, ?_⟩
  · intro x
    exact lt_of_lt_of_le (mul_pos ((gaussian_null_density hn).pos x) (exp_pos _))
      (twoRate_gaussian_floor hn hL hH hη x)
  · rw [integral_add ((integrable_normalLaplaceKernel hn hL).const_mul η)
      ((integrable_normalLaplaceKernel hn hH).const_mul (1 - η)),
      integral_const_mul, integral_const_mul, integral_normalLaplaceKernel_eq_one hn hL,
      integral_normalLaplaceKernel_eq_one hn hH]
    ring

/-- Absolute integrability of the forward KL integrand, including endpoint weights. -/
theorem integrable_twoRate_null_kl (hn : 0 < n) (hL : 0 < L) (hH : 0 < H)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    let p := gaussianPDFReal 0 (invSampleSize n hn)
    let q := fun x => η * normalLaplaceKernel n hn L x + (1 - η) * normalLaplaceKernel n hn H x
    Integrable (fun x => p x * log (p x / q x)) :=
  integrable_densityKL_of_lower (gaussian_null_density hn) (twoRate_positive_density hn hL hH hη)
    (twoRate_gaussian_floor hn hL hH hη)

/-- Lemma 10. The cosine gap gives a linear and an exponential affinity bound
and a lower bound on KL(null ‖ mixture), with no extra integrability hypothesis. -/
theorem twoRate_hellinger_kl (hn : 0 < n) (hL : 0 < L) (hH : 0 < H)
    (hη : η ∈ Set.Icc (0 : ℝ) 1) :
    let p := gaussianPDFReal 0 (invSampleSize n hn)
    let q := fun x => η * normalLaplaceKernel n hn L x + (1 - η) * normalLaplaceKernel n hn H x
    let Δ := exp (-1 / 2) * (η * (n / (L ^ 2 + n)) + (1 - η) * (n / (H ^ 2 + n)))
    Δ ^ 2 ≤ 8 * (1 - affinity p q) ∧
      affinity p q ≤ 1 - Δ ^ 2 / 8 ∧
      affinity p q ≤ exp (-(Δ ^ 2) / 8) ∧
      Δ ^ 2 / 4 ≤ densityKL p q := by
  exact bounded_test_bounds (gaussian_null_density hn) (twoRate_positive_density hn hL hH hη)
    (ψ := fun x => Real.cos (√n * x)) (by fun_prop) (fun x => Real.abs_cos_le_one _)
    (twoRate_gaussian_floor hn hL hH hη) (twoRateKernel_cos_gap hn hL hH η)

end LeanWikiLib.Probability.LaplaceGaussianConvolution
