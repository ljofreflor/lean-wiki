import LeanWikiLib.Probability.NormalLaplaceKernel
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-! # Jensen lower bound for the normal–Laplace convolution
Use the supporting tangent at the exact Laplace mean of the log density ratio.
The upper integrand is the original integrable convolution.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real MeasureTheory ProbabilityTheory Set

theorem integral_sq_mul_laplaceRateKernel {lam : ℝ} (hl : 0 < lam) :
    (∫ y : ℝ, y ^ 2 * laplaceRateKernel lam y) = 2 / lam ^ 2 := by
  have hg : Gamma 3 = 2 := by
    convert Gamma_nat_eq_factorial 2 using 1 <;> norm_num [Nat.factorial]
  have hi : (∫ t : ℝ in Ioi 0, t ^ 2 * exp (-(lam * t))) = (1 / lam) ^ 3 * 2 := by
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 3) (by norm_num) hl
    simp_rw [hg, show (3 : ℝ) - 1 = ↑(2 : ℕ) by norm_num, Real.rpow_natCast,
      show (3 : ℝ) = ↑(3 : ℕ) by norm_num, Real.rpow_natCast] at h
    exact h
  calc
    _ = ∫ y : ℝ, (lam / 2) * (|y| ^ 2 * exp (-(lam * |y|))) := by
      apply integral_congr_ae
      filter_upwards with y
      rw [sq_abs, laplaceRateKernel, neg_mul]
      ring
    _ = _ := by
      rw [integral_const_mul, integral_comp_abs (f := fun t => t ^ 2 * exp (-(lam * t))), hi]
      field_simp

lemma integrable_sq_mul_laplaceRateKernel {lam : ℝ} (hl : 0 < lam) :
    Integrable (fun y : ℝ => y ^ 2 * laplaceRateKernel lam y) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_sq_mul_laplaceRateKernel hl]
  positivity

lemma gaussianPDFReal_shift_invSampleSize {n : ℝ} (hn : 0 < n) (z y : ℝ) :
    gaussianPDFReal 0 (invSampleSize n hn) (z - y) =
      gaussianPDFReal 0 (invSampleSize n hn) z * exp (n*z*y - n/2*y^2) := by
  rw [gaussianPDFReal, gaussianPDFReal, coe_invSampleSize, sub_zero, sub_zero,
    mul_assoc _ (exp _) (exp _), ← Real.exp_add]
  congr 2
  field_simp
  ring

theorem normalLaplaceKernel_jensen_mul {n lam : ℝ} (hn : 0 < n) (hl : 0 < lam) (z : ℝ) :
    gaussianPDFReal 0 (invSampleSize n hn) z * exp (-n / lam ^ 2) ≤
      normalLaplaceKernel n hn lam z := by
  let v := invSampleSize n hn
  let m := -n / lam ^ 2
  let c := gaussianPDFReal 0 v z * exp m
  let g := fun y : ℝ => n*z*(y * laplaceRateKernel lam y) -
    n/2*(y^2 * laplaceRateKernel lam y) + (1-m)*laplaceRateKernel lam y
  have h₁ := (integrable_mul_laplaceRateKernel hl).const_mul (n*z)
  have h₂ := (integrable_sq_mul_laplaceRateKernel hl).const_mul (n/2)
  have h₃ := (integrable_laplaceRateKernel hl).const_mul (1-m)
  have hg : Integrable g := (h₁.sub h₂).add h₃
  have he : (∫ y, g y) = 1 := by
    refine (integral_add (h₁.sub h₂) h₃).trans ?_
    simp only [Pi.sub_apply]
    rw [integral_sub h₁ h₂, integral_const_mul,
      integral_const_mul, integral_const_mul, integral_mul_laplaceRateKernel hl,
      integral_sq_mul_laplaceRateKernel hl, integral_laplaceRateKernel_eq_one hl]
    unfold m
    ring
  calc
    _ = ∫ y, c * g y := by rw [integral_const_mul, he, mul_one]
    _ ≤ _ := by
      refine integral_mono (hg.const_mul c)
        (integrable_laplaceGaussIntegrand (v := v) (z := z) hl.le) ?_
      intro y
      let q := n*z*y - n/2*y^2
      have ht : exp m * (q - m + 1) ≤ exp q := by
        have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (q-m)) (exp_pos m).le
        rwa [← Real.exp_add, show m + (q-m) = q by ring] at h
      have h := mul_le_mul_of_nonneg_left ht (mul_nonneg
        (laplaceRateKernel_nonneg (y := y) hl.le) (gaussianPDFReal_nonneg 0 v z))
      change c * g y ≤ laplaceRateKernel lam y * gaussianPDFReal 0 (invSampleSize n hn) (z-y)
      rw [gaussianPDFReal_shift_invSampleSize hn]
      unfold c g v
      unfold q v at h
      linarith only [h]

theorem normalLaplaceKernel_jensen {n lam : ℝ} (hn : 0 < n) (hl : 0 < lam) (z : ℝ) :
    exp (-n / lam ^ 2) ≤ normalLaplaceKernel n hn lam z /
      gaussianPDFReal 0 (invSampleSize n hn) z := by
  rw [le_div_iff₀ (gaussianPDFReal_pos _ _ _ (invSampleSize_ne_zero n hn)), mul_comm]
  exact normalLaplaceKernel_jensen_mul hn hl z

/-- Log-density lower bound for a comparison mixture, uniform in the observation. -/
theorem normalLaplaceKernel_witness_log {n L : ℝ} (hn : 0 < n) (hn₂ : 2 ≤ n)
    (hL : 0 < L) (z : ℝ) :
    log (gaussianPDFReal 0 (invSampleSize n hn) z) - 3 / n ≤
      log ((1 / n) * normalLaplaceKernel n hn L z +
        (1 - 1 / n) * normalLaplaceKernel n hn n z) := by
  let a := 1 - 1 / n
  let φ := gaussianPDFReal 0 (invSampleSize n hn) z
  have hp : 0 < φ := gaussianPDFReal_pos _ _ _ (invSampleSize_ne_zero n hn)
  have hx : 1 / n ≤ 1 / (2 : ℝ) := one_div_le_one_div_of_le (by norm_num) hn₂
  have ha : 0 < a := by unfold a; linarith
  have hb : -(2 / n) ≤ log a := by
    apply le_trans _ (Real.one_sub_inv_le_log_of_pos ha)
    rw [le_sub_comm, inv_eq_one_div, div_le_iff₀ ha]
    unfold a
    field_simp
    nlinarith
  calc
    _ ≤ log (a * (φ * exp (-n / n^2))) := by
      rw [Real.log_mul ha.ne' (by positivity), Real.log_mul hp.ne' (exp_pos _).ne',
        Real.log_exp, show -n / n^2 = -(1 / n) by field_simp]
      change log φ - 3 / n ≤ _
      rw [show (3 : ℝ) / n = 2 / n + 1 / n by ring]
      linarith
    _ ≤ _ := by
      apply Real.log_le_log (by positivity)
      exact le_add_of_nonneg_of_le
        (mul_nonneg (by positivity) (normalLaplaceKernel_pos hn hL).le)
        (mul_le_mul_of_nonneg_left (normalLaplaceKernel_jensen_mul hn hn z) ha.le)

end LeanWikiLib.Probability.LaplaceGaussianConvolution
