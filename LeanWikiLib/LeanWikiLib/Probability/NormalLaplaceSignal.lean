/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.NormalLaplaceKernel
import LeanWikiLib.Probability.LaplaceMixturePopulationGibbs
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-! # The normal–Laplace kernel at a signal, for large rates

This module formalizes Lemma 8 of glm-oracle `research/authentic-marginal-map-proof.md`
(issue #5).

* `integral_laplaceRateKernel_tail`: a rate-`λ` Laplace law puts mass `e^{-λt}` on
  `(t, ∞) ∪ (-∞, -t]`, for `t ≥ 0`.
* `laplaceGaussConv_le_signal`: if `|z| ≥ b/2` with `b ≥ 0`, then
  `K_v(z, λ) ≤ (2πv)^{-1/2} (e^{-b²/(32v)} + e^{-λb/4})`.
* `normalLaplaceKernel_le_signal`: the same with `v = 1/n`, i.e.
  `Kₙ(z, λ) ≤ (2π/n)^{-1/2} (e^{-nb²/32} + e^{-λb/4})`.
* `normalLaplaceKernel_signal_eventually`: for every `M : ℕ` and `b > 0`, for all large `n`,
  `Kₙ(z, H) ≤ n^{-M}` whenever `H ≥ √n` and `|z| ≥ b/2`.
-/

noncomputable section
namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real Set MeasureTheory ProbabilityTheory Filter
open scoped Topology NNReal

theorem integral_laplaceRateKernel_Ioi {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ y in Ioi t, laplaceRateKernel lam y = exp (-lam * t) / 2 := by
  have hEq : ∫ y in Ioi t, laplaceRateKernel lam y = ∫ y in Ioi t, (lam / 2) * exp (-lam * y) :=
    setIntegral_congr_fun measurableSet_Ioi fun y hy => by
      unfold laplaceRateKernel
      rw [abs_of_pos (ht.trans_lt hy)]
  rw [hEq, integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hlam) t, neg_div_neg_eq]
  field_simp [hlam.ne']

theorem integral_laplaceRateKernel_Iic_neg {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ y in Iic (-t), laplaceRateKernel lam y = exp (-lam * t) / 2 := by
  rw [← integral_comp_neg_Ioi]
  simpa only [laplaceRateKernel, abs_neg] using integral_laplaceRateKernel_Ioi hlam ht

/-- Two-sided tail mass of the Laplace law. -/
theorem integral_laplaceRateKernel_tail {lam t : ℝ} (hlam : 0 < lam) (ht : 0 ≤ t) :
    ∫ y in Ioi t ∪ Iic (-t), laplaceRateKernel lam y = exp (-lam * t) := by
  have hdisj : Disjoint (Ioi t) (Iic (-t)) := Set.disjoint_left.mpr fun y h₁ h₂ => by
    simp only [mem_Ioi, mem_Iic] at h₁ h₂
    linarith
  have hint := integrable_laplaceRateKernel hlam
  rw [setIntegral_union hdisj measurableSet_Iic hint.integrableOn hint.integrableOn,
    integral_laplaceRateKernel_Ioi hlam ht, integral_laplaceRateKernel_Iic_neg hlam ht]
  ring

/-- Gaussian density away from the origin. -/
theorem gaussianPDFReal_le_of_le_abs {v : ℝ≥0} (hv : v ≠ 0) {b x : ℝ} (hb : 0 ≤ b)
    (hx : b / 4 ≤ |x|) :
    gaussianPDFReal 0 v x ≤ (√(2 * π * (v : ℝ)))⁻¹ * exp (-b ^ 2 / (32 * (v : ℝ))) := by
  have hv' : 0 < (v : ℝ) := NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hv)
  have hx2 : b ^ 2 / 16 ≤ x ^ 2 := by
    have h := mul_le_mul hx hx (by positivity) (abs_nonneg x)
    have h' := abs_mul_abs_self x
    nlinarith
  unfold gaussianPDFReal
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  rw [sub_zero, div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hx2 hv'.le]

/-- Lemma 8: the normal–Laplace kernel at an observation of magnitude at least `b/2`. -/
theorem laplaceGaussConv_le_signal {v : ℝ≥0} (hv : v ≠ 0) {lam z b : ℝ} (hlam : 0 < lam)
    (hb : 0 ≤ b) (hz : b / 2 ≤ |z|) :
    laplaceGaussConv v lam z ≤
      (√(2 * π * (v : ℝ)))⁻¹ * (exp (-b ^ 2 / (32 * (v : ℝ))) + exp (-lam * (b / 4))) := by
  have hAm : MeasurableSet (Ioi (b / 4) ∪ Iic (-(b / 4))) :=
    measurableSet_Ioi.union measurableSet_Iic
  have hc0 : 0 ≤ (√(2 * π * (v : ℝ)))⁻¹ := by positivity
  have he0 : 0 ≤ exp (-b ^ 2 / (32 * (v : ℝ))) := (exp_pos _).le
  have hint := integrable_laplaceRateKernel hlam
  have hdom : Integrable fun y =>
      (√(2 * π * (v : ℝ)))⁻¹ * exp (-b ^ 2 / (32 * (v : ℝ))) * laplaceRateKernel lam y +
        (√(2 * π * (v : ℝ)))⁻¹ *
          (Ioi (b / 4) ∪ Iic (-(b / 4))).indicator (laplaceRateKernel lam) y :=
    (hint.const_mul _).add ((hint.indicator hAm).const_mul _)
  have hpoint : ∀ y, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) ≤
      (√(2 * π * (v : ℝ)))⁻¹ * exp (-b ^ 2 / (32 * (v : ℝ))) * laplaceRateKernel lam y +
        (√(2 * π * (v : ℝ)))⁻¹ *
          (Ioi (b / 4) ∪ Iic (-(b / 4))).indicator (laplaceRateKernel lam) y := by
    intro y
    have hℓ := laplaceRateKernel_nonneg (y := y) hlam.le
    by_cases hy : y ∈ Ioi (b / 4) ∪ Iic (-(b / 4))
    · rw [Set.indicator_of_mem hy]
      have h₁ := mul_le_mul_of_nonneg_left (gaussianPDFReal_le_invSqrt (v := v) (z - y)) hℓ
      have h₂ := mul_nonneg (mul_nonneg hc0 he0) hℓ
      nlinarith
    · rw [Set.indicator_of_notMem hy, mul_zero, add_zero]
      have hy' : |y| ≤ b / 4 := by
        simp only [mem_union, mem_Ioi, mem_Iic, not_or, not_lt, not_le] at hy
        exact abs_le.mpr ⟨by linarith [hy.2], hy.1⟩
      have hzy : b / 4 ≤ |z - y| := by
        have := abs_sub_abs_le_abs_sub z y
        linarith
      have h₁ := mul_le_mul_of_nonneg_left (gaussianPDFReal_le_of_le_abs hv hb hzy) hℓ
      nlinarith
  have hle := integral_mono (integrable_laplaceGaussIntegrand (v := v) hlam.le (z := z)) hdom
    hpoint
  rw [integral_add (hint.const_mul _) ((hint.indicator hAm).const_mul _), integral_const_mul,
    integral_const_mul, integral_laplaceRateKernel_eq_one hlam, integral_indicator hAm,
    integral_laplaceRateKernel_tail hlam (by linarith)] at hle
  unfold laplaceGaussConv
  nlinarith

/-- Lemma 8 for the observational variance `1/n`. -/
theorem normalLaplaceKernel_le_signal {n lam z b : ℝ} (hn : 0 < n) (hlam : 0 < lam)
    (hb : 0 ≤ b) (hz : b / 2 ≤ |z|) :
    normalLaplaceKernel n hn lam z ≤
      (√(2 * π * (1 / n)))⁻¹ * (exp (-(n * b ^ 2 / 32)) + exp (-lam * (b / 4))) := by
  have h := laplaceGaussConv_le_signal (invSampleSize_ne_zero n hn) hlam hb hz
  rw [coe_invSampleSize] at h
  have hexp : -b ^ 2 / (32 * (1 / n)) = -(n * b ^ 2 / 32) := by
    rw [mul_one_div, div_div_eq_mul_div]
    ring
  rw [hexp] at h
  exact h

/-- Lemma 8, asymptotic form: for every `M`, eventually `Kₙ(z, H) ≤ n^{-M}` uniformly over
`H ≥ √n` and `|z| ≥ b/2`. -/
theorem normalLaplaceKernel_signal_eventually (M : ℕ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℕ in atTop, ∀ (hn : 0 < (n : ℝ)) (H z : ℝ), √(n : ℝ) ≤ H → b / 2 ≤ |z| →
      normalLaplaceKernel n hn H z ≤ ((n : ℝ) ^ M)⁻¹ := by
  have hc0 : 0 < b / 4 := by positivity
  have hlim : Tendsto (fun x : ℝ => (b / 4 * x) ^ (2 * M + 1) * exp (-(b / 4 * x))) atTop
      (𝓝 0) :=
    (tendsto_pow_mul_exp_neg_atTop_nhds_zero (2 * M + 1)).comp
      (tendsto_id.const_mul_atTop hc0)
  have hev : ∀ᶠ x : ℝ in atTop,
      (b / 4 * x) ^ (2 * M + 1) * exp (-(b / 4 * x)) < (b / 4) ^ (2 * M + 1) / 2 ∧
        8 / b ≤ x ∧ 0 < x :=
    (hlim.eventually (gt_mem_nhds (by positivity))).and
      ((eventually_ge_atTop _).and (eventually_gt_atTop 0))
  have hsq : Tendsto (fun n : ℕ => √(n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hsq.eventually hev] with n hnx hn H z hH hz
  obtain ⟨h₁, h₂, h₃⟩ := hnx
  have hxn : √(n : ℝ) ^ 2 = n := Real.sq_sqrt (Nat.cast_nonneg n)
  have hH0 : 0 < H := h₃.trans_le hH
  have hK := normalLaplaceKernel_le_signal hn hH0 hb.le hz
  set s := √(n : ℝ) with hs
  set E := exp (-(b / 4 * s)) with hE
  have hsb : 8 ≤ s * b := (div_le_iff₀ hb).mp h₂
  have he₁ : exp (-((n : ℝ) * b ^ 2 / 32)) ≤ E := by
    refine exp_le_exp.mpr ?_
    rw [← hxn]
    nlinarith [mul_nonneg (mul_nonneg h₃.le hb.le) (sub_nonneg.mpr hsb)]
  have he₂ : exp (-H * (b / 4)) ≤ E :=
    exp_le_exp.mpr (by nlinarith [mul_le_mul_of_nonneg_right hH hc0.le])
  have hsqpos : 0 < √(2 * π * (1 / (n : ℝ))) :=
    Real.sqrt_pos.mpr (mul_pos (by positivity) (one_div_pos.mpr hn))
  have hC : (√(2 * π * (1 / (n : ℝ))))⁻¹ ≤ s := by
    rw [inv_le_comm₀ hsqpos h₃, hs, ← Real.sqrt_inv, inv_eq_one_div]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.two_le_pi, one_div_pos.mpr hn])
  have hE0 : 0 < E := exp_pos _
  have hK₂ : normalLaplaceKernel n hn H z ≤ s * (2 * E) := by
    calc
      _ ≤ (√(2 * π * (1 / (n : ℝ))))⁻¹ * (exp (-((n : ℝ) * b ^ 2 / 32)) + exp (-H * (b / 4))) :=
        hK
      _ ≤ s * (2 * E) :=
        mul_le_mul hC (by linarith) (by positivity) h₃.le
  have hsk : s ^ (2 * M + 1) * E < 1 / 2 := by
    have h₄ : (b / 4) ^ (2 * M + 1) * (s ^ (2 * M + 1) * E) <
        (b / 4) ^ (2 * M + 1) * (1 / 2) := by
      rw [mul_pow] at h₁
      linarith
    exact lt_of_mul_lt_mul_left h₄ (pow_pos hc0 _).le
  have hnM : (n : ℝ) ^ M = s ^ (2 * M) := by rw [← hxn, ← pow_mul]
  have hsucc : s ^ (2 * M + 1) = s ^ (2 * M) * s := pow_succ _ _
  have hnMpos : 0 < (n : ℝ) ^ M := pow_pos hn M
  rw [← one_div, le_div_iff₀ hnMpos, hnM]
  have hK₃ := mul_le_mul_of_nonneg_right hK₂ (pow_nonneg h₃.le (2 * M))
  rw [hsucc] at hsk
  nlinarith

end LeanWikiLib.Probability.LaplaceGaussianConvolution
