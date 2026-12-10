/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussianConvolution

/-!
# Convolved Laplace tail above the component rate

`tendsto_scaled_conv_at` recovers a positive limit at the component rate.
Multiplying by the extra factor `exp((α − λ) z)` sends the same convolution
to `+∞` when `α > λ`.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open Filter Real
open scoped NNReal Topology

variable {v : ℝ≥0}

/-- Above the component rate, scaling the convolved density sends it to `+∞`. -/
theorem tendsto_scaled_conv_above {lam α : ℝ} (hv : v ≠ 0) (hlam : 0 < lam) (hα : lam < α) :
    Tendsto (fun z : ℝ => exp (α * z) * laplaceGaussConv v lam z) atTop atTop := by
  set L : ℝ := (lam / 2) * exp ((v : ℝ) * lam ^ 2 / 2)
  have hL : 0 < L := by
    unfold L
    positivity
  have hat := tendsto_scaled_conv_at (v := v) hv hlam
  have hexp : Tendsto (fun z : ℝ => exp ((α - lam) * z)) atTop atTop :=
    tendsto_exp_atTop.comp ((tendsto_id.const_mul_atTop (sub_pos.mpr hα)))
  rw [tendsto_atTop] at hexp ⊢
  intro b
  have hlow : ∀ᶠ z in atTop, L / 2 < exp (lam * z) * laplaceGaussConv v lam z :=
    hat.eventually (Ioi_mem_nhds (half_lt_self hL))
  filter_upwards [hexp (b / (L / 2)), hlow] with z hz hgt
  have hrepr : exp (α * z) * laplaceGaussConv v lam z =
      exp ((α - lam) * z) * (exp (lam * z) * laplaceGaussConv v lam z) := by
    rw [← mul_assoc, ← exp_add, sub_mul, sub_add_cancel]
  have hhalfPos : 0 < L / 2 := div_pos hL two_pos
  have hprod : b ≤ exp ((α - lam) * z) * (L / 2) := by
    have hz' : b / (L / 2) ≤ exp ((α - lam) * z) := hz
    rwa [div_le_iff₀ hhalfPos] at hz'
  have hexpPos : 0 ≤ exp ((α - lam) * z) := (exp_pos _).le
  have hge : exp ((α - lam) * z) * (L / 2) ≤
      exp ((α - lam) * z) * (exp (lam * z) * laplaceGaussConv v lam z) :=
    mul_le_mul_of_nonneg_left hgt.le hexpPos
  rw [hrepr]
  linarith

lemma laplaceGaussConv_nonneg {lam z : ℝ} (hlam : 0 ≤ lam) :
    0 ≤ laplaceGaussConv v lam z := by
  unfold laplaceGaussConv
  exact MeasureTheory.integral_nonneg fun _ =>
    mul_nonneg (laplaceRateKernel_nonneg hlam) (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _)

/-- Above the slowest rate, a nonnegative mixer with positive mass there sends
the scaled convolved density to `+∞`. -/
theorem tendsto_scaled_gaussMixture_above (s : Finset ℝ) (w : ℝ → ℝ) {lam0 α : ℝ}
    (hv : v ≠ 0) (hlam0 : lam0 ∈ s) (_hmin : ∀ lam ∈ s, lam0 ≤ lam) (hα : lam0 < α)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : ∀ lam ∈ s, 0 ≤ w lam) (hw0 : 0 < w lam0) :
    Tendsto (fun z : ℝ => exp (α * z) * finiteLaplaceGaussMixture v s w z) atTop atTop := by
  have hlow : Tendsto (fun z : ℝ => w lam0 * (exp (α * z) * laplaceGaussConv v lam0 z))
      atTop atTop :=
    (tendsto_scaled_conv_above (v := v) hv (hpos lam0 hlam0) hα).const_mul_atTop hw0
  rw [tendsto_atTop] at hlow ⊢
  intro b
  filter_upwards [hlow b] with z hz
  have hrepr : exp (α * z) * finiteLaplaceGaussMixture v s w z =
      ∑ lam ∈ s, w lam * (exp (α * z) * laplaceGaussConv v lam z) := by
    unfold finiteLaplaceGaussMixture
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [mul_left_comm (exp (α * z)) (w lam) (laplaceGaussConv v lam z)]
  have hnonneg : ∀ lam ∈ s, 0 ≤ w lam * (exp (α * z) * laplaceGaussConv v lam z) := by
    intro lam hlam
    exact mul_nonneg (hw lam hlam)
      (mul_nonneg (exp_pos _).le (laplaceGaussConv_nonneg (hpos lam hlam).le))
  have hge : w lam0 * (exp (α * z) * laplaceGaussConv v lam0 z) ≤
      exp (α * z) * finiteLaplaceGaussMixture v s w z := by
    rw [hrepr]
    exact Finset.single_le_sum hnonneg hlam0
  exact le_trans hz hge

end LeanWikiLib.Probability.LaplaceGaussianConvolution
