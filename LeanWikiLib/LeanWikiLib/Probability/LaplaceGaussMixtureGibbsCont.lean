/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureGibbs
import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# Density, equicontinuity, and Gibbs inequality for the convolved mixture
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ENNReal NNReal BigOperators MeasureTheory

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

theorem laplaceGaussConv_le_invSqrt {lam z : ℝ} (hlam : 0 < lam) :
    laplaceGaussConv v lam z ≤ (√(2 * π * (v : ℝ)))⁻¹ := by
  have hint := integrable_laplaceGaussIntegrand (v := v) hlam.le (z := z)
  have hdom : Integrable fun y =>
      laplaceRateKernel lam y * (√(2 * π * (v : ℝ)))⁻¹ :=
    (integrable_laplaceRateKernel hlam).mul_const _
  have hpoint : ∀ y, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) ≤
      laplaceRateKernel lam y * (√(2 * π * (v : ℝ)))⁻¹ :=
    fun y => mul_le_mul_of_nonneg_left (gaussianPDFReal_le_invSqrt (z - y))
      (laplaceRateKernel_nonneg hlam.le)
  have hle := integral_mono hint hdom hpoint
  rw [integral_mul_const, integral_laplaceRateKernel_eq_one hlam, one_mul] at hle
  simpa [laplaceGaussConv] using hle

theorem continuous_laplaceGaussConv {lam : ℝ} (hlam : 0 < lam) :
    Continuous (laplaceGaussConv v lam) := by
  unfold laplaceGaussConv
  refine continuous_of_dominated
    (fun z => (measurable_laplaceGaussIntegrand (v := v) lam z).aestronglyMeasurable)
    (fun z => ae_of_all volume fun y => ?_)
    ((integrable_laplaceRateKernel hlam).mul_const ((√(2 * π * (v : ℝ)))⁻¹))
    (ae_of_all volume fun y => ?_)
  · rw [Real.norm_eq_abs]
    have hnn : 0 ≤ laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) :=
      mul_nonneg (laplaceRateKernel_nonneg (y := y) hlam.le)
        (gaussianPDFReal_nonneg 0 v (z - y))
    rw [abs_of_nonneg hnn]
    exact mul_le_mul_of_nonneg_left (gaussianPDFReal_le_invSqrt (v := v) (z - y))
      (laplaceRateKernel_nonneg (y := y) hlam.le)
  · exact continuous_const.mul ((continuous_gaussianPDFReal (0 : ℝ)).comp
      (continuous_id.sub continuous_const))

theorem finiteLaplaceGaussMixture_ge_floor (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (z : ℝ) :
    convFloorConst v s hs * exp (-(s.max' hs) * |z|) ≤ finiteLaplaceGaussMixture v s w z := by
  classical
  have hker : ∀ lam ∈ s, convFloorConst v s hs * exp (-(s.max' hs) * |z|) ≤
      laplaceGaussConv v lam z := by
    intro lam hlam
    have hbase := laplaceGaussConv_ge_exp (v := v) (lam := lam) (z := z) (hpos lam hlam)
    have hcoe : s.min' hs / 2 ≤ lam / 2 := by
      gcongr
      exact min'_le _ _ hlam
    have hexp : exp (-(s.max' hs) * (|z| + 1)) ≤ exp (-lam * (|z| + 1)) := by
      rw [exp_le_exp]
      have ht : 0 ≤ |z| + 1 := by positivity
      nlinarith [le_max' s lam hlam, ht]
    have hsplit : exp (-(s.max' hs)) * exp (-(s.max' hs) * |z|) =
        exp (-(s.max' hs) * (|z| + 1)) := by
      rw [← exp_add]
      congr 1
      ring
    have hstep : convFloorConst v s hs * exp (-(s.max' hs) * |z|) ≤
        (lam / 2) * exp (-lam * (|z| + 1)) * gaussKernelMass v := by
      unfold convFloorConst
      calc
        (s.min' hs / 2) * exp (-(s.max' hs)) * gaussKernelMass v *
            exp (-(s.max' hs) * |z|)
          = (s.min' hs / 2) * gaussKernelMass v *
              (exp (-(s.max' hs)) * exp (-(s.max' hs) * |z|)) := by ring
        _ = (s.min' hs / 2) * exp (-(s.max' hs) * (|z| + 1)) * gaussKernelMass v := by
            rw [hsplit]; ring
        _ ≤ (lam / 2) * exp (-lam * (|z| + 1)) * gaussKernelMass v := by
            have hmass : 0 ≤ gaussKernelMass v := gaussKernelMass_nonneg
            have hleft : 0 ≤ exp (-(s.max' hs) * (|z| + 1)) := (exp_pos _).le
            have hcoe' : 0 ≤ lam / 2 := div_nonneg (hpos lam hlam).le zero_le_two
            have hprod :
                (s.min' hs / 2) * exp (-(s.max' hs) * (|z| + 1)) ≤
                  (lam / 2) * exp (-lam * (|z| + 1)) :=
              mul_le_mul hcoe hexp hleft hcoe'
            exact mul_le_mul hprod le_rfl hmass (mul_nonneg hcoe' (exp_pos _).le)
    exact hstep.trans hbase
  unfold finiteLaplaceGaussMixture
  have hsum : ∑ lam ∈ s, w lam * (convFloorConst v s hs * exp (-(s.max' hs) * |z|)) ≤
      ∑ lam ∈ s, w lam * laplaceGaussConv v lam z :=
    sum_le_sum fun lam hlam => mul_le_mul_of_nonneg_left (hker lam hlam) (hw.1 lam hlam)
  have hleft : ∑ lam ∈ s, w lam * (convFloorConst v s hs * exp (-(s.max' hs) * |z|)) =
      convFloorConst v s hs * exp (-(s.max' hs) * |z|) := by
    rw [← sum_mul, hw.2, one_mul]
  exact hleft.symm.trans_le hsum

theorem finiteLaplaceGaussMixture_pos (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (z : ℝ) :
    0 < finiteLaplaceGaussMixture v s w z :=
  (mul_pos (convFloorConst_pos hv hs hpos) (exp_pos _)).trans_le
    (finiteLaplaceGaussMixture_ge_floor (v := v) hs hpos hw z)

theorem finiteLaplaceGaussMixture_le_invSqrt (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (z : ℝ) :
    finiteLaplaceGaussMixture v s w z ≤ (√(2 * π * (v : ℝ)))⁻¹ := by
  classical
  unfold finiteLaplaceGaussMixture
  have hker : ∀ lam ∈ s, laplaceGaussConv v lam z ≤ (√(2 * π * (v : ℝ)))⁻¹ :=
    fun lam hlam => laplaceGaussConv_le_invSqrt (hpos lam hlam)
  calc
    ∑ lam ∈ s, w lam * laplaceGaussConv v lam z
        ≤ ∑ lam ∈ s, w lam * (√(2 * π * (v : ℝ)))⁻¹ :=
      sum_le_sum fun lam hlam =>
        mul_le_mul_of_nonneg_left (hker lam hlam) (hw.1 lam hlam)
    _ = (√(2 * π * (v : ℝ)))⁻¹ := by rw [← sum_mul, hw.2, one_mul]

theorem continuous_finiteLaplaceGaussMixture {w : ℝ → ℝ} (hpos : ∀ lam ∈ s, 0 < lam) :
    Continuous (finiteLaplaceGaussMixture v s w) := by
  unfold finiteLaplaceGaussMixture
  refine continuous_finsetSum _ fun lam hlam => ?_
  exact continuous_const.mul (continuous_laplaceGaussConv (hpos lam hlam))

lemma abs_convDensity_sub (hpos : ∀ lam ∈ s, 0 < lam) (w w' : ℝ → ℝ) (z : ℝ) :
    |finiteLaplaceGaussMixture v s w z - finiteLaplaceGaussMixture v s w' z| ≤
      (√(2 * π * (v : ℝ)))⁻¹ * l1On s w w' := by
  classical
  unfold finiteLaplaceGaussMixture l1On
  have hker : ∀ lam ∈ s, laplaceGaussConv v lam z ≤ (√(2 * π * (v : ℝ)))⁻¹ :=
    fun lam hlam => laplaceGaussConv_le_invSqrt (hpos lam hlam)
  calc
    |∑ lam ∈ s, w lam * laplaceGaussConv v lam z -
        ∑ lam ∈ s, w' lam * laplaceGaussConv v lam z|
        = |∑ lam ∈ s, (w lam - w' lam) * laplaceGaussConv v lam z| := by
          congr 1
          rw [← sum_sub_distrib]
          refine sum_congr rfl fun lam _ => ?_
          ring
    _ ≤ ∑ lam ∈ s, |(w lam - w' lam) * laplaceGaussConv v lam z| :=
          abs_sum_le_sum_abs _ _
    _ = ∑ lam ∈ s, |w lam - w' lam| * laplaceGaussConv v lam z := by
          refine sum_congr rfl fun lam hlam => ?_
          have hnn : 0 ≤ laplaceGaussConv v lam z :=
            le_trans (mul_nonneg
              (mul_nonneg (div_nonneg (hpos lam hlam).le zero_le_two) (exp_pos _).le)
              gaussKernelMass_nonneg) (laplaceGaussConv_ge_exp (hpos lam hlam))
          rw [abs_mul, abs_of_nonneg hnn]
    _ ≤ ∑ lam ∈ s, |w lam - w' lam| * (√(2 * π * (v : ℝ)))⁻¹ := by
          refine sum_le_sum fun lam hlam =>
            mul_le_mul_of_nonneg_left (hker lam hlam) (abs_nonneg _)
    _ = (√(2 * π * (v : ℝ)))⁻¹ * ∑ lam ∈ s, |w lam - w' lam| := by
          rw [← sum_mul]
          ring

theorem abs_convLog_le_envelope (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (y : ℝ) :
    |log (finiteLaplaceGaussMixture v s w y)| ≤ convLogEnvelope v s hs y := by
  have hposw := finiteLaplaceGaussMixture_pos hv hs hpos hw y
  have hupper := finiteLaplaceGaussMixture_le_invSqrt (v := v) hpos hw y
  have hfloor := finiteLaplaceGaussMixture_ge_floor (v := v) hs hpos hw y
  set U : ℝ := (√(2 * π * (v : ℝ)))⁻¹
  have hU : 0 < U := inv_pos.mpr (Real.sqrt_pos.mpr (by positivity))
  have hlogUpper : log (finiteLaplaceGaussMixture v s w y) ≤ log U :=
    log_le_log hposw hupper
  have hC : 0 < convFloorConst v s hs := convFloorConst_pos hv hs hpos
  have hlogLower : log (convFloorConst v s hs) - s.max' hs * |y| ≤
      log (finiteLaplaceGaussMixture v s w y) := by
    have hc : 0 < convFloorConst v s hs * exp (-(s.max' hs) * |y|) :=
      mul_pos hC (exp_pos _)
    have hlogc := log_le_log hc hfloor
    have hsplit : log (convFloorConst v s hs * exp (-(s.max' hs) * |y|)) =
        log (convFloorConst v s hs) + (-(s.max' hs) * |y|) := by
      rw [log_mul hC.ne' (exp_pos _).ne', log_exp]
    linarith
  have habs : |log (finiteLaplaceGaussMixture v s w y)| ≤
      |log U| + |log (convFloorConst v s hs)| + s.max' hs * |y| := by
    rw [abs_le]
    constructor
    · calc
        -(|log U| + |log (convFloorConst v s hs)| + s.max' hs * |y|)
            ≤ log (convFloorConst v s hs) - s.max' hs * |y| := by
              have : log (convFloorConst v s hs) ≥ -|log (convFloorConst v s hs)| := neg_abs_le _
              have hUabs : 0 ≤ |log U| := abs_nonneg _
              linarith
        _ ≤ log (finiteLaplaceGaussMixture v s w y) := hlogLower
    · calc
        log (finiteLaplaceGaussMixture v s w y) ≤ log U := hlogUpper
        _ ≤ |log U| := le_abs_self _
        _ ≤ |log U| + |log (convFloorConst v s hs)| + s.max' hs * |y| := by
            have : 0 ≤ |log (convFloorConst v s hs)| := abs_nonneg _
            have : 0 ≤ s.max' hs * |y| := mul_nonneg (max'_pos_of_rate hs hpos).le (abs_nonneg _)
            linarith
  simpa [convLogEnvelope, U] using habs

theorem abs_convLog_sub_le_of_abs_le (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w w' : ℝ → ℝ} (hw : isProbWeight s w) (hw' : isProbWeight s w') {M y : ℝ}
    (hy : |y| ≤ M) :
    |log (finiteLaplaceGaussMixture v s w y) - log (finiteLaplaceGaussMixture v s w' y)| ≤
      convEquiConst v s hs M * l1On s w w' := by
  have hM : 0 ≤ M := le_trans (abs_nonneg y) hy
  set c : ℝ := convFloorConst v s hs * exp (-(s.max' hs) * M)
  have hc : 0 < c := mul_pos (convFloorConst_pos hv hs hpos) (exp_pos _)
  have hfloor : c ≤ convFloorConst v s hs * exp (-(s.max' hs) * |y|) := by
    have hexp : exp (-(s.max' hs) * M) ≤ exp (-(s.max' hs) * |y|) := by
      rw [exp_le_exp]
      nlinarith [max'_pos_of_rate hs hpos |>.le, abs_nonneg y, hy]
    exact mul_le_mul_of_nonneg_left hexp (convFloorConst_pos hv hs hpos).le
  have hwge : c ≤ finiteLaplaceGaussMixture v s w y :=
    hfloor.trans (finiteLaplaceGaussMixture_ge_floor (v := v) hs hpos hw y)
  have hw'ge : c ≤ finiteLaplaceGaussMixture v s w' y :=
    hfloor.trans (finiteLaplaceGaussMixture_ge_floor (v := v) hs hpos hw' y)
  have hposw := finiteLaplaceGaussMixture_pos hv hs hpos hw y
  have hposw' := finiteLaplaceGaussMixture_pos hv hs hpos hw' y
  have hM0 : max M 0 = M := max_eq_left hM
  calc
    |log (finiteLaplaceGaussMixture v s w y) - log (finiteLaplaceGaussMixture v s w' y)|
        ≤ |finiteLaplaceGaussMixture v s w y - finiteLaplaceGaussMixture v s w' y| /
            min (finiteLaplaceGaussMixture v s w y) (finiteLaplaceGaussMixture v s w' y) :=
          abs_log_sub_log_le hposw hposw'
    _ ≤ |finiteLaplaceGaussMixture v s w y - finiteLaplaceGaussMixture v s w' y| / c := by
          gcongr
          exact le_min hwge hw'ge
    _ ≤ ((√(2 * π * (v : ℝ)))⁻¹ * l1On s w w') / c := by
          gcongr
          exact abs_convDensity_sub hpos w w' y
    _ = convEquiConst v s hs M * l1On s w w' := by
          unfold convEquiConst c
          rw [hM0]
          have hden : convFloorConst v s hs * exp (-(s.max' hs) * M) ≠ 0 := by
            exact (mul_pos (convFloorConst_pos hv hs hpos) (exp_pos _)).ne'
          field_simp [hden]

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
