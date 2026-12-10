/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureShift
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# Sample-mean centering of one shifted Laplace–Gaussian pilot

`tendsto_measureReal_convSampleNpmle_of_shift` centers every replicate by the
true coefficient. The sample mean of those replicates is a measurable estimator
of that coefficient. Subtracting it is the true centering followed by a common
shift equal to the mean error.

The Gaussian density is Lipschitz. On a slab the logarithm of the convolved
mixture is therefore Lipschitz in the location, uniformly in the probability
weights, with constant `convLocConst`. Off the slab the oscillation is charged
to `convLogEnvelope`, of order `λ_max |y|`. The argument does not integrate
`exp((λ_max − λ_min)|x|)` and does not use `(H − L)² / (4n) < 1`.

A single observation used as its own location collapses that coordinate to `0`
and does not restore the centered law. The average of two sample means from
distinct coefficients converges to the average coefficient, not to either one.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Probability.SimplexL1Net
open Real MeasureTheory ProbabilityTheory Filter Set Finset Topology
open scoped ENNReal NNReal BigOperators

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

/-- Derivative of the Gaussian density: `-(x - μ) / v` times the density. -/
lemma hasDerivAt_gaussianPDFReal_loc (μ : ℝ) (v : ℝ≥0) (x : ℝ) :
    HasDerivAt (gaussianPDFReal μ v) (-(x - μ) / (v : ℝ) * gaussianPDFReal μ v x) x := by
  rcases eq_or_ne v 0 with rfl | hv
  · simp [gaussianPDFReal_zero_var]
  rw [gaussianPDFReal_def]
  have hv' : (v : ℝ) ≠ 0 := NNReal.coe_ne_zero.mpr hv
  have hq : HasDerivAt (fun x : ℝ => -(x - μ) ^ 2 / (2 * (v : ℝ)))
      (-(x - μ) / (v : ℝ)) x := by
    convert ((((hasDerivAt_id x).sub_const μ).pow 2).neg.div_const (2 * (v : ℝ))) using 1
    · ext y
      simp only [id_eq, Pi.neg_apply, Pi.pow_apply]
    · simp only [id_eq]
      field_simp [hv']
      ring_nf
  convert hq.exp.const_mul (Real.sqrt (2 * π * (v : ℝ)))⁻¹ using 1
  · ring_nf

/-- Lipschitz constant of `gaussianPDFReal 0 v`, from the bound on `|x| φ(x)`. -/
def gaussPDFLip (v : ℝ≥0) : ℝ :=
  Real.exp (-(1 / 2)) / ((v : ℝ) * Real.sqrt (2 * π))

/-- Lipschitz constant of `z ↦ log (finiteLaplaceGaussMixture v s w z)` on `|z| ≤ M`,
uniformly in the probability weights. -/
def convLocConst (v : ℝ≥0) (s : Finset ℝ) (hs : s.Nonempty) (M : ℝ) : ℝ :=
  gaussPDFLip v /
    (convFloorConst v s hs * Real.exp (-(s.max' hs) * max M 0))

lemma gaussPDFLip_pos (hv : v ≠ 0) : 0 < gaussPDFLip v := by
  unfold gaussPDFLip
  exact div_pos (Real.exp_pos _)
    (mul_pos (lt_of_le_of_ne (NNReal.coe_nonneg v) (Ne.symm (NNReal.coe_ne_zero.mpr hv)))
      (Real.sqrt_pos.mpr (by positivity)))

lemma convLocConst_pos (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (M : ℝ) :
    0 < convLocConst v s hs M := by
  unfold convLocConst
  exact div_pos (gaussPDFLip_pos hv)
    (mul_pos (convFloorConst_pos hv hs hpos) (Real.exp_pos _))

/-- `t exp(-t²/2)` attains its maximum at `|t| = 1`. -/
lemma mul_exp_neg_sq_div_two_le (t : ℝ) :
    t * Real.exp (-(t ^ 2) / 2) ≤ Real.exp (-(1 / 2)) := by
  by_cases ht : t ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg ht (Real.exp_pos _).le).trans (Real.exp_pos _).le
  · have ht0 : 0 < t := (not_le.mp ht)
    rw [← Real.log_le_log_iff (mul_pos ht0 (Real.exp_pos _)) (Real.exp_pos _)]
    rw [Real.log_mul ht0.ne' (Real.exp_pos _).ne', Real.log_exp, Real.log_exp]
    have hsq : 0 < t ^ 2 := sq_pos_of_pos ht0
    have hlogsq : Real.log (t ^ 2) ≤ t ^ 2 - 1 := Real.log_le_sub_one_of_pos hsq
    have htwice : Real.log (t ^ 2) = 2 * Real.log t := by
      rw [pow_two, Real.log_mul ht0.ne' ht0.ne', two_mul]
    have hlogt : Real.log t ≤ (t ^ 2 - 1) / 2 := by
      have htwo : 2 * Real.log t ≤ t ^ 2 - 1 := by rwa [htwice] at hlogsq
      linarith
    linarith

lemma abs_x_mul_gaussianPDF_le (hv : v ≠ 0) (x : ℝ) :
    |x| * gaussianPDFReal 0 v x ≤
      Real.sqrt (v : ℝ) * (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp (-(1 / 2)) := by
  have hv0 : 0 < (v : ℝ) :=
    lt_of_le_of_ne (NNReal.coe_nonneg v) (Ne.symm (NNReal.coe_ne_zero.mpr hv))
  have hsqrt : 0 < Real.sqrt (v : ℝ) := Real.sqrt_pos.mpr hv0
  have hc : 0 ≤ (Real.sqrt (2 * π * (v : ℝ)))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
  set t : ℝ := |x| / Real.sqrt (v : ℝ)
  have ht := mul_exp_neg_sq_div_two_le t
  have hsq : (Real.sqrt (v : ℝ)) ^ 2 = (v : ℝ) := Real.sq_sqrt hv0.le
  have hexp : -(x ^ 2) / (2 * (v : ℝ)) = -(t ^ 2) / 2 := by
    rw [← sq_abs]
    have ht2 : t ^ 2 = |x| ^ 2 / (v : ℝ) := by
      unfold t
      rw [div_pow, hsq]
    rw [ht2]
    field_simp [hv0.ne']
  have hmul : |x| * Real.exp (-(x ^ 2) / (2 * (v : ℝ))) =
      Real.sqrt (v : ℝ) * (t * Real.exp (-(t ^ 2) / 2)) := by
    rw [hexp]
    unfold t
    field_simp [hsqrt.ne']
  rw [gaussianPDFReal, sub_zero, ← mul_assoc, mul_comm |x|, mul_assoc, hmul]
  calc
    (Real.sqrt (2 * π * (v : ℝ)))⁻¹ *
        (Real.sqrt (v : ℝ) * (t * Real.exp (-(t ^ 2) / 2)))
        = Real.sqrt (v : ℝ) * ((Real.sqrt (2 * π * (v : ℝ)))⁻¹ *
            (t * Real.exp (-(t ^ 2) / 2))) := by ring
    _ ≤ Real.sqrt (v : ℝ) * ((Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp (-(1 / 2))) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ht hc) (Real.sqrt_nonneg _)
    _ = Real.sqrt (v : ℝ) * (Real.sqrt (2 * π * (v : ℝ)))⁻¹ * Real.exp (-(1 / 2)) := by ring

lemma abs_deriv_gaussianPDFReal_le (hv : v ≠ 0) (x : ℝ) :
    |deriv (gaussianPDFReal 0 v) x| ≤ gaussPDFLip v := by
  have hv0 : 0 < (v : ℝ) :=
    lt_of_le_of_ne (NNReal.coe_nonneg v) (Ne.symm (NNReal.coe_ne_zero.mpr hv))
  rw [(hasDerivAt_gaussianPDFReal_loc 0 v x).deriv, sub_zero]
  rw [abs_mul, abs_div, abs_neg, abs_of_pos hv0, abs_of_nonneg (gaussianPDFReal_nonneg 0 v x)]
  have hmul := abs_x_mul_gaussianPDF_le hv x
  have hdiv : |x| / (v : ℝ) * gaussianPDFReal 0 v x ≤
      (Real.sqrt (v : ℝ) * (Real.sqrt (2 * π * (v : ℝ)))⁻¹ *
        Real.exp (-(1 / 2))) / (v : ℝ) := by
    have hrew : |x| / (v : ℝ) * gaussianPDFReal 0 v x =
        (|x| * gaussianPDFReal 0 v x) / (v : ℝ) := by
      field_simp [hv0.ne']
    rw [hrew]
    exact div_le_div_of_nonneg_right hmul hv0.le
  refine hdiv.trans ?_
  unfold gaussPDFLip
  have hsplit : Real.sqrt (2 * π * (v : ℝ)) =
      Real.sqrt (2 * π) * Real.sqrt (v : ℝ) := by
    have hassoc : 2 * (π * (v : ℝ)) = (2 * π) * (v : ℝ) := by ring
    rw [show 2 * π * (v : ℝ) = 2 * (π * (v : ℝ)) by ring, hassoc,
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 2 * π)]
  rw [hsplit, mul_inv]
  have hcancel : Real.sqrt (v : ℝ) * (Real.sqrt (v : ℝ))⁻¹ = 1 :=
    mul_inv_cancel₀ (Real.sqrt_pos.mpr hv0).ne'
  have hrearr :
      Real.sqrt (v : ℝ) * ((Real.sqrt (2 * π))⁻¹ * (Real.sqrt (v : ℝ))⁻¹) *
          Real.exp (-(1 / 2)) / (v : ℝ) =
        Real.exp (-(1 / 2)) * ((Real.sqrt (2 * π))⁻¹ * (v : ℝ)⁻¹) := by
    calc
      Real.sqrt (v : ℝ) * ((Real.sqrt (2 * π))⁻¹ * (Real.sqrt (v : ℝ))⁻¹) *
            Real.exp (-(1 / 2)) / (v : ℝ)
          = (Real.sqrt (v : ℝ) * (Real.sqrt (v : ℝ))⁻¹) *
              ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(1 / 2)) * (v : ℝ)⁻¹) := by
            rw [div_eq_mul_inv]
            ring
      _ = 1 * ((Real.sqrt (2 * π))⁻¹ * Real.exp (-(1 / 2)) * (v : ℝ)⁻¹) := by rw [hcancel]
      _ = Real.exp (-(1 / 2)) * ((Real.sqrt (2 * π))⁻¹ * (v : ℝ)⁻¹) := by ring
  have hgoal : Real.exp (-(1 / 2)) * ((Real.sqrt (2 * π))⁻¹ * (v : ℝ)⁻¹) =
      Real.exp (-(1 / 2)) / ((v : ℝ) * Real.sqrt (2 * π)) := by
    calc
      Real.exp (-(1 / 2)) * ((Real.sqrt (2 * π))⁻¹ * (v : ℝ)⁻¹)
          = Real.exp (-(1 / 2)) * ((v : ℝ)⁻¹ * (Real.sqrt (2 * π))⁻¹) := by ring
      _ = Real.exp (-(1 / 2)) * ((v : ℝ) * Real.sqrt (2 * π))⁻¹ := by rw [← mul_inv]
      _ = Real.exp (-(1 / 2)) / ((v : ℝ) * Real.sqrt (2 * π)) := by rw [← div_eq_mul_inv]
  exact le_of_eq (hrearr.trans hgoal)

lemma gaussianPDFReal_abs_sub (hv : v ≠ 0) (a b : ℝ) :
    |gaussianPDFReal 0 v a - gaussianPDFReal 0 v b| ≤ gaussPDFLip v * |a - b| := by
  have hf : Differentiable ℝ (gaussianPDFReal 0 v) :=
    fun x => (hasDerivAt_gaussianPDFReal_loc 0 v x).differentiableAt
  have hle : ∀ x, deriv (gaussianPDFReal 0 v) x ≤ gaussPDFLip v :=
    fun x => (abs_le.mp (abs_deriv_gaussianPDFReal_le hv x)).2
  have hge : ∀ x, -gaussPDFLip v ≤ deriv (gaussianPDFReal 0 v) x :=
    fun x => (abs_le.mp (abs_deriv_gaussianPDFReal_le hv x)).1
  suffices hpair : ∀ p q : ℝ, p ≤ q →
      |gaussianPDFReal 0 v p - gaussianPDFReal 0 v q| ≤ gaussPDFLip v * |p - q| by
    rcases le_total a b with hab | hab
    · exact hpair a b hab
    · simpa [abs_sub_comm] using hpair b a hab
  intro p q hpq
  have hup := image_sub_le_mul_sub_of_deriv_le hf hle hpq
  have hdown := mul_sub_le_image_sub_of_le_deriv hf hge hpq
  have habs : |q - p| = q - p := abs_of_nonneg (sub_nonneg.mpr hpq)
  have habsDiff : |gaussianPDFReal 0 v q - gaussianPDFReal 0 v p| ≤
      gaussPDFLip v * (q - p) := by
    rw [abs_le]
    constructor <;> linarith
  have hfin : |gaussianPDFReal 0 v p - gaussianPDFReal 0 v q| ≤
      gaussPDFLip v * |q - p| := by
    rw [abs_sub_comm]
    refine habsDiff.trans_eq ?_
    rw [← habs, abs_abs]
  rwa [abs_sub_comm q p] at hfin

lemma laplaceGaussConv_abs_sub (hv : v ≠ 0) {lam z z' : ℝ} (hlam : 0 < lam) :
    |laplaceGaussConv v lam z - laplaceGaussConv v lam z'| ≤
      gaussPDFLip v * |z - z'| := by
  have hintz := integrable_laplaceGaussIntegrand (v := v) hlam.le (z := z)
  have hintz' := integrable_laplaceGaussIntegrand (v := v) hlam.le (z := z')
  have hsub : Integrable (fun y =>
      laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) -
        laplaceRateKernel lam y * gaussianPDFReal 0 v (z' - y)) :=
    hintz.sub hintz'
  have hker : Integrable (laplaceRateKernel lam) := integrable_laplaceRateKernel hlam
  have habsFun : Integrable (fun y =>
      |laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) -
        laplaceRateKernel lam y * gaussianPDFReal 0 v (z' - y)|) := by
    simpa [Real.norm_eq_abs] using hsub.norm
  have hdom : Integrable (fun y =>
      laplaceRateKernel lam y * (gaussPDFLip v * |z - z'|)) :=
    hker.mul_const _
  have hpoint : ∀ y,
      |laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) -
          laplaceRateKernel lam y * gaussianPDFReal 0 v (z' - y)| ≤
        laplaceRateKernel lam y * (gaussPDFLip v * |z - z'|) := by
    intro y
    have hlip := gaussianPDFReal_abs_sub hv (z - y) (z' - y)
    have hsubz : |(z - y) - (z' - y)| = |z - z'| := by ring_nf
    rw [hsubz] at hlip
    rw [← mul_sub, abs_mul, abs_of_nonneg (laplaceRateKernel_nonneg hlam.le)]
    exact mul_le_mul_of_nonneg_left hlip (laplaceRateKernel_nonneg hlam.le)
  rw [laplaceGaussConv, laplaceGaussConv, ← integral_sub hintz hintz']
  have hnorm : |∫ y, laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) -
      laplaceRateKernel lam y * gaussianPDFReal 0 v (z' - y)| ≤
      ∫ y, |laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) -
        laplaceRateKernel lam y * gaussianPDFReal 0 v (z' - y)| := by
    simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
      (fun y => laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) -
        laplaceRateKernel lam y * gaussianPDFReal 0 v (z' - y))
  refine hnorm.trans ?_
  have hint := integral_mono habsFun hdom hpoint
  have hconst : ∫ y, laplaceRateKernel lam y * (gaussPDFLip v * |z - z'|) =
      gaussPDFLip v * |z - z'| := by
    rw [integral_mul_const, integral_laplaceRateKernel_eq_one hlam, one_mul]
  exact hint.trans_eq hconst

lemma finiteLaplaceGaussMixture_abs_sub (hv : v ≠ 0) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (z z' : ℝ) :
    |finiteLaplaceGaussMixture v s w z - finiteLaplaceGaussMixture v s w z'| ≤
      gaussPDFLip v * |z - z'| := by
  classical
  unfold finiteLaplaceGaussMixture
  have hdiff : |∑ lam ∈ s, w lam * laplaceGaussConv v lam z -
      ∑ lam ∈ s, w lam * laplaceGaussConv v lam z'| =
      |∑ lam ∈ s, w lam * (laplaceGaussConv v lam z - laplaceGaussConv v lam z')| := by
    congr 1
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun _ _ => ?_
    ring
  rw [hdiff]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hsum : ∑ lam ∈ s, |w lam * (laplaceGaussConv v lam z - laplaceGaussConv v lam z')| =
      ∑ lam ∈ s, w lam * |laplaceGaussConv v lam z - laplaceGaussConv v lam z'| := by
    refine sum_congr rfl fun lam hlam => ?_
    rw [abs_mul, abs_of_nonneg (hw.1 lam hlam)]
  rw [hsum]
  refine (sum_le_sum fun lam hlam =>
    mul_le_mul_of_nonneg_left (laplaceGaussConv_abs_sub hv (hpos lam hlam))
      (hw.1 lam hlam)).trans ?_
  rw [← sum_mul, hw.2, one_mul]

/-- On a slab, the convolved log-density is Lipschitz in the location, uniformly in the weights. -/
theorem abs_convLog_location_le (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) {M z z' : ℝ} (hz : |z| ≤ M) (hz' : |z'| ≤ M) :
    |log (finiteLaplaceGaussMixture v s w z) - log (finiteLaplaceGaussMixture v s w z')| ≤
      convLocConst v s hs M * |z - z'| := by
  have hM : 0 ≤ M := le_trans (abs_nonneg z) hz
  set c : ℝ := convFloorConst v s hs * exp (-(s.max' hs) * M)
  have hc : 0 < c := mul_pos (convFloorConst_pos hv hs hpos) (exp_pos _)
  have hfloor (y : ℝ) (hy : |y| ≤ M) :
      c ≤ finiteLaplaceGaussMixture v s w y := by
    have hexp : exp (-(s.max' hs) * M) ≤ exp (-(s.max' hs) * |y|) := by
      rw [exp_le_exp]
      nlinarith [max'_pos_of_rate hs hpos |>.le, abs_nonneg y, hy]
    have hstep : c ≤ convFloorConst v s hs * exp (-(s.max' hs) * |y|) :=
      mul_le_mul_of_nonneg_left hexp (convFloorConst_pos hv hs hpos).le
    exact hstep.trans (finiteLaplaceGaussMixture_ge_floor (v := v) hs hpos hw y)
  have hposz := finiteLaplaceGaussMixture_pos hv hs hpos hw z
  have hposz' := finiteLaplaceGaussMixture_pos hv hs hpos hw z'
  have hM0 : max M 0 = M := max_eq_left hM
  calc
    |log (finiteLaplaceGaussMixture v s w z) - log (finiteLaplaceGaussMixture v s w z')|
        ≤ |finiteLaplaceGaussMixture v s w z - finiteLaplaceGaussMixture v s w z'| /
            min (finiteLaplaceGaussMixture v s w z) (finiteLaplaceGaussMixture v s w z') :=
          abs_log_sub_log_le hposz hposz'
    _ ≤ |finiteLaplaceGaussMixture v s w z - finiteLaplaceGaussMixture v s w z'| / c := by
          gcongr
          exact le_min (hfloor z hz) (hfloor z' hz')
    _ ≤ (gaussPDFLip v * |z - z'|) / c := by
          gcongr
          exact finiteLaplaceGaussMixture_abs_sub hv hpos hw z z'
    _ = convLocConst v s hs M * |z - z'| := by
          unfold convLocConst c
          rw [hM0]
          have hden : convFloorConst v s hs * exp (-(s.max' hs) * M) ≠ 0 := hc.ne'
          field_simp [hden]

lemma convLogEnvelope_sub_le (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (y δ : ℝ) :
    convLogEnvelope v s hs (y - δ) ≤
      convLogEnvelope v s hs y + s.max' hs * |δ| := by
  unfold convLogEnvelope
  have htri : |y - δ| ≤ |y| + |δ| := by
    simpa [sub_eq_add_neg, abs_neg] using abs_add_le y (-δ)
  have hmax : 0 ≤ s.max' hs := (max'_pos_of_rate hs hpos).le
  nlinarith

lemma convLogEnvelope_ge_rate (hs : s.Nonempty) (y : ℝ) :
    s.max' hs * |y| ≤ convLogEnvelope v s hs y := by
  unfold convLogEnvelope
  have h1 : 0 ≤ |log ((√(2 * π * (v : ℝ)))⁻¹)| := abs_nonneg _
  have h2 : 0 ≤ |log (convFloorConst v s hs)| := abs_nonneg _
  linarith

/-- Sample mean of the first `n` coordinates. -/
def sampleMean (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, x i

/-- Subtract one common location from every coordinate. -/
def shiftSample (δ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ :=
  fun i => x i - δ

/-- Center the sample by its own sample mean. -/
def centerByMean (n : ℕ) (x : ℕ → ℝ) : ℕ → ℝ :=
  shiftSample (sampleMean n x) x

lemma measurable_sampleMean (n : ℕ) : Measurable (sampleMean n) := by
  unfold sampleMean
  exact (Finset.measurable_sum _ fun i _ => measurable_pi_apply i).const_mul _

lemma measurable_centerByMean (n : ℕ) : Measurable (centerByMean n) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).sub (measurable_sampleMean n)

lemma sampleMean_one (x : ℕ → ℝ) : sampleMean 1 x = x 0 := by
  unfold sampleMean
  simp

lemma centerByMean_one_zero (x : ℕ → ℝ) : centerByMean 1 x 0 = 0 := by
  unfold centerByMean shiftSample
  rw [sampleMean_one]
  ring

lemma sampleMean_centerPilot {n : ℕ} (hn : 0 < n) (μ : ℝ) (x : ℕ → ℝ) :
    sampleMean n (centerPilot μ x) = sampleMean n x - μ := by
  unfold sampleMean centerPilot
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul, mul_sub]
  have hmul : (n : ℝ)⁻¹ * ((n : ℝ) * μ) = μ := by
    rw [← mul_assoc, inv_mul_cancel₀ hn0, one_mul]
  rw [hmul]

lemma centerByMean_centerPilot {n : ℕ} (hn : 0 < n) (μ : ℝ) (x : ℕ → ℝ) :
    centerByMean n (centerPilot μ x) = centerByMean n x := by
  funext i
  unfold centerByMean shiftSample
  rw [sampleMean_centerPilot hn, centerPilot]
  ring

/-- Estimated centering removes the sample mean, so the first `n` residuals sum to zero. -/
theorem sum_range_centerByMean {n : ℕ} (hn : 0 < n) (x : ℕ → ℝ) :
    ∑ i ∈ Finset.range n, centerByMean n x i = 0 := by
  unfold centerByMean shiftSample
  rw [sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  unfold sampleMean
  field_simp [hn0]
  ring

lemma laplaceGaussMixtureLaw_singleton (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (a : ℝ) :
    laplaceGaussMixtureLaw v s w {a} = 0 := by
  rw [laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw,
    withDensity_apply _ (measurableSet_singleton a)]
  exact setLIntegral_measure_zero _ _ volume_singleton

lemma iidReal_coord_singleton {Q : Measure ℝ} [IsProbabilityMeasure Q] (a : ℝ) :
    (iidReal Q) {x : ℕ → ℝ | x 0 = a} = Q {a} := by
  have heval : MeasurePreserving (fun x : ℕ → ℝ => x 0) (iidReal Q) Q :=
    measurePreserving_eval_infinitePi (fun _ : ℕ => Q) 0
  have hset : {x : ℕ → ℝ | x 0 = a} = (fun x => x 0) ⁻¹' {a} := by
    ext x
    simp
  rw [hset, ← Measure.map_apply (measurable_pi_apply 0) (measurableSet_singleton a), heval.map_eq]

/-- Centering one observation by itself puts that coordinate at `0`, so the image
is not the centered i.i.d. law. -/
theorem not_map_centerByMean_one_eq_iid (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    (iidReal (laplaceGaussMixtureLaw v s w)).map (centerByMean 1) ≠
      iidReal (laplaceGaussMixtureLaw v s w) := by
  intro hEq
  have hprob : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  let S : Set (ℕ → ℝ) := {x | x 0 = 0}
  have hS : MeasurableSet S := by
    have : S = (fun x : ℕ → ℝ => x 0) ⁻¹' {(0 : ℝ)} := by
      ext x
      simp [S]
    rw [this]
    exact (measurableSet_singleton (0 : ℝ)).preimage (measurable_pi_apply 0)
  have hpush : ((iidReal (laplaceGaussMixtureLaw v s w)).map (centerByMean 1)) S = 1 := by
    rw [Measure.map_apply (measurable_centerByMean 1) hS]
    have hpre : centerByMean 1 ⁻¹' S = Set.univ := by
      ext x
      simp [S, centerByMean_one_zero]
    rw [hpre, measure_univ]
  have hcent : (iidReal (laplaceGaussMixtureLaw v s w)) S = 0 := by
    simpa [S] using (iidReal_coord_singleton (Q := laplaceGaussMixtureLaw v s w) (0 : ℝ)).trans
      (laplaceGaussMixtureLaw_singleton hv hs hpos hw 0)
  rw [hEq] at hpush
  exact zero_ne_one (hcent.symm.trans hpush)

set_option maxHeartbeats 800000 in
/-- A common location shift of size at most `1` changes the empirical log-likelihood by the
slab Lipschitz constant times that size, plus a multiple of the truncated envelope. -/
theorem convEmp_shift_abs_sub (hv : v ≠ 0) {n : ℕ} (hn : 0 < n) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) {M : ℝ} (hM : 1 < M)
    {δ : ℝ} (hδ : |δ| ≤ 1) (x : ℕ → ℝ) :
    |convEmp v s w n (shiftSample δ x) - convEmp v s w n x| ≤
      convLocConst v s hs M * |δ| +
        (2 + 1 / (M - 1)) * convEmpTrunc v s hs (M - 1) n x := by
  have hM1 : 0 < M - 1 := by linarith
  have hmax : 0 < s.max' hs := max'_pos_of_rate hs hpos
  set K : ℝ := 2 + 1 / (M - 1)
  have hKnonneg : 0 ≤ K := by
    unfold K
    positivity
  have hpoint : ∀ i ∈ Finset.range n,
      |log (finiteLaplaceGaussMixture v s w (x i - δ)) -
          log (finiteLaplaceGaussMixture v s w (x i))| ≤
        convLocConst v s hs M * |δ| + K * convTrunc v s hs (M - 1) (x i) := by
    intro i _
    by_cases hy : |x i| ≤ M - 1
    · have hyM : |x i| ≤ M := by linarith
      have hyδ : |x i - δ| ≤ M := by
        have htri : |x i - δ| ≤ |x i| + |δ| := by
          simpa [sub_eq_add_neg, abs_neg] using abs_add_le (x i) (-δ)
        linarith
      have hlog := abs_convLog_location_le hv hs hpos hw hyM hyδ
      have hdist : |(x i) - (x i - δ)| = |δ| := by ring_nf
      rw [hdist] at hlog
      have htrunc : convTrunc v s hs (M - 1) (x i) = 0 := by
        simp [convTrunc, show ¬ M - 1 < |x i| from not_lt.mpr hy]
      rw [htrunc, mul_zero, add_zero, abs_sub_comm]
      exact hlog
    · have hgt : M - 1 < |x i| := lt_of_not_ge hy
      have htri : |log (finiteLaplaceGaussMixture v s w (x i - δ)) -
          log (finiteLaplaceGaussMixture v s w (x i))| ≤
          |log (finiteLaplaceGaussMixture v s w (x i - δ))| +
            |log (finiteLaplaceGaussMixture v s w (x i))| := abs_sub _ _
      have henvδ := abs_convLog_le_envelope hv hs hpos hw (x i - δ)
      have henv := abs_convLog_le_envelope hv hs hpos hw (x i)
      have hshift := convLogEnvelope_sub_le (v := v) hs hpos (x i) δ
      have hδ1 : |δ| ≤ 1 := hδ
      have hsum : |log (finiteLaplaceGaussMixture v s w (x i - δ))| +
          |log (finiteLaplaceGaussMixture v s w (x i))| ≤
          2 * convLogEnvelope v s hs (x i) + s.max' hs := by
        have h1 : convLogEnvelope v s hs (x i - δ) ≤
            convLogEnvelope v s hs (x i) + s.max' hs * |δ| := hshift
        have h2 : s.max' hs * |δ| ≤ s.max' hs :=
          mul_le_of_le_one_right hmax.le hδ1
        linarith [henvδ, henv]
      have hrate : s.max' hs * |x i| ≤ convLogEnvelope v s hs (x i) :=
        convLogEnvelope_ge_rate (v := v) hs (x i)
      have hlam : s.max' hs < convLogEnvelope v s hs (x i) / (M - 1) := by
        have hlt : s.max' hs * (M - 1) < s.max' hs * |x i| := by
          gcongr
        have henvGt : s.max' hs * (M - 1) < convLogEnvelope v s hs (x i) :=
          lt_of_lt_of_le hlt hrate
        rwa [lt_div_iff₀ hM1]
      have htail : 2 * convLogEnvelope v s hs (x i) + s.max' hs ≤
          K * convLogEnvelope v s hs (x i) := by
        have hle : s.max' hs ≤ convLogEnvelope v s hs (x i) / (M - 1) := le_of_lt hlam
        have hstep := add_le_add_left hle (2 * convLogEnvelope v s hs (x i))
        rw [add_comm (s.max' hs), add_comm (convLogEnvelope v s hs (x i) / (M - 1))] at hstep
        have hid : 2 * convLogEnvelope v s hs (x i) +
            convLogEnvelope v s hs (x i) / (M - 1) =
            K * convLogEnvelope v s hs (x i) := by
          unfold K
          rw [div_eq_mul_inv, div_eq_mul_inv]
          ring_nf
        exact hstep.trans_eq hid
      have htrunc : convTrunc v s hs (M - 1) (x i) = convLogEnvelope v s hs (x i) := by
        simp [convTrunc, hgt]
      have hlocnn : 0 ≤ convLocConst v s hs M * |δ| :=
        mul_nonneg (convLocConst_pos hv hs hpos M).le (abs_nonneg _)
      calc
        |log (finiteLaplaceGaussMixture v s w (x i - δ)) -
            log (finiteLaplaceGaussMixture v s w (x i))|
            ≤ 2 * convLogEnvelope v s hs (x i) + s.max' hs := htri.trans hsum
        _ ≤ K * convLogEnvelope v s hs (x i) := htail
        _ ≤ convLocConst v s hs M * |δ| + K * convTrunc v s hs (M - 1) (x i) := by
            rw [htrunc]
            linarith
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hleft : |convEmp v s w n (shiftSample δ x) - convEmp v s w n x| =
      (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n,
        (log (finiteLaplaceGaussMixture v s w (x i - δ)) -
          log (finiteLaplaceGaussMixture v s w (x i)))| := by
    unfold convEmp shiftSample
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  rw [hleft]
  have hsumAbs : |∑ i ∈ Finset.range n,
      (log (finiteLaplaceGaussMixture v s w (x i - δ)) -
        log (finiteLaplaceGaussMixture v s w (x i)))| ≤
      ∑ i ∈ Finset.range n, |log (finiteLaplaceGaussMixture v s w (x i - δ)) -
        log (finiteLaplaceGaussMixture v s w (x i))| :=
    abs_sum_le_sum_abs _ _
  have hbound : ∑ i ∈ Finset.range n, |log (finiteLaplaceGaussMixture v s w (x i - δ)) -
      log (finiteLaplaceGaussMixture v s w (x i))| ≤
      ∑ i ∈ Finset.range n,
        (convLocConst v s hs M * |δ| + K * convTrunc v s hs (M - 1) (x i)) :=
    sum_le_sum hpoint
  have hsplit : ∑ i ∈ Finset.range n,
      (convLocConst v s hs M * |δ| + K * convTrunc v s hs (M - 1) (x i)) =
      (n : ℝ) * (convLocConst v s hs M * |δ|) +
        K * ∑ i ∈ Finset.range n, convTrunc v s hs (M - 1) (x i) := by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, mul_sum]
  have htail : (n : ℝ)⁻¹ * (K * ∑ i ∈ Finset.range n, convTrunc v s hs (M - 1) (x i)) =
      K * convEmpTrunc v s hs (M - 1) n x := by
    rw [convEmpTrunc, mul_comm K, ← mul_assoc, mul_comm ((n : ℝ)⁻¹)]
    ring
  calc
    (n : ℝ)⁻¹ * |∑ i ∈ Finset.range n,
        (log (finiteLaplaceGaussMixture v s w (x i - δ)) -
          log (finiteLaplaceGaussMixture v s w (x i)))|
        ≤ (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n,
            (convLocConst v s hs M * |δ| + K * convTrunc v s hs (M - 1) (x i)) := by
          gcongr
          exact hsumAbs.trans hbound
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * (convLocConst v s hs M * |δ|) +
          K * ∑ i ∈ Finset.range n, convTrunc v s hs (M - 1) (x i)) := by
          rw [hsplit]
    _ = convLocConst v s hs M * |δ| +
          (n : ℝ)⁻¹ * (K * ∑ i ∈ Finset.range n, convTrunc v s hs (M - 1) (x i)) := by
          field_simp [hn0]
    _ = convLocConst v s hs M * |δ| + K * convEmpTrunc v s hs (M - 1) n x := by
          rw [htail]

/-- The sample mean of the centered convolution converges almost surely to `0`. -/
theorem ae_tendsto_sampleMean_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    ∀ᵐ x ∂(iidReal (laplaceGaussMixtureLaw v s w)),
      Tendsto (fun n => sampleMean n x) atTop (𝓝 0) := by
  have hprob : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hint := ae_tendsto_iid_average
    (integrable_id_laplaceGaussMixtureLaw (v := v) hs hpos hw) continuous_id.measurable
  simpa [sampleMean, integral_id_laplaceGaussMixtureLaw hv hs hpos hw] using hint

/-- The sample mean of the pilot at coefficient `μ` converges almost surely to `μ`. -/
theorem ae_tendsto_sampleMean_shifted (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) :
    ∀ᵐ x ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)),
      Tendsto (fun n => sampleMean n x) atTop (𝓝 μ) := by
  have hprob0 : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hprob : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) := by
    simpa [shiftedLaplaceGaussMixtureLaw] using
      (inferInstance : IsProbabilityMeasure
        ((laplaceGaussMixtureLaw v s w).map (fun y => y + μ)))
  have hint := ae_tendsto_iid_average
    (integrable_id_shiftedLaplaceGaussMixtureLaw (v := v) hs hpos hw μ) continuous_id.measurable
  simpa [sampleMean, integral_id_shiftedLaplaceGaussMixtureLaw hv hs hpos hw μ] using hint

theorem shiftedLaplaceGaussMixtureLaw_map_sub_const (μ c : ℝ) (w : ℝ → ℝ) :
    (shiftedLaplaceGaussMixtureLaw μ v s w).map (fun y => y - c) =
      shiftedLaplaceGaussMixtureLaw (μ - c) v s w := by
  unfold shiftedLaplaceGaussMixtureLaw
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  have hcomp : ((fun y : ℝ => y - c) ∘ fun y => y + μ) = fun y => y + (μ - c) := by
    funext y
    change (y + μ) - c = y + (μ - c)
    ring_nf
  rw [hcomp]

/-- Centering a pilot at the average of two coefficients restores the centered law
if and only if the two coefficients agree. -/
theorem center_at_pooledBarycenter_eq_centered_iff (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ μ' : ℝ) :
    (shiftedLaplaceGaussMixtureLaw μ v s w).map (fun y => y - (μ + μ') / 2) =
        laplaceGaussMixtureLaw v s w ↔ μ = μ' := by
  rw [shiftedLaplaceGaussMixtureLaw_map_sub_const]
  rw [shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw]
  constructor
  · intro h
    linarith
  · rintro rfl
    ring

theorem pooledBarycenter_ne_left {μ μ' : ℝ} (hμ : μ ≠ μ') : (μ + μ') / 2 ≠ μ := by
  intro h
  apply hμ
  linarith

theorem pooledBarycenter_ne_right {μ μ' : ℝ} (hμ : μ ≠ μ') : (μ + μ') / 2 ≠ μ' := by
  intro h
  apply hμ
  linarith

/-- The average of the two sample means converges to the average coefficient. -/
theorem ae_tendsto_pooledSampleMean (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ μ' : ℝ) :
    ∀ᵐ x ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)),
      ∀ᵐ x' ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w)),
        Tendsto (fun n => (sampleMean n x + sampleMean n x') / 2) atTop
          (𝓝 ((μ + μ') / 2)) := by
  filter_upwards [ae_tendsto_sampleMean_shifted hv hs hpos hw μ] with x hx
  filter_upwards [ae_tendsto_sampleMean_shifted hv hs hpos hw μ'] with x' hx'
  have hsum := hx.add hx'
  simpa [add_div] using hsum.div_const 2

/-- A pooled sample mean of two distinct coefficients does not converge to either coefficient. -/
theorem not_tendsto_pooledSampleMean_left (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) {μ μ' : ℝ}
    (hμ : μ ≠ μ') :
    ∀ᵐ x ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)),
      ∀ᵐ x' ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w)),
        ¬ Tendsto (fun n => (sampleMean n x + sampleMean n x') / 2) atTop (𝓝 μ) := by
  filter_upwards [ae_tendsto_pooledSampleMean hv hs hpos hw μ μ'] with x hx
  filter_upwards [hx] with x' hx'
  intro hμtend
  exact pooledBarycenter_ne_left hμ (tendsto_nhds_unique hx' hμtend)

theorem not_tendsto_pooledSampleMean_right (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) {μ μ' : ℝ}
    (hμ : μ ≠ μ') :
    ∀ᵐ x ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ v s w)),
      ∀ᵐ x' ∂(iidReal (shiftedLaplaceGaussMixtureLaw μ' v s w)),
        ¬ Tendsto (fun n => (sampleMean n x + sampleMean n x') / 2) atTop (𝓝 μ') := by
  filter_upwards [ae_tendsto_pooledSampleMean hv hs hpos hw μ μ'] with x hx
  filter_upwards [hx] with x' hx'
  intro hμtend
  exact pooledBarycenter_ne_right hμ (tendsto_nhds_unique hx' hμtend)

theorem measurableSet_centerByMean_far [NeZero v] (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (n : ℕ) (wstar : ℝ → ℝ) (ε : ℝ) :
    MeasurableSet {x : ℕ → ℝ |
      ε ≤ l1On s (convSampleNpmle (v := v) s n (centerByMean n x)) wstar} :=
  (measurableSet_convSampleNpmle_far (v := v) hs hpos n wstar ε).preimage
    (measurable_centerByMean n)

set_option maxHeartbeats 800000 in
/-- After centering by the sample mean, the convolved selector converges in probability
to the mixing weights. The replicates are drawn from one coefficient. -/
theorem tendsto_measureReal_convSampleNpmle_of_sampleMean (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar)
    (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (centerByMean n x)) wstar})
      atTop (𝓝 0) := by
  have : NeZero v := ⟨hv⟩
  have hprob : IsProbabilityMeasure (laplaceGaussMixtureLaw v s wstar) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hwstar
  have hprobShift : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s wstar) := by
    simpa [shiftedLaplaceGaussMixtureLaw] using
      (inferInstance : IsProbabilityMeasure
        ((laplaceGaussMixtureLaw v s wstar).map (fun y => y + μ)))
  let Q : Measure ℝ := laplaceGaussMixtureLaw v s wstar
  have habs : Integrable (fun y : ℝ => |y|) Q :=
    integrable_abs_laplaceGaussMixtureLaw hs hpos hwstar
  obtain ⟨η, hη, hgap⟩ := exists_convPopLogLik_gap (Q := Q) hv hs hpos habs wstar hwstar
    (fun w hw => convPopLogLik_le_of_wellSpecified hv hs hpos hwstar hw)
    (fun w hw heq => l1On_eq_zero_of_convPopLogLik_eq hv hs hpos hwstar hw heq) hε
  have hsmall : ∀ᶠ k : ℕ in atTop, convPopTrunc v Q s hs (k : ℝ) < η / 96 :=
    (tendsto_order.1 (tendsto_convPopTrunc_zero (Q := Q) hs hpos habs)).2 (η / 96) (by positivity)
  rw [eventually_atTop] at hsmall
  obtain ⟨k0, hk0⟩ := hsmall
  let Mnat : ℕ := max (k0 + 1) 2
  have hM2 : 2 ≤ Mnat := le_max_right _ _
  have hMk : k0 ≤ Mnat := (Nat.le_succ k0).trans (le_max_left _ _)
  have hMk1 : k0 ≤ Mnat - 1 := by
    have h1 : k0 + 1 ≤ Mnat := le_max_left _ _
    omega
  have hτ : convPopTrunc v Q s hs (Mnat : ℝ) ≤ η / 96 := le_of_lt (hk0 _ hMk)
  have hτLoc : convPopTrunc v Q s hs ((Mnat - 1 : ℕ) : ℝ) ≤ η / 96 :=
    le_of_lt (hk0 _ hMk1)
  have hcast : ((Mnat - 1 : ℕ) : ℝ) = (Mnat : ℝ) - 1 := by
    have hM1le : 1 ≤ Mnat := le_trans (by decide : 1 ≤ 2) hM2
    rw [Nat.cast_sub hM1le]
    simp
  let M : ℝ := (Mnat : ℝ)
  have hMgt : 1 < M := by
    unfold M
    exact_mod_cast (lt_of_lt_of_le (by decide : 1 < 2) hM2)
  let loc : ℝ := convLocConst v s hs M
  have hloc : 0 < loc := convLocConst_pos hv hs hpos M
  let δ0 : ℝ := min 1 ((η / 12) / loc)
  have hδ0pos : 0 < δ0 := by
    unfold δ0
    exact lt_min one_pos (div_pos (by positivity) hloc)
  have hδ0_one : δ0 ≤ 1 := min_le_left _ _
  have hδ0_loc : loc * δ0 ≤ η / 12 := by
    have hle : δ0 ≤ (η / 12) / loc := min_le_right _ _
    have hmul : δ0 * loc ≤ η / 12 := (le_div_iff₀ hloc).mp hle
    linarith
  let K : ℝ := 2 + 1 / (M - 1)
  have hMge : (2 : ℝ) ≤ M := by
    change (2 : ℝ) ≤ (Mnat : ℝ)
    exact_mod_cast hM2
  have hK : K ≤ 3 := by
    unfold K
    have hden : (1 : ℝ) ≤ M - 1 := by linarith
    have hposM : 0 < M - 1 := by linarith
    have hdiv : 1 / (M - 1) ≤ 1 := by
      rw [div_le_one hposM]
      exact hden
    linarith
  let eNet : ℝ := η / 24
  let eTailW : ℝ := η / 48
  let eTailL : ℝ := η / 96
  have heNet : 0 < eNet := by positivity
  have heTailW : 0 < eTailW := by positivity
  have heTailL : 0 < eTailL := by positivity
  have hCpos : 0 < convEquiConst v s hs M := convEquiConst_pos hv hs hpos M
  have : Nonempty (Grid s) := ⟨⟨s.min' hs, min'_mem _ _⟩⟩
  let rhs : ℝ := 96 * convEquiConst v s hs M * ((Fintype.card (Grid s) - 1 : ℕ) : ℝ) / η
  obtain ⟨N, hNg⟩ := exists_nat_gt rhs
  have hN : 0 < N := by
    have hrhs : 0 ≤ rhs := by positivity
    have : (0 : ℝ) < N := lt_of_le_of_lt hrhs hNg
    exact Nat.cast_pos.mp this
  let mesh : ℝ := 2 * ((Fintype.card (Grid s) - 1 : ℕ) : ℝ) / (N : ℝ)
  have hmeshC : 2 * convEquiConst v s hs M * mesh ≤ η / 24 := by
    unfold mesh
    set C : ℝ := convEquiConst v s hs M
    set k : ℝ := ((Fintype.card (Grid s) - 1 : ℕ) : ℝ)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hrewrite : 2 * C * (2 * k / N) = (4 * C * k) / N := by ring
    rw [hrewrite, div_le_iff₀ hNpos]
    have h96 : 96 * C * k < N * η := by
      have hNg' : 96 * C * k / η < N := by simpa [rhs, C, k] using hNg
      rwa [div_lt_iff₀ hη] at hNg'
    nlinarith [h96]
  let P0 : Measure (ℕ → ℝ) := iidReal Q
  let uOf : (Grid s → Fin (N + 1)) → ℝ → ℝ :=
    fun f => weightOfGrid (simplexNetWeight N f)
  let D : ℕ → Set (ℕ → ℝ) := fun n =>
    {x | (∀ f ∈ simplexNetIdx (ι := Grid s) N,
        |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet) ∧
      convEmpTrunc v s hs M n x ≤ convPopTrunc v Q s hs M + eTailW ∧
      convEmpTrunc v s hs (M - 1) n x ≤ convPopTrunc v Q s hs (M - 1) + eTailL ∧
      |sampleMean n x| ≤ δ0}
  let G : ℕ → Set (ℕ → ℝ) := fun n => if n = 0 then ∅ else D n
  have hGmeas : ∀ n, MeasurableSet (G n) := by
    intro n
    by_cases hn : n = 0
    · simp [G, hn]
    · simp only [G, hn, ite_false]
      have hballs : ∀ f ∈ simplexNetIdx (ι := Grid s) N,
          MeasurableSet {x | |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet} := by
        intro f hf
        have havg : Measurable fun x : ℕ → ℝ => convEmp v s (uOf f) n x := by
          unfold convEmp
          refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
          exact (measurable_convLog hpos (uOf f)).comp (measurable_pi_apply i)
        have hg : Measurable fun x : ℕ → ℝ =>
            |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| :=
          continuous_abs.measurable.comp (havg.sub measurable_const)
        exact hg measurableSet_Iic
      have htruncW : MeasurableSet {x | convEmpTrunc v s hs M n x ≤
          convPopTrunc v Q s hs M + eTailW} := by
        have hg : Measurable fun x : ℕ → ℝ => convEmpTrunc v s hs M n x := by
          unfold convEmpTrunc
          refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
          exact (measurable_convTrunc hs M).comp (measurable_pi_apply i)
        exact hg measurableSet_Iic
      have htruncL : MeasurableSet {x | convEmpTrunc v s hs (M - 1) n x ≤
          convPopTrunc v Q s hs (M - 1) + eTailL} := by
        have hg : Measurable fun x : ℕ → ℝ => convEmpTrunc v s hs (M - 1) n x := by
          unfold convEmpTrunc
          refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
          exact (measurable_convTrunc hs (M - 1)).comp (measurable_pi_apply i)
        exact hg measurableSet_Iic
      have hmean : MeasurableSet {x | |sampleMean n x| ≤ δ0} := by
        have hg : Measurable fun x : ℕ → ℝ => |sampleMean n x| :=
          continuous_abs.measurable.comp (measurable_sampleMean n)
        exact hg measurableSet_Iic
      have hinter : MeasurableSet (⋂ f ∈ simplexNetIdx (ι := Grid s) N,
          {x | |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet}) :=
        MeasurableSet.biInter (simplexNetIdx (ι := Grid s) N).countable_toSet hballs
      have hD : D n = (⋂ f ∈ simplexNetIdx (ι := Grid s) N,
          {x | |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet}) ∩
          ({x | convEmpTrunc v s hs M n x ≤ convPopTrunc v Q s hs M + eTailW} ∩
            ({x | convEmpTrunc v s hs (M - 1) n x ≤
                convPopTrunc v Q s hs (M - 1) + eTailL} ∩
              {x | |sampleMean n x| ≤ δ0})) := by
        ext x
        simp [D, Set.mem_inter_iff, Set.mem_iInter]
      rw [hD]
      exact hinter.inter (htruncW.inter (htruncL.inter hmean))
  have hclose : ∀ n x, 0 < n → x ∈ G n →
      ∀ w, IsConvSampleMax v s n (shiftSample (sampleMean n x) x) w →
        l1On s w wstar < ε := by
    intro n x hn hx w hw
    have hne : n ≠ 0 := hn.ne'
    have hxD : x ∈ D n := by simpa [G, hne] using hx
    have hmeanLe : |sampleMean n x| ≤ δ0 := hxD.2.2.2
    have hmean1 : |sampleMean n x| ≤ 1 := hmeanLe.trans hδ0_one
    have hdevShift : ∀ z, isProbWeight s z →
        |convEmp v s z n (shiftSample (sampleMean n x) x) - convPopLogLik v Q s z| ≤ η / 3 := by
      intro z hz
      have hlocBound := convEmp_shift_abs_sub hv hn hs hpos hz hMgt hmean1 x
      have hdev0 : |convEmp v s z n x - convPopLogLik v Q s z| ≤ η / 6 := by
        let zG : Grid s → ℝ := gridOfWeight (s := s) z
        have hzG : zG ∈ probSimplex (Grid s) := gridOfWeight_mem_probSimplex hz
        obtain ⟨f, hf, hl1⟩ := exists_simplexNet_l1 hzG hN
        have hmesh : l1On s z (uOf f) ≤ mesh := by
          have hl1on : l1On s z (uOf f) =
              ∑ i : Grid s, |zG i - simplexNetWeight N f i| := by
            have hagree : ∀ lam ∈ s, weightOfGrid (gridOfWeight (s := s) z) lam = z lam :=
              weightOfGrid_gridOfWeight_agree (s := s) z
            rw [← l1On_weightOfGrid zG (simplexNetWeight N f)]
            unfold l1On
            refine sum_congr rfl fun lam hlam => ?_
            rw [hagree lam hlam]
          simpa [hl1on, mesh, uOf] using hl1
        have hnet : |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet :=
          hxD.1 f hf
        have htr : convEmpTrunc v s hs M n x ≤ convPopTrunc v Q s hs M + eTailW := hxD.2.1
        have hbound := abs_convEmp_sub_pop (Q := Q) hv hn hs hpos habs M hN hz hf
          x mesh eNet eTailW hmesh hnet htr
        have hsum : 2 * convEquiConst v s hs M * mesh + 2 * eTailW +
            4 * convPopTrunc v Q s hs M + eNet ≤ η / 6 := by
          unfold eNet eTailW
          nlinarith [hmeshC, hτ]
        exact le_trans hbound hsum
      have htri : |convEmp v s z n (shiftSample (sampleMean n x) x) - convPopLogLik v Q s z| ≤
          |convEmp v s z n (shiftSample (sampleMean n x) x) - convEmp v s z n x| +
            |convEmp v s z n x - convPopLogLik v Q s z| :=
        abs_sub_le _ _ _
      have hlocNum : convLocConst v s hs M * |sampleMean n x| +
          (2 + 1 / (M - 1)) * convEmpTrunc v s hs (M - 1) n x ≤ η / 6 := by
        have hlocδ : loc * |sampleMean n x| ≤ η / 12 := by
          have habsδ : |sampleMean n x| ≤ δ0 := hmeanLe
          have hlocnn : 0 ≤ loc := hloc.le
          exact (mul_le_mul_of_nonneg_left habsδ hlocnn).trans hδ0_loc
        have htrunc : convEmpTrunc v s hs (M - 1) n x ≤
            convPopTrunc v Q s hs (M - 1) + eTailL := hxD.2.2.1
        have hpopEq : convPopTrunc v Q s hs (M - 1) =
            convPopTrunc v Q s hs ((Mnat - 1 : ℕ) : ℝ) := by
          rw [← hcast]
        have hKtr : K * convEmpTrunc v s hs (M - 1) n x ≤ η / 32 + η / 32 := by
          have hpop : convPopTrunc v Q s hs (M - 1) ≤ η / 96 := by
            rw [hpopEq]
            exact hτLoc
          have hK0 : 0 ≤ K := by
            unfold K
            positivity
          have hpop0 : 0 ≤ convPopTrunc v Q s hs (M - 1) := by
            unfold convPopTrunc
            refine integral_nonneg fun y => ?_
            by_cases hy : M - 1 < |y|
            · simp [convTrunc, hy, convLogEnvelope_nonneg hs hpos y]
            · simp [convTrunc, hy]
          have htail : K * eTailL ≤ η / 32 := by
            unfold eTailL
            nlinarith [hK, hK0]
          have hpopK : K * convPopTrunc v Q s hs (M - 1) ≤ η / 32 := by
            nlinarith [hK, hK0, hpop, hpop0]
          have hKnn : 0 ≤ K := by
            unfold K
            positivity
          calc
            K * convEmpTrunc v s hs (M - 1) n x ≤
                K * (convPopTrunc v Q s hs (M - 1) + eTailL) :=
              mul_le_mul_of_nonneg_left htrunc hKnn
            _ = K * convPopTrunc v Q s hs (M - 1) + K * eTailL := by ring
            _ ≤ η / 32 + η / 32 := by linarith
        have hKdef : 2 + 1 / (M - 1) = K := rfl
        rw [hKdef]
        have : loc = convLocConst v s hs M := rfl
        rw [this] at hlocδ
        linarith
      linarith
    exact convSampleMax_l1_lt (Q := Q) (δ := η / 3) hs wstar hwstar hε (by linarith)
      hgap hdevShift hw
  have hae : ∀ᵐ x ∂P0, ∀ᶠ n in atTop, x ∈ G n := by
    have hnetAe : ∀ᵐ x ∂P0, ∀ f ∈ simplexNetIdx (ι := Grid s) N,
        Tendsto (fun n => convEmp v s (uOf f) n x) atTop
          (𝓝 (convPopLogLik v Q s (uOf f))) := by
      rw [eventually_all_finset (simplexNetIdx (ι := Grid s) N)]
      intro f hf
      have hu := weightOfGrid_isProbWeight (simplexNetWeight_mem_probSimplex hN hf)
      simpa [P0, uOf] using ae_tendsto_convEmpiricalLog hv hs (uOf f) hpos hu habs
    have htrAe : ∀ᵐ x ∂P0, Tendsto (fun n => convEmpTrunc v s hs M n x) atTop
        (𝓝 (convPopTrunc v Q s hs M)) := by
      simpa [P0] using ae_tendsto_convEmpiricalTrunc hs hpos M habs
    have htrLAe : ∀ᵐ x ∂P0, Tendsto (fun n => convEmpTrunc v s hs (M - 1) n x) atTop
        (𝓝 (convPopTrunc v Q s hs (M - 1))) := by
      simpa [P0] using ae_tendsto_convEmpiricalTrunc hs hpos (M - 1) habs
    have hmeanAe : ∀ᵐ x ∂P0, Tendsto (fun n => sampleMean n x) atTop (𝓝 0) := by
      simpa [P0, Q] using ae_tendsto_sampleMean_centered hv hs hpos hwstar
    filter_upwards [hnetAe, htrAe, htrLAe, hmeanAe] with x hx hxt hxtL hmean
    have hnetEv : ∀ᶠ n in atTop, ∀ f ∈ simplexNetIdx (ι := Grid s) N,
        |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet := by
      rw [eventually_all_finset (simplexNetIdx (ι := Grid s) N)]
      intro f hf
      filter_upwards [((tendsto_iff_dist_tendsto_zero.mp (hx f hf)).eventually
          (Iio_mem_nhds heNet))] with n hn
      exact le_of_lt (by simpa [Real.dist_eq] using hn)
    have htrEv : ∀ᶠ n in atTop,
        convEmpTrunc v s hs M n x ≤ convPopTrunc v Q s hs M + eTailW := by
      filter_upwards [(tendsto_order.1 hxt).2 (convPopTrunc v Q s hs M + eTailW)
          (by linarith)] with n hn
      exact hn.le
    have htrLEv : ∀ᶠ n in atTop,
        convEmpTrunc v s hs (M - 1) n x ≤ convPopTrunc v Q s hs (M - 1) + eTailL := by
      filter_upwards [(tendsto_order.1 hxtL).2 (convPopTrunc v Q s hs (M - 1) + eTailL)
          (by linarith)] with n hn
      exact hn.le
    have hmeanEv : ∀ᶠ n in atTop, |sampleMean n x| ≤ δ0 := by
      filter_upwards [(tendsto_order.1 hmean).1 (-δ0) (neg_lt_zero.mpr hδ0pos),
        (tendsto_order.1 hmean).2 δ0 hδ0pos] with n hn1 hn2
      exact abs_le.mpr ⟨le_of_lt hn1, le_of_lt hn2⟩
    filter_upwards [hnetEv, htrEv, htrLEv, hmeanEv, eventually_gt_atTop 0] with n hn htr htrL hm npos
    have hmem : x ∈ D n := ⟨hn, htr, htrL, hm⟩
    have hne : n ≠ 0 := npos.ne'
    simpa [G, hne] using hmem
  have hGprob : Tendsto (fun n => P0.real (G n)) atTop (𝓝 1) := by
    let F : ℕ → (ℕ → ℝ) → ℝ := fun n ω => (G n).indicator (1 : (ℕ → ℝ) → ℝ) ω
    have hFmeas : ∀ n, AEStronglyMeasurable (F n) P0 := fun n =>
      ((measurable_indicator_const_iff (1 : ℝ)).2 (hGmeas n)).aestronglyMeasurable
    have hbound : ∀ n, ∀ᵐ ω ∂P0, ‖F n ω‖ ≤ (1 : ℝ) := by
      intro n
      refine ae_of_all P0 fun ω => ?_
      simp only [F]
      by_cases hω : ω ∈ G n
      · rw [indicator_of_mem hω, Pi.one_apply]
        simp
      · rw [indicator_of_notMem hω]
        simp
    have hlim : ∀ᵐ ω ∂P0, Tendsto (fun n => F n ω) atTop (𝓝 1) := by
      filter_upwards [hae] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with n hn
      simp only [F, indicator_of_mem hn, Pi.one_apply]
    have hconv := tendsto_integral_of_dominated_convergence (fun _ : ℕ → ℝ => (1 : ℝ))
      hFmeas (integrable_const _) hbound hlim
    have hFint : ∀ n, ∫ ω, F n ω ∂P0 = P0.real (G n) := by
      intro n
      simpa [F] using integral_indicator_one (μ := P0) (hGmeas n)
    have hOne : ∫ _ : ℕ → ℝ, (1 : ℝ) ∂P0 = 1 := by
      rw [integral_const, measureReal_univ_eq_one]
      simp
    have hconv' : Tendsto (fun n => P0.real (G n)) atTop (𝓝 (∫ _ : ℕ → ℝ, (1 : ℝ) ∂P0)) := by
      convert hconv using 1
      ext n
      exact (hFint n).symm
    simpa [hOne] using hconv'
  let bad : ℕ → Set (ℕ → ℝ) :=
    fun n => {x | ∃ w, IsConvSampleMax v s n (shiftSample (sampleMean n x) x) w ∧
      ε ≤ l1On s w wstar}
  have hsub : ∀ n, bad n ⊆ (G n)ᶜ := by
    intro n x hx hG
    rcases hx with ⟨w, hw, hfar⟩
    by_cases hn : n = 0
    · simp [G, hn] at hG
    · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      have hlt := hclose n x hn0 hG w hw
      exact not_le_of_gt hlt hfar
  have hcompl : Tendsto (fun n => P0.real (G n)ᶜ) atTop (𝓝 0) := by
    have hsub1 : ∀ n, P0 (G n) ≤ 1 := by
      intro n
      have hle : P0 (G n) ≤ P0 Set.univ := measure_mono (Set.subset_univ (G n))
      simpa [measure_univ] using hle
    have heq : ∀ n, P0.real (G n)ᶜ = 1 - P0.real (G n) := by
      intro n
      rw [measureReal_def, measure_compl (hGmeas n) (measure_ne_top P0 (G n)), measure_univ,
        ENNReal.toReal_sub_of_le (hsub1 n) ENNReal.one_ne_top]
      simp [measureReal_def]
    have htend : Tendsto (fun n => 1 - P0.real (G n)) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hGprob
    simpa [heq, sub_self] using htend
  have houter : Tendsto (fun n => P0.real (bad n)) atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => measureReal_mono (hsub n) (measure_ne_top P0 (G n)ᶜ)) hcompl
  have hsel : ∀ n, {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (centerByMean n x)) wstar} ⊆
      bad n := by
    intro n x hx
    exact ⟨convSampleNpmle (v := v) s n (centerByMean n x),
      convSampleNpmle_isSampleMax (v := v) hs hpos n (centerByMean n x), hx⟩
  have hcent : Tendsto (fun n => P0.real
      {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (centerByMean n x)) wstar})
      atTop (𝓝 0) :=
    squeeze_zero (fun _ => measureReal_nonneg)
      (fun n => measureReal_mono (hsel n) (measure_ne_top P0 (bad n))) houter
  refine hcent.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  let badSet : Set (ℕ → ℝ) :=
    {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (centerByMean n x)) wstar}
  have hset : MeasurableSet badSet :=
    measurableSet_centerByMean_far (v := v) hs hpos n wstar ε
  have hpre : badSet = centerPilot μ ⁻¹' badSet := by
    ext x
    simp only [badSet, mem_ofPred_eq, Set.mem_preimage]
    rw [centerByMean_centerPilot hn]
  have hmap : (iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).map (centerPilot μ) =
      iidReal Q := by
    simpa [shiftedLaplaceGaussMixtureLaw, Q] using
      (iidReal_map_centerPilot (μ := μ) (Q := laplaceGaussMixtureLaw v s wstar))
  calc
    P0.real badSet = (iidReal Q).real badSet := rfl
    _ = ((iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).map (centerPilot μ)).real
          badSet := by rw [hmap]
    _ = (iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).real
          (centerPilot μ ⁻¹' badSet) :=
        map_measureReal_apply (measurable_centerPilot μ) hset
    _ = (iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).real badSet := by rw [← hpre]

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
