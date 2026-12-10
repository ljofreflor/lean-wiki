/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureGibbsCont
import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Moments.Basic

/-!
# Gibbs inequality for a Gaussian convolution of a finite Laplace mixture

The population criterion is `∫ log (finiteLaplaceGaussMixture v s w) ∂Q`, with `Q` the
law of the mixture convolved with `N(0, v)`. Gibbs' inequality `log t ≤ t - 1` makes the
true weight a maximizer. Equality of the integrals forces the convolved densities to agree,
and `finiteLaplaceGaussMixture_weight_unique` turns that into `ℓ¹` uniqueness.

The comparison uses the exponential floor of the convolved density. It does not integrate
the Laplace component-density ratio.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ENNReal NNReal BigOperators MeasureTheory

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

/-- Population log-likelihood of the convolved finite mixture. -/
def convPopLogLik (v : ℝ≥0) (Q : Measure ℝ) (s : Finset ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ y, log (finiteLaplaceGaussMixture v s w y) ∂Q

lemma integrable_density_mul_gauss (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (_hw : isProbWeight s w) (z : ℝ) :
    Integrable fun y =>
      finiteLaplaceMixtureDensity s w y * gaussianPDFReal 0 v (z - y) := by
  classical
  have hrepr : (fun y => finiteLaplaceMixtureDensity s w y * gaussianPDFReal 0 v (z - y)) =
      fun y => ∑ lam ∈ s, w lam *
        (laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) := by
    funext y
    simp only [finiteLaplaceMixtureDensity, Finset.sum_mul, mul_assoc]
  rw [hrepr]
  exact integrable_finsetSum _ fun lam hlam =>
    (integrable_laplaceGaussIntegrand (v := v) (hpos lam hlam).le (z := z)).const_mul (w lam)

lemma integral_density_mul_gauss_eq (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ}
    (_hw : isProbWeight s w) (z : ℝ) :
    ∫ y, finiteLaplaceMixtureDensity s w y * gaussianPDFReal 0 v (z - y) =
      finiteLaplaceGaussMixture v s w z := by
  classical
  have hrepr : (fun y => finiteLaplaceMixtureDensity s w y * gaussianPDFReal 0 v (z - y)) =
      fun y => ∑ lam ∈ s, w lam *
        (laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) := by
    funext y
    simp only [finiteLaplaceMixtureDensity, Finset.sum_mul, mul_assoc]
  rw [hrepr, integral_finsetSum _ fun lam hlam =>
    (integrable_laplaceGaussIntegrand (v := v) (hpos lam hlam).le (z := z)).const_mul (w lam)]
  unfold finiteLaplaceGaussMixture laplaceGaussConv
  refine sum_congr rfl fun lam hlam => ?_
  rw [integral_const_mul]

lemma measurable_ofReal_convDensity {w : ℝ → ℝ} (hpos : ∀ lam ∈ s, 0 < lam) :
    Measurable fun y => ENNReal.ofReal (finiteLaplaceGaussMixture v s w y) :=
  ENNReal.measurable_ofReal.comp (continuous_finiteLaplaceGaussMixture (v := v) hpos).measurable

/-- The convolved mixture is Lebesgue measure weighted by the convolved density. -/
theorem laplaceGaussMixtureLaw_eq_withDensity (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    laplaceGaussMixtureLaw v s w =
      (volume : Measure ℝ).withDensity fun z =>
        ENNReal.ofReal (finiteLaplaceGaussMixture v s w z) := by
  have hf : Measurable fun y => ENNReal.ofReal (finiteLaplaceMixtureDensity s w y) :=
    measurable_ofReal_density w
  have hg : Measurable (gaussianPDF 0 v) := measurable_gaussianPDF 0 v
  unfold laplaceGaussMixtureLaw
  rw [laplaceMixtureLaw, gaussianReal_of_var_ne_zero 0 hv,
    conv_withDensity_eq_lconvolution hf hg]
  refine congr_arg (volume.withDensity) ?_
  funext z
  rw [lconvolution_def]
  have hshift : ∀ y, -y + z = z - y := fun y => by ring
  have hdenPos : ∀ y, 0 ≤ finiteLaplaceMixtureDensity s w y :=
    fun y => (finiteLaplaceMixtureDensity_pos hs w hpos hw y).le
  have hprod : ∀ y, ENNReal.ofReal (finiteLaplaceMixtureDensity s w y) *
      gaussianPDF 0 v (-y + z) =
      ENNReal.ofReal (finiteLaplaceMixtureDensity s w y * gaussianPDFReal 0 v (z - y)) := by
    intro y
    rw [gaussianPDF, hshift y, ENNReal.ofReal_mul (hdenPos y)]
  rw [lintegral_congr hprod, ← ofReal_integral_eq_lintegral_ofReal
      (integrable_density_mul_gauss hpos hw z)
      (ae_of_all _ fun y => mul_nonneg (hdenPos y) (gaussianPDFReal_nonneg _ _ _))]
  exact congr_arg ENNReal.ofReal (integral_density_mul_gauss_eq hpos hw z)

theorem isProbabilityMeasure_laplaceGaussMixtureLaw (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) := by
  have : IsProbabilityMeasure (laplaceMixtureLaw s w) :=
    isProbabilityMeasure_laplaceMixtureLaw hs hpos hw
  unfold laplaceGaussMixtureLaw
  infer_instance

theorem lintegral_ofReal_convDensity_eq_one (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    ∫⁻ y, ENNReal.ofReal (finiteLaplaceGaussMixture v s w y) ∂(volume : Measure ℝ) = 1 := by
  have : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hlaw := laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw
  have huniv : laplaceGaussMixtureLaw v s w Set.univ = 1 := measure_univ
  rw [hlaw, withDensity_apply _ MeasurableSet.univ, setLIntegral_univ] at huniv
  exact huniv

theorem integrable_finiteLaplaceGaussMixture (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    Integrable (finiteLaplaceGaussMixture v s w) := by
  refine ⟨(continuous_finiteLaplaceGaussMixture (v := v) hpos).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal
      (ae_of_all _ fun y => (finiteLaplaceGaussMixture_pos hv hs hpos hw y).le)]
  rw [lintegral_ofReal_convDensity_eq_one hv hs hpos hw]
  exact ENNReal.one_lt_top

theorem integral_finiteLaplaceGaussMixture_eq_one (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    ∫ y, finiteLaplaceGaussMixture v s w y = 1 := by
  have hlin := lintegral_ofReal_convDensity_eq_one hv hs hpos hw
  have hint := integrable_finiteLaplaceGaussMixture hv hs hpos hw
  have hnn : ∀ᵐ y ∂(volume : Measure ℝ), 0 ≤ finiteLaplaceGaussMixture v s w y :=
    ae_of_all _ fun y => (finiteLaplaceGaussMixture_pos hv hs hpos hw y).le
  rw [← ofReal_integral_eq_lintegral_ofReal hint hnn, ← ENNReal.ofReal_one] at hlin
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun y => (finiteLaplaceGaussMixture_pos hv hs hpos hw y).le)
    zero_le_one).mp hlin

/-- `|y|` is integrable under the convolved mixture. -/
theorem integrable_abs_laplaceGaussMixtureLaw (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) :
    Integrable (fun y : ℝ => |y|) (laplaceGaussMixtureLaw v s w) := by
  have : IsProbabilityMeasure (laplaceMixtureLaw s w) :=
    isProbabilityMeasure_laplaceMixtureLaw hs hpos hw
  have hX := integrable_abs_laplaceMixtureLaw hs hpos hw
  have hZ : Integrable (fun z : ℝ => |z|) (gaussianReal 0 v) := by
    have hLp : MemLp id (1 : ℝ≥0∞) (gaussianReal 0 v) :=
      memLp_id_gaussianReal' 1 (by simp)
    have hint := hLp.integrable_norm_rpow (by simp : (1 : ℝ≥0∞) ≠ 0) (by simp)
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hint
  let μ := laplaceMixtureLaw s w
  let γ := gaussianReal 0 v
  have hprod : Integrable (fun p : ℝ × ℝ => |p.1 + p.2|) (μ.prod γ) := by
    refine Integrable.mono' ((hX.comp_fst γ).norm.add (hZ.comp_snd μ))
      ((continuous_abs.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable) ?_
    filter_upwards with p
    simp only [Real.norm_eq_abs, abs_abs]
    exact abs_add_le _ _
  have hmeas : AEStronglyMeasurable (fun y : ℝ => |y|) (laplaceGaussMixtureLaw v s w) :=
    continuous_abs.aestronglyMeasurable
  unfold laplaceGaussMixtureLaw Measure.conv at hmeas ⊢
  rw [integrable_map_measure hmeas (by fun_prop)]
  simpa [Function.comp_def] using hprod

theorem integrable_abs_mul_finiteLaplaceGaussMixture (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    Integrable fun y => |y| * finiteLaplaceGaussMixture v s w y := by
  have habs := integrable_abs_laplaceGaussMixtureLaw (v := v) hs hpos hw
  rw [laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw,
    integrable_withDensity_iff_integrable_smul' (measurable_ofReal_convDensity hpos)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)] at habs
  refine habs.congr ?_
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (finiteLaplaceGaussMixture_pos hv hs hpos hw y).le, smul_eq_mul,
    mul_comm]

lemma integrable_convDensity_mul_log (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w w' : ℝ → ℝ} (hw : isProbWeight s w) (hw' : isProbWeight s w') :
    Integrable fun y => finiteLaplaceGaussMixture v s w y *
      log (finiteLaplaceGaussMixture v s w' y) := by
  let bound : ℝ → ℝ := fun y =>
    finiteLaplaceGaussMixture v s w y * convLogEnvelope v s hs y
  have hp := integrable_finiteLaplaceGaussMixture hv hs hpos hw
  have habs := integrable_abs_mul_finiteLaplaceGaussMixture hv hs hpos hw
  have hbound : Integrable bound := by
    unfold bound convLogEnvelope
    have h1 : Integrable fun y =>
        finiteLaplaceGaussMixture v s w y * |log ((√(2 * π * (v : ℝ)))⁻¹)| :=
      hp.mul_const _
    have h2 : Integrable fun y =>
        finiteLaplaceGaussMixture v s w y * |log (convFloorConst v s hs)| :=
      hp.mul_const _
    have h3 : Integrable fun y =>
        finiteLaplaceGaussMixture v s w y * (s.max' hs * |y|) := by
      have hmul : (fun y => finiteLaplaceGaussMixture v s w y * (s.max' hs * |y|)) =
          fun y => s.max' hs * (|y| * finiteLaplaceGaussMixture v s w y) := by
        funext y; ring
      rw [hmul]
      exact habs.const_mul _
    have hsum : Integrable fun y =>
        finiteLaplaceGaussMixture v s w y * |log ((√(2 * π * (v : ℝ)))⁻¹)| +
          finiteLaplaceGaussMixture v s w y * |log (convFloorConst v s hs)| +
          finiteLaplaceGaussMixture v s w y * (s.max' hs * |y|) :=
      (h1.add h2).add h3
    refine hsum.congr ?_
    filter_upwards with y
    ring
  refine hbound.mono' ?_ ?_
  · exact ((continuous_finiteLaplaceGaussMixture (v := v) hpos).measurable.mul
      ((continuous_finiteLaplaceGaussMixture (v := v) hpos).measurable.log)).aestronglyMeasurable
  · refine ae_of_all volume fun y => ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (finiteLaplaceGaussMixture_pos hv hs hpos hw y).le]
    exact mul_le_mul_of_nonneg_left
      (abs_convLog_le_envelope hv hs hpos hw' y)
      (finiteLaplaceGaussMixture_pos hv hs hpos hw y).le

theorem convPopLogLik_eq_integral_density (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {wstar w : ℝ → ℝ}
    (hwstar : isProbWeight s wstar) (_hw : isProbWeight s w) :
    convPopLogLik v (laplaceGaussMixtureLaw v s wstar) s w =
      ∫ y, finiteLaplaceGaussMixture v s wstar y *
        log (finiteLaplaceGaussMixture v s w y) := by
  unfold convPopLogLik
  rw [laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hwstar,
    integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_convDensity hpos)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show (ENNReal.ofReal (finiteLaplaceGaussMixture v s wstar y)).toReal •
      log (finiteLaplaceGaussMixture v s w y) =
    finiteLaplaceGaussMixture v s wstar y * log (finiteLaplaceGaussMixture v s w y)
  rw [ENNReal.toReal_ofReal (finiteLaplaceGaussMixture_pos hv hs hpos hwstar y).le, smul_eq_mul]

/-- Under the convolved true mixture, every other probability weight has smaller or equal
population log-likelihood. -/
theorem convPopLogLik_le_of_wellSpecified (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {wstar w : ℝ → ℝ}
    (hwstar : isProbWeight s wstar) (hw : isProbWeight s w) :
    convPopLogLik v (laplaceGaussMixtureLaw v s wstar) s w ≤
      convPopLogLik v (laplaceGaussMixtureLaw v s wstar) s wstar := by
  let p : ℝ → ℝ := finiteLaplaceGaussMixture v s wstar
  let q : ℝ → ℝ := finiteLaplaceGaussMixture v s w
  have hp : ∀ y, 0 < p y := fun y => finiteLaplaceGaussMixture_pos hv hs hpos hwstar y
  have hq : ∀ y, 0 < q y := fun y => finiteLaplaceGaussMixture_pos hv hs hpos hw y
  have hintp := integrable_finiteLaplaceGaussMixture hv hs hpos hwstar
  have hintq := integrable_finiteLaplaceGaussMixture hv hs hpos hw
  have hp1 := integral_finiteLaplaceGaussMixture_eq_one hv hs hpos hwstar
  have hq1 := integral_finiteLaplaceGaussMixture_eq_one hv hs hpos hw
  have hplogq := integrable_convDensity_mul_log hv hs hpos hwstar hw
  have hplogp := integrable_convDensity_mul_log hv hs hpos hwstar hwstar
  have hpoint : ∀ y, p y * log (q y / p y) ≤ q y - p y := by
    intro y
    have hlog := log_le_sub_one_of_pos (div_pos (hq y) (hp y))
    have hmul := mul_le_mul_of_nonneg_left hlog (hp y).le
    have hcancel : p y * (q y / p y - 1) = q y - p y := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (hp y).ne']
    linarith
  have hintKL : Integrable fun y => p y * log (q y / p y) := by
    have hrepr : (fun y => p y * log (q y / p y)) =
        fun y => p y * log (q y) - p y * log (p y) := by
      funext y
      rw [log_div (hq y).ne' (hp y).ne']
      ring
    rw [hrepr]
    exact hplogq.sub hplogp
  have hintDiff : Integrable fun y => q y - p y := hintq.sub hintp
  have hle : ∫ y, p y * log (q y / p y) ≤ ∫ y, q y - p y :=
    integral_mono hintKL hintDiff hpoint
  have hrhs : ∫ y, q y - p y = 0 := by
    rw [integral_sub hintq hintp, hq1, hp1, sub_self]
  have hKL : ∫ y, p y * log (q y / p y) ≤ 0 := hle.trans_eq hrhs
  have hsplit : ∫ y, p y * log (q y / p y) =
      (∫ y, p y * log (q y)) - (∫ y, p y * log (p y)) := by
    have hrepr : (fun y => p y * log (q y / p y)) =
        fun y => p y * log (q y) - p y * log (p y) := by
      funext y
      rw [log_div (hq y).ne' (hp y).ne']
      ring
    rw [hrepr]
    exact integral_sub hplogq hplogp
  rw [convPopLogLik_eq_integral_density hv hs hpos hwstar hw,
    convPopLogLik_eq_integral_density hv hs hpos hwstar hwstar, ← sub_nonpos]
  rw [← hsplit]
  exact hKL

/-- Equal convolved population log-likelihoods force the weights to agree in `ℓ¹`. -/
theorem l1On_eq_zero_of_convPopLogLik_eq (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {wstar w : ℝ → ℝ}
    (hwstar : isProbWeight s wstar) (hw : isProbWeight s w)
    (heq : convPopLogLik v (laplaceGaussMixtureLaw v s wstar) s w =
      convPopLogLik v (laplaceGaussMixtureLaw v s wstar) s wstar) :
    l1On s w wstar = 0 := by
  let p : ℝ → ℝ := finiteLaplaceGaussMixture v s wstar
  let q : ℝ → ℝ := finiteLaplaceGaussMixture v s w
  have hp : ∀ y, 0 < p y := fun y => finiteLaplaceGaussMixture_pos hv hs hpos hwstar y
  have hq : ∀ y, 0 < q y := fun y => finiteLaplaceGaussMixture_pos hv hs hpos hw y
  have hintp := integrable_finiteLaplaceGaussMixture hv hs hpos hwstar
  have hintq := integrable_finiteLaplaceGaussMixture hv hs hpos hw
  have hp1 := integral_finiteLaplaceGaussMixture_eq_one hv hs hpos hwstar
  have hq1 := integral_finiteLaplaceGaussMixture_eq_one hv hs hpos hw
  have hplogq := integrable_convDensity_mul_log hv hs hpos hwstar hw
  have hplogp := integrable_convDensity_mul_log hv hs hpos hwstar hwstar
  have hIntEq : ∫ y, p y * log (q y) = ∫ y, p y * log (p y) := by
    rw [← convPopLogLik_eq_integral_density hv hs hpos hwstar hw,
      ← convPopLogLik_eq_integral_density hv hs hpos hwstar hwstar, heq]
  have hKL0 : ∫ y, p y * log (q y / p y) = 0 := by
    have hrepr : (fun y => p y * log (q y / p y)) =
        fun y => p y * log (q y) - p y * log (p y) := by
      funext y
      rw [log_div (hq y).ne' (hp y).ne']
      ring
    rw [hrepr, integral_sub hplogq hplogp, hIntEq, sub_self]
  have hDiff0 : ∫ y, q y - p y = 0 := by
    rw [integral_sub hintq hintp, hq1, hp1, sub_self]
  let g : ℝ → ℝ := fun y => (q y - p y) - p y * log (q y / p y)
  have hgInt : Integrable g := (hintq.sub hintp).sub (by
    have hrepr : (fun y => p y * log (q y / p y)) =
        fun y => p y * log (q y) - p y * log (p y) := by
      funext y
      rw [log_div (hq y).ne' (hp y).ne']
      ring
    rw [show (fun y => p y * log (q y / p y)) = _ from hrepr]
    exact hplogq.sub hplogp)
  have hg0 : ∫ y, g y = 0 := by
    have hKL : Integrable fun y => p y * log (q y / p y) := by
      have hrepr : (fun y => p y * log (q y / p y)) =
          fun y => p y * log (q y) - p y * log (p y) := by
        funext y
        rw [log_div (hq y).ne' (hp y).ne']
        ring
      rw [hrepr]
      exact hplogq.sub hplogp
    have hge : ∫ y, (q y - p y) - p y * log (q y / p y) =
        (∫ y, q y - p y) - (∫ y, p y * log (q y / p y)) :=
      integral_sub (hintq.sub hintp) hKL
    have hgint : ∫ y, g y = ∫ y, (q y - p y) - p y * log (q y / p y) := by
      apply integral_congr_ae
      filter_upwards with y
      simp [g]
    rw [hgint, hge, hDiff0, hKL0, sub_self]
  have hgCont : Continuous g := by
    have hpCont : Continuous p := continuous_finiteLaplaceGaussMixture hpos
    have hqCont : Continuous q := continuous_finiteLaplaceGaussMixture hpos
    have hratio : Continuous fun y => q y / p y :=
      hqCont.div hpCont fun y => (hp y).ne'
    have hlog : Continuous fun y => log (q y / p y) :=
      hratio.log fun y => (div_pos (hq y) (hp y)).ne'
    exact (hqCont.sub hpCont).sub (hpCont.mul hlog)
  have hgNn : ∀ y, 0 ≤ g y := by
    intro y
    have hlog := log_le_sub_one_of_pos (div_pos (hq y) (hp y))
    have hmul := mul_le_mul_of_nonneg_left hlog (hp y).le
    have hcancel : p y * (q y / p y - 1) = q y - p y := by
      rw [mul_sub, mul_one, mul_div_cancel₀ _ (hp y).ne']
    have : p y * log (q y / p y) ≤ q y - p y := by linarith
    linarith
  have hgZero : g = 0 :=
    eq_zero_of_integral_eq_zero_of_continuous_nonneg hgCont hgNn hgInt hg0
  have hden : ∀ y, q y = p y := by
    intro y
    have hgy : g y = 0 := congrFun hgZero y
    have hrepr : g y = p y * (q y / p y - 1 - log (q y / p y)) := by
      have hcancel : p y * (q y / p y - 1) = q y - p y := by
        rw [mul_sub, mul_one, mul_div_cancel₀ _ (hp y).ne']
      simp only [g]
      rw [← hcancel]
      ring
    rw [hrepr] at hgy
    have hgap : q y / p y - 1 - log (q y / p y) = 0 :=
      (mul_eq_zero.mp hgy).resolve_left (hp y).ne'
    have hratio : q y / p y = 1 :=
      (logGap_eq_zero_iff (div_pos (hq y) (hp y))).mp hgap
    exact (div_eq_one_iff_eq (hp y).ne').mp hratio
  have hwt := finiteLaplaceGaussMixture_weight_unique (v := v) s w wstar hv hpos hden
  unfold l1On
  exact sum_eq_zero fun lam hlam => by simp [hwt lam hlam]

theorem convPopLogLik_eq_of_l1On_eq_zero {Q : Measure ℝ} {w w' : ℝ → ℝ}
    (hl1 : l1On s w w' = 0) :
    convPopLogLik v Q s w = convPopLogLik v Q s w' := by
  have hagree : ∀ lam ∈ s, w lam = w' lam := by
    have hsum :=
      (sum_eq_zero_iff_of_nonneg fun lam (_ : lam ∈ s) => abs_nonneg (w lam - w' lam)).mp hl1
    intro lam hlam
    exact sub_eq_zero.mp (abs_eq_zero.mp (hsum lam hlam))
  have hden : ∀ y, finiteLaplaceGaussMixture v s w y = finiteLaplaceGaussMixture v s w' y := by
    intro y
    unfold finiteLaplaceGaussMixture
    exact sum_congr rfl fun lam hlam => by rw [hagree lam hlam]
  simp only [convPopLogLik, hden]

/-- Under the convolved true mixture, the population log-likelihood separates probability
weights exactly by `ℓ¹` distance. -/
theorem convPopLogLik_eq_iff_l1On_eq_zero (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {wstar w : ℝ → ℝ}
    (hwstar : isProbWeight s wstar) (hw : isProbWeight s w) :
    convPopLogLik v (laplaceGaussMixtureLaw v s wstar) s w =
      convPopLogLik v (laplaceGaussMixtureLaw v s wstar) s wstar ↔
        l1On s w wstar = 0 := by
  constructor
  · exact l1On_eq_zero_of_convPopLogLik_eq hv hs hpos hwstar hw
  · intro hl1
    exact convPopLogLik_eq_of_l1On_eq_zero (v := v) (Q := laplaceGaussMixtureLaw v s wstar) hl1

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
