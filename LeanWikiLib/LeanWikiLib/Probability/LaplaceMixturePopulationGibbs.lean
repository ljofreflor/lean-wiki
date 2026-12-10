/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceMixtureUniformLLN
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real

/-!
# Well-specified Gibbs inequality for a finite Laplace mixture

The population log-likelihood is the integral of `log f_w` against a probability
measure `Q`. When `Q` is the law of a probability weight `w*` on a finite grid of
positive Laplace rates, Gibbs' inequality `log t ≤ t - 1` says that `w*` maximizes
that integral. Equality holds only when the two mixture densities agree, and a
finite Laplace mixture is determined by its density, so the `ℓ¹` distance is zero.

The argument does not integrate `exp((λ_max − λ_min)|x|)` and does not use
`(H − L)² / (4n) < 1`.
-/

namespace LeanWikiLib.Probability.LaplaceMixtureIdentifiability

open Real Filter Finset MeasureTheory Metric Set
open scoped Topology ENNReal

noncomputable section

open Classical

variable {s : Finset ℝ}

/-- Law of a finite Laplace mixture, as a density with respect to Lebesgue measure. -/
def laplaceMixtureLaw (s : Finset ℝ) (w : ℝ → ℝ) : Measure ℝ :=
  volume.withDensity fun y => ENNReal.ofReal (finiteLaplaceMixtureDensity s w y)

lemma integrable_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable fun y : ℝ => exp (-a * |y|) := by
  have hIoi : IntegrableOn (fun y : ℝ => exp (-a * |y|)) (Ioi 0) := by
    refine (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr ha) 0).congr_fun ?_ measurableSet_Ioi
    intro y hy
    show exp (-a * y) = exp (-a * |y|)
    rw [abs_of_pos (mem_Ioi.mp hy)]
  have hIic : IntegrableOn (fun y : ℝ => exp (-a * |y|)) (Iic 0) := by
    refine (integrableOn_exp_mul_Iic ha 0).congr_fun ?_ measurableSet_Iic
    intro y hy
    show exp (a * y) = exp (-a * |y|)
    rw [abs_of_nonpos (mem_Iic.mp hy), neg_mul_neg]
  rw [← integrableOn_univ]
  have huniv : Set.Ioi (0 : ℝ) ∪ Set.Iic 0 = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iic, Set.mem_univ, iff_true]
    by_cases hy : 0 < y
    · exact Or.inl hy
    · exact Or.inr (le_of_not_gt hy)
  rw [← huniv]
  exact hIoi.union hIic

lemma integrable_abs_mul_exp_neg_abs {a : ℝ} (ha : 0 < a) :
    Integrable fun y : ℝ => |y| * exp (-a * |y|) := by
  let f : ℝ → ℝ := fun y => |y| * exp (-a * |y|)
  have hIoi : IntegrableOn f (Set.Ioi 0) := by
    have h := integrableOn_rpow_mul_exp_neg_mul_rpow (p := (1 : ℝ)) (s := (1 : ℝ)) (b := a)
      (by norm_num : (-1 : ℝ) < 1) one_pos ha
    refine h.congr_fun (fun y hy => ?_) measurableSet_Ioi
    show y ^ (1 : ℝ) * exp (-a * y ^ (1 : ℝ)) = f y
    simp [f, abs_of_pos (Set.mem_Ioi.mp hy), Real.rpow_one]
  have hIio : IntegrableOn f (Set.Iio 0) := by
    have hiff :=
      (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (f := f) (s := Set.Ioi (0 : ℝ)) (Homeomorph.neg ℝ).measurableEmbedding
    have hpre : Neg.neg ⁻¹' Set.Ioi (0 : ℝ) = Set.Iio 0 := by
      ext y
      simp only [Set.mem_preimage, Set.mem_Ioi, Set.mem_Iio, neg_pos]
    have heven : f ∘ Neg.neg = f := by
      funext y
      simp [f, abs_neg]
    rw [← hpre, ← heven]
    exact hiff.mpr hIoi
  have h0 : IntegrableOn f {(0 : ℝ)} := by
    rw [integrableOn_singleton_iff]
    exact Or.inr (by simp)
  have hIic : IntegrableOn f (Set.Iic 0) := by
    have hunion : Set.Iio (0 : ℝ) ∪ {(0 : ℝ)} = Set.Iic 0 := by
      ext y
      simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Iic]
      exact le_iff_lt_or_eq.symm
    rw [← hunion]
    exact hIio.union h0
  rw [← integrableOn_univ]
  have huniv : Set.Ioi (0 : ℝ) ∪ Set.Iic 0 = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iic, Set.mem_univ, iff_true]
    by_cases hy : 0 < y
    · exact Or.inl hy
    · exact Or.inr (le_of_not_gt hy)
  rw [← huniv]
  exact hIoi.union hIic

lemma integrable_laplaceRateKernel {lam : ℝ} (hlam : 0 < lam) :
    Integrable (laplaceRateKernel lam) := by
  refine ((integrable_exp_neg_abs hlam).const_mul (lam / 2)).congr ?_
  filter_upwards with y
  unfold laplaceRateKernel
  rw [neg_mul]

/-- A positive-rate Laplace density integrates to one. -/
theorem integral_laplaceRateKernel_eq_one {lam : ℝ} (hlam : 0 < lam) :
    ∫ y, laplaceRateKernel lam y = 1 := by
  have hint := integrable_laplaceRateKernel hlam
  have hIoi : ∫ y in Ioi 0, laplaceRateKernel lam y = 1 / 2 := by
    have hEq : ∫ y in Ioi 0, laplaceRateKernel lam y =
        ∫ y in Ioi 0, (lam / 2) * exp (-lam * y) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      unfold laplaceRateKernel
      rw [abs_of_pos hy]
    rw [hEq, integral_const_mul]
    have hexp := integral_exp_mul_Ioi (a := -lam) (neg_lt_zero.mpr hlam) 0
    rw [hexp]
    have hsimp : -exp ((-lam) * 0) / (-lam) = 1 / lam := by
      rw [mul_zero, exp_zero, neg_div_neg_eq, one_div]
    rw [hsimp]
    field_simp [hlam.ne']
  have hIic : ∫ y in Iic 0, laplaceRateKernel lam y = 1 / 2 := by
    have hEq : ∫ y in Iic 0, laplaceRateKernel lam y =
        ∫ y in Iic 0, (lam / 2) * exp (lam * y) := by
      refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      unfold laplaceRateKernel
      rw [abs_of_nonpos hy, neg_mul_neg]
    rw [hEq, integral_const_mul]
    have hexp := integral_exp_mul_Iic hlam 0
    rw [hexp, mul_zero, exp_zero, one_div]
    field_simp [hlam.ne']
  have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iic 0) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy1 hy2
    exact not_le_of_gt (show (0 : ℝ) < y from Set.mem_Ioi.mp hy1)
      (show y ≤ (0 : ℝ) from Set.mem_Iic.mp hy2)
  have huniv : Set.Ioi (0 : ℝ) ∪ Set.Iic 0 = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iic, Set.mem_univ, iff_true]
    by_cases hy : 0 < y
    · exact Or.inl hy
    · exact Or.inr (le_of_not_gt hy)
  have hsplit := setIntegral_union hdisj measurableSet_Iic hint.integrableOn hint.integrableOn
  calc
    ∫ y, laplaceRateKernel lam y
        = ∫ y in Ioi 0 ∪ Iic 0, laplaceRateKernel lam y := by
          rw [huniv, setIntegral_univ]
    _ = (∫ y in Ioi 0, laplaceRateKernel lam y) +
          ∫ y in Iic 0, laplaceRateKernel lam y := hsplit
    _ = 1 / 2 + 1 / 2 := by rw [hIoi, hIic]
    _ = 1 := by norm_num

/-- Every probability mixture is bounded by the slowest exponential tail. -/
theorem finiteLaplaceMixtureDensity_le_expTail (hs : s.Nonempty) (w : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w) (y : ℝ) :
    finiteLaplaceMixtureDensity s w y ≤
      (s.max' hs / 2) * exp (-s.min' hs * |y|) := by
  classical
  have hker : ∀ lam ∈ s,
      laplaceRateKernel lam y ≤ (s.max' hs / 2) * exp (-s.min' hs * |y|) := by
    intro lam hlam
    unfold laplaceRateKernel
    have hcoe : lam / 2 ≤ s.max' hs / 2 := by
      gcongr
      exact le_max' _ _ hlam
    have hexp : exp (-lam * |y|) ≤ exp (-s.min' hs * |y|) := by
      rw [exp_le_exp]
      have hy : 0 ≤ |y| := abs_nonneg y
      nlinarith [min'_le s lam hlam, hy]
    exact mul_le_mul hcoe hexp (exp_pos _).le
      (div_nonneg (max'_pos_of_rate hs hpos).le zero_le_two)
  unfold finiteLaplaceMixtureDensity
  have hsum : ∑ lam ∈ s, w lam * laplaceRateKernel lam y ≤
      ∑ lam ∈ s, w lam * ((s.max' hs / 2) * exp (-s.min' hs * |y|)) :=
    sum_le_sum fun lam hlam =>
      mul_le_mul_of_nonneg_left (hker lam hlam) (hw.1 lam hlam)
  have hleft : ∑ lam ∈ s, w lam * ((s.max' hs / 2) * exp (-s.min' hs * |y|)) =
      (s.max' hs / 2) * exp (-s.min' hs * |y|) := by
    rw [← sum_mul, hw.2, one_mul]
  exact hsum.trans (le_of_eq hleft)

theorem integrable_finiteLaplaceMixtureDensity (hs : s.Nonempty) (w : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w) :
    Integrable (finiteLaplaceMixtureDensity s w) := by
  refine Integrable.mono'
    ((integrable_exp_neg_abs (min'_pos_of_rate hs hpos)).const_mul (s.max' hs / 2))
    (continuous_finiteLaplaceMixtureDensity w).aestronglyMeasurable ?_
  refine ae_of_all volume fun y => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (finiteLaplaceMixtureDensity_pos hs w hpos hw y).le]
  exact finiteLaplaceMixtureDensity_le_expTail hs w hpos hw y

theorem integrable_abs_mul_finiteLaplaceMixtureDensity (hs : s.Nonempty) (w : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w) :
    Integrable fun y => |y| * finiteLaplaceMixtureDensity s w y := by
  refine Integrable.mono'
    ((integrable_abs_mul_exp_neg_abs (min'_pos_of_rate hs hpos)).const_mul (s.max' hs / 2))
    ((measurable_id.norm.mul
      (continuous_finiteLaplaceMixtureDensity w).measurable).aestronglyMeasurable) ?_
  refine ae_of_all volume fun y => ?_
  rw [Real.norm_eq_abs]
  have hnn : 0 ≤ |y| * finiteLaplaceMixtureDensity s w y :=
    mul_nonneg (abs_nonneg y) (finiteLaplaceMixtureDensity_pos hs w hpos hw y).le
  rw [abs_of_nonneg hnn]
  have hden := finiteLaplaceMixtureDensity_le_expTail hs w hpos hw y
  have hy : 0 ≤ |y| := abs_nonneg y
  calc
    |y| * finiteLaplaceMixtureDensity s w y
        ≤ |y| * ((s.max' hs / 2) * exp (-s.min' hs * |y|)) :=
          mul_le_mul_of_nonneg_left hden hy
    _ = (s.max' hs / 2) * (|y| * exp (-s.min' hs * |y|)) := by ring

/-- A probability weight on positive rates induces a probability density. -/
theorem integral_finiteLaplaceMixtureDensity_eq_one (w : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w) :
    ∫ y, finiteLaplaceMixtureDensity s w y = 1 := by
  classical
  unfold finiteLaplaceMixtureDensity
  rw [integral_finsetSum _ fun lam hlam =>
    (integrable_laplaceRateKernel (hpos lam hlam)).const_mul (w lam)]
  have hterm : ∀ lam ∈ s, ∫ y, w lam * laplaceRateKernel lam y = w lam := by
    intro lam hlam
    rw [integral_const_mul, integral_laplaceRateKernel_eq_one (hpos lam hlam), mul_one]
  rw [sum_congr rfl hterm]
  exact hw.2

theorem isProbabilityMeasure_laplaceMixtureLaw (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) :
    IsProbabilityMeasure (laplaceMixtureLaw s w) := by
  rw [isProbabilityMeasure_iff]
  unfold laplaceMixtureLaw
  rw [withDensity_apply _ MeasurableSet.univ, setLIntegral_univ]
  rw [← ofReal_integral_eq_lintegral_ofReal
      (integrable_finiteLaplaceMixtureDensity hs w hpos hw)
      (ae_of_all _ fun y => (finiteLaplaceMixtureDensity_pos hs w hpos hw y).le)]
  rw [integral_finiteLaplaceMixtureDensity_eq_one w hpos hw]
  simp

lemma measurable_ofReal_density (w : ℝ → ℝ) :
    Measurable fun y => ENNReal.ofReal (finiteLaplaceMixtureDensity s w y) :=
  ENNReal.measurable_ofReal.comp (continuous_finiteLaplaceMixtureDensity w).measurable

/-- `|y|` is integrable under a finite positive-rate Laplace mixture. -/
theorem integrable_abs_laplaceMixtureLaw (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) :
    Integrable (fun y : ℝ => |y|) (laplaceMixtureLaw s w) := by
  unfold laplaceMixtureLaw
  rw [integrable_withDensity_iff_integrable_smul' (measurable_ofReal_density w)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine (integrable_abs_mul_finiteLaplaceMixtureDensity hs w hpos hw).congr ?_
  filter_upwards with y
  rw [ENNReal.toReal_ofReal (finiteLaplaceMixtureDensity_pos hs w hpos hw y).le, smul_eq_mul,
    mul_comm]

/-- The population log-likelihood is the Lebesgue integral against the true density. -/
theorem popLogLik_eq_integral_density (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {wstar w : ℝ → ℝ} (hwstar : isProbWeight s wstar) (_hw : isProbWeight s w) :
    popLogLik (laplaceMixtureLaw s wstar) s w =
      ∫ y, finiteLaplaceMixtureDensity s wstar y *
        log (finiteLaplaceMixtureDensity s w y) := by
  unfold popLogLik laplaceMixtureLaw
  rw [integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_density wstar)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  show (ENNReal.ofReal (finiteLaplaceMixtureDensity s wstar y)).toReal •
      log (finiteLaplaceMixtureDensity s w y) =
    finiteLaplaceMixtureDensity s wstar y * log (finiteLaplaceMixtureDensity s w y)
  rw [ENNReal.toReal_ofReal (finiteLaplaceMixtureDensity_pos hs wstar hpos hwstar y).le,
    smul_eq_mul]

lemma integrable_density_mul_log (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w w' : ℝ → ℝ} (hw : isProbWeight s w) (hw' : isProbWeight s w') :
    Integrable fun y => finiteLaplaceMixtureDensity s w y *
      log (finiteLaplaceMixtureDensity s w' y) := by
  let bound : ℝ → ℝ := fun y =>
    finiteLaplaceMixtureDensity s w y * logEnvelope s hs y
  have hbound : Integrable bound := by
    unfold bound logEnvelope
    have hp := integrable_finiteLaplaceMixtureDensity hs w hpos hw
    have habs := integrable_abs_mul_finiteLaplaceMixtureDensity hs w hpos hw
    have h1 : Integrable fun y =>
        finiteLaplaceMixtureDensity s w y * |log (s.max' hs / 2)| :=
      hp.mul_const _
    have h2 : Integrable fun y =>
        finiteLaplaceMixtureDensity s w y * |log (s.min' hs / 2)| :=
      hp.mul_const _
    have h3 : Integrable fun y =>
        finiteLaplaceMixtureDensity s w y * (s.max' hs * |y|) := by
      have hmul : (fun y => finiteLaplaceMixtureDensity s w y * (s.max' hs * |y|)) =
          fun y => s.max' hs * (|y| * finiteLaplaceMixtureDensity s w y) := by
        funext y; ring
      rw [hmul]
      exact habs.const_mul _
    have hsum : Integrable fun y =>
        finiteLaplaceMixtureDensity s w y * |log (s.max' hs / 2)| +
          finiteLaplaceMixtureDensity s w y * |log (s.min' hs / 2)| +
          finiteLaplaceMixtureDensity s w y * (s.max' hs * |y|) :=
      (h1.add h2).add h3
    refine hsum.congr ?_
    filter_upwards with y
    ring
  refine hbound.mono' ?_ ?_
  · exact ((continuous_finiteLaplaceMixtureDensity w).measurable.mul
      (measurable_log_density w')).aestronglyMeasurable
  · refine ae_of_all volume fun y => ?_
    rw [Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (finiteLaplaceMixtureDensity_pos hs w hpos hw y).le]
    exact mul_le_mul_of_nonneg_left
      (abs_log_density_le_envelope hs w' hpos hw' y)
      (finiteLaplaceMixtureDensity_pos hs w hpos hw y).le

/-- A continuous nonnegative integrand with integral zero vanishes everywhere.
The comparison uses the positive Lebesgue length of a small interval, not an
open-positivity typeclass. -/
lemma eq_zero_of_integral_eq_zero_of_continuous_nonneg {f : ℝ → ℝ}
    (hf : Continuous f) (hnn : ∀ y, 0 ≤ f y) (hint : Integrable f)
    (h0 : ∫ y, f y = 0) : f = 0 := by
  funext y0
  by_contra hy
  have hpos : 0 < f y0 := lt_of_le_of_ne (hnn y0) (Ne.symm hy)
  obtain ⟨δ, hδ, hball⟩ := Metric.continuous_iff.mp hf y0 (f y0 / 2) (half_pos hpos)
  set t : Set ℝ := Ioo (y0 - δ) (y0 + δ)
  have hlow : ∀ y ∈ t, f y0 / 2 ≤ f y := by
    intro y hy
    have hdist : dist y y0 < δ := by
      rw [Real.dist_eq, abs_lt]
      exact ⟨by linarith [mem_Ioo.mp hy], by linarith [mem_Ioo.mp hy]⟩
    have hclose := hball y hdist
    rw [Real.dist_eq, abs_lt] at hclose
    linarith
  have hconstInt : IntegrableOn (fun _ : ℝ => f y0 / 2) t := by
    refine integrableOn_const ?_
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_ne_top
  have hfInt : IntegrableOn f t := hint.integrableOn
  have hmono : ∫ y in t, f y0 / 2 ≤ ∫ y in t, f y :=
    setIntegral_mono_on hconstInt hfInt measurableSet_Ioo hlow
  have hlen : volume.real t = 2 * δ := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith : (0 : ℝ) ≤ (y0 + δ) - (y0 - δ))]
    ring
  have hconstPos : 0 < ∫ y in t, f y0 / 2 := by
    rw [setIntegral_const, hlen]
    have : (2 * δ) * (f y0 / 2) = δ * f y0 := by ring
    -- `a • b = a * b` on `ℝ`.
    simpa [this] using mul_pos hδ hpos
  have hset : 0 < ∫ y in t, f y := hconstPos.trans_le hmono
  have hle : ∫ y in t, f y ≤ ∫ y, f y :=
    setIntegral_le_integral hint (ae_of_all _ hnn)
  linarith

lemma logGap_nonneg {t : ℝ} (ht : 0 < t) : 0 ≤ t - 1 - log t := by
  linarith [log_le_sub_one_of_pos ht]

lemma logGap_eq_zero_iff {t : ℝ} (ht : 0 < t) : t - 1 - log t = 0 ↔ t = 1 := by
  constructor
  · intro h
    by_contra hne
    linarith [log_lt_sub_one_of_pos ht hne]
  · intro h
    simp [h, log_one]

/-- Gibbs: under the true mixture, every other probability weight has smaller
or equal population log-likelihood. -/
theorem popLogLik_le_of_wellSpecified (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {wstar w : ℝ → ℝ} (hwstar : isProbWeight s wstar) (hw : isProbWeight s w) :
    popLogLik (laplaceMixtureLaw s wstar) s w ≤
      popLogLik (laplaceMixtureLaw s wstar) s wstar := by
  let p : ℝ → ℝ := finiteLaplaceMixtureDensity s wstar
  let q : ℝ → ℝ := finiteLaplaceMixtureDensity s w
  have hp : ∀ y, 0 < p y := fun y => finiteLaplaceMixtureDensity_pos hs wstar hpos hwstar y
  have hq : ∀ y, 0 < q y := fun y => finiteLaplaceMixtureDensity_pos hs w hpos hw y
  have hintp := integrable_finiteLaplaceMixtureDensity hs wstar hpos hwstar
  have hintq := integrable_finiteLaplaceMixtureDensity hs w hpos hw
  have hp1 := integral_finiteLaplaceMixtureDensity_eq_one wstar hpos hwstar
  have hq1 := integral_finiteLaplaceMixtureDensity_eq_one w hpos hw
  have hplogq := integrable_density_mul_log hs hpos hwstar hw
  have hplogp := integrable_density_mul_log hs hpos hwstar hwstar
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
  rw [popLogLik_eq_integral_density hs hpos hwstar hw,
    popLogLik_eq_integral_density hs hpos hwstar hwstar, ← sub_nonpos]
  rw [← hsplit]
  exact hKL

/-- Equal population log-likelihoods under the true mixture force the weights
to agree in `ℓ¹`. -/
theorem l1On_eq_zero_of_popLogLik_eq (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {wstar w : ℝ → ℝ} (hwstar : isProbWeight s wstar) (hw : isProbWeight s w)
    (heq : popLogLik (laplaceMixtureLaw s wstar) s w =
      popLogLik (laplaceMixtureLaw s wstar) s wstar) :
    l1On s w wstar = 0 := by
  let p : ℝ → ℝ := finiteLaplaceMixtureDensity s wstar
  let q : ℝ → ℝ := finiteLaplaceMixtureDensity s w
  have hp : ∀ y, 0 < p y := fun y => finiteLaplaceMixtureDensity_pos hs wstar hpos hwstar y
  have hq : ∀ y, 0 < q y := fun y => finiteLaplaceMixtureDensity_pos hs w hpos hw y
  have hintp := integrable_finiteLaplaceMixtureDensity hs wstar hpos hwstar
  have hintq := integrable_finiteLaplaceMixtureDensity hs w hpos hw
  have hp1 := integral_finiteLaplaceMixtureDensity_eq_one wstar hpos hwstar
  have hq1 := integral_finiteLaplaceMixtureDensity_eq_one w hpos hw
  have hplogq := integrable_density_mul_log hs hpos hwstar hw
  have hplogp := integrable_density_mul_log hs hpos hwstar hwstar
  have hIntEq : ∫ y, p y * log (q y) = ∫ y, p y * log (p y) := by
    rw [← popLogLik_eq_integral_density hs hpos hwstar hw,
      ← popLogLik_eq_integral_density hs hpos hwstar hwstar, heq]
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
    have hpCont : Continuous p := continuous_finiteLaplaceMixtureDensity wstar
    have hqCont : Continuous q := continuous_finiteLaplaceMixtureDensity w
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
  have hwt := finiteLaplaceMixtureDensity_weight_unique s w wstar hpos hden
  unfold l1On
  exact sum_eq_zero fun lam hlam => by simp [hwt lam hlam]

theorem popLogLik_eq_of_l1On_eq_zero {Q : Measure ℝ} {w w' : ℝ → ℝ}
    (hl1 : l1On s w w' = 0) : popLogLik Q s w = popLogLik Q s w' := by
  have hagree : ∀ lam ∈ s, w lam = w' lam := by
    have hsum :=
      (sum_eq_zero_iff_of_nonneg fun lam (_ : lam ∈ s) => abs_nonneg (w lam - w' lam)).mp hl1
    intro lam hlam
    exact sub_eq_zero.mp (abs_eq_zero.mp (hsum lam hlam))
  exact popLogLik_congr_on hagree

/-- Under the true mixture, the population log-likelihood separates probability
weights exactly by `ℓ¹` distance. -/
theorem popLogLik_eq_iff_l1On_eq_zero (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {wstar w : ℝ → ℝ} (hwstar : isProbWeight s wstar) (hw : isProbWeight s w) :
    popLogLik (laplaceMixtureLaw s wstar) s w =
      popLogLik (laplaceMixtureLaw s wstar) s wstar ↔
        l1On s w wstar = 0 := by
  constructor
  · exact l1On_eq_zero_of_popLogLik_eq hs hpos hwstar hw
  · intro hl1
    exact popLogLik_eq_of_l1On_eq_zero (Q := laplaceMixtureLaw s wstar) hl1

/-- Sample NPMLE consistency for a well-specified finite Laplace mixture.
Uniqueness of the population maximizer is the Gibbs theorem above, not a hypothesis. -/
theorem tendsto_measureReal_exists_farSampleMax_of_wellSpecified
    (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (laplaceMixtureLaw s wstar)).real
        {x | ∃ w, IsSampleMax s n x w ∧ ε ≤ l1On s w wstar})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (laplaceMixtureLaw s wstar) :=
    isProbabilityMeasure_laplaceMixtureLaw hs hpos hwstar
  exact tendsto_measureReal_exists_farSampleMax hs hpos
    (integrable_abs_laplaceMixtureLaw hs hpos hwstar) wstar hwstar
    (fun w hw => popLogLik_le_of_wellSpecified hs hpos hwstar hw)
    (fun w hw heq => l1On_eq_zero_of_popLogLik_eq hs hpos hwstar hw heq) hε

end

end LeanWikiLib.Probability.LaplaceMixtureIdentifiability
