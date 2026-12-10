/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussianConvolution
import LeanWikiLib.Probability.LaplaceMixturePopulationGibbs
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Group.Convolution
import Mathlib.MeasureTheory.Group.IntegralConvolution

/-!
# The unconvolved NPMLE criterion is misspecified for a Gaussian pilot

`sampleNpmle` maximizes the average log of the Laplace mixture density `f_w`.
That population criterion has unique maximizer `w*` when the marginal is
`f_{w*}` itself. The orthogonal pilot is the Gaussian convolution of that
mixture. On the two-point grid `{1, 3}` with equal weights and noise variance
`100`, the pure slow rate has strictly larger population log-likelihood than
the true weight. The true weight is therefore not a maximizer, and the
existing selector theorem does not send `sampleNpmle` to the pilot's mixing
weights.

The comparison is an integral of the bounded log-density ratio against the
product of the Laplace mixture and an independent `N(0, 100)`. It does not
integrate `exp((λ_max − λ_min)|x|)` and does not use `(H − L)² / (4n) < 1`.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real Filter MeasureTheory ProbabilityTheory Set
set_option linter.style.haveILetI false
open scoped Topology ENNReal NNReal

noncomputable section

set_option linter.style.openClassical false
open Classical

local instance : DecidableEq ℝ := Classical.decEq ℝ

/-- Rate grid for the two-point counterexample. -/
def misspecGrid : Finset ℝ := {1, 3}

/-- Equal weights on `{1, 3}`. -/
def misspecTrue : ℝ → ℝ :=
  fun lam => if lam = 1 then 1 / 2 else if lam = 3 then 1 / 2 else 0

/-- All mass on the slow rate `1`. -/
def misspecSlow : ℝ → ℝ :=
  fun lam => if lam = 1 then 1 else 0

/-- Pilot noise variance. -/
def misspecVar : ℝ≥0 := 100

lemma misspecGrid_nonempty : misspecGrid.Nonempty := by
  unfold misspecGrid
  exact ⟨1, by simp⟩

lemma misspecGrid_pos : ∀ lam ∈ misspecGrid, 0 < lam := by
  intro lam hlam
  simp only [misspecGrid, Finset.mem_insert, Finset.mem_singleton] at hlam
  rcases hlam with rfl | rfl
  · norm_num
  · norm_num

lemma misspecTrue_prob : isProbWeight misspecGrid misspecTrue := by
  refine ⟨?_, ?_⟩
  · intro lam hlam
    simp only [misspecGrid, Finset.mem_insert, Finset.mem_singleton] at hlam
    rcases hlam with rfl | rfl <;> simp [misspecTrue]
  · unfold misspecGrid
    rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 3)]
    simp [misspecTrue]
    norm_num

lemma misspecSlow_prob : isProbWeight misspecGrid misspecSlow := by
  refine ⟨?_, ?_⟩
  · intro lam hlam
    simp only [misspecGrid, Finset.mem_insert, Finset.mem_singleton] at hlam
    rcases hlam with rfl | rfl <;> simp [misspecSlow]
  · unfold misspecGrid
    rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 3)]
    simp [misspecSlow]

lemma misspec_l1_pos : 0 < l1On misspecGrid misspecSlow misspecTrue := by
  unfold l1On misspecGrid
  rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 3)]
  simp [misspecSlow, misspecTrue]
  norm_num

lemma misspecSlow_density (y : ℝ) :
    finiteLaplaceMixtureDensity misspecGrid misspecSlow y = (1 / 2) * exp (-|y|) := by
  unfold finiteLaplaceMixtureDensity laplaceRateKernel misspecGrid
  rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 3)]
  simp [misspecSlow]

lemma misspecTrue_density (y : ℝ) :
    finiteLaplaceMixtureDensity misspecGrid misspecTrue y =
      (1 / 4) * exp (-|y|) + (3 / 4) * exp (-(3 * |y|)) := by
  unfold finiteLaplaceMixtureDensity laplaceRateKernel misspecGrid
  rw [Finset.sum_pair (by norm_num : (1 : ℝ) ≠ 3)]
  simp [misspecTrue]
  ring

/-- Log ratio of the slow-rate density to the true two-point density. -/
def logRatio (y : ℝ) : ℝ :=
  log (2 / (1 + 3 * exp (-(2 * |y|))))

lemma logRatio_eq_sub (y : ℝ) :
    log (finiteLaplaceMixtureDensity misspecGrid misspecSlow y) -
        log (finiteLaplaceMixtureDensity misspecGrid misspecTrue y) =
      logRatio y := by
  have hslow := misspecSlow_density y
  have htrue := misspecTrue_density y
  have hposS : 0 < finiteLaplaceMixtureDensity misspecGrid misspecSlow y := by
    rw [hslow]
    positivity
  have hposT : 0 < finiteLaplaceMixtureDensity misspecGrid misspecTrue y := by
    rw [htrue]
    positivity
  rw [logRatio, ← log_div hposS.ne' hposT.ne', hslow, htrue]
  congr 1
  have hexp : exp (-(3 * |y|)) = exp (-|y|) * exp (-(2 * |y|)) := by
    rw [← exp_add]
    congr 1
    ring
  rw [hexp]
  have he : exp (-|y|) ≠ 0 := exp_ne_zero _
  field_simp [he]
  ring_nf

lemma exp_two_gt_seven : (7 : ℝ) < exp 2 := by
  refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 6)
  simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
  norm_num

lemma log_two_lt_seven_tenths : log 2 < 7 / 10 := by
  have hexp : (2 : ℝ) < exp (7 / 10) := by
    refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 5)
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  have hlog := log_lt_log (by norm_num : (0 : ℝ) < 2) hexp
  rwa [log_exp] at hlog

lemma logRatio_ge_neg_log_two (y : ℝ) : -log 2 ≤ logRatio y := by
  unfold logRatio
  have hden : 1 + 3 * exp (-(2 * |y|)) ≤ 4 := by
    have hexp : exp (-(2 * |y|)) ≤ 1 := by
      rw [exp_le_one_iff]
      nlinarith [abs_nonneg y]
    linarith
  have hpos : 0 < 1 + 3 * exp (-(2 * |y|)) := by positivity
  have hfrac : 1 / 2 ≤ 2 / (1 + 3 * exp (-(2 * |y|))) := by
    rw [div_le_div_iff₀ (by norm_num) hpos]
    nlinarith
  have hlog := log_le_log (by norm_num) hfrac
  have hhalf : log ((1 : ℝ) / 2) = -log 2 := by
    rw [log_div (by norm_num) (by norm_num), log_one, zero_sub]
  rw [hhalf] at hlog
  exact hlog

lemma logRatio_le_log_two (y : ℝ) : logRatio y ≤ log 2 := by
  unfold logRatio
  have hden : (1 : ℝ) ≤ 1 + 3 * exp (-(2 * |y|)) := by
    have : 0 ≤ 3 * exp (-(2 * |y|)) := by positivity
    linarith
  have hpos : 0 < 1 + 3 * exp (-(2 * |y|)) := by positivity
  have hfrac : 2 / (1 + 3 * exp (-(2 * |y|))) ≤ 2 := by
    rw [div_le_iff₀ hpos]
    nlinarith
  have hlog := log_le_log (by positivity) hfrac
  simpa using hlog

lemma exp_three_fifths_lt_ratio : exp (3 / 5) < 2 / (1 + 3 * exp (-4)) := by
  have hexp4 : (49 : ℝ) < exp 4 := by
    have h2 := exp_two_gt_seven
    have : exp 4 = exp 2 * exp 2 := by
      rw [← exp_add]
      congr 1
      norm_num
    nlinarith
  have hden : 1 + 3 * exp (-4) < 52 / 49 := by
    have hinv : exp (-4) < 1 / 49 := by
      have hlt : (exp 4)⁻¹ < (49 : ℝ)⁻¹ :=
        (inv_lt_inv₀ (exp_pos _) (by norm_num)).mpr hexp4
      rw [exp_neg, one_div]
      exact hlt
    linarith
  have hpos : 0 < 1 + 3 * exp (-4) := by positivity
  have hfrac : 49 / 26 < 2 / (1 + 3 * exp (-4)) := by
    rw [div_lt_div_iff₀ (by norm_num) hpos]
    nlinarith
  have hupper : exp (3 / 5) ≤
      (∑ m ∈ Finset.range 4, (3 / 5) ^ m / (m.factorial : ℝ)) +
        (3 / 5) ^ 4 * (4 + 1) / ((Nat.factorial 4 : ℝ) * 4) := by
    simpa using exp_bound' (x := (3 : ℝ) / 5) (by norm_num) (by norm_num) (n := 4) (by norm_num)
  have hsum : (∑ m ∈ Finset.range 4, (3 / 5) ^ m / (m.factorial : ℝ)) +
      (3 / 5) ^ 4 * 5 / ((Nat.factorial 4 : ℝ) * 4) < 49 / 26 := by
    simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
    norm_num
  linarith

lemma logRatio_ge_three_fifths {y : ℝ} (hy : 2 ≤ |y|) : 3 / 5 ≤ logRatio y := by
  unfold logRatio
  have hmono : exp (-(2 * |y|)) ≤ exp (-4) := by
    rw [exp_le_exp]
    nlinarith [abs_nonneg y]
  have hden : 1 + 3 * exp (-(2 * |y|)) ≤ 1 + 3 * exp (-4) := by linarith
  have hpos : 0 < 1 + 3 * exp (-(2 * |y|)) := by positivity
  have hpos4 : 0 < 1 + 3 * exp (-4) := by positivity
  have hfrac : 2 / (1 + 3 * exp (-4)) ≤ 2 / (1 + 3 * exp (-(2 * |y|))) := by
    rw [div_le_div_iff₀ hpos4 hpos]
    nlinarith
  have hlog := log_le_log (by positivity) hfrac
  have hbase : 3 / 5 < log (2 / (1 + 3 * exp (-4))) := by
    rw [← log_exp (3 / 5)]
    exact log_lt_log (exp_pos _) exp_three_fifths_lt_ratio
  linarith

lemma integral_laplaceRateKernel_Ioi_one {lam : ℝ} (hlam : 0 < lam) :
    ∫ y in Ioi 1, laplaceRateKernel lam y = exp (-lam) / 2 := by
  have hEq : ∫ y in Ioi 1, laplaceRateKernel lam y =
      ∫ y in Ioi 1, (lam / 2) * exp (-lam * y) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
    unfold laplaceRateKernel
    have hy0 : 0 < y := by
      have : (1 : ℝ) < y := hy
      linarith
    rw [abs_of_pos hy0]
  rw [hEq, integral_const_mul]
  have hexp := integral_exp_mul_Ioi (a := -lam) (neg_lt_zero.mpr hlam) 1
  rw [hexp]
  have hsimp : -exp ((-lam) * 1) / (-lam) = exp (-lam) / lam := by
    rw [neg_div_neg_eq, mul_one]
  rw [hsimp]
  field_simp [hlam.ne']

lemma integral_laplaceRateKernel_Iio_neg_one {lam : ℝ} (hlam : 0 < lam) :
    ∫ y in Iio (-1), laplaceRateKernel lam y = exp (-lam) / 2 := by
  have hEq : ∫ y in Iio (-1), laplaceRateKernel lam y =
      ∫ y in Iio (-1), (lam / 2) * exp (lam * y) := by
    refine setIntegral_congr_fun measurableSet_Iio fun y hy => ?_
    unfold laplaceRateKernel
    have hy0 : y < 0 := by
      have : y < (-1 : ℝ) := hy
      linarith
    rw [abs_of_neg hy0, neg_mul_neg]
  rw [hEq, integral_const_mul]
  have hIic : ∫ y in Iic (-1), exp (lam * y) = exp (-lam) / lam := by
    simpa using integral_exp_mul_Iic hlam (-1)
  have hsing : ∫ y in {(-1 : ℝ)}, exp (lam * y) = 0 :=
    setIntegral_measure_zero _ (by simp : volume {(-1 : ℝ)} = 0)
  have hdisj : Disjoint (Iio (-1 : ℝ)) {(-1 : ℝ)} := by
    refine Set.disjoint_left.mpr ?_
    intro y hy1 hy2
    simp only [Set.mem_Iio, Set.mem_singleton_iff] at hy1 hy2
    linarith
  have huniv : Iio (-1 : ℝ) ∪ {(-1 : ℝ)} = Iic (-1) := by
    ext y
    simp only [Set.mem_union, Set.mem_Iio, Set.mem_singleton_iff, Set.mem_Iic]
    constructor
    · rintro (h | rfl)
      · exact le_of_lt h
      · exact le_rfl
    · intro h
      rcases lt_or_eq_of_le h with hlt | rfl
      · exact Or.inl hlt
      · exact Or.inr rfl
  have hintIio : IntegrableOn (fun y : ℝ => exp (lam * y)) (Iio (-1)) :=
    (integrableOn_exp_mul_Iic hlam (-1)).mono_set (by
      intro y hy
      exact le_of_lt (Set.mem_Iio.mp hy))
  have hintSing : IntegrableOn (fun y : ℝ => exp (lam * y)) {(-1 : ℝ)} := by
    rw [integrableOn_singleton_iff]
    exact Or.inr (by simp)
  have hsplit := setIntegral_union hdisj (by simp : MeasurableSet {(-1 : ℝ)}) hintIio hintSing
  have hsum : ∫ y in Iio (-1) ∪ {(-1 : ℝ)}, exp (lam * y) =
      (∫ y in Iio (-1), exp (lam * y)) + ∫ y in {(-1 : ℝ)}, exp (lam * y) := hsplit
  rw [huniv] at hsum
  have hsub : ∫ y in Iio (-1), exp (lam * y) = exp (-lam) / lam := by
    linarith [hIic, hsing]
  rw [hsub]
  field_simp [hlam.ne']

lemma abs_gt_one_eq : {y : ℝ | 1 < |y|} = Ioi 1 ∪ Iio (-1) := by
  ext y
  simp only [mem_ofPred_eq, mem_union, mem_Ioi, mem_Iio]
  constructor
  · intro h
    rcases le_or_gt 0 y with hy | hy
    · rw [abs_of_nonneg hy] at h
      exact Or.inl h
    · rw [abs_of_neg hy] at h
      exact Or.inr (by linarith)
  · rintro (h | h)
    · rw [abs_of_pos (by linarith : (0 : ℝ) < y)]
      exact h
    · have hy : y < 0 := by linarith
      rw [abs_of_neg hy]
      linarith

lemma integral_laplaceRateKernel_abs_gt_one {lam : ℝ} (hlam : 0 < lam) :
    ∫ y in {y | 1 < |y|}, laplaceRateKernel lam y = exp (-lam) := by
  have hdisj : Disjoint (Ioi (1 : ℝ)) (Iio (-1)) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy1 hy2
    have h1 : (1 : ℝ) < y := Set.mem_Ioi.mp hy1
    have h2 : y < -1 := Set.mem_Iio.mp hy2
    linarith
  have hintPos : IntegrableOn (laplaceRateKernel lam) (Ioi 1) := by
    refine IntegrableOn.congr_fun
      ((integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hlam) 1).const_mul (lam / 2)) ?_
      measurableSet_Ioi
    intro y hy
    unfold laplaceRateKernel
    have hy0 : 0 < y := by
      have : (1 : ℝ) < y := Set.mem_Ioi.mp hy
      linarith
    rw [abs_of_pos hy0]
  have hintNeg : IntegrableOn (laplaceRateKernel lam) (Iio (-1)) := by
    have hbase :=
      ((integrableOn_exp_mul_Iic hlam (-1)).mono_set
        (fun y hy => le_of_lt (Set.mem_Iio.mp hy))).const_mul (lam / 2)
    refine IntegrableOn.congr_fun hbase ?_ measurableSet_Iio
    intro y hy
    unfold laplaceRateKernel
    have hy0 : y < 0 := by
      have : y < (-1 : ℝ) := Set.mem_Iio.mp hy
      linarith
    rw [abs_of_neg hy0, neg_mul_neg]
  have hsplit := setIntegral_union hdisj measurableSet_Iio hintPos hintNeg
  rw [abs_gt_one_eq, hsplit, integral_laplaceRateKernel_Ioi_one hlam,
    integral_laplaceRateKernel_Iio_neg_one hlam]
  linarith

lemma misspecTrue_density_kernels (y : ℝ) :
    finiteLaplaceMixtureDensity misspecGrid misspecTrue y =
      (1 / 2) * laplaceRateKernel 1 y + (1 / 2) * laplaceRateKernel 3 y := by
  rw [misspecTrue_density, laplaceRateKernel, laplaceRateKernel]
  ring_nf

lemma integral_misspecTrue_abs_gt_one :
    ∫ y in {y | 1 < |y|}, finiteLaplaceMixtureDensity misspecGrid misspecTrue y =
      (1 / 2) * (exp (-1) + exp (-3)) := by
  have hrepr : (fun y => finiteLaplaceMixtureDensity misspecGrid misspecTrue y) =
      fun y => (1 / 2) * laplaceRateKernel 1 y + (1 / 2) * laplaceRateKernel 3 y := by
    funext y
    exact misspecTrue_density_kernels y
  rw [hrepr]
  rw [integral_add
      (((integrable_laplaceRateKernel (by norm_num)).const_mul (1 / 2)).integrableOn)
      (((integrable_laplaceRateKernel (by norm_num)).const_mul (1 / 2)).integrableOn)]
  rw [integral_const_mul, integral_const_mul, integral_laplaceRateKernel_abs_gt_one (by norm_num),
    integral_laplaceRateKernel_abs_gt_one (by norm_num)]
  ring

lemma misspecTrue_real_abs_le_one :
    (laplaceMixtureLaw misspecGrid misspecTrue).real (Icc (-1) 1) =
      1 - (1 / 2) * (exp (-1) + exp (-3)) := by
  haveI : IsProbabilityMeasure (laplaceMixtureLaw misspecGrid misspecTrue) :=
    isProbabilityMeasure_laplaceMixtureLaw misspecGrid_nonempty misspecGrid_pos misspecTrue_prob
  have htailSet : MeasurableSet {y : ℝ | 1 < |y|} := by
    have : {y : ℝ | 1 < |y|} = (fun y : ℝ => |y|) ⁻¹' Ioi 1 := by
      ext y
      simp
    rw [this]
    exact measurableSet_Ioi.preimage continuous_abs.measurable
  have hcomp : (Icc (-1 : ℝ) 1) = {y | 1 < |y|}ᶜ := by
    ext y
    simp [mem_Icc, not_lt, abs_le]
  have htailMeas : (laplaceMixtureLaw misspecGrid misspecTrue).real {y | 1 < |y|} =
      ∫ y in {y | 1 < |y|}, finiteLaplaceMixtureDensity misspecGrid misspecTrue y := by
    rw [measureReal_def, laplaceMixtureLaw, withDensity_apply _ htailSet]
    rw [← ofReal_integral_eq_lintegral_ofReal
        ((integrable_finiteLaplaceMixtureDensity misspecGrid_nonempty misspecTrue misspecGrid_pos
          misspecTrue_prob).integrableOn)
        (ae_of_all _ fun y => (finiteLaplaceMixtureDensity_pos misspecGrid_nonempty misspecTrue
          misspecGrid_pos misspecTrue_prob y).le)]
    rw [ENNReal.toReal_ofReal]
    exact integral_nonneg fun y =>
      (finiteLaplaceMixtureDensity_pos misspecGrid_nonempty misspecTrue misspecGrid_pos
        misspecTrue_prob y).le
  rw [hcomp]
  have hcompl := probReal_compl_eq_one_sub (μ := laplaceMixtureLaw misspecGrid misspecTrue)
    htailSet
  rw [hcompl, htailMeas, integral_misspecTrue_abs_gt_one]

lemma gaussian_center_lt :
    (gaussianReal 0 misspecVar).real (Ioo (-3) 3) < 6 / 25 := by
  have hv : misspecVar ≠ 0 := by
    simp [misspecVar]
  have hpdf : ∀ x, gaussianPDFReal 0 misspecVar x ≤ (√(2 * π * (misspecVar : ℝ)))⁻¹ := by
    intro x
    unfold gaussianPDFReal
    have hexp : exp (-(x - 0) ^ 2 / (2 * (misspecVar : ℝ))) ≤ 1 := by
      rw [exp_le_one_iff]
      have hden : 0 < 2 * (misspecVar : ℝ) := by
        simp [misspecVar]
      have hnum : 0 ≤ (x - 0) ^ 2 := sq_nonneg _
      exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hnum) hden.le
    have hcoef : 0 ≤ (√(2 * π * (misspecVar : ℝ)))⁻¹ := by positivity
    exact mul_le_of_le_one_right hcoef hexp
  have hint : IntegrableOn (gaussianPDFReal 0 misspecVar) (Ioo (-3) 3) :=
    (integrable_gaussianPDFReal 0 misspecVar).integrableOn
  have hconst : IntegrableOn (fun _ : ℝ => (√(2 * π * (misspecVar : ℝ)))⁻¹) (Ioo (-3) 3) :=
    integrableOn_const (by
      rw [Real.volume_Ioo]
      exact ENNReal.ofReal_ne_top)
  have hmono := setIntegral_mono_on hint hconst measurableSet_Ioo fun x _ => hpdf x
  have hlen : (volume : Measure ℝ).real (Ioo (-3) 3) = 6 := by
    rw [measureReal_def, Real.volume_Ioo, ENNReal.toReal_ofReal (by norm_num)]
    ring
  have hconstInt : ∫ x : ℝ in Ioo (-3) 3, (√(2 * π * (misspecVar : ℝ)))⁻¹ =
      6 * (√(2 * π * (misspecVar : ℝ)))⁻¹ := by
    rw [setIntegral_const, smul_eq_mul]
    exact congrArg (fun t => t * (√(2 * π * (misspecVar : ℝ)))⁻¹) hlen
  have hsqrt : (25 : ℝ) < √(2 * π * (misspecVar : ℝ)) := by
    have hπ : (25 / 8 : ℝ) < π := by
      have h314 := pi_gt_d2
      have : (25 / 8 : ℝ) < 3.14 := by norm_num
      linarith
    have hsq : (25 : ℝ) ^ 2 < 2 * π * 100 := by
      have : (25 : ℝ) ^ 2 = 200 * (25 / 8) := by norm_num
      nlinarith
    have hcoe : (misspecVar : ℝ) = 100 := by simp [misspecVar]
    rw [hcoe, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 25)]
    exact Real.sqrt_lt_sqrt (by positivity) hsq
  have hdiv : 6 * (√(2 * π * (misspecVar : ℝ)))⁻¹ < 6 / 25 := by
    rw [div_eq_mul_inv]
    refine mul_lt_mul_of_pos_left ?_ (by norm_num)
    exact (inv_lt_inv₀ (by positivity) (by norm_num)).mpr hsqrt
  have hmes : (gaussianReal 0 misspecVar).real (Ioo (-3) 3) =
      ∫ y in Ioo (-3) 3, gaussianPDFReal 0 misspecVar y := by
    rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv,
      ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
  linarith

/-- The Gaussian convolution of the equal two-point mixture. -/
def misspecLaw : Measure ℝ :=
  laplaceMixtureLaw misspecGrid misspecTrue ∗ gaussianReal 0 misspecVar

lemma misspecLaw_prob : IsProbabilityMeasure misspecLaw := by
  haveI : IsProbabilityMeasure (laplaceMixtureLaw misspecGrid misspecTrue) :=
    isProbabilityMeasure_laplaceMixtureLaw misspecGrid_nonempty misspecGrid_pos misspecTrue_prob
  unfold misspecLaw
  infer_instance

lemma integrable_abs_misspecLaw : Integrable (fun y : ℝ => |y|) misspecLaw := by
  haveI : IsProbabilityMeasure (laplaceMixtureLaw misspecGrid misspecTrue) :=
    isProbabilityMeasure_laplaceMixtureLaw misspecGrid_nonempty misspecGrid_pos misspecTrue_prob
  have hX := integrable_abs_laplaceMixtureLaw misspecGrid_nonempty misspecGrid_pos misspecTrue_prob
  have hZ : Integrable (fun z : ℝ => |z|) (gaussianReal 0 misspecVar) := by
    have hLp : MemLp id (1 : ℝ≥0∞) (gaussianReal 0 misspecVar) :=
      memLp_id_gaussianReal' 1 (by simp)
    have hint := hLp.integrable_norm_rpow (by simp : (1 : ℝ≥0∞) ≠ 0) (by simp)
    simpa [ENNReal.toReal_one, Real.rpow_one, Real.norm_eq_abs] using hint
  let μ := laplaceMixtureLaw misspecGrid misspecTrue
  let γ := gaussianReal 0 misspecVar
  have hprod : Integrable (fun p : ℝ × ℝ => |p.1 + p.2|) (μ.prod γ) := by
    refine Integrable.mono' ((hX.comp_fst γ).norm.add (hZ.comp_snd μ))
      ((continuous_abs.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable) ?_
    filter_upwards with p
    simp only [Real.norm_eq_abs, abs_abs]
    exact abs_add_le _ _
  have hmeas : AEStronglyMeasurable (fun y : ℝ => |y|) misspecLaw :=
    continuous_abs.aestronglyMeasurable
  unfold misspecLaw Measure.conv at hmeas ⊢
  rw [integrable_map_measure hmeas (by fun_prop)]
  simpa [Function.comp_def] using hprod

lemma integrable_log_density_misspecLaw (w : ℝ → ℝ) (hw : isProbWeight misspecGrid w) :
    Integrable (fun y => log (finiteLaplaceMixtureDensity misspecGrid w y)) misspecLaw := by
  haveI : IsProbabilityMeasure misspecLaw := misspecLaw_prob
  have habs := integrable_abs_misspecLaw
  let bound : ℝ → ℝ := fun y => logEnvelope misspecGrid misspecGrid_nonempty y
  have hbound : Integrable bound misspecLaw := by
    unfold bound logEnvelope
    have hconst1 : Integrable (fun _ : ℝ => |log (misspecGrid.max' misspecGrid_nonempty / 2)|)
        misspecLaw := integrable_const _
    have hconst2 : Integrable (fun _ : ℝ => |log (misspecGrid.min' misspecGrid_nonempty / 2)|)
        misspecLaw := integrable_const _
    have hlin : Integrable (fun y : ℝ => misspecGrid.max' misspecGrid_nonempty * |y|) misspecLaw :=
      habs.const_mul _
    exact (hconst1.add hconst2).add hlin
  refine hbound.mono' ?_ ?_
  · exact (measurable_log_density w).aestronglyMeasurable
  · refine ae_of_all _ fun y => ?_
    rw [Real.norm_eq_abs]
    exact abs_log_density_le_envelope misspecGrid_nonempty w misspecGrid_pos hw y

/-- `logRatio` is continuous because the ratio stays in `(0, ∞)`. -/
lemma continuous_logRatio : Continuous logRatio := by
  unfold logRatio
  have habs : Continuous (fun y : ℝ => -(2 * |y|)) :=
    continuous_neg.comp (continuous_const.mul continuous_abs)
  have hexp : Continuous (fun y : ℝ => exp (-(2 * |y|))) := continuous_exp.comp habs
  have hden : Continuous (fun y : ℝ => 1 + 3 * exp (-(2 * |y|))) :=
    continuous_const.add (continuous_const.mul hexp)
  have hcont : Continuous (fun y : ℝ => 2 / (1 + 3 * exp (-(2 * |y|)))) :=
    continuous_const.div hden fun y => by
      have : 0 < 1 + 3 * exp (-(2 * |y|)) := by positivity
      exact this.ne'
  exact hcont.log fun y => by
    have : 0 < 2 / (1 + 3 * exp (-(2 * |y|))) := by positivity
    exact this.ne'

lemma integrable_logRatio_prod :
    Integrable (fun p : ℝ × ℝ => logRatio (p.1 + p.2))
      ((laplaceMixtureLaw misspecGrid misspecTrue).prod (gaussianReal 0 misspecVar)) := by
  haveI : IsProbabilityMeasure (laplaceMixtureLaw misspecGrid misspecTrue) :=
    isProbabilityMeasure_laplaceMixtureLaw misspecGrid_nonempty misspecGrid_pos misspecTrue_prob
  refine integrable_of_le_of_le
    ((continuous_logRatio.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable) ?_ ?_
    (integrable_const (-1)) (integrable_const 1)
  · refine ae_of_all _ fun p => ?_
    have hlog : -log 2 ≤ logRatio (p.1 + p.2) := logRatio_ge_neg_log_two _
    have hlt : log 2 < 1 := by
      have : (2 : ℝ) < exp 1 := by
        refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 3)
        simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
        norm_num
      have hlog' := log_lt_log (by norm_num) this
      rwa [log_exp] at hlog'
    linarith
  · refine ae_of_all _ fun p => ?_
    have hlog : logRatio (p.1 + p.2) ≤ log 2 := logRatio_le_log_two _
    have hlt : log 2 < 1 := by
      have : (2 : ℝ) < exp 1 := by
        refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 3)
        simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
        norm_num
      have hlog' := log_lt_log (by norm_num) this
      rwa [log_exp] at hlog'
    linarith

/-- On `|x| ≤ 1` and `|z| ≥ 3`, the observation `|x + z|` is at least `2`. -/
lemma abs_add_ge_two {x z : ℝ} (hx : |x| ≤ 1) (hz : 3 ≤ |z|) : 2 ≤ |x + z| := by
  have htri : |z| ≤ |x + z| + |x| := by
    calc
      |z| = |(x + z) + (-x)| := by
        congr 1
        abel
      _ ≤ |x + z| + |-x| := abs_add_le _ _
      _ = |x + z| + |x| := by rw [abs_neg]
  linarith

def misspecGood : Set (ℝ × ℝ) := Set.Icc (-1) 1 ×ˢ (Set.Ioo (-3) 3)ᶜ

def misspecSimple (p : ℝ × ℝ) : ℝ :=
  if p ∈ misspecGood then 3 / 5 else -7 / 10

lemma logRatio_ge_simple (p : ℝ × ℝ) : misspecSimple p ≤ logRatio (p.1 + p.2) := by
  by_cases hp : p ∈ misspecGood
  · have hx : |p.1| ≤ 1 := by
      have hmem : p.1 ∈ Icc (-1) 1 := (mem_prod.mp hp).1
      rw [Set.mem_Icc, ← abs_le] at hmem
      exact hmem
    have hz : 3 ≤ |p.2| := by
      have hmem : p.2 ∈ (Ioo (-3) 3)ᶜ := (mem_prod.mp hp).2
      simp only [Set.mem_compl_iff, Set.mem_Ioo, not_and_or, not_lt] at hmem
      rcases hmem with h | h
      · rw [abs_of_nonpos (by linarith)]
        linarith
      · rw [abs_of_nonneg (by linarith)]
        exact h
    have hy : 2 ≤ |p.1 + p.2| := abs_add_ge_two hx hz
    simp only [misspecSimple, hp, ite_true]
    exact logRatio_ge_three_fifths hy
  · simp only [misspecSimple, hp, ite_false]
    have hlog : -log 2 ≤ logRatio (p.1 + p.2) := logRatio_ge_neg_log_two _
    have hlt := log_two_lt_seven_tenths
    linarith

lemma misspecSimple_eq (p : ℝ × ℝ) :
    misspecSimple p = -7 / 10 + (13 / 10) * misspecGood.indicator (fun _ => (1 : ℝ)) p := by
  by_cases hp : p ∈ misspecGood
  · simp [misspecSimple, hp]
    norm_num
  · simp [misspecSimple, hp]

lemma misspecGood_measurable : MeasurableSet misspecGood :=
  measurableSet_Icc.prod (measurableSet_Ioo.compl)

lemma integral_misspecSimple_pos :
    0 < ∫ p, misspecSimple p
      ∂((laplaceMixtureLaw misspecGrid misspecTrue).prod (gaussianReal 0 misspecVar)) := by
  haveI : IsProbabilityMeasure (laplaceMixtureLaw misspecGrid misspecTrue) :=
    isProbabilityMeasure_laplaceMixtureLaw misspecGrid_nonempty misspecGrid_pos misspecTrue_prob
  let P := (laplaceMixtureLaw misspecGrid misspecTrue).prod (gaussianReal 0 misspecVar)
  have hrepr : (fun p => misspecSimple p) =
      fun p => -7 / 10 + (13 / 10) * misspecGood.indicator (fun _ => (1 : ℝ)) p := by
    funext p
    exact misspecSimple_eq p
  have hind : Integrable (misspecGood.indicator fun _ : ℝ × ℝ => (1 : ℝ)) P := by
    refine integrable_of_le_of_le (measurable_const.indicator misspecGood_measurable
        |>.aestronglyMeasurable) ?_ ?_ (integrable_const 0) (integrable_const 1)
    · refine ae_of_all _ fun p => ?_
      by_cases hp : p ∈ misspecGood <;> simp [hp]
    · refine ae_of_all _ fun p => ?_
      by_cases hp : p ∈ misspecGood <;> simp [hp]
  have hint : Integrable (fun p => misspecSimple p) P := by
    rw [hrepr]
    exact (integrable_const _).add (hind.const_mul _)
  have hconst : ∫ p, (-7 / 10 : ℝ) ∂P = -7 / 10 := by
    simp [integral_const, probReal_univ, smul_eq_mul]
  have hindInt : ∫ p, misspecGood.indicator (fun _ => (1 : ℝ)) p ∂P = P.real misspecGood :=
    integral_indicator_one misspecGood_measurable
  have hsplit : ∫ p, misspecSimple p ∂P =
      -7 / 10 + (13 / 10) * P.real misspecGood := by
    rw [hrepr, integral_add (integrable_const _) (hind.const_mul _), integral_const_mul, hconst,
      hindInt]
  have hp : (513 / 875 : ℝ) < P.real misspecGood := by
    have hprod := measureReal_prod_prod (μ := laplaceMixtureLaw misspecGrid misspecTrue)
      (ν := gaussianReal 0 misspecVar) (Icc (-1) 1) ((Ioo (-3) 3)ᶜ)
    have htail : (gaussianReal 0 misspecVar).real (Ioo (-3) 3)ᶜ =
        1 - (gaussianReal 0 misspecVar).real (Ioo (-3) 3) :=
      probReal_compl_eq_one_sub measurableSet_Ioo
    have hcenter := gaussian_center_lt
    have hslow := misspecTrue_real_abs_le_one
    have hslowLt : 27 / 35 <
        (laplaceMixtureLaw misspecGrid misspecTrue).real (Icc (-1) 1) := by
      have htailLt : (1 / 2) * (exp (-1) + exp (-3)) < 8 / 35 := by
        -- reuse the bound already proved inside `misspecTrue_real_abs_le_one` by recomputing
        have hneg1 : exp (-1) < 2 / 5 := lt_trans exp_neg_one_lt_d9 (by norm_num)
        have hneg2 : exp (-2) < 1 / 7 := by
          have hlt : (exp 2)⁻¹ < (7 : ℝ)⁻¹ :=
            (inv_lt_inv₀ (exp_pos _) (by norm_num)).mpr exp_two_gt_seven
          rw [exp_neg, one_div]
          exact hlt
        have hneg3 : exp (-3) < 2 / 35 := by
          rw [show (-3 : ℝ) = -1 + -2 by ring, exp_add]
          calc
            exp (-1) * exp (-2) < (2 / 5) * exp (-2) :=
              mul_lt_mul_of_pos_right hneg1 (exp_pos _)
            _ < (2 / 5) * (1 / 7) := mul_lt_mul_of_pos_left hneg2 (by norm_num)
            _ = 2 / 35 := by ring
        have hsum : exp (-1) + exp (-3) < 2 / 5 + 2 / 35 := add_lt_add hneg1 hneg3
        have hhalf : (1 / 2) * (exp (-1) + exp (-3)) < (1 / 2) * (2 / 5 + 2 / 35) :=
          mul_lt_mul_of_pos_left hsum (by norm_num)
        have harith : (1 / 2) * (2 / 5 + 2 / 35) = 8 / 35 := by norm_num
        linarith
      linarith [hslow]
    have hgauss : 19 / 25 < (gaussianReal 0 misspecVar).real (Ioo (-3) 3)ᶜ := by
      rw [htail]
      linarith [hcenter]
    have hmul : (27 / 35) * (19 / 25) <
        (laplaceMixtureLaw misspecGrid misspecTrue).real (Icc (-1) 1) *
          (gaussianReal 0 misspecVar).real (Ioo (-3) 3)ᶜ :=
      mul_lt_mul hslowLt hgauss.le (by norm_num) (by
        have := hslowLt
        linarith)
    have harith : (27 / 35) * (19 / 25) = 513 / 875 := by norm_num
    have hrect : P.real misspecGood =
        (laplaceMixtureLaw misspecGrid misspecTrue).real (Icc (-1) 1) *
          (gaussianReal 0 misspecVar).real (Ioo (-3) 3)ᶜ := by
      simp [P, misspecGood]
    linarith
  have hlin : 0 < (13 / 10) * (513 / 875 : ℝ) - 7 / 10 := by norm_num
  have hmul : (13 / 10) * (513 / 875 : ℝ) < (13 / 10) * P.real misspecGood := by
    refine mul_lt_mul_of_pos_left hp (by norm_num)
  linarith

/-- Under the Gaussian convolution of the equal mixture on `{1, 3}`, the pure slow
rate has strictly larger population log-likelihood than the true weight. -/
theorem popLogLik_lt_slow_of_gaussConv :
    popLogLik misspecLaw misspecGrid misspecTrue <
      popLogLik misspecLaw misspecGrid misspecSlow := by
  haveI : IsProbabilityMeasure (laplaceMixtureLaw misspecGrid misspecTrue) :=
    isProbabilityMeasure_laplaceMixtureLaw misspecGrid_nonempty misspecGrid_pos misspecTrue_prob
  haveI : IsProbabilityMeasure misspecLaw := misspecLaw_prob
  have hslow := integrable_log_density_misspecLaw misspecSlow misspecSlow_prob
  have htrue := integrable_log_density_misspecLaw misspecTrue misspecTrue_prob
  have hdiff : popLogLik misspecLaw misspecGrid misspecSlow -
      popLogLik misspecLaw misspecGrid misspecTrue =
      ∫ y, logRatio y ∂misspecLaw := by
    unfold popLogLik
    rw [← integral_sub hslow htrue]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    exact logRatio_eq_sub y
  have hconv : ∫ y, logRatio y ∂misspecLaw =
      ∫ x, ∫ z, logRatio (x + z) ∂gaussianReal 0 misspecVar
        ∂laplaceMixtureLaw misspecGrid misspecTrue := by
    simpa [misspecLaw] using integral_conv (f := logRatio)
      (by
        have hbounded : Integrable logRatio misspecLaw := by
          refine integrable_of_le_of_le continuous_logRatio.aestronglyMeasurable ?_ ?_
            (integrable_const (-1)) (integrable_const 1)
          · refine ae_of_all _ fun y => ?_
            have hge := logRatio_ge_neg_log_two y
            have hlt : log 2 < 1 := by
              have : (2 : ℝ) < exp 1 := by
                refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 3)
                simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
                norm_num
              have hlog := log_lt_log (by norm_num) this
              rwa [log_exp] at hlog
            linarith
          · refine ae_of_all _ fun y => ?_
            have hle := logRatio_le_log_two y
            have hlt : log 2 < 1 := by
              have : (2 : ℝ) < exp 1 := by
                refine lt_of_lt_of_le ?_ (sum_le_exp_of_nonneg (by norm_num) 3)
                simp_rw [Finset.sum_range_succ, Nat.factorial_succ]
                norm_num
              have hlog := log_lt_log (by norm_num) this
              rwa [log_exp] at hlog
            linarith
        exact hbounded)
  have hprod : ∫ x, ∫ z, logRatio (x + z) ∂gaussianReal 0 misspecVar
      ∂laplaceMixtureLaw misspecGrid misspecTrue =
      ∫ p, logRatio (p.1 + p.2)
        ∂((laplaceMixtureLaw misspecGrid misspecTrue).prod (gaussianReal 0 misspecVar)) := by
    exact (integral_prod (fun p => logRatio (p.1 + p.2)) integrable_logRatio_prod).symm
  have hmono : ∫ p, misspecSimple p
      ∂((laplaceMixtureLaw misspecGrid misspecTrue).prod (gaussianReal 0 misspecVar)) ≤
      ∫ p, logRatio (p.1 + p.2)
        ∂((laplaceMixtureLaw misspecGrid misspecTrue).prod (gaussianReal 0 misspecVar)) := by
    refine integral_mono ?_ integrable_logRatio_prod fun p => logRatio_ge_simple p
    -- integrability of the simple function is the content of `integral_misspecSimple_pos`
    have hind : Integrable (misspecGood.indicator fun _ : ℝ × ℝ => (1 : ℝ))
        ((laplaceMixtureLaw misspecGrid misspecTrue).prod (gaussianReal 0 misspecVar)) := by
      refine integrable_of_le_of_le
        ((measurable_const.indicator misspecGood_measurable).aestronglyMeasurable) ?_ ?_
        (integrable_const 0) (integrable_const 1)
      · refine ae_of_all _ fun p => ?_
        by_cases hp : p ∈ misspecGood <;> simp [hp]
      · refine ae_of_all _ fun p => ?_
        by_cases hp : p ∈ misspecGood <;> simp [hp]
    have hrepr : (fun p => misspecSimple p) =
        fun p => -7 / 10 + (13 / 10) * misspecGood.indicator (fun _ => (1 : ℝ)) p := by
      funext p
      exact misspecSimple_eq p
    change Integrable (fun p => misspecSimple p) _
    rw [hrepr]
    exact (integrable_const _).add (hind.const_mul _)
  have hpos := integral_misspecSimple_pos
  linarith

/-- The true mixing weight is not the unique population maximizer of the
unconvolved log-likelihood under its Gaussian convolution. -/
theorem not_popLogLik_unique_maximizer_of_gaussConv :
    isProbWeight misspecGrid misspecTrue ∧ isProbWeight misspecGrid misspecSlow ∧
      0 < l1On misspecGrid misspecSlow misspecTrue ∧
      popLogLik misspecLaw misspecGrid misspecTrue <
        popLogLik misspecLaw misspecGrid misspecSlow :=
  ⟨misspecTrue_prob, misspecSlow_prob, misspec_l1_pos, popLogLik_lt_slow_of_gaussConv⟩

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
