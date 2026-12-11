/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureSplit
import LeanWikiLib.Probability.LaplaceGaussianCF
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# A pilot at the wrong constant does not center one observation

`splitPilot` needs a second block of replicates of the same coefficient. An
orthogonal design has one observation of `β⁰_j`. Any pilot that converges in
probability to a constant `c` sends the residual to the convolution shifted by
`μ - c`. That law is the centered convolution if and only if `c = μ`.

An independent pilot, such as a measurable function of other coefficients,
restores the centered law of this one observation if and only if it equals the
coefficient almost surely. The characteristic function of the centered
convolution does not vanish: it is the Gaussian factor times a convex
combination of the Laplace factors `λ²/(λ²+t²)`.

The argument does not call `tendsto_measureReal_convSampleNpmle_of_pilot` at a
nonzero coefficient. It does not integrate `exp((λ_max−λ_min)|x|)` and does
not use `(H−L)²/(4n)<1`.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Probability.LaplaceGaussianCF
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ENNReal NNReal BigOperators

noncomputable section

open Classical

set_option linter.style.haveILetI false

variable {v : ℝ≥0} {s : Finset ℝ}

/-- Real part of the Laplace frequency `λ - i t` is the rate. -/
lemma laplaceFreq_re (lam t : ℝ) :
    ((lam : ℂ) - ↑t * Complex.I).re = lam := by
  simp [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im]

/-- Real part of `-λ + i t` is `-λ`. -/
lemma neg_laplaceFreq_re (lam t : ℝ) :
    ((-lam : ℂ) + ↑t * Complex.I).re = -lam := by
  simp [Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
    Complex.I_re, Complex.I_im]

lemma laplaceFreq_ne_zero {lam t : ℝ} (hlam : lam ≠ 0) :
    (lam : ℂ) - ↑t * Complex.I ≠ 0 := by
  intro h
  exact hlam (by simpa [laplaceFreq_re] using congrArg Complex.re h)

lemma neg_laplaceFreq_ne_zero {lam t : ℝ} (hlam : lam ≠ 0) :
    (-lam : ℂ) + ↑t * Complex.I ≠ 0 := by
  intro h
  have hr := congrArg Complex.re h
  rw [neg_laplaceFreq_re] at hr
  exact hlam (neg_eq_zero.mp hr)

/-- The two half-line integrals add to the Laplace characteristic factor. -/
lemma laplaceChar_add {lam t : ℝ} (hlam : 0 < lam) :
    (lam / 2 : ℂ) / ((lam : ℂ) - ↑t * Complex.I) +
        (lam / 2 : ℂ) / ((lam : ℂ) + ↑t * Complex.I) =
      (laplaceCF lam t : ℂ) := by
  have h1 := laplaceFreq_ne_zero (t := t) hlam.ne'
  have h2 : (lam : ℂ) + ↑t * Complex.I ≠ 0 := by
    intro h
    have hr := congrArg Complex.re h
    simp [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im, Complex.I_re,
      Complex.I_im] at hr
    exact hlam.ne' hr
  rw [div_add_div _ _ h1 h2]
  have hnum : (lam / 2 : ℂ) * ((lam : ℂ) + ↑t * Complex.I) +
      ((lam : ℂ) - ↑t * Complex.I) * (lam / 2 : ℂ) = (lam : ℂ) ^ 2 := by
    ring
  have hden : ((lam : ℂ) - ↑t * Complex.I) * ((lam : ℂ) + ↑t * Complex.I) =
      (lam : ℂ) ^ 2 + (t : ℂ) ^ 2 := by
    calc
      ((lam : ℂ) - ↑t * Complex.I) * ((lam : ℂ) + ↑t * Complex.I)
          = (lam : ℂ) ^ 2 - (↑t * Complex.I) ^ 2 := by ring
      _ = (lam : ℂ) ^ 2 - (t : ℂ) ^ 2 * Complex.I ^ 2 := by ring
      _ = (lam : ℂ) ^ 2 - (t : ℂ) ^ 2 * (-1) := by rw [Complex.I_sq]
      _ = (lam : ℂ) ^ 2 + (t : ℂ) ^ 2 := by ring
  rw [hnum, hden, laplaceCF]
  simp only [← Complex.ofReal_pow, ← Complex.ofReal_add, ← Complex.ofReal_div]

lemma integrable_laplaceRateChar {lam t : ℝ} (hlam : 0 < lam) :
    Integrable fun y : ℝ =>
      (laplaceRateKernel lam y : ℂ) * Complex.exp (↑t * ↑y * Complex.I) := by
  have hcont : Continuous fun y : ℝ =>
      (laplaceRateKernel lam y : ℂ) * Complex.exp (↑t * ↑y * Complex.I) := by
    unfold laplaceRateKernel
    fun_prop
  refine (integrable_laplaceRateKernel hlam).mono' hcont.aestronglyMeasurable ?_
  filter_upwards with y
  rw [norm_mul, Complex.norm_exp, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (laplaceRateKernel_nonneg hlam.le)]
  have hre : (↑t * ↑y * Complex.I).re = 0 := by
    simp [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
  rw [hre, Real.exp_zero, mul_one]

/-- The Laplace kernel has characteristic integral `λ²/(λ²+t²)`. -/
theorem integral_laplaceRateKernel_char {lam : ℝ} (hlam : 0 < lam) (t : ℝ) :
    ∫ y, (laplaceRateKernel lam y : ℂ) * Complex.exp (↑t * ↑y * Complex.I) =
      (laplaceCF lam t : ℂ) := by
  have hint := integrable_laplaceRateChar (t := t) hlam
  have hIoi : ∫ y in Ioi 0,
      (laplaceRateKernel lam y : ℂ) * Complex.exp (↑t * ↑y * Complex.I) =
      (lam / 2 : ℂ) / ((lam : ℂ) - ↑t * Complex.I) := by
    let a : ℂ := (-lam : ℂ) + ↑t * Complex.I
    have hEq : ∫ y in Ioi 0,
        (laplaceRateKernel lam y : ℂ) * Complex.exp (↑t * ↑y * Complex.I) =
        ∫ (y : ℝ) in Set.Ioi (0 : ℝ), (lam / 2 : ℂ) * Complex.exp (a * y) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun y hy => ?_
      unfold laplaceRateKernel
      rw [abs_of_pos hy, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc, ← Complex.exp_add]
      have hexp : (↑(-lam * y) : ℂ) + ↑t * ↑y * Complex.I = a * y := by
        simp only [a, Complex.ofReal_mul, Complex.ofReal_neg]
        ring
      have hconst : (↑(lam / 2) : ℂ) = (lam / 2 : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [hexp, hconst]
    rw [hEq, integral_const_mul]
    have ha : a.re < 0 := by
      rw [neg_laplaceFreq_re]
      exact neg_lt_zero.mpr hlam
    rw [integral_exp_mul_complex_Ioi ha 0]
    simp only [Complex.ofReal_zero, mul_zero, Complex.exp_zero]
    have haNeg : a = -((lam : ℂ) - ↑t * Complex.I) := by
      simp only [a]
      ring
    rw [haNeg, neg_div, div_neg, neg_neg, mul_one_div]
  have hIic : ∫ y in Iic 0,
      (laplaceRateKernel lam y : ℂ) * Complex.exp (↑t * ↑y * Complex.I) =
      (lam / 2 : ℂ) / ((lam : ℂ) + ↑t * Complex.I) := by
    let b : ℂ := (lam : ℂ) + ↑t * Complex.I
    have hEq : ∫ y in Iic 0,
        (laplaceRateKernel lam y : ℂ) * Complex.exp (↑t * ↑y * Complex.I) =
        ∫ (y : ℝ) in Set.Iic (0 : ℝ), (lam / 2 : ℂ) * Complex.exp (b * y) := by
      refine setIntegral_congr_fun measurableSet_Iic fun y hy => ?_
      unfold laplaceRateKernel
      rw [abs_of_nonpos hy, neg_mul_neg, Complex.ofReal_mul, Complex.ofReal_exp, mul_assoc,
        ← Complex.exp_add]
      have hexp : (↑(lam * y) : ℂ) + ↑t * ↑y * Complex.I = b * y := by
        simp only [b, Complex.ofReal_mul]
        ring
      have hconst : (↑(lam / 2) : ℂ) = (lam / 2 : ℂ) := by
        rw [Complex.ofReal_div, Complex.ofReal_ofNat]
      rw [hexp, hconst]
    rw [hEq, integral_const_mul]
    have hb : 0 < b.re := by
      simp only [b, Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul, add_zero]
      exact hlam
    rw [integral_exp_mul_complex_Iic hb 0]
    simp only [b, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one_div]
  have hdisj : Disjoint (Set.Ioi (0 : ℝ)) (Set.Iic 0) := by
    refine Set.disjoint_left.mpr ?_
    intro y hy1 hy2
    exact not_le_of_gt (Set.mem_Ioi.mp hy1) (Set.mem_Iic.mp hy2)
  have huniv : Set.Ioi (0 : ℝ) ∪ Set.Iic 0 = Set.univ := by
    ext y
    simp only [Set.mem_union, Set.mem_Ioi, Set.mem_Iic, Set.mem_univ, iff_true]
    by_cases hy : 0 < y
    · exact Or.inl hy
    · exact Or.inr (le_of_not_gt hy)
  have hsplit := setIntegral_union hdisj measurableSet_Iic hint.integrableOn hint.integrableOn
  calc
    ∫ y, (laplaceRateKernel lam y : ℂ) * Complex.exp (↑t * ↑y * Complex.I)
        = ∫ y in Ioi 0 ∪ Iic 0,
            (laplaceRateKernel lam y : ℂ) * Complex.exp (↑t * ↑y * Complex.I) := by
          rw [huniv, setIntegral_univ]
    _ = (∫ y in Ioi 0, (laplaceRateKernel lam y : ℂ) * Complex.exp (↑t * ↑y * Complex.I)) +
          ∫ y in Iic 0,
            (laplaceRateKernel lam y : ℂ) * Complex.exp (↑t * ↑y * Complex.I) := hsplit
    _ = (lam / 2 : ℂ) / ((lam : ℂ) - ↑t * Complex.I) +
          (lam / 2 : ℂ) / ((lam : ℂ) + ↑t * Complex.I) := by rw [hIoi, hIic]
    _ = (laplaceCF lam t : ℂ) := laplaceChar_add hlam

lemma sum_mul_laplaceCF_pos (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (t : ℝ) :
    0 < ∑ lam ∈ s, w lam * laplaceCF lam t := by
  have hnn : ∀ lam ∈ s, 0 ≤ w lam * laplaceCF lam t :=
    fun lam hlam => mul_nonneg (hw.1 lam hlam) (laplaceCF_pos lam t (hpos lam hlam)).le
  by_contra hle
  have hz : ∑ lam ∈ s, w lam * laplaceCF lam t = 0 :=
    le_antisymm (not_lt.mp hle) (Finset.sum_nonneg hnn)
  have hterm := (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hz
  have hw0 : ∀ lam ∈ s, w lam = 0 := by
    intro lam hlam
    exact (mul_eq_zero.mp (hterm lam hlam)).resolve_right
      (laplaceCF_pos lam t (hpos lam hlam)).ne'
  have hsum : ∑ lam ∈ s, w lam = 0 := Finset.sum_eq_zero hw0
  rw [hw.2] at hsum
  exact one_ne_zero hsum

/-- Characteristic function of a finite Laplace mixture. -/
theorem charFun_laplaceMixtureLaw (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (t : ℝ) :
    charFun (laplaceMixtureLaw s w) t =
      ∑ lam ∈ s, (w lam : ℂ) * (laplaceCF lam t : ℂ) := by
  have hprob : IsProbabilityMeasure (laplaceMixtureLaw s w) :=
    isProbabilityMeasure_laplaceMixtureLaw hs hpos hw
  rw [charFun_apply_real, laplaceMixtureLaw,
    integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_density w)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have hnn : ∀ y, 0 ≤ finiteLaplaceMixtureDensity s w y :=
    fun y => (finiteLaplaceMixtureDensity_pos hs w hpos hw y).le
  have hrew : (fun y => (ENNReal.ofReal (finiteLaplaceMixtureDensity s w y)).toReal •
      Complex.exp (↑t * ↑y * Complex.I)) =
      fun y => ∑ lam ∈ s, (w lam : ℂ) *
        ((laplaceRateKernel lam y : ℂ) * Complex.exp (↑t * ↑y * Complex.I)) := by
    funext y
    rw [ENNReal.toReal_ofReal (hnn y), Algebra.smul_def]
    unfold finiteLaplaceMixtureDensity
    rw [map_sum (algebraMap ℝ ℂ), Finset.sum_mul]
    refine Finset.sum_congr rfl fun lam _ => ?_
    rw [map_mul (algebraMap ℝ ℂ), mul_assoc]
    rfl
  rw [hrew, integral_finsetSum _
    (fun lam hlam =>
      (integrable_laplaceRateChar (t := t) (hpos lam hlam)).const_mul (w lam : ℂ))]
  refine Finset.sum_congr rfl fun lam hlam => ?_
  rw [integral_const_mul]
  exact congrArg (fun z : ℂ => (w lam : ℂ) * z)
    (integral_laplaceRateKernel_char (hpos lam hlam) t)

/-- The centered convolution has a nowhere-zero characteristic function. -/
theorem charFun_laplaceGaussMixtureLaw_ne_zero (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (t : ℝ) :
    charFun (laplaceGaussMixtureLaw v s w) t ≠ 0 := by
  have hprobL : IsProbabilityMeasure (laplaceMixtureLaw s w) :=
    isProbabilityMeasure_laplaceMixtureLaw hs hpos hw
  have hprobG : IsProbabilityMeasure (gaussianReal 0 v) := inferInstance
  rw [laplaceGaussMixtureLaw, charFun_conv, charFun_gaussianReal (μ := 0) (v := v),
    charFun_laplaceMixtureLaw hs hpos hw]
  have hgauss : Complex.exp (↑t * (0 : ℝ) * Complex.I - ↑v * ↑t ^ 2 / 2) ≠ 0 :=
    Complex.exp_ne_zero _
  refine mul_ne_zero ?_ hgauss
  let σ : ℝ := ∑ lam ∈ s, w lam * laplaceCF lam t
  have hcoe : ∑ lam ∈ s, (w lam : ℂ) * (laplaceCF lam t : ℂ) = (σ : ℂ) := by
    simp only [σ]
    refine Eq.trans (Finset.sum_congr rfl fun lam _ => (Complex.ofReal_mul _ _).symm) ?_
    exact (Complex.ofReal_sum s (fun lam => w lam * laplaceCF lam t)).symm
  rw [hcoe]
  exact Complex.ofReal_ne_zero.mpr (sum_mul_laplaceCF_pos hpos hw t).ne'

lemma charFun_map_neg {μ : Measure ℝ} [IsProbabilityMeasure μ] (t : ℝ) :
    charFun (μ.map (fun x : ℝ => -x)) t = charFun μ (-t) := by
  have hfun : (fun x : ℝ => -x) = fun x => (-1 : ℝ) • x := by
    funext x
    simp
  rw [hfun, charFun_map_smul]
  simp

lemma charFun_map_sub_prod {μ ν : Measure ℝ} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (t : ℝ) :
    charFun ((μ.prod ν).map (fun p : ℝ × ℝ => p.1 - p.2)) t =
      charFun μ t * charFun ν (-t) := by
  have hprobNeg : IsProbabilityMeasure (ν.map (fun x : ℝ => -x)) := inferInstance
  have hcomp : (fun p : ℝ × ℝ => p.1 - p.2) =
      (fun p : ℝ × ℝ => p.1 + p.2) ∘ Prod.map id (fun x : ℝ => -x) := by
    funext p
    simp [Function.comp_apply, sub_eq_add_neg]
  have hprod : (μ.prod ν).map (Prod.map id (fun x : ℝ => -x)) =
      μ.prod (ν.map (fun x : ℝ => -x)) := by
    have hmap := (Measure.map_prod_map μ ν measurable_id measurable_neg).symm
    simpa [Measure.map_id] using hmap
  calc
    charFun ((μ.prod ν).map (fun p : ℝ × ℝ => p.1 - p.2)) t
        = charFun ((μ.prod ν).map ((fun p : ℝ × ℝ => p.1 + p.2) ∘
            Prod.map id (fun x : ℝ => -x))) t := by rw [hcomp]
    _ = charFun (((μ.prod ν).map (Prod.map id (fun x : ℝ => -x))).map
          (fun p : ℝ × ℝ => p.1 + p.2)) t := by
          rw [Measure.map_map (by fun_prop) (by fun_prop)]
    _ = charFun ((μ.prod (ν.map (fun x : ℝ => -x))).map (fun p : ℝ × ℝ => p.1 + p.2)) t := by
          rw [← hprod]
    _ = charFun μ t * charFun (ν.map (fun x : ℝ => -x)) t := by
          rw [charFun_map_add_prod_eq_mul, Pi.mul_apply]
    _ = charFun μ t * charFun ν (-t) := by rw [charFun_map_neg]

lemma map_prod_sub_dirac {μ : Measure ℝ} [IsProbabilityMeasure μ] (c : ℝ) :
    ((μ.prod (Measure.dirac c)).map (fun p : ℝ × ℝ => p.1 - p.2)) =
      μ.map (fun y => y - c) := by
  rw [Measure.prod_dirac, Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1

/-- An independent pilot restores the centered law if and only if it equals the coefficient. -/
theorem map_sub_indepPilot_eq_centered_iff (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) {R : Measure ℝ} [IsProbabilityMeasure R] :
    ((shiftedLaplaceGaussMixtureLaw μ v s w).prod R).map (fun p : ℝ × ℝ => p.1 - p.2) =
        laplaceGaussMixtureLaw v s w ↔
      R = Measure.dirac μ := by
  have hprob0 : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hprobμ : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s w) :=
    shiftedLaplaceGaussMixtureLaw_isProbability hs hpos hw μ
  constructor
  · intro hEq
    apply Measure.ext_of_charFun
    funext t
    have hchar := congrArg (fun ν : Measure ℝ => charFun ν (-t)) hEq
    rw [charFun_map_sub_prod, shiftedLaplaceGaussMixtureLaw, charFun_map_add_const] at hchar
    have hne := charFun_laplaceGaussMixtureLaw_ne_zero (v := v) hs hpos hw (-t)
    set θ : ℂ := ↑(inner ℝ μ (-t)) * Complex.I
    have hassoc : charFun (laplaceGaussMixtureLaw v s w) (-t) *
        (Complex.exp θ * charFun R t) =
        charFun (laplaceGaussMixtureLaw v s w) (-t) * 1 := by
      rw [mul_one]
      simpa [θ, mul_assoc, neg_neg] using hchar
    have hcancel : Complex.exp θ * charFun R t = 1 :=
      mul_left_cancel₀ hne hassoc
    have hphase : charFun R t = Complex.exp (-θ) := by
      calc
        charFun R t = Complex.exp (-θ) * (Complex.exp θ * charFun R t) := by
          rw [← mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, one_mul]
        _ = Complex.exp (-θ) := by rw [hcancel, mul_one]
    rw [charFun_dirac, hphase]
    congr 1
    simp [θ, neg_mul]
  · rintro rfl
    rw [map_prod_sub_dirac, shiftedLaplaceGaussMixtureLaw_map_sub]

/-- Subtracting a constant restores the centered law if and only if the constant is the coefficient. -/
theorem map_sub_const_eq_centered_iff (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ c : ℝ) :
    (shiftedLaplaceGaussMixtureLaw μ v s w).map (fun y => y - c) =
        laplaceGaussMixtureLaw v s w ↔ c = μ := by
  rw [shiftedLaplaceGaussMixtureLaw_map_sub_const,
    shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw]
  constructor
  · intro h
    exact (sub_eq_zero.mp h).symm
  · intro h
    rw [h, sub_self]

/-- Subtracting a pilot that converges in probability to `c` sends one observation
to the convolution shifted by `μ - c`. -/
theorem tendstoInDistribution_sub_pilot
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {obs : Ω → ℝ} (hobs : Measurable obs)
    (pilot : ℕ → Ω → ℝ) (hmeas : ∀ n, Measurable (pilot n))
    {c : ℝ} (hconv : TendstoInMeasure P pilot atTop (fun _ => c)) :
    TendstoInDistribution (fun n ω => obs ω - pilot n ω) atTop (fun ω => obs ω - c)
      (fun _ => P) P := by
  let Z : Ω → ℝ := fun ω => obs ω - c
  let Y : ℕ → Ω → ℝ := fun n ω => c - pilot n ω
  have hZ : AEMeasurable Z P := (hobs.sub measurable_const).aemeasurable
  have hYmeas : ∀ n, AEMeasurable (Y n) P :=
    fun n => (measurable_const.sub (hmeas n)).aemeasurable
  have hY : TendstoInMeasure P Y atTop (fun _ => (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm] at hconv ⊢
    intro ε hε
    have hset : ∀ n, {ω | ε ≤ ‖Y n ω - 0‖} = {ω | ε ≤ ‖pilot n ω - c‖} := by
      intro n
      ext ω
      simp [Y, Real.norm_eq_abs, sub_zero, abs_sub_comm]
    simp only [hset]
    exact hconv ε hε
  have hsum :=
    (tendstoInDistribution_const (μ' := P) (l := atTop) hZ).add_of_tendstoInMeasure_const
      (c := (0 : ℝ)) hY hYmeas
  refine hsum.congr (fun n => EventuallyEq.of_eq ?_) (EventuallyEq.of_eq ?_)
  · funext ω
    simp [Z, Y, Pi.add_apply]
  · funext ω
    simp [Z]

/-- The limit law of that residual is the convolution shifted by `μ - c`. -/
theorem map_obs_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {obs : Ω → ℝ} (hobs : Measurable obs) {μ c : ℝ} {w : ℝ → ℝ}
    (hobsLaw : P.map obs = shiftedLaplaceGaussMixtureLaw μ v s w) :
    P.map (fun ω => obs ω - c) = shiftedLaplaceGaussMixtureLaw (μ - c) v s w := by
  have hcomp : (fun ω : Ω => obs ω - c) = (fun y : ℝ => y - c) ∘ obs := rfl
  rw [hcomp, ← Measure.map_map (by fun_prop) hobs, hobsLaw,
    shiftedLaplaceGaussMixtureLaw_map_sub_const]

/-- The limit law is centered if and only if the pilot converges to the coefficient. -/
theorem map_obs_sub_const_eq_centered_iff (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {obs : Ω → ℝ} (hobs : Measurable obs) {μ c : ℝ}
    (hobsLaw : P.map obs = shiftedLaplaceGaussMixtureLaw μ v s w) :
    P.map (fun ω => obs ω - c) = laplaceGaussMixtureLaw v s w ↔ c = μ := by
  rw [map_obs_sub_const hobs hobsLaw,
    shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw]
  constructor
  · intro h
    exact (sub_eq_zero.mp h).symm
  · intro h
    rw [h, sub_self]

/-- A pilot converging to a constant other than the coefficient does not restore the centered law. -/
theorem not_tendstoInDistribution_sub_pilot_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {obs : Ω → ℝ} (hobs : Measurable obs)
    (pilot : ℕ → Ω → ℝ) (hmeas : ∀ n, Measurable (pilot n))
    {μ c : ℝ} (hc : c ≠ μ)
    (hobsLaw : P.map obs = shiftedLaplaceGaussMixtureLaw μ v s w)
    (hconv : TendstoInMeasure P pilot atTop (fun _ => c))
    {Ω' : Type*} [MeasurableSpace Ω'] {ν : Measure Ω'} [IsProbabilityMeasure ν] {Z : Ω' → ℝ}
    (hZ : ν.map Z = laplaceGaussMixtureLaw v s w) :
    ¬ TendstoInDistribution (fun n ω => obs ω - pilot n ω) atTop Z (fun _ : ℕ => P) ν := by
  intro hbad
  have hgood :=
    tendstoInDistribution_sub_pilot hobs pilot hmeas hconv
  have heq := tendstoInDistribution_unique _ hbad hgood
  rw [hZ, map_obs_sub_const hobs hobsLaw] at heq
  exact hc ((sub_eq_zero.mp
    ((shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw (μ - c)).1 heq.symm)).symm)

/-- i.i.d. copies of the residual limit are not the centered pilot sample. -/
theorem iidReal_injective {Q Q' : Measure ℝ} [IsProbabilityMeasure Q] [IsProbabilityMeasure Q']
    (h : iidReal Q = iidReal Q') : Q = Q' := by
  have hQ := (measurePreserving_eval_infinitePi (μ := fun _ : ℕ => Q) 0).map_eq
  have hQ' := (measurePreserving_eval_infinitePi (μ := fun _ : ℕ => Q') 0).map_eq
  have hmap := congrArg (Measure.map (fun x : ℕ → ℝ => x 0)) h
  rw [← hQ, ← hQ']
  exact hmap

/-- The product law of the wrong shift is not the sampling measure of the centered selector. -/
theorem iidReal_foreignPilot_limit_ne_centered (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w)
    {μ c : ℝ} (hc : c ≠ μ) :
    iidReal (shiftedLaplaceGaussMixtureLaw (μ - c) v s w) ≠
      iidReal (laplaceGaussMixtureLaw v s w) := by
  have hprob0 : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hprob : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw (μ - c) v s w) :=
    shiftedLaplaceGaussMixtureLaw_isProbability hs hpos hw (μ - c)
  intro h
  have hmarg := iidReal_injective h
  exact hc ((sub_eq_zero.mp
    ((shiftedLaplaceGaussMixtureLaw_eq_center_iff hv hs hpos hw (μ - c)).1 hmarg)).symm)

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
