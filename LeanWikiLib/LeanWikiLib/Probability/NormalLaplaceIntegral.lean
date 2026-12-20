/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.NormalLaplaceKernel
import LeanWikiLib.Probability.LaplaceGaussMixtureForeign

/-! # Normal–Laplace densities and characteristic integrals

The finite-mixture convolution law identifies the Lebesgue density. Specializing
to a singleton gives the rate kernel with observational variance 1/n.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open LeanWikiLib.Probability.LaplaceGaussianCF
open Real MeasureTheory ProbabilityTheory Filter
open scoped Topology

private lemma singleton_weight (lam : ℝ) : isProbWeight {lam} (fun _ => 1) := by
  simp [isProbWeight]

private lemma singleton_rate {lam : ℝ} (hl : 0 < lam) : ∀ x ∈ ({lam} : Finset ℝ), 0 < x := by
  simpa using hl

theorem integral_normalLaplaceKernel_eq_one {n lam : ℝ} (hn : 0 < n) (hl : 0 < lam) :
    (∫ z, normalLaplaceKernel n hn lam z) = 1 := by
  simpa [finiteLaplaceGaussMixture, normalLaplaceKernel] using
    integral_finiteLaplaceGaussMixture_eq_one (invSampleSize_ne_zero n hn)
      (Finset.singleton_nonempty lam) (singleton_rate hl) (singleton_weight lam)

theorem integrable_normalLaplaceKernel {n lam : ℝ} (hn : 0 < n) (hl : 0 < lam) :
    Integrable (normalLaplaceKernel n hn lam) := by
  apply Integrable.of_integral_ne_zero
  rw [integral_normalLaplaceKernel_eq_one hn hl]
  exact one_ne_zero

/-- Fourier integral with positive phase for any finite probability mixture. -/
theorem integral_finiteLaplaceGaussMixture_char {v : NNReal} (hv : v ≠ 0)
    {s : Finset ℝ} (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) (t : ℝ) :
    (∫ z, (finiteLaplaceGaussMixture v s w z : ℂ) *
      Complex.exp (↑t * ↑z * Complex.I)) =
    (∑ lam ∈ s, (w lam : ℂ) * (laplaceCF lam t : ℂ)) *
      Complex.exp (-(v : ℂ) * (t : ℂ) ^ 2 / 2) := by
  have hprob : IsProbabilityMeasure (laplaceMixtureLaw s w) :=
    isProbabilityMeasure_laplaceMixtureLaw hs hpos hw
  calc
    _ = charFun (laplaceGaussMixtureLaw v s w) t := by
      rw [charFun_apply_real, laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw,
        integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_convDensity hpos)
          (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
      refine integral_congr_ae (ae_of_all _ fun z => ?_)
      dsimp only
      rw [ENNReal.toReal_ofReal (finiteLaplaceGaussMixture_pos hv hs hpos hw z).le,
        Complex.real_smul]
    _ = _ := by
      rw [laplaceGaussMixtureLaw, charFun_conv, charFun_laplaceMixtureLaw hs hpos hw,
        charFun_gaussianReal]
      simp [neg_div]

/-- The density integral realizes the algebraic characteristic function for every t. -/
theorem integral_normalLaplaceKernel_char {n lam : ℝ} (hn : 0 < n) (hl : 0 < lam) (t : ℝ) :
    (∫ z, (normalLaplaceKernel n hn lam z : ℂ) * Complex.exp (↑t * ↑z * Complex.I)) =
      (hierarchicalNullCF n lam t : ℂ) := by
  have h := integral_finiteLaplaceGaussMixture_char (invSampleSize_ne_zero n hn)
    (Finset.singleton_nonempty lam) (singleton_rate hl) (singleton_weight lam) t
  simp only [finiteLaplaceGaussMixture, Finset.sum_singleton, one_mul, Complex.ofReal_one] at h
  refine h.trans ?_
  rw [hierarchicalNullCF, Complex.ofReal_mul, Complex.ofReal_exp, mul_comm]
  congr 2
  push_cast
  rw [coe_invSampleSize]
  push_cast
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

/-- Joint continuity along any continuous family of positive variances and rates.
The local majorant is a constant multiple of the Laplace density at half the base rate. -/
theorem continuousAt_laplaceGaussConv_params {X : Type*} [TopologicalSpace X]
    [FirstCountableTopology X]
    {v : X → NNReal} {r z : X → ℝ} {x : X}
    (hv : ContinuousAt v x) (hr : ContinuousAt r x) (hz : ContinuousAt z x)
    (hvx : 0 < v x) (hrx : 0 < r x) :
    ContinuousAt (fun u => laplaceGaussConv (v u) (r u) (z u)) x := by
  let a := r x / 2
  have ha : 0 < a := half_pos hrx
  have hv' : ContinuousAt (fun u => (v u : ℝ)) x := NNReal.continuous_coe.continuousAt.comp hv
  have hvx' : 0 < (v x : ℝ) := hvx
  let c := fun u => (√(2 * π * (v u : ℝ)))⁻¹
  have hc : ContinuousAt c x :=
    (continuousAt_const.mul hv').sqrt.inv₀ (by dsimp; positivity)
  have hlo : ∀ᶠ u in 𝓝 x, a < r u := hr.eventually (lt_mem_nhds (half_lt_self hrx))
  have hhi : ∀ᶠ u in 𝓝 x, r u < 4 * a :=
    hr.eventually (gt_mem_nhds (by unfold a; linarith))
  have hc' : ∀ᶠ u in 𝓝 x, c u < c x + 1 :=
    hc.eventually (gt_mem_nhds (by linarith))
  unfold laplaceGaussConv
  refine continuousAt_of_dominated
    (Eventually.of_forall fun u =>
      (measurable_laplaceGaussIntegrand (v := v u) (r u) (z u)).aestronglyMeasurable)
    ?_ (((integrable_laplaceRateKernel ha).const_mul 4).mul_const (c x + 1)) ?_
  · filter_upwards [hlo, hhi, hc'] with u hl hu hcu
    filter_upwards with y
    have hp := laplaceRateKernel_nonneg (y := y) (ha.trans hl).le
    have hq := gaussianPDFReal_nonneg 0 (v u) (z u - y)
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hp hq)]
    have hk : laplaceRateKernel (r u) y ≤ 4 * laplaceRateKernel a y :=
      (laplaceRateKernel_le_mul_of_le ha hl.le).trans
        (mul_le_mul_of_nonneg_right ((div_le_iff₀ ha).mpr hu.le)
          (laplaceRateKernel_nonneg ha.le))
    exact mul_le_mul hk ((gaussianPDFReal_le_invSqrt (v := v u) (z u - y)).trans hcu.le)
      hq (hp.trans hk)
  · filter_upwards with y
    have hker : ContinuousAt (fun u => laplaceRateKernel (r u) y) x := by
      unfold laplaceRateKernel
      exact (hr.div_const 2).mul (Real.continuous_exp.continuousAt.comp (hr.neg.mul_const |y|))
    have hnum : ContinuousAt (fun u => -(z u - y - 0) ^ 2) x :=
      (((hz.sub_const y).sub_const 0).pow 2).neg
    have hden : ContinuousAt (fun u => 2 * (v u : ℝ)) x := hv'.const_mul 2
    have hne : 2 * (v x : ℝ) ≠ 0 := by positivity
    have hpdf : ContinuousAt (fun u => gaussianPDFReal 0 (v u) (z u - y)) x :=
      hc.mul (Real.continuous_exp.continuousAt.comp (hnum.div hden hne))
    exact hker.mul hpdf

theorem continuousOn_normalLaplaceKernel {n : ℝ} (hn : 0 < n) :
    ContinuousOn (fun p : ℝ × ℝ => normalLaplaceKernel n hn p.1 p.2) {p | 0 < p.1} := by
  intro p hp
  exact (continuousAt_laplaceGaussConv_params (v := fun _ => invSampleSize n hn)
    continuousAt_const continuous_fst.continuousAt continuous_snd.continuousAt
    (pos_iff_ne_zero.mpr (invSampleSize_ne_zero n hn)) hp).continuousWithinAt

theorem integrable_normalLaplaceKernel_char {n lam : ℝ} (hn : 0 < n) (hl : 0 < lam) (t : ℝ) :
    Integrable fun z : ℝ => (normalLaplaceKernel n hn lam z : ℂ) *
      Complex.exp (↑t * ↑z * Complex.I) := by
  have hc : Continuous fun z : ℝ => (normalLaplaceKernel n hn lam z : ℂ) *
      Complex.exp (↑t * ↑z * Complex.I) := by
    have hk := continuous_normalLaplaceKernel hn hl
    fun_prop
  refine (integrable_normalLaplaceKernel hn hl).mono' hc.aestronglyMeasurable ?_
  filter_upwards with z
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (normalLaplaceKernel_pos hn hl), ← Complex.ofReal_mul,
    Complex.norm_exp_ofReal_mul_I, mul_one]

/-- The real part is the bounded cosine test used in the affinity argument. -/
theorem integral_normalLaplaceKernel_cos {n lam : ℝ} (hn : 0 < n) (hl : 0 < lam) (t : ℝ) :
    (∫ z, normalLaplaceKernel n hn lam z * Real.cos (t * z)) =
      hierarchicalNullCF n lam t := by
  have h := integral_re (integrable_normalLaplaceKernel_char hn hl t)
  rw [integral_normalLaplaceKernel_char hn hl] at h
  change (∫ z, ((normalLaplaceKernel n hn lam z : ℂ) *
    Complex.exp (↑t * ↑z * Complex.I)).re) = (hierarchicalNullCF n lam t : ℂ).re at h
  simpa only [Complex.re_ofReal_mul, ← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re,
    Complex.ofReal_re] using h

theorem integral_normalLaplaceKernel_cos_sqrt {n lam : ℝ} (hn : 0 < n) (hl : 0 < lam) :
    (∫ z, normalLaplaceKernel n hn lam z * Real.cos (√n * z)) =
      exp (-1 / 2) * (lam ^ 2 / (lam ^ 2 + n)) := by
  rw [integral_normalLaplaceKernel_cos hn hl, hierarchicalNullCF,
    laplaceCF_fixed_rate_at_sqrt_n n lam hn, Real.sq_sqrt hn.le]
  congr 2
  field_simp

/-- Real test integral for two rates, including coincident rates and endpoint weights.
The linear identity also holds for arbitrary real coefficients η and 1−η. -/
theorem integral_twoRateKernel_cos {n L H : ℝ} (hn : 0 < n) (hL : 0 < L) (hH : 0 < H)
    (η t : ℝ) :
    (∫ z, (η * normalLaplaceKernel n hn L z + (1 - η) * normalLaplaceKernel n hn H z) *
      Real.cos (t * z)) = twoPointHierarchicalNullCF n L H η t := by
  have hint : ∀ r : ℝ, 0 < r → Integrable (fun z =>
      normalLaplaceKernel n hn r z * Real.cos (t * z)) := by
    intro r hr
    refine (integrable_normalLaplaceKernel hn hr).mul_bdd (c := 1) ?_ ?_
    · fun_prop
    · filter_upwards with z
      exact (Real.norm_eq_abs _).trans_le (Real.abs_cos_le_one _)
  simp_rw [add_mul, mul_assoc]
  rw [integral_add ((hint L hL).const_mul η) ((hint H hH).const_mul (1 - η)),
    integral_const_mul, integral_const_mul, integral_normalLaplaceKernel_cos hn hL,
    integral_normalLaplaceKernel_cos hn hH]
  unfold hierarchicalNullCF twoPointHierarchicalNullCF
  ring

/-- The matching null moment as a Lebesgue integral against the Gaussian density. -/
theorem integral_gaussianPDFReal_cos_sqrt {n : ℝ} (hn : 0 < n) :
    (∫ z, gaussianPDFReal 0 (invSampleSize n hn) z * Real.cos (√n * z)) = exp (-1 / 2) := by
  let v := invSampleSize n hn
  have hcf : charFun (gaussianReal 0 v) (√n) = (exp (-1 / 2) : ℂ) := by
    rw [charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    rw [← Complex.ofReal_pow, Real.sq_sqrt hn.le]
    unfold v
    rw [coe_invSampleSize]
    push_cast
    have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
    ring
  have hint : Integrable (fun z : ℝ => Complex.exp (↑(√n) * ↑z * Complex.I))
      (gaussianReal 0 v) := by
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    filter_upwards with z
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  have h := integral_re hint
  rw [← charFun_apply_real, hcf] at h
  change (∫ z : ℝ, (Complex.exp (↑(√n) * ↑z * Complex.I)).re ∂gaussianReal 0 v) =
    (exp (-1 / 2) : ℂ).re at h
  simp only [← Complex.ofReal_mul, Complex.exp_ofReal_mul_I_re, Complex.ofReal_re] at h
  rw [integral_gaussianReal_eq_integral_smul (invSampleSize_ne_zero n hn)] at h
  exact h

/-- The gap from the centered Gaussian characteristic value at frequency √n. -/
theorem twoRateKernel_cos_gap {n L H : ℝ} (hn : 0 < n) (hL : 0 < L) (hH : 0 < H)
    (η : ℝ) :
    (∫ z, gaussianPDFReal 0 (invSampleSize n hn) z * Real.cos (√n * z)) -
      (∫ z, (η * normalLaplaceKernel n hn L z + (1 - η) * normalLaplaceKernel n hn H z) *
        Real.cos (√n * z)) =
    exp (-1 / 2) * (η * (n / (L ^ 2 + n)) + (1 - η) * (n / (H ^ 2 + n))) := by
  rw [integral_gaussianPDFReal_cos_sqrt hn, integral_twoRateKernel_cos hn hL hH,
    twoPointHierarchicalNullCF_at_sqrt_n n L H η hn,
    laplaceCF_fixed_rate_at_sqrt_n n L hn, laplaceCF_fixed_rate_at_sqrt_n n H hn]
  have h (r : ℝ) : r ^ 2 / (r ^ 2 + n) = 1 - n / (r ^ 2 + n) := by
    field_simp
    ring
  rw [h L, h H]
  ring

end LeanWikiLib.Probability.LaplaceGaussianConvolution
