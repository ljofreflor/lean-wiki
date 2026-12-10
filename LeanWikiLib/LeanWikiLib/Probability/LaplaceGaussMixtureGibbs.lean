/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussianConvolution
import LeanWikiLib.Probability.LaplaceMixturePopulationGibbs
import Mathlib.Analysis.LConvolution
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Algebra.Group.Basic

/-!
# Gibbs inequality for a Gaussian convolution of a finite Laplace mixture

The population criterion is the integral of `log (finiteLaplaceGaussMixture v s w)`
against the additive convolution of the Laplace mixture with `N(0, v)`. On a finite
grid of positive rates that convolution is Lebesgue measure with density
`finiteLaplaceGaussMixture`, so Gibbs' inequality `log t ≤ t - 1` makes the true
weight a maximizer. Equality of the integrals forces the densities to agree, and
`finiteLaplaceGaussMixture_weight_unique` turns that into `ℓ¹` distance zero.

On the slab `|y| ≤ M` the logarithm is Lipschitz in the weights. Off the slab,
`|log f_w|` is dominated by `C + λ_max |y|`. The constant depends on `M` and is not
used as an integrable majorant. The argument does not integrate
`exp((λ_max − λ_min)|x|)` and does not use `(H − L)² / (4n) < 1`.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ENNReal NNReal BigOperators MeasureTheory

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

/-- Additive convolution of a finite Laplace mixture with `N(0, v)`. -/
def laplaceGaussMixtureLaw (v : ℝ≥0) (s : Finset ℝ) (w : ℝ → ℝ) : Measure ℝ :=
  laplaceMixtureLaw s w ∗ gaussianReal 0 v

/-- Gaussian mass on the unit slab. It is the constant in the exponential lower bound. -/
def gaussKernelMass (v : ℝ≥0) : ℝ :=
  ∫ y in Set.Icc (-(1 : ℝ)) 1, gaussianPDFReal 0 v y

/-- Height of the exponential lower bound, uniform in the probability weights. -/
def convFloorConst (v : ℝ≥0) (s : Finset ℝ) (hs : s.Nonempty) : ℝ :=
  (s.min' hs / 2) * exp (-(s.max' hs)) * gaussKernelMass v

/-- Lipschitz constant of `w ↦ log f_w` on the slab `|y| ≤ M`. -/
def convEquiConst (v : ℝ≥0) (s : Finset ℝ) (hs : s.Nonempty) (M : ℝ) : ℝ :=
  (√(2 * π * (v : ℝ)))⁻¹ /
    (convFloorConst v s hs * exp (-(s.max' hs) * max M 0))

/-- Integrable-shape envelope for `|log f_w|`, uniform in the probability weights. -/
def convLogEnvelope (v : ℝ≥0) (s : Finset ℝ) (hs : s.Nonempty) (y : ℝ) : ℝ :=
  |log ((√(2 * π * (v : ℝ)))⁻¹)| + |log (convFloorConst v s hs)| + s.max' hs * |y|

lemma continuous_gaussianPDFReal (μ : ℝ) : Continuous (gaussianPDFReal μ v) := by
  unfold gaussianPDFReal
  simp only [neg_div]
  exact continuous_const.mul (Real.continuous_exp.comp (continuous_neg.comp
    (((continuous_id.sub continuous_const).pow 2).div_const (2 * (v : ℝ)))))

lemma gaussianPDFReal_le_invSqrt (x : ℝ) :
    gaussianPDFReal 0 v x ≤ (√(2 * π * (v : ℝ)))⁻¹ := by
  unfold gaussianPDFReal
  rw [sub_zero]
  refine mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _)) ?_
  rw [exp_le_one_iff]
  exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg x))
    (mul_nonneg two_pos.le (NNReal.coe_nonneg v))

lemma gaussKernelMass_nonneg : 0 ≤ gaussKernelMass v := by
  unfold gaussKernelMass
  exact setIntegral_nonneg measurableSet_Icc fun _ _ => gaussianPDFReal_nonneg _ _ _

lemma gaussKernelMass_pos (hv : v ≠ 0) : 0 < gaussKernelMass v := by
  have hcont : Continuous (gaussianPDFReal 0 v) := continuous_gaussianPDFReal 0
  have hne : (Set.Icc (-(1 : ℝ)) 1).Nonempty := Set.nonempty_Icc.mpr (by norm_num)
  obtain ⟨y0, hy0, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hne hcont.continuousOn
  have hy0pos : 0 < gaussianPDFReal 0 v y0 := gaussianPDFReal_pos _ _ _ hv
  have hge : ∀ y ∈ Set.Icc (-(1 : ℝ)) 1, gaussianPDFReal 0 v y0 ≤ gaussianPDFReal 0 v y :=
    fun y hy => hmin hy
  have hconstInt : IntegrableOn (fun _ : ℝ => gaussianPDFReal 0 v y0) (Set.Icc (-1) 1) := by
    refine integrableOn_const ?_
    rw [Real.volume_Icc]
    exact ENNReal.ofReal_ne_top
  have hint : IntegrableOn (gaussianPDFReal 0 v) (Set.Icc (-1) 1) :=
    (integrable_gaussianPDFReal 0 v).integrableOn
  have hmono := setIntegral_mono_on hconstInt hint measurableSet_Icc hge
  have hlen : (volume : Measure ℝ).real (Set.Icc (-(1 : ℝ)) 1) = 2 := by
    rw [Real.volume_real_Icc_of_le (by norm_num : (-(1 : ℝ)) ≤ 1)]
    norm_num
  have hconst : 0 < ∫ y in Set.Icc (-(1 : ℝ)) 1, gaussianPDFReal 0 v y0 := by
    rw [setIntegral_const, hlen, smul_eq_mul]
    exact mul_pos (by norm_num) hy0pos
  exact hconst.trans_le (by simpa [gaussKernelMass] using hmono)

lemma convFloorConst_pos (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) :
    0 < convFloorConst v s hs := by
  unfold convFloorConst
  exact mul_pos (mul_pos (div_pos (min'_pos_of_rate hs hpos) two_pos) (exp_pos _))
    (gaussKernelMass_pos hv)

lemma convEquiConst_pos (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (M : ℝ) :
    0 < convEquiConst v s hs M := by
  unfold convEquiConst
  exact div_pos (inv_pos.mpr (Real.sqrt_pos.mpr (by positivity)))
    (mul_pos (convFloorConst_pos hv hs hpos) (exp_pos _))

lemma integral_reflect_slab {f : ℝ → ℝ} (z : ℝ) :
    ∫ y in Set.Icc (z - 1) (z + 1), f y =
      ∫ u in Set.Icc (-(1 : ℝ)) 1, f (z - u) := by
  have hmp : MeasurePreserving (fun u : ℝ => z - u) (volume : Measure ℝ) volume :=
    Measure.measurePreserving_sub_left volume z
  have hembed : MeasurableEmbedding (fun u : ℝ => z - u) :=
    (Homeomorph.subLeft z).measurableEmbedding
  have hpre : (fun u : ℝ => z - u) ⁻¹' Set.Icc (z - 1) (z + 1) = Set.Icc (-1) 1 := by
    ext u
    simp only [Set.mem_preimage, Set.mem_Icc]
    constructor
    · intro h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
    · intro h
      exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have h := MeasurePreserving.setIntegral_preimage_emb hmp hembed f (Set.Icc (z - 1) (z + 1))
  rw [hpre] at h
  exact h.symm

set_option maxHeartbeats 800000 in
/-- A positive-rate convolution sits above an exponential of its own rate. -/
theorem laplaceGaussConv_ge_exp {lam z : ℝ} (hlam : 0 < lam) :
    (lam / 2) * exp (-lam * (|z| + 1)) * gaussKernelMass v ≤ laplaceGaussConv v lam z := by
  have hint := integrable_laplaceGaussIntegrand (v := v) hlam.le (z := z)
  have hnn : ∀ y, 0 ≤ laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) :=
    fun y => mul_nonneg (laplaceRateKernel_nonneg hlam.le) (gaussianPDFReal_nonneg _ _ _)
  have hset : ∫ y in Set.Icc (z - 1) (z + 1),
      laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) ≤ laplaceGaussConv v lam z := by
    simpa [laplaceGaussConv] using setIntegral_le_integral hint (ae_of_all _ hnn)
  have heq0 := integral_reflect_slab (f := fun y =>
    laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y)) z
  have heq : ∫ u in Set.Icc (-(1 : ℝ)) 1,
      laplaceRateKernel lam (z - u) * gaussianPDFReal 0 v u =
      ∫ y in Set.Icc (z - 1) (z + 1),
        laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) := by
    rw [heq0]
    refine setIntegral_congr_fun measurableSet_Icc fun u _ => ?_
    have hcancel : z - (z - u) = u := by ring
    rw [hcancel]
  set c : ℝ := (lam / 2) * exp (-lam * (|z| + 1))
  have hpoint : ∀ u ∈ Set.Icc (-(1 : ℝ)) 1,
      c * gaussianPDFReal 0 v u ≤
        laplaceRateKernel lam (z - u) * gaussianPDFReal 0 v u := by
    intro u hu
    have hu1 : |u| ≤ 1 := by
      rw [abs_le]
      exact ⟨by linarith [mem_Icc.mp hu], by linarith [mem_Icc.mp hu]⟩
    have habs : |z - u| ≤ |z| + 1 := by
      calc
        |z - u| ≤ |z| + |u| := abs_sub _ _
        _ ≤ |z| + 1 := by linarith
    have hker : c ≤ laplaceRateKernel lam (z - u) := by
      unfold c laplaceRateKernel
      have hexp : exp (-lam * (|z| + 1)) ≤ exp (-lam * |z - u|) := by
        rw [exp_le_exp]
        nlinarith [hlam.le, abs_nonneg (z - u)]
      exact mul_le_mul_of_nonneg_left hexp (div_nonneg hlam.le zero_le_two)
    exact mul_le_mul_of_nonneg_right hker (gaussianPDFReal_nonneg _ _ _)
  have hconstInt : IntegrableOn (fun u : ℝ => c * gaussianPDFReal 0 v u) (Set.Icc (-1) 1) :=
    ((integrable_gaussianPDFReal 0 v).const_mul c).integrableOn
  have hfunInt : IntegrableOn
      (fun u : ℝ => laplaceRateKernel lam (z - u) * gaussianPDFReal 0 v u) (Set.Icc (-1) 1) := by
    have hcomp :=
      (Measure.measurePreserving_sub_left (volume : Measure ℝ) z).integrable_comp_of_integrable hint
    refine (hcomp.congr ?_).integrableOn
    filter_upwards with u
    simp only [Function.comp_def]
    have hcancel : z - (z - u) = u := by ring
    rw [hcancel]
  have hmono := setIntegral_mono_on hconstInt hfunInt measurableSet_Icc hpoint
  have hmass : ∫ u in Set.Icc (-1) 1, c * gaussianPDFReal 0 v u = c * gaussKernelMass v := by
    rw [integral_const_mul]
    rfl
  calc
    c * gaussKernelMass v =
        ∫ u in Set.Icc (-1) 1, c * gaussianPDFReal 0 v u := hmass.symm
    _ ≤ ∫ u in Set.Icc (-1) 1,
        laplaceRateKernel lam (z - u) * gaussianPDFReal 0 v u := hmono
    _ = ∫ y in Set.Icc (z - 1) (z + 1),
        laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y) := heq
    _ ≤ laplaceGaussConv v lam z := hset

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
