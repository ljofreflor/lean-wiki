/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureMeasurableArgmax
import Mathlib.MeasureTheory.Group.LIntegral
import Mathlib.MeasureTheory.Group.MeasurableEquiv
import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue
import Mathlib.MeasureTheory.Measure.Haar.OfBasis
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral

/-!
# Location shift of a Gaussian convolution of a finite Laplace mixture

`laplaceGaussMixtureLaw` is symmetric about zero: its barycenter is `0`.
An orthogonal pilot at a coefficient `μ` is the translate of that law by `μ`.
The barycenter of the translate is `μ`, so a nonzero coefficient is not the
centered law. Subtracting `μ` restores the centered convolution.

The population integral of `log (finiteLaplaceGaussMixture v s w (· - μ))`
against the shifted law is the centered population log-likelihood, so Gibbs'
inequality and `ℓ¹` uniqueness transfer. The measurable selector
`convSampleNpmle`, applied to the centered sample, maximizes that shifted
empirical criterion and converges in probability to the true weights.

The argument does not integrate `exp((λ_max − λ_min)|x|)` and does not use
`(H − L)² / (4n) < 1`.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Real MeasureTheory ProbabilityTheory Filter Set Finset
open scoped Topology ENNReal NNReal BigOperators MeasureTheory

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

lemma gaussianPDFReal_neg (x : ℝ) : gaussianPDFReal 0 v (-x) = gaussianPDFReal 0 v x := by
  unfold gaussianPDFReal
  rw [sub_zero, sub_zero, neg_sq]

lemma laplaceRateKernel_neg (lam y : ℝ) :
    laplaceRateKernel lam (-y) = laplaceRateKernel lam y := by
  simp [laplaceRateKernel, abs_neg]

lemma laplaceGaussConv_neg {lam z : ℝ} :
    laplaceGaussConv v lam (-z) = laplaceGaussConv v lam z := by
  unfold laplaceGaussConv
  have hembed : MeasurableEmbedding (fun y : ℝ => -y) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hmap := hembed.integral_map (μ := (volume : Measure ℝ))
    (fun y => laplaceRateKernel lam y * gaussianPDFReal 0 v (z - y))
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hmap
  have hcomp : ∀ y,
      laplaceRateKernel lam (-y) * gaussianPDFReal 0 v (z - -y) =
        laplaceRateKernel lam y * gaussianPDFReal 0 v (-z - y) := by
    intro y
    rw [laplaceRateKernel_neg]
    have harg : z - -y = -(-z - y) := by ring
    rw [harg, gaussianPDFReal_neg]
  rw [integral_congr_ae (ae_of_all _ hcomp)] at hmap
  exact hmap.symm

lemma finiteLaplaceGaussMixture_neg (w : ℝ → ℝ) (z : ℝ) :
    finiteLaplaceGaussMixture v s w (-z) = finiteLaplaceGaussMixture v s w z := by
  unfold finiteLaplaceGaussMixture
  refine sum_congr rfl fun _ _ => ?_
  rw [laplaceGaussConv_neg]

/-- The centered convolution is integrable in the identity, so it has a barycenter. -/
theorem integrable_id_laplaceGaussMixtureLaw (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    {w : ℝ → ℝ} (hw : isProbWeight s w) :
    Integrable (fun y : ℝ => y) (laplaceGaussMixtureLaw v s w) := by
  refine (integrable_abs_laplaceGaussMixtureLaw hs hpos hw).mono'
    continuous_id.aestronglyMeasurable ?_
  filter_upwards with y
  simp [Real.norm_eq_abs]

/-- Symmetry about zero makes the barycenter of the centered convolution vanish. -/
theorem integral_id_laplaceGaussMixtureLaw (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) :
    ∫ y, y ∂(laplaceGaussMixtureLaw v s w) = 0 := by
  rw [laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw,
    integral_withDensity_eq_integral_toReal_smul (measurable_ofReal_convDensity hpos)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) (fun y => y)]
  have hnn : ∀ y, 0 ≤ finiteLaplaceGaussMixture v s w y :=
    fun y => (finiteLaplaceGaussMixture_pos hv hs hpos hw y).le
  have hrew : (fun y => (ENNReal.ofReal (finiteLaplaceGaussMixture v s w y)).toReal • y) =
      fun y => y * finiteLaplaceGaussMixture v s w y := by
    funext y
    rw [ENNReal.toReal_ofReal (hnn y), smul_eq_mul, mul_comm]
  rw [hrew]
  set f : ℝ → ℝ := finiteLaplaceGaussMixture v s w
  have hint : Integrable (fun y => y * f y) := by
    refine (integrable_abs_mul_finiteLaplaceGaussMixture hv hs hpos hw).mono'
      ((continuous_id.mul (continuous_finiteLaplaceGaussMixture (v := v) hpos))).aestronglyMeasurable ?_
    filter_upwards with y
    exact le_of_eq (by rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hnn y)])
  have hembed : MeasurableEmbedding (fun y : ℝ => -y) :=
    (MeasurableEquiv.neg ℝ).measurableEmbedding
  have hmap := hembed.integral_map (μ := (volume : Measure ℝ)) (fun y => y * f y)
  rw [Measure.map_neg_eq_self (volume : Measure ℝ)] at hmap
  have hcomp : ∀ y, -y * f (-y) = -(y * f y) := by
    intro y
    have heven : f (-y) = f y := by
      simpa [f] using finiteLaplaceGaussMixture_neg (v := v) (s := s) w y
    rw [heven]
    ring
  rw [integral_congr_ae (ae_of_all _ hcomp), integral_neg] at hmap
  linarith

/-- Law of an orthogonal pilot at coefficient `μ`: the centered convolution translated by `μ`. -/
def shiftedLaplaceGaussMixtureLaw (μ : ℝ) (v : ℝ≥0) (s : Finset ℝ) (w : ℝ → ℝ) : Measure ℝ :=
  (laplaceGaussMixtureLaw v s w).map (fun y => y + μ)

/-- Subtracting the coefficient returns the centered convolution. -/
theorem shiftedLaplaceGaussMixtureLaw_map_sub (μ : ℝ) (w : ℝ → ℝ) :
    (shiftedLaplaceGaussMixtureLaw μ v s w).map (fun y => y - μ) =
      laplaceGaussMixtureLaw v s w := by
  unfold shiftedLaplaceGaussMixtureLaw
  rw [Measure.map_map (f := fun y => y + μ) (g := fun y => y - μ) (by fun_prop) (by fun_prop)]
  have hcomp : ((fun y : ℝ => y - μ) ∘ fun y => y + μ) = id := by
    funext y
    rw [Function.comp_apply, id_eq]
    ring
  rw [hcomp, Measure.map_id]

theorem integrable_id_shiftedLaplaceGaussMixtureLaw (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) :
    Integrable (fun y : ℝ => y) (shiftedLaplaceGaussMixtureLaw μ v s w) := by
  rw [shiftedLaplaceGaussMixtureLaw, (measurableEmbedding_addRight μ).integrable_map_iff]
  have : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hfun : ((fun y : ℝ => y) ∘ fun y => y + μ) = fun y => y + μ := by
    funext y
    rfl
  rw [hfun]
  exact (integrable_id_laplaceGaussMixtureLaw (v := v) hs hpos hw).add (integrable_const μ)

/-- The barycenter of the shifted pilot is the coefficient. -/
theorem integral_id_shiftedLaplaceGaussMixtureLaw (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) :
    ∫ y, y ∂(shiftedLaplaceGaussMixtureLaw μ v s w) = μ := by
  have hembed : MeasurableEmbedding (fun y : ℝ => y + μ) := measurableEmbedding_addRight μ
  rw [shiftedLaplaceGaussMixtureLaw, hembed.integral_map]
  have : IsProbabilityMeasure (laplaceGaussMixtureLaw v s w) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hw
  have hid := integrable_id_laplaceGaussMixtureLaw (v := v) hs hpos hw
  have hconst : Integrable (fun _ : ℝ => μ) (laplaceGaussMixtureLaw v s w) := integrable_const μ
  rw [integral_add hid hconst, integral_id_laplaceGaussMixtureLaw (v := v) hv hs hpos hw,
    integral_const, probReal_univ, one_smul, zero_add]

/-- The centered law is the pilot law if and only if the coefficient is zero. -/
theorem shiftedLaplaceGaussMixtureLaw_eq_center_iff (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) :
    shiftedLaplaceGaussMixtureLaw μ v s w = laplaceGaussMixtureLaw v s w ↔ μ = 0 := by
  constructor
  · intro h
    have hshift := integral_id_shiftedLaplaceGaussMixtureLaw hv hs hpos hw μ
    rw [h, integral_id_laplaceGaussMixtureLaw hv hs hpos hw] at hshift
    exact hshift.symm
  · rintro rfl
    unfold shiftedLaplaceGaussMixtureLaw
    have hfun : (fun y : ℝ => y + 0) = id := by
      funext y
      simp [id_eq]
    rw [hfun, Measure.map_id]

/-- The shifted pilot is Lebesgue measure with the translated convolved density. -/
theorem shiftedLaplaceGaussMixtureLaw_eq_withDensity (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {w : ℝ → ℝ} (hw : isProbWeight s w) (μ : ℝ) :
    shiftedLaplaceGaussMixtureLaw μ v s w =
      (volume : Measure ℝ).withDensity fun z =>
        ENNReal.ofReal (finiteLaplaceGaussMixture v s w (z - μ)) := by
  rw [shiftedLaplaceGaussMixtureLaw, laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw]
  refine Measure.ext fun t ht => ?_
  have hadd : Measurable (fun y : ℝ => y + μ) := by fun_prop
  rw [Measure.map_apply hadd ht,
    withDensity_apply (fun z => ENNReal.ofReal (finiteLaplaceGaussMixture v s w z))
      (ht.preimage hadd),
    withDensity_apply (fun z => ENNReal.ofReal (finiteLaplaceGaussMixture v s w (z - μ))) ht]
  rw [← lintegral_indicator (ht.preimage hadd), ← lintegral_indicator ht]
  have htrans := lintegral_add_right_eq_self (μ := (volume : Measure ℝ))
    (fun z => t.indicator (fun u => ENNReal.ofReal (finiteLaplaceGaussMixture v s w (u - μ))) z) μ
  rw [← htrans]
  refine lintegral_congr fun y => ?_
  by_cases hy : y + μ ∈ t
  · have hy' : y ∈ (fun z => z + μ) ⁻¹' t := hy
    rw [Set.indicator_of_mem hy', Set.indicator_of_mem hy, add_sub_cancel_right]
  · have hy' : y ∉ (fun z => z + μ) ⁻¹' t := hy
    rw [Set.indicator_of_notMem hy', Set.indicator_of_notMem hy]

/-- A known location does not change identification of the weights. -/
theorem shiftedLaplaceGaussMixture_weight_unique (hv : v ≠ 0) (hpos : ∀ lam ∈ s, 0 < lam)
    {w w' : ℝ → ℝ} (μ : ℝ)
    (hEq : ∀ z, finiteLaplaceGaussMixture v s w (z - μ) =
      finiteLaplaceGaussMixture v s w' (z - μ)) :
    ∀ lam ∈ s, w lam = w' lam := by
  refine finiteLaplaceGaussMixture_weight_unique (v := v) s w w' hv hpos ?_
  intro t
  simpa [add_sub_cancel_right] using hEq (t + μ)

/-- Equal shifted pilot laws have the same coefficient and the same weights. -/
theorem shiftedLaplaceGaussMixtureLaw_injective (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {μ μ' : ℝ} {w w' : ℝ → ℝ}
    (hw : isProbWeight s w) (hw' : isProbWeight s w')
    (h : shiftedLaplaceGaussMixtureLaw μ v s w = shiftedLaplaceGaussMixtureLaw μ' v s w') :
    μ = μ' ∧ ∀ lam ∈ s, w lam = w' lam := by
  have hμ : μ = μ' := by
    have h1 := integral_id_shiftedLaplaceGaussMixtureLaw hv hs hpos hw μ
    have h2 := integral_id_shiftedLaplaceGaussMixtureLaw hv hs hpos hw' μ'
    rw [h] at h1
    linarith
  subst hμ
  have hcent : laplaceGaussMixtureLaw v s w = laplaceGaussMixtureLaw v s w' := by
    have hsub := congrArg (Measure.map (fun y : ℝ => y - μ)) h
    simpa [shiftedLaplaceGaussMixtureLaw_map_sub] using hsub
  rw [laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw,
    laplaceGaussMixtureLaw_eq_withDensity hv hs hpos hw'] at hcent
  set f : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (finiteLaplaceGaussMixture v s w y)
  set g : ℝ → ℝ≥0∞ := fun y => ENNReal.ofReal (finiteLaplaceGaussMixture v s w' y)
  have hf : Measurable f := measurable_ofReal_convDensity hpos
  have hg : Measurable g := measurable_ofReal_convDensity hpos
  have hfrn := Measure.rnDeriv_withDensity (volume : Measure ℝ) hf
  have hgrn := Measure.rnDeriv_withDensity (volume : Measure ℝ) hg
  rw [hcent] at hfrn
  have hae : f =ᵐ[volume] g := hfrn.symm.trans hgrn
  have hnn : ∀ y, 0 ≤ finiteLaplaceGaussMixture v s w y :=
    fun y => (finiteLaplaceGaussMixture_pos hv hs hpos hw y).le
  have hnn' : ∀ y, 0 ≤ finiteLaplaceGaussMixture v s w' y :=
    fun y => (finiteLaplaceGaussMixture_pos hv hs hpos hw' y).le
  have haeReal : (fun y => finiteLaplaceGaussMixture v s w y) =ᵐ[volume]
      fun y => finiteLaplaceGaussMixture v s w' y := by
    filter_upwards [hae] with y hy
    exact (ENNReal.ofReal_eq_ofReal_iff (hnn y) (hnn' y)).mp hy
  have hcont : Continuous (finiteLaplaceGaussMixture v s w) :=
    continuous_finiteLaplaceGaussMixture hpos
  have hcont' : Continuous (finiteLaplaceGaussMixture v s w') :=
    continuous_finiteLaplaceGaussMixture hpos
  have hden : finiteLaplaceGaussMixture v s w = finiteLaplaceGaussMixture v s w' :=
    (Continuous.ae_eq_iff_eq (volume : Measure ℝ) hcont hcont').mp haeReal
  refine ⟨rfl, shiftedLaplaceGaussMixture_weight_unique (v := v) hv hpos (μ := 0) ?_⟩
  intro z
  simpa using congrFun hden z

/-- Population log-likelihood of the rate weights at a coefficient `μ`. -/
def shiftedConvPopLogLik (μ : ℝ) (v : ℝ≥0) (Q : Measure ℝ) (s : Finset ℝ) (w : ℝ → ℝ) : ℝ :=
  ∫ y, log (finiteLaplaceGaussMixture v s w (y - μ)) ∂Q

theorem shiftedConvPopLogLik_eq (μ : ℝ) (wstar w : ℝ → ℝ) :
    shiftedConvPopLogLik μ v (shiftedLaplaceGaussMixtureLaw μ v s wstar) s w =
      convPopLogLik v (laplaceGaussMixtureLaw v s wstar) s w := by
  unfold shiftedConvPopLogLik convPopLogLik shiftedLaplaceGaussMixtureLaw
  rw [(measurableEmbedding_addRight μ).integral_map]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  exact congr_arg (fun t => log (finiteLaplaceGaussMixture v s w t)) (by ring)

theorem shiftedConvPopLogLik_le_of_wellSpecified (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {wstar w : ℝ → ℝ}
    (hwstar : isProbWeight s wstar) (hw : isProbWeight s w) (μ : ℝ) :
    shiftedConvPopLogLik μ v (shiftedLaplaceGaussMixtureLaw μ v s wstar) s w ≤
      shiftedConvPopLogLik μ v (shiftedLaplaceGaussMixtureLaw μ v s wstar) s wstar := by
  rw [shiftedConvPopLogLik_eq, shiftedConvPopLogLik_eq]
  exact convPopLogLik_le_of_wellSpecified hv hs hpos hwstar hw

theorem l1On_eq_zero_of_shiftedConvPopLogLik_eq (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {wstar w : ℝ → ℝ}
    (hwstar : isProbWeight s wstar) (hw : isProbWeight s w) (μ : ℝ)
    (heq : shiftedConvPopLogLik μ v (shiftedLaplaceGaussMixtureLaw μ v s wstar) s w =
      shiftedConvPopLogLik μ v (shiftedLaplaceGaussMixtureLaw μ v s wstar) s wstar) :
    l1On s w wstar = 0 := by
  rw [shiftedConvPopLogLik_eq, shiftedConvPopLogLik_eq] at heq
  exact l1On_eq_zero_of_convPopLogLik_eq hv hs hpos hwstar hw heq

theorem shiftedConvPopLogLik_eq_iff_l1On_eq_zero (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) {wstar w : ℝ → ℝ}
    (hwstar : isProbWeight s wstar) (hw : isProbWeight s w) (μ : ℝ) :
    shiftedConvPopLogLik μ v (shiftedLaplaceGaussMixtureLaw μ v s wstar) s w =
        shiftedConvPopLogLik μ v (shiftedLaplaceGaussMixtureLaw μ v s wstar) s wstar ↔
      l1On s w wstar = 0 := by
  constructor
  · exact l1On_eq_zero_of_shiftedConvPopLogLik_eq hv hs hpos hwstar hw μ
  · intro hl1
    rw [shiftedConvPopLogLik_eq, shiftedConvPopLogLik_eq]
    exact convPopLogLik_eq_of_l1On_eq_zero (v := v)
      (Q := laplaceGaussMixtureLaw v s wstar) hl1

/-- Center a sample by a coefficient. -/
def centerPilot (μ : ℝ) (x : ℕ → ℝ) : ℕ → ℝ := fun i => x i - μ

lemma measurable_centerPilot (μ : ℝ) : Measurable (centerPilot μ) :=
  Measurable.of_eval fun i => (measurable_pi_apply i).sub measurable_const

/-- Empirical log-likelihood of the rate weights at a known coefficient. -/
def shiftedConvEmp (μ : ℝ) (v : ℝ≥0) (s : Finset ℝ) (w : ℝ → ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, log (finiteLaplaceGaussMixture v s w (x i - μ))

lemma shiftedConvEmp_eq (μ : ℝ) (w : ℝ → ℝ) (n : ℕ) (x : ℕ → ℝ) :
    shiftedConvEmp μ v s w n x = convEmp v s w n (centerPilot μ x) := rfl

/-- A maximizer of the shifted empirical log-likelihood. -/
def IsShiftedConvSampleMax (μ : ℝ) (v : ℝ≥0) (s : Finset ℝ) (n : ℕ) (x : ℕ → ℝ)
    (w : ℝ → ℝ) : Prop :=
  isProbWeight s w ∧ ∀ w', isProbWeight s w' →
    shiftedConvEmp μ v s w' n x ≤ shiftedConvEmp μ v s w n x

lemma isShiftedConvSampleMax_iff (μ : ℝ) (n : ℕ) (x : ℕ → ℝ) (w : ℝ → ℝ) :
    IsShiftedConvSampleMax μ v s n x w ↔ IsConvSampleMax v s n (centerPilot μ x) w := by
  unfold IsShiftedConvSampleMax IsConvSampleMax
  simp only [shiftedConvEmp_eq]

theorem convSampleNpmle_isShiftedSampleMax [NeZero v] (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam)
    (μ : ℝ) (n : ℕ) (x : ℕ → ℝ) :
    IsShiftedConvSampleMax μ v s n x (convSampleNpmle (v := v) s n (centerPilot μ x)) := by
  rw [isShiftedConvSampleMax_iff]
  exact convSampleNpmle_isSampleMax (v := v) hs hpos n (centerPilot μ x)

theorem measurable_shiftedConvSampleNpmle [NeZero v] (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam)
    (μ : ℝ) (n : ℕ) (lam : ℝ) :
    Measurable fun x : ℕ → ℝ => convSampleNpmle (v := v) s n (centerPilot μ x) lam :=
  (measurable_convSampleNpmle (v := v) hs hpos n lam).comp (measurable_centerPilot μ)

theorem measurableSet_shiftedConvSampleNpmle_far [NeZero v] (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam)
    (μ : ℝ) (n : ℕ) (wstar : ℝ → ℝ) (ε : ℝ) :
    MeasurableSet {x : ℕ → ℝ |
      ε ≤ l1On s (convSampleNpmle (v := v) s n (centerPilot μ x)) wstar} :=
  (measurableSet_convSampleNpmle_far (v := v) hs hpos n wstar ε).preimage
    (measurable_centerPilot μ)

/-- Pushing an i.i.d. translate back by the same coefficient restores the original product law. -/
theorem iidReal_map_centerPilot {μ : ℝ} {Q : Measure ℝ} [IsProbabilityMeasure Q] :
    (iidReal (Q.map (fun y => y + μ))).map (centerPilot μ) = iidReal Q := by
  have hprob : IsProbabilityMeasure (Q.map (fun y => y + μ)) := inferInstance
  refine Measure.eq_infinitePi (fun _ : ℕ => Q) ?_
  intro tBox u hu
  have hbox : MeasurableSet (Set.pi (tBox : Set ℕ) u) :=
    MeasurableSet.pi tBox.countable_toSet fun i hi => hu i
  rw [Measure.map_apply (measurable_centerPilot μ) hbox]
  have hpre : centerPilot μ ⁻¹' Set.pi (tBox : Set ℕ) u =
      Set.pi (tBox : Set ℕ) fun i => (fun y : ℝ => y - μ) ⁻¹' u i := by
    ext x
    simp [centerPilot, Set.mem_pi, Set.mem_preimage]
  rw [hpre, iidReal]
  have hmeas : ∀ i ∈ tBox, MeasurableSet ((fun y : ℝ => y - μ) ⁻¹' u i) :=
    fun i _ => (hu i).preimage (measurable_id.sub measurable_const)
  rw [Measure.infinitePi_pi (fun _ : ℕ => Q.map (fun y => y + μ)) hmeas]
  refine prod_congr rfl fun i hi => ?_
  have hprei : MeasurableSet ((fun y : ℝ => y - μ) ⁻¹' u i) :=
    (hu i).preimage (measurable_id.sub measurable_const)
  rw [Measure.map_apply (f := fun y => y + μ) (by fun_prop) hprei]
  have hset : (fun y : ℝ => y + μ) ⁻¹' ((fun y => y - μ) ⁻¹' u i) = u i := by
    ext y
    simp
  rw [hset]

/-- After centering by the true coefficient, the convolved selector converges in probability
to the mixing weights. -/
theorem tendsto_measureReal_convSampleNpmle_of_shift [NeZero v] (hv : v ≠ 0)
    (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar)
    (μ : ℝ) {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).real
        {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (centerPilot μ x)) wstar})
      atTop (𝓝 0) := by
  have hprob : IsProbabilityMeasure (laplaceGaussMixtureLaw v s wstar) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hwstar
  have hprobShift : IsProbabilityMeasure (shiftedLaplaceGaussMixtureLaw μ v s wstar) := by
    simpa [shiftedLaplaceGaussMixtureLaw] using
      (inferInstance : IsProbabilityMeasure
        ((laplaceGaussMixtureLaw v s wstar).map (fun y => y + μ)))
  refine (tendsto_measureReal_convSampleNpmle_of_pilot hv hs hpos wstar hwstar hε).congr fun n => ?_
  have hset := measurableSet_convSampleNpmle_far (v := v) hs hpos n wstar ε
  have hpre : {x | ε ≤ l1On s (convSampleNpmle (v := v) s n (centerPilot μ x)) wstar} =
      centerPilot μ ⁻¹' {x | ε ≤ l1On s (convSampleNpmle (v := v) s n x) wstar} := by
    ext x
    rfl
  have hmap : (iidReal (shiftedLaplaceGaussMixtureLaw μ v s wstar)).map (centerPilot μ) =
      iidReal (laplaceGaussMixtureLaw v s wstar) := by
    simpa [shiftedLaplaceGaussMixtureLaw] using
      (iidReal_map_centerPilot (μ := μ) (Q := laplaceGaussMixtureLaw v s wstar))
  rw [hpre, ← map_measureReal_apply (measurable_centerPilot μ) hset, hmap]

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
