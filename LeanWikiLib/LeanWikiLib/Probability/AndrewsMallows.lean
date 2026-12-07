/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.NormalScaleMixture
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Topology.Instances.NNReal.Lemmas
import TauCeti.Analysis.CompletelyMonotone.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Basic
import TauCeti.Analysis.CompletelyMonotone.Bernstein.HausdorffBernsteinWidder
import TauCeti.Analysis.CompletelyMonotone.Bernstein.Power
import TauCeti.Analysis.CompletelyMonotone.Composition
import TauCeti.Analysis.CompletelyMonotone.Laplace.Representation
import TauCeti.Analysis.CompletelyMonotone.Power

/-!
# Andrews–Mallows characterization bridge

`thm:andrews-mallows-characterization`: connect the normal scale-mixture kernel
to complete monotonicity / Bernstein–Widder (Tau Ceti).

* **Necessity (Dirac / fixed mixer):** for each `v ≥ 0`, `y ↦ kernel(v, √y)` is
  completely monotone, hence an Andrews–Mallows candidate.
* **Dirac Laplace representation:** the same profile is the Laplace transform of a
  weighted Dirac mass at rate `v²/2`.
* **Sufficiency engine:** continuous complete monotonicity of `y ↦ f(√y)` yields a
  Laplace representing measure via Hausdorff–Bernstein–Widder.
* **Change of variables:** mixer scale `v` ↔ Laplace rate `t = v²/2`.
-/

namespace LeanWikiLib.Probability

open Real MeasureTheory TauCeti
open scoped NNReal ENNReal

/-- Prefactor `(2π)^{-1/2}` in Andrews–Mallows (2.1). -/
noncomputable def andrewsMallowsPrefactor : ℝ := (2 * π)⁻¹.sqrt

lemma andrewsMallowsPrefactor_nonneg : 0 ≤ andrewsMallowsPrefactor :=
  Real.sqrt_nonneg _

lemma andrewsMallowsPrefactor_pos : 0 < andrewsMallowsPrefactor := by
  refine Real.sqrt_pos.mpr ?_
  exact inv_pos.mpr (by positivity : 0 < 2 * π)

/-- Closed-form profile in the squared variable: `c · v · exp(-(v²/2) y)`. -/
noncomputable def normalScaleMixtureSqrt (v y : ℝ) : ℝ :=
  andrewsMallowsPrefactor * v * exp (-(v ^ 2 / 2) * y)

lemma normalScaleMixtureKernel_sqrt (v y : ℝ) (hy : 0 ≤ y) :
    normalScaleMixtureKernel v (sqrt y) = normalScaleMixtureSqrt v y := by
  have hy' : (sqrt y) ^ 2 = y := Real.sq_sqrt hy
  simp only [normalScaleMixtureKernel, normalScaleMixtureSqrt, andrewsMallowsPrefactor, hy']
  have harg : -(1 / 2 : ℝ) * v ^ 2 * y = -(v ^ 2 / 2) * y := by ring
  rw [harg]

/-- Laplace rate associated to mixer scale `v`: `t = v²/2`. -/
noncomputable def mixerToRate (v : ℝ≥0) : ℝ≥0 :=
  ⟨(v : ℝ) ^ 2 / 2, by positivity⟩

lemma mixerToRate_coe (v : ℝ≥0) : (mixerToRate v : ℝ) = (v : ℝ) ^ 2 / 2 := rfl

lemma continuous_mixerToRate : Continuous mixerToRate := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun v : ℝ≥0 => (mixerToRate v : ℝ)
  simp only [mixerToRate_coe]
  fun_prop

lemma measurable_mixerToRate : Measurable mixerToRate :=
  continuous_mixerToRate.measurable

/-- Inverse change of variables: rate `t` → mixer scale `√(2t)`. -/
noncomputable def rateToMixer (t : ℝ≥0) : ℝ≥0 :=
  ⟨sqrt (2 * (t : ℝ)), by positivity⟩

lemma rateToMixer_coe (t : ℝ≥0) : (rateToMixer t : ℝ) = sqrt (2 * (t : ℝ)) := rfl

lemma rateToMixer_mixerToRate (v : ℝ≥0) : rateToMixer (mixerToRate v) = v := by
  refine Subtype.ext ?_
  have hv : 0 ≤ (v : ℝ) := v.coe_nonneg
  have hsimp : (2 : ℝ) * ((v : ℝ) ^ 2 / 2) = (v : ℝ) ^ 2 := by ring
  calc
    (rateToMixer (mixerToRate v) : ℝ) = sqrt (2 * ((v : ℝ) ^ 2 / 2)) := by
      simp [rateToMixer_coe, mixerToRate_coe]
    _ = sqrt ((v : ℝ) ^ 2) := by rw [hsimp]
    _ = |(v : ℝ)| := Real.sqrt_sq_eq_abs _
    _ = (v : ℝ) := abs_of_nonneg hv

lemma mixerToRate_rateToMixer (t : ℝ≥0) : mixerToRate (rateToMixer t) = t := by
  refine Subtype.ext ?_
  have h2t : 0 ≤ 2 * (t : ℝ) := by positivity
  calc
    (mixerToRate (rateToMixer t) : ℝ) = (sqrt (2 * (t : ℝ))) ^ 2 / 2 := by
      simp [mixerToRate_coe, rateToMixer_coe]
    _ = (2 * (t : ℝ)) / 2 := by rw [Real.sq_sqrt h2t]
    _ = (t : ℝ) := by ring

/-- Fixed-mixer profile `y ↦ c·v·e^{-(v²/2)y}` is completely monotone for `v ≥ 0`. -/
theorem isCompletelyMonotone_normalScaleMixtureSqrt (v : ℝ) (hv : 0 ≤ v) :
    IsCompletelyMonotone (fun y => normalScaleMixtureSqrt v y) := by
  have hrate : 0 ≤ v ^ 2 / 2 := by positivity
  have hexp : IsCompletelyMonotone (fun y => exp (-(v ^ 2 / 2) * y)) :=
    isCompletelyMonotone_exp_neg_mul hrate
  have hconst : 0 ≤ andrewsMallowsPrefactor * v :=
    mul_nonneg andrewsMallowsPrefactor_nonneg hv
  have hsmul := hexp.smul hconst
  exact hsmul.congr fun y _ => by
    simp [normalScaleMixtureSqrt, Pi.smul_apply, smul_eq_mul]

/-- Andrews–Mallows sign criterion for a fixed mixer scale. -/
theorem isAndrewsMallowsCandidate_normalScaleMixtureKernel (v : ℝ) (hv : 0 ≤ v) :
    isAndrewsMallowsCandidate (normalScaleMixtureKernel v) := by
  intro n y hy
  have hcm := isCompletelyMonotone_normalScaleMixtureSqrt v hv
  have hsign := hcm.neg_one_pow_mul_iteratedDeriv_nonneg n hy
  have heq : Set.EqOn (fun t : ℝ => normalScaleMixtureKernel v (sqrt t))
      (fun t => normalScaleMixtureSqrt v t) (Set.Ioi 0) := by
    intro t ht
    exact normalScaleMixtureKernel_sqrt v t (le_of_lt ht)
  have hder := heq.iteratedDeriv_of_isOpen isOpen_Ioi n hy
  rw [hder]
  exact hsign

/-- Laplace rate measure for a Dirac mixer: mass `c·v` at rate `v²/2`. -/
noncomputable def diracAndrewsMallowsLaplace (v : ℝ≥0) : Measure ℝ≥0 :=
  (ENNReal.ofReal (andrewsMallowsPrefactor * (v : ℝ))) • Measure.dirac (mixerToRate v)

instance instIsFiniteMeasure_diracAndrewsMallowsLaplace (v : ℝ≥0) :
    IsFiniteMeasure (diracAndrewsMallowsLaplace v) := by
  refine ⟨?_⟩
  change
    ENNReal.ofReal (andrewsMallowsPrefactor * (v : ℝ)) *
        Measure.dirac (mixerToRate v) Set.univ < ⊤
  simp

/-- Dirac necessity: the sqrt-kernel profile is the Laplace transform of the rate measure. -/
theorem representsLaplace_diracAndrewsMallows (v : ℝ≥0) :
    RepresentsLaplace (diracAndrewsMallowsLaplace v)
      (fun y => normalScaleMixtureSqrt (v : ℝ) y) := by
  refine ⟨inferInstance, fun y _hy => ?_⟩
  have hv : 0 ≤ (v : ℝ) := v.coe_nonneg
  have hmass : (ENNReal.ofReal (andrewsMallowsPrefactor * (v : ℝ))).toReal =
      andrewsMallowsPrefactor * (v : ℝ) :=
    ENNReal.toReal_ofReal (mul_nonneg andrewsMallowsPrefactor_nonneg hv)
  -- Goal: `normalScaleMixtureSqrt = laplaceTransform (...)`.
  calc
    normalScaleMixtureSqrt (v : ℝ) y
        = andrewsMallowsPrefactor * (v : ℝ) * exp (-(y * ((v : ℝ) ^ 2 / 2))) := by
          simp [normalScaleMixtureSqrt, mul_comm y, neg_mul]
    _ = (ENNReal.ofReal (andrewsMallowsPrefactor * (v : ℝ))).toReal *
            exp (-(y * (mixerToRate v : ℝ))) := by
          simp [hmass, mixerToRate_coe]
    _ = laplaceTransform (diracAndrewsMallowsLaplace v) y := by
          simp [diracAndrewsMallowsLaplace, laplaceTransform_smul_measure,
            laplaceTransform_dirac]

/-- Nonnegative mixer weight `c · v`. -/
noncomputable def mixerWeight (v : ℝ≥0) : ℝ≥0 :=
  ⟨andrewsMallowsPrefactor * (v : ℝ),
    mul_nonneg andrewsMallowsPrefactor_nonneg v.coe_nonneg⟩

lemma mixerWeight_coe (v : ℝ≥0) :
    (mixerWeight v : ℝ) = andrewsMallowsPrefactor * (v : ℝ) :=
  rfl

lemma continuous_mixerWeight : Continuous mixerWeight :=
  Continuous.subtype_mk (by fun_prop) fun v =>
    mul_nonneg andrewsMallowsPrefactor_nonneg v.coe_nonneg

lemma measurable_mixerWeight : Measurable mixerWeight :=
  continuous_mixerWeight.measurable

/-- Weighted mixer measure `ν(dv) = c·v G(dv)` on `ℝ≥0`. -/
noncomputable def weightedMixer (G : Measure ℝ≥0) : Measure ℝ≥0 :=
  G.withDensity fun v : ℝ≥0 => (mixerWeight v : ℝ≥0∞)

/-- Andrews–Mallows Laplace measure: push weighted mixer forward by `v ↦ v²/2`. -/
noncomputable def andrewsMallowsLaplace (G : Measure ℝ≥0) : Measure ℝ≥0 :=
  (weightedMixer G).map mixerToRate

/-- Mixture density against an arbitrary mixer: `∫ kernel(v, √y) ∂G`. -/
noncomputable def normalScaleMixtureIntegral (G : Measure ℝ≥0) (y : ℝ) : ℝ :=
  ∫ v : ℝ≥0, normalScaleMixtureSqrt (v : ℝ) y ∂G

/-- Finite convex combinations of fixed-mixer profiles remain completely monotone. -/
theorem isCompletelyMonotone_finsetMixture {ι : Type*} (s : Finset ι) (v : ι → ℝ≥0)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) :
    IsCompletelyMonotone fun y => ∑ i ∈ s, w i * normalScaleMixtureSqrt (v i : ℝ) y := by
  have hterm : ∀ i ∈ s,
      IsCompletelyMonotone fun y => w i * normalScaleMixtureSqrt (v i : ℝ) y := by
    intro i hi
    have hv : 0 ≤ (v i : ℝ) := (v i).coe_nonneg
    exact (isCompletelyMonotone_normalScaleMixtureSqrt (v i) hv).smul (hw i hi) |>.congr
      fun y _ => by simp [Pi.smul_apply, smul_eq_mul]
  simpa [Finset.sum_apply] using IsCompletelyMonotone.sum hterm

/-- Sign half of Tau Ceti open-half-line CM is exactly the Andrews–Mallows candidate
criterion for `f`, applied to `y ↦ f(√y)`. -/
theorem isAndrewsMallowsCandidate_iff_sign (f : ℝ → ℝ) :
    isAndrewsMallowsCandidate f ↔
      ∀ n : ℕ, ∀ y : ℝ, 0 < y →
        0 ≤ (-1 : ℝ) ^ n * iteratedDeriv n (fun t => f (sqrt t)) y :=
  Iff.rfl

/-- Sufficiency engine: continuous complete monotonicity of `y ↦ f(√y)` yields a Laplace
representing measure (Hausdorff–Bernstein–Widder). -/
theorem exists_representsLaplace_of_andrewsMallowsContinuousCM (f : ℝ → ℝ)
    (h : IsContinuousCompletelyMonotoneOnIoi fun y => f (sqrt y)) :
    ∃ μ : Measure ℝ≥0, RepresentsLaplace μ fun y => f (sqrt y) :=
  (hausdorff_bernstein_widder _).1 h

/-- Continuous complete monotonicity of the AM sqrt-profile iff a Laplace representation
exists (Bernstein–Widder). -/
theorem andrewsMallows_sqrt_iff_representsLaplace (f : ℝ → ℝ) :
    IsContinuousCompletelyMonotoneOnIoi (fun y => f (sqrt y)) ↔
      ∃ μ : Measure ℝ≥0, RepresentsLaplace μ fun y => f (sqrt y) :=
  hausdorff_bernstein_widder _

/-- Laplace density on ℝ: `½ e^{-|x|}`. -/
noncomputable def laplaceDensity (x : ℝ) : ℝ :=
  (1 / 2) * exp (-|x|)

/-- The AM sqrt-profile of the standard Laplace density is `½ e^{-√y}` on `y ≥ 0`. -/
lemma laplaceDensity_sqrt (y : ℝ) (_hy : 0 ≤ y) :
    laplaceDensity (sqrt y) = (1 / 2) * exp (-sqrt y) := by
  simp [laplaceDensity, abs_of_nonneg (Real.sqrt_nonneg y)]

/-- Exp-rate form appearing after the AM change of variables for the Laplace mixer:
`y ↦ ½ e^{-y}` is completely monotone. -/
theorem isCompletelyMonotone_half_exp_neg :
    IsCompletelyMonotone fun y => (1 / 2) * exp (-y) := by
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  have hexp := isCompletelyMonotone_exp_neg_mul (x := (1 : ℝ)) (by norm_num)
  exact (hexp.smul hhalf).congr fun _ _ => by simp [Pi.smul_apply, smul_eq_mul]

/-- `√` is Bernstein (`t ↦ t^(1/2)`), so `y ↦ e^{-√y}` is continuously completely monotone
by Tau Ceti subordination. -/
theorem isContinuousCompletelyMonotoneOnIoi_exp_neg_sqrt :
    IsContinuousCompletelyMonotoneOnIoi fun y => exp (-sqrt y) := by
  have hB : IsBernsteinFunction fun t : ℝ => t ^ (1 / 2 : ℝ) :=
    isBernsteinFunction_rpow (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1)
  have hcm :=
    hB.isContinuousCompletelyMonotoneOnIoi_exp_neg_mul (x := (1 : ℝ)) (by norm_num)
  refine hcm.congr fun t ht => ?_
  have _ht0 : 0 ≤ t := Set.mem_Ici.mp ht
  dsimp only
  -- RHS is `exp (-1 * t^(1/2))`; identify with `exp (-√t)`.
  have hrpow : t ^ (1 / 2 : ℝ) = Real.sqrt t := (Real.sqrt_eq_rpow t).symm
  rw [show (-1 : ℝ) * t ^ (1 / 2 : ℝ) = -Real.sqrt t by rw [hrpow]; ring]

/-- Laplace density sqrt-profile `½ e^{-√y}` is continuously completely monotone. -/
theorem isContinuousCompletelyMonotoneOnIoi_laplaceDensity_sqrt :
    IsContinuousCompletelyMonotoneOnIoi fun y => (1 / 2) * exp (-sqrt y) := by
  have hhalf : 0 ≤ (1 / 2 : ℝ) := by norm_num
  exact (isContinuousCompletelyMonotoneOnIoi_exp_neg_sqrt).smul hhalf |>.congr fun _ _ => by
    simp [Pi.smul_apply, smul_eq_mul]

/-- Consequently the Laplace law meets the Andrews–Mallows CM criterion on the positive ray. -/
theorem isAndrewsMallowsCandidate_laplaceDensity :
    isAndrewsMallowsCandidate laplaceDensity := by
  intro n y hy
  have hcm := isContinuousCompletelyMonotoneOnIoi_laplaceDensity_sqrt
  have heq : Set.EqOn (fun t : ℝ => laplaceDensity (sqrt t))
      (fun t => (1 / 2) * exp (-sqrt t)) (Set.Ioi 0) := by
    intro t ht
    exact laplaceDensity_sqrt t (le_of_lt ht)
  have hder := heq.iteratedDeriv_of_isOpen isOpen_Ioi n hy
  rw [hder]
  exact hcm.isCompletelyMonotoneOnIoi.neg_one_pow_mul_iteratedDeriv_nonneg n hy

/-! ## Student-$t$ / Pearson VII example -/

/-- Unnormalized Student-$t$ / Pearson VII density
`x ↦ (1 + (x/a)²)^{-m}` (Andrews–Mallows §4.1). -/
noncomputable def studentTDensity (a m x : ℝ) : ℝ :=
  (1 + (x / a) ^ 2) ^ (-m)

lemma studentTDensity_sqrt (a m y : ℝ) (_ha : a ≠ 0) (hy : 0 ≤ y) :
    studentTDensity a m (sqrt y) = (1 + y / a ^ 2) ^ (-m) := by
  have hsq : (sqrt y / a) ^ 2 = y / a ^ 2 := by
    rw [div_pow, Real.sq_sqrt hy]
  simp [studentTDensity, hsq]

/-- `y ↦ (1 + y/a²)^{-m}` is completely monotone on `(0, ∞)` by composing
`u ↦ u^{-m}` with the affine Bernstein function `y ↦ 1 + y/a²`. -/
theorem isCompletelyMonotoneOnIoi_studentTDensity_sqrt
    (a m : ℝ) (ha : 0 < a) (hm : 0 ≤ m) :
    IsCompletelyMonotoneOnIoi fun y => (1 + y / a ^ 2) ^ (-m) := by
  have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha
  have hinv : 0 ≤ (a ^ 2)⁻¹ := inv_nonneg.mpr ha2.le
  have hB : IsBernsteinFunction fun y : ℝ => 1 + (a ^ 2)⁻¹ * y :=
    isBernsteinFunction_affine (by norm_num : (0 : ℝ) ≤ 1) hinv
  have hpos : ∀ t : ℝ, 0 < t → 0 < 1 + (a ^ 2)⁻¹ * t := fun t ht => by
    have : 0 ≤ (a ^ 2)⁻¹ * t := mul_nonneg hinv ht.le
    linarith
  have hcm :=
    (isCompletelyMonotoneOnIoi_rpow_neg hm).comp_isBernsteinFunction hB hpos
  refine hcm.congr fun y hy => ?_
  simp [Function.comp_apply, div_eq_mul_inv, mul_comm y]

/-- Student-$t$ / Pearson VII meets the Andrews–Mallows candidate criterion. -/
theorem isAndrewsMallowsCandidate_studentTDensity
    (a m : ℝ) (ha : 0 < a) (hm : 0 ≤ m) :
    isAndrewsMallowsCandidate (studentTDensity a m) := by
  intro n y hy
  have hcm := isCompletelyMonotoneOnIoi_studentTDensity_sqrt a m ha hm
  have heq : Set.EqOn (fun t : ℝ => studentTDensity a m (sqrt t))
      (fun t => (1 + t / a ^ 2) ^ (-m)) (Set.Ioi 0) := by
    intro t ht
    exact studentTDensity_sqrt a m t ha.ne' (le_of_lt ht)
  have hder := heq.iteratedDeriv_of_isOpen isOpen_Ioi n hy
  rw [hder]
  exact hcm.neg_one_pow_mul_iteratedDeriv_nonneg n hy

/-! ## General finite weighted mixer → Laplace representation -/

lemma normalScaleMixtureSqrt_eq_weight_exp (v : ℝ≥0) (y : ℝ) :
    normalScaleMixtureSqrt (v : ℝ) y =
      (mixerWeight v : ℝ) * exp (-(y * (mixerToRate v : ℝ))) := by
  simp [normalScaleMixtureSqrt, mixerWeight_coe, mixerToRate_coe, mul_comm y, neg_mul]

lemma normalScaleMixtureIntegral_eq_weight_exp (G : Measure ℝ≥0) (y : ℝ) :
    normalScaleMixtureIntegral G y =
      ∫ v : ℝ≥0, (mixerWeight v : ℝ) * exp (-(y * (mixerToRate v : ℝ))) ∂G := by
  refine integral_congr_ae (.of_forall fun v => ?_)
  exact normalScaleMixtureSqrt_eq_weight_exp v y

/-- Pushing the weighted mixer forward by `mixerToRate` recovers the Laplace transform
kernel (change of variables). -/
lemma laplaceTransform_andrewsMallowsLaplace (G : Measure ℝ≥0) (y : ℝ) :
    laplaceTransform (andrewsMallowsLaplace G) y =
      ∫ v : ℝ≥0, exp (-(y * (mixerToRate v : ℝ))) ∂(weightedMixer G) := by
  simp only [andrewsMallowsLaplace, laplaceTransform_apply]
  rw [integral_map measurable_mixerToRate.aemeasurable (by fun_prop)]

/-- Undoing the weight density turns the weighted-mixer integral into the AM mixture. -/
lemma integral_weightedMixer_exp (G : Measure ℝ≥0) (y : ℝ) :
    ∫ v : ℝ≥0, exp (-(y * (mixerToRate v : ℝ))) ∂(weightedMixer G) =
      ∫ v : ℝ≥0, (mixerWeight v : ℝ) * exp (-(y * (mixerToRate v : ℝ))) ∂G := by
  simp only [weightedMixer]
  rw [integral_withDensity_eq_integral_smul measurable_mixerWeight]
  refine integral_congr_ae (.of_forall fun v => ?_)
  simp [NNReal.smul_def, smul_eq_mul]

instance instIsFiniteMeasure_andrewsMallowsLaplace (G : Measure ℝ≥0)
    [IsFiniteMeasure (weightedMixer G)] : IsFiniteMeasure (andrewsMallowsLaplace G) := by
  dsimp [andrewsMallowsLaplace]
  infer_instance

/-- When the weighted mixer is a finite measure, the AM mixture integral is exactly the
Laplace transform of `andrewsMallowsLaplace G` (necessity for general finite mixers with
`∫ v\,dG < ∞`). -/
theorem representsLaplace_andrewsMallows (G : Measure ℝ≥0)
    [IsFiniteMeasure (weightedMixer G)] :
    RepresentsLaplace (andrewsMallowsLaplace G) (normalScaleMixtureIntegral G) := by
  refine ⟨inferInstance, fun y _hy => ?_⟩
  calc
    normalScaleMixtureIntegral G y
        = ∫ v : ℝ≥0, (mixerWeight v : ℝ) * exp (-(y * (mixerToRate v : ℝ))) ∂G :=
          normalScaleMixtureIntegral_eq_weight_exp G y
    _ = ∫ v : ℝ≥0, exp (-(y * (mixerToRate v : ℝ))) ∂(weightedMixer G) :=
          (integral_weightedMixer_exp G y).symm
    _ = laplaceTransform (andrewsMallowsLaplace G) y :=
          (laplaceTransform_andrewsMallowsLaplace G y).symm

/-- Consequently the mixture profile is continuously completely monotone on `[0, ∞)`. -/
theorem isContinuousCompletelyMonotoneOnIoi_normalScaleMixtureIntegral
    (G : Measure ℝ≥0) [IsFiniteMeasure (weightedMixer G)] :
    IsContinuousCompletelyMonotoneOnIoi (normalScaleMixtureIntegral G) :=
  (representsLaplace_andrewsMallows G).isContinuousCompletelyMonotoneOnIoi

/-- Recover the weighted mixer by pushing the Laplace measure back through `rateToMixer`. -/
noncomputable def recoverWeightedMixer (μ : Measure ℝ≥0) : Measure ℝ≥0 :=
  μ.map rateToMixer

lemma continuous_rateToMixer : Continuous rateToMixer := by
  refine continuous_induced_rng.2 ?_
  change Continuous fun t : ℝ≥0 => (rateToMixer t : ℝ)
  simp only [rateToMixer_coe]
  fun_prop

lemma measurable_rateToMixer : Measurable rateToMixer :=
  continuous_rateToMixer.measurable

/-- Change-of-variables recovery: `rateToMixer` inverts the pushforward by `mixerToRate`. -/
theorem recoverWeightedMixer_andrewsMallows (G : Measure ℝ≥0) :
    recoverWeightedMixer (andrewsMallowsLaplace G) = weightedMixer G := by
  simp only [recoverWeightedMixer, andrewsMallowsLaplace]
  have hcomp : rateToMixer ∘ mixerToRate = id := by
    funext v
    exact rateToMixer_mixerToRate v
  rw [Measure.map_map measurable_rateToMixer measurable_mixerToRate, hcomp, Measure.map_id]

/-- Inverse of `mixerWeight` in `ℝ≥0∞` (undoes the `c·v` reweighting). -/
noncomputable def invMixerWeight (v : ℝ≥0) : ℝ≥0∞ :=
  ((mixerWeight v : ℝ≥0∞))⁻¹

lemma measurable_invMixerWeight : Measurable invMixerWeight :=
  (measurable_mixerWeight.coe_nnreal_ennreal).inv

lemma mixerWeight_eq_zero_iff (v : ℝ≥0) : mixerWeight v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hcoe : andrewsMallowsPrefactor * (v : ℝ) = 0 := by
      simpa [mixerWeight_coe] using congr_arg (fun x : ℝ≥0 => (x : ℝ)) h
    have hv : (v : ℝ) = 0 :=
      (mul_eq_zero.mp hcoe).resolve_left andrewsMallowsPrefactor_pos.ne'
    exact Subtype.ext hv
  · rintro rfl
    refine Subtype.ext ?_
    simp [mixerWeight_coe]

/-- Recover the unweighted mixer by undoing `c·v` after the rate↔mixer inversion. -/
noncomputable def recoverMixer (μ : Measure ℝ≥0) : Measure ℝ≥0 :=
  (recoverWeightedMixer μ).withDensity invMixerWeight

/-- If `G` charges no mass at `0`, undoing the weight recovers `G`. -/
theorem recoverMixer_andrewsMallows (G : Measure ℝ≥0) (h0 : G {0} = 0) :
    recoverMixer (andrewsMallowsLaplace G) = G := by
  simp only [recoverMixer, recoverWeightedMixer_andrewsMallows, weightedMixer]
  have hne : ∀ᵐ v ∂G, (mixerWeight v : ℝ≥0∞) ≠ 0 := by
    have hset : G {v : ℝ≥0 | mixerWeight v = 0} = 0 := by
      have : {v : ℝ≥0 | mixerWeight v = 0} = {0} := by
        ext v
        simp [mixerWeight_eq_zero_iff]
      simpa [this] using h0
    exact (ae_iff.2 (by simpa using hset))
  have htop : ∀ᵐ v ∂G, (mixerWeight v : ℝ≥0∞) ≠ ∞ :=
    Filter.Eventually.of_forall fun _ => ENNReal.coe_ne_top
  exact withDensity_inv_same measurable_mixerWeight.coe_nnreal_ennreal hne htop

end LeanWikiLib.Probability
