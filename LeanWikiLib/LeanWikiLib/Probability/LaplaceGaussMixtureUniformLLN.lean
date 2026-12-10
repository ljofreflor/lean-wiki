/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Probability.LaplaceGaussMixtureGibbsIneq

/-!
# Uniform law for the convolved Laplace-mixture log-likelihood

The slab Lipschitz constant is `convEquiConst` and the tail is `convLogEnvelope`.
Neither integrates the ratio of Laplace component densities.
-/

namespace LeanWikiLib.Probability.LaplaceGaussianConvolution

open LeanWikiLib.Probability.LaplaceMixtureIdentifiability
open Finset Filter MeasureTheory Metric ProbabilityTheory Real Set SimplexL1Net Topology
open scoped Topology ENNReal NNReal BigOperators MeasureTheory

noncomputable section

open Classical

variable {v : ℝ≥0} {s : Finset ℝ}

def convTrunc (v : ℝ≥0) (s : Finset ℝ) (hs : s.Nonempty) (M y : ℝ) : ℝ :=
  if M < |y| then convLogEnvelope v s hs y else 0

def convPopTrunc (v : ℝ≥0) (Q : Measure ℝ) (s : Finset ℝ) (hs : s.Nonempty) (M : ℝ) : ℝ :=
  ∫ y, convTrunc v s hs M y ∂Q

def convEmp (v : ℝ≥0) (s : Finset ℝ) (w : ℝ → ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, log (finiteLaplaceGaussMixture v s w (x i))

def convEmpTrunc (v : ℝ≥0) (s : Finset ℝ) (hs : s.Nonempty) (M : ℝ) (n : ℕ) (x : ℕ → ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, convTrunc v s hs M (x i)

def IsConvSampleMax (v : ℝ≥0) (s : Finset ℝ) (n : ℕ) (x : ℕ → ℝ) (w : ℝ → ℝ) : Prop :=
  isProbWeight s w ∧ ∀ w', isProbWeight s w' → convEmp v s w' n x ≤ convEmp v s w n x

lemma convLogEnvelope_nonneg (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam) (y : ℝ) :
    0 ≤ convLogEnvelope v s hs y := by
  unfold convLogEnvelope
  exact add_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))
    (mul_nonneg (max'_pos_of_rate hs hpos).le (abs_nonneg _))

lemma measurable_convLog (hpos : ∀ lam ∈ s, 0 < lam) (w : ℝ → ℝ) :
    Measurable fun y => log (finiteLaplaceGaussMixture v s w y) :=
  measurable_log.comp (continuous_finiteLaplaceGaussMixture (v := v) hpos).measurable

lemma measurable_convEnvelope (hs : s.Nonempty) : Measurable (convLogEnvelope v s hs) := by
  unfold convLogEnvelope
  exact (measurable_const.add measurable_const).add
    (measurable_const.mul (continuous_abs : Continuous fun y : ℝ => |y|).measurable)

lemma measurable_convTrunc (hs : s.Nonempty) (M : ℝ) : Measurable (convTrunc v s hs M) := by
  unfold convTrunc
  refine Measurable.ite ?_ (measurable_convEnvelope hs) measurable_const
  exact ((isOpen_Ioi (α := ℝ) (a := M)).preimage
    (continuous_abs : Continuous fun y : ℝ => |y|)).measurableSet

lemma convPop_congr_on {Q : Measure ℝ} {w z : ℝ → ℝ}
    (h : ∀ lam ∈ s, w lam = z lam) : convPopLogLik v Q s w = convPopLogLik v Q s z := by
  have hden : ∀ y, finiteLaplaceGaussMixture v s w y = finiteLaplaceGaussMixture v s z y := by
    intro y
    unfold finiteLaplaceGaussMixture
    exact sum_congr rfl fun lam hlam => by rw [h lam hlam]
  simp only [convPopLogLik, hden]

lemma integrable_convEnvelope {Q : Measure ℝ} [IsProbabilityMeasure Q] (hs : s.Nonempty)
    (habs : Integrable (fun y : ℝ => |y|) Q) :
    Integrable (convLogEnvelope v s hs) Q := by
  unfold convLogEnvelope
  exact ((integrable_const _).add (integrable_const _)).add (habs.const_mul (s.max' hs))

lemma integrable_convTrunc {Q : Measure ℝ} [IsProbabilityMeasure Q] (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (habs : Integrable (fun y : ℝ => |y|) Q) (M : ℝ) :
    Integrable (convTrunc v s hs M) Q := by
  refine (integrable_convEnvelope (v := v) hs habs).mono'
    (measurable_convTrunc (v := v) hs M).aestronglyMeasurable ?_
  refine ae_of_all Q fun y => ?_
  rw [Real.norm_eq_abs]
  by_cases hy : M < |y|
  · simp [convTrunc, hy, abs_of_nonneg (convLogEnvelope_nonneg hs hpos y)]
  · simp [convTrunc, hy, abs_zero, convLogEnvelope_nonneg hs hpos y]

lemma integrable_convLog {Q : Measure ℝ} [IsProbabilityMeasure Q] (hv : v ≠ 0) (hs : s.Nonempty)
    (w : ℝ → ℝ) (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w)
    (habs : Integrable (fun y : ℝ => |y|) Q) :
    Integrable (fun y => log (finiteLaplaceGaussMixture v s w y)) Q := by
  refine (integrable_convEnvelope (v := v) hs habs).mono'
    (measurable_convLog (v := v) hpos w).aestronglyMeasurable ?_
  refine ae_of_all Q fun y => ?_
  rw [Real.norm_eq_abs]
  exact abs_convLog_le_envelope hv hs hpos hw y

theorem abs_convLog_sub (hv : v ≠ 0) (hs : s.Nonempty) (w w' : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w) (hw' : isProbWeight s w')
    (M y : ℝ) :
    |log (finiteLaplaceGaussMixture v s w y) - log (finiteLaplaceGaussMixture v s w' y)| ≤
      convEquiConst v s hs M * l1On s w w' +
        (if M < |y| then 2 * convLogEnvelope v s hs y else 0) := by
  by_cases hy : |y| ≤ M
  · have hlip := abs_convLog_sub_le_of_abs_le hv hs hpos hw hw' hy
    have htail : (if M < |y| then 2 * convLogEnvelope v s hs y else 0) = 0 := by
      rw [ite_eq_right (not_lt.mpr hy)]
    have hconst : 0 ≤ convEquiConst v s hs M * l1On s w w' :=
      mul_nonneg (convEquiConst_pos hv hs hpos M).le (l1On_nonneg _ _)
    linarith
  · have hgt : M < |y| := lt_of_not_ge hy
    have hwlog := abs_convLog_le_envelope hv hs hpos hw y
    have hw'log := abs_convLog_le_envelope hv hs hpos hw' y
    have htri : |log (finiteLaplaceGaussMixture v s w y) -
        log (finiteLaplaceGaussMixture v s w' y)| ≤
        |log (finiteLaplaceGaussMixture v s w y)| +
          |log (finiteLaplaceGaussMixture v s w' y)| := abs_sub _ _
    have henv : |log (finiteLaplaceGaussMixture v s w y)| +
        |log (finiteLaplaceGaussMixture v s w' y)| ≤ 2 * convLogEnvelope v s hs y := by
      linarith
    have hlip0 : 0 ≤ convEquiConst v s hs M * l1On s w w' :=
      mul_nonneg (convEquiConst_pos hv hs hpos M).le (l1On_nonneg _ _)
    simp only [ite_eq_left hgt]
    linarith

theorem convEmpiricalOsc (hv : v ≠ 0) {n : ℕ} (hn : 0 < n) (hs : s.Nonempty) (w w' : ℝ → ℝ)
    (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w) (hw' : isProbWeight s w')
    (M : ℝ) (xs : Fin n → ℝ) :
    |(n : ℝ)⁻¹ * ∑ i : Fin n, log (finiteLaplaceGaussMixture v s w (xs i)) -
        (n : ℝ)⁻¹ * ∑ i : Fin n, log (finiteLaplaceGaussMixture v s w' (xs i))| ≤
      convEquiConst v s hs M * l1On s w w' +
        (2 / (n : ℝ)) * ∑ i : Fin n, if M < |xs i| then convLogEnvelope v s hs (xs i) else 0 := by
  classical
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hpoint : ∀ i : Fin n,
      |log (finiteLaplaceGaussMixture v s w (xs i)) -
          log (finiteLaplaceGaussMixture v s w' (xs i))| ≤
        convEquiConst v s hs M * l1On s w w' +
          (if M < |xs i| then 2 * convLogEnvelope v s hs (xs i) else 0) :=
    fun i => abs_convLog_sub hv hs w w' hpos hw hw' M (xs i)
  have hsum : |∑ i : Fin n, (log (finiteLaplaceGaussMixture v s w (xs i)) -
      log (finiteLaplaceGaussMixture v s w' (xs i)))| ≤
      ∑ i : Fin n, |log (finiteLaplaceGaussMixture v s w (xs i)) -
        log (finiteLaplaceGaussMixture v s w' (xs i))| :=
    abs_sum_le_sum_abs _ _
  have hbound : ∑ i : Fin n, |log (finiteLaplaceGaussMixture v s w (xs i)) -
      log (finiteLaplaceGaussMixture v s w' (xs i))| ≤
      ∑ i : Fin n, (convEquiConst v s hs M * l1On s w w' +
        (if M < |xs i| then 2 * convLogEnvelope v s hs (xs i) else 0)) :=
    sum_le_sum fun i _ => hpoint i
  have hsplit : ∑ i : Fin n, (convEquiConst v s hs M * l1On s w w' +
      (if M < |xs i| then 2 * convLogEnvelope v s hs (xs i) else 0)) =
      (n : ℝ) * (convEquiConst v s hs M * l1On s w w') +
        2 * ∑ i : Fin n, if M < |xs i| then convLogEnvelope v s hs (xs i) else 0 := by
    rw [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    congr 1
    have htailsum : ∑ i : Fin n, (if M < |xs i| then 2 * convLogEnvelope v s hs (xs i) else 0) =
        ∑ i : Fin n, 2 * (if M < |xs i| then convLogEnvelope v s hs (xs i) else 0) := by
      refine sum_congr rfl fun i _ => ?_
      by_cases hi : M < |xs i|
      · simp [ite_eq_left hi]
      · simp [ite_eq_right hi, mul_zero]
    rw [htailsum, ← Finset.mul_sum]
  have hleft : |(n : ℝ)⁻¹ * ∑ i : Fin n, log (finiteLaplaceGaussMixture v s w (xs i)) -
      (n : ℝ)⁻¹ * ∑ i : Fin n, log (finiteLaplaceGaussMixture v s w' (xs i))| =
      (n : ℝ)⁻¹ * |∑ i : Fin n, (log (finiteLaplaceGaussMixture v s w (xs i)) -
        log (finiteLaplaceGaussMixture v s w' (xs i)))| := by
    rw [← mul_sub, ← sum_sub_distrib, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))]
  rw [hleft]
  have hstep : (n : ℝ)⁻¹ * |∑ i : Fin n, (log (finiteLaplaceGaussMixture v s w (xs i)) -
      log (finiteLaplaceGaussMixture v s w' (xs i)))| ≤
      (n : ℝ)⁻¹ * ∑ i : Fin n, (convEquiConst v s hs M * l1On s w w' +
        (if M < |xs i| then 2 * convLogEnvelope v s hs (xs i) else 0)) := by
    gcongr
    exact hsum.trans hbound
  calc
    (n : ℝ)⁻¹ * |∑ i : Fin n, (log (finiteLaplaceGaussMixture v s w (xs i)) -
        log (finiteLaplaceGaussMixture v s w' (xs i)))|
        ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, (convEquiConst v s hs M * l1On s w w' +
            (if M < |xs i| then 2 * convLogEnvelope v s hs (xs i) else 0)) := hstep
    _ = (n : ℝ)⁻¹ * ((n : ℝ) * (convEquiConst v s hs M * l1On s w w') +
          2 * ∑ i : Fin n, if M < |xs i| then convLogEnvelope v s hs (xs i) else 0) := by
          rw [hsplit]
    _ = convEquiConst v s hs M * l1On s w w' +
          (2 / (n : ℝ)) * ∑ i : Fin n, if M < |xs i| then convLogEnvelope v s hs (xs i) else 0 := by
          field_simp [hn0]

theorem abs_convPop_sub {Q : Measure ℝ} [IsProbabilityMeasure Q] (hv : v ≠ 0) (hs : s.Nonempty)
    (w w' : ℝ → ℝ) (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w)
    (hw' : isProbWeight s w') (M : ℝ) (habs : Integrable (fun y : ℝ => |y|) Q) :
    |convPopLogLik v Q s w - convPopLogLik v Q s w'| ≤
      convEquiConst v s hs M * l1On s w w' + 2 * convPopTrunc v Q s hs M := by
  have hintw := integrable_convLog hv hs w hpos hw habs
  have hintw' := integrable_convLog hv hs w' hpos hw' habs
  have hdiff : Integrable (fun y => log (finiteLaplaceGaussMixture v s w y) -
      log (finiteLaplaceGaussMixture v s w' y)) Q := hintw.sub hintw'
  have hpoint : ∀ y, |log (finiteLaplaceGaussMixture v s w y) -
      log (finiteLaplaceGaussMixture v s w' y)| ≤
      convEquiConst v s hs M * l1On s w w' + 2 * convTrunc v s hs M y := by
    intro y
    simpa [convTrunc, two_mul] using abs_convLog_sub hv hs w w' hpos hw hw' M y
  have hboundInt : Integrable (fun y => convEquiConst v s hs M * l1On s w w' +
      2 * convTrunc v s hs M y) Q :=
    (integrable_const _).add ((integrable_convTrunc hs hpos habs M).const_mul 2)
  have hintAbs : Integrable (fun y => |log (finiteLaplaceGaussMixture v s w y) -
      log (finiteLaplaceGaussMixture v s w' y)|) Q :=
    hdiff.norm
  have hle : ∫ y, |log (finiteLaplaceGaussMixture v s w y) -
      log (finiteLaplaceGaussMixture v s w' y)| ∂Q ≤
      ∫ y, convEquiConst v s hs M * l1On s w w' +
        2 * convTrunc v s hs M y ∂Q :=
    integral_mono hintAbs hboundInt hpoint
  have hsplit : ∫ y, convEquiConst v s hs M * l1On s w w' +
      2 * convTrunc v s hs M y ∂Q =
      convEquiConst v s hs M * l1On s w w' + 2 * convPopTrunc v Q s hs M := by
    rw [integral_add (integrable_const _) ((integrable_convTrunc hs hpos habs M).const_mul 2),
      integral_const, integral_const_mul, measureReal_univ_eq_one, one_smul]
    rfl
  calc
    |convPopLogLik v Q s w - convPopLogLik v Q s w'|
        = |∫ y, log (finiteLaplaceGaussMixture v s w y) -
            log (finiteLaplaceGaussMixture v s w' y) ∂Q| := by
          rw [convPopLogLik, convPopLogLik, integral_sub hintw hintw']
    _ ≤ ∫ y, |log (finiteLaplaceGaussMixture v s w y) -
          log (finiteLaplaceGaussMixture v s w' y)| ∂Q := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun y => log (finiteLaplaceGaussMixture v s w y) -
            log (finiteLaplaceGaussMixture v s w' y))
    _ ≤ convEquiConst v s hs M * l1On s w w' + 2 * convPopTrunc v Q s hs M := by
        rw [← hsplit]
        exact hle

/-- The truncated envelope is dominated by an integrable function of order `|y|`,
so its integral vanishes as the slab expands. -/
theorem tendsto_convPopTrunc_zero {Q : Measure ℝ} [IsProbabilityMeasure Q] (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (habs : Integrable (fun y : ℝ => |y|) Q) :
    Tendsto (fun M : ℕ => convPopTrunc v Q s hs (M : ℝ)) atTop (𝓝 0) := by
  have hconv := tendsto_integral_of_dominated_convergence
    (f := fun _ : ℝ => (0 : ℝ)) (convLogEnvelope v s hs)
    (fun M => (measurable_convTrunc (v := v) hs (M : ℝ)).aestronglyMeasurable)
    (integrable_convEnvelope (v := v) hs habs)
    (fun M => ae_of_all Q fun y => by
      rw [Real.norm_eq_abs]
      by_cases hy : (M : ℝ) < |y|
      · simp [convTrunc, hy, abs_of_nonneg (convLogEnvelope_nonneg hs hpos y)]
      · simp [convTrunc, hy, abs_zero, convLogEnvelope_nonneg hs hpos y])
    (ae_of_all Q fun y => by
      refine tendsto_atTop_of_eventually_const (i₀ := Nat.ceil |y| + 1) ?_
      intro M hM
      have hlt : |y| < (M : ℝ) := by
        have hceil : |y| ≤ Nat.ceil |y| := Nat.le_ceil _
        have hM' : (Nat.ceil |y| : ℝ) + 1 ≤ M := by exact_mod_cast hM
        linarith
      simp [convTrunc, not_lt.mpr hlt.le])
  simpa [convPopTrunc, integral_zero] using hconv

/-- Strong law for an integrable observable on the canonical i.i.d. sequence. -/
theorem ae_tendsto_iid_average {Q : Measure ℝ} [IsProbabilityMeasure Q] {f : ℝ → ℝ}
    (hf : Integrable f Q) (hfmeas : Measurable f) :
    ∀ᵐ x ∂(iidReal Q), Tendsto (fun n : ℕ => (n : ℝ)⁻¹ * ∑ i ∈ Finset.range n, f (x i))
      atTop (𝓝 (∫ y, f y ∂Q)) := by
  set P : Measure (ℕ → ℝ) := iidReal Q
  have heval : ∀ i : ℕ, MeasurePreserving (fun x : ℕ → ℝ => x i) P Q :=
    fun i => measurePreserving_eval_infinitePi (fun _ : ℕ => Q) i
  have hcoord : ∀ i, IdentDistrib (fun x : ℕ → ℝ => x i) (fun x => x 0) P P := fun i =>
    ⟨(measurable_pi_apply i).aemeasurable, (measurable_pi_apply 0).aemeasurable, by
      rw [(heval i).map_eq, (heval 0).map_eq]⟩
  have hident : ∀ i, IdentDistrib (fun x : ℕ → ℝ => f (x i)) (fun x => f (x 0)) P P :=
    fun i => (hcoord i).comp hfmeas
  have hindepCoord : iIndepFun (fun i (x : ℕ → ℝ) => x i) P :=
    iIndepFun_infinitePi (P := fun _ : ℕ => Q) (X := fun _ : ℕ => (id : ℝ → ℝ))
      (fun _ => measurable_id)
  have hindep : Pairwise fun i j =>
      IndepFun (fun x : ℕ → ℝ => f (x i)) (fun x => f (x j)) P :=
    fun i j hij => (hindepCoord.indepFun hij).comp hfmeas hfmeas
  have hint0 : Integrable (fun x : ℕ → ℝ => f (x 0)) P :=
    ((heval 0).integrable_comp hf.1).2 hf
  have hlimit : ∫ x, f (x 0) ∂P = ∫ y, f y ∂Q := by
    rw [← (heval 0).map_eq]
    exact (integral_map (measurable_pi_apply 0).aemeasurable
      (by rw [(heval 0).map_eq]; exact hf.1)).symm
  simpa [hlimit, smul_eq_mul, iidReal] using
    strong_law_ae (fun i (x : ℕ → ℝ) => f (x i)) hint0 hindep hident

theorem ae_tendsto_convEmpiricalLog {Q : Measure ℝ} [IsProbabilityMeasure Q] (hv : v ≠ 0) (hs : s.Nonempty)
    (w : ℝ → ℝ) (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w)
    (habs : Integrable (fun y : ℝ => |y|) Q) :
    ∀ᵐ x ∂(iidReal Q), Tendsto (fun n : ℕ => convEmp v s w n x) atTop
      (𝓝 (convPopLogLik v Q s w)) := by
  simpa [convEmp, convPopLogLik] using
    ae_tendsto_iid_average (integrable_convLog hv hs w hpos hw habs) (measurable_convLog hpos w)

theorem ae_tendsto_convEmpiricalTrunc {Q : Measure ℝ} [IsProbabilityMeasure Q] (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (M : ℝ) (habs : Integrable (fun y : ℝ => |y|) Q) :
    ∀ᵐ x ∂(iidReal Q), Tendsto (fun n : ℕ => convEmpTrunc v s hs M n x) atTop
      (𝓝 (convPopTrunc v Q s hs M)) := by
  simpa [convEmpTrunc, convPopTrunc] using
    ae_tendsto_iid_average (integrable_convTrunc hs hpos habs M)
      (measurable_convTrunc hs M)

lemma convEmpiricalAbsRange (hv : v ≠ 0) {n : ℕ} (hn : 0 < n) (hs : s.Nonempty)
    (w w' : ℝ → ℝ) (hpos : ∀ lam ∈ s, 0 < lam) (hw : isProbWeight s w)
    (hw' : isProbWeight s w') (M : ℝ) (x : ℕ → ℝ) :
    |convEmp v s w n x - convEmp v s w' n x| ≤
      convEquiConst v s hs M * l1On s w w' +
        2 * convEmpTrunc v s hs M n x := by
  have hfin := convEmpiricalOsc hv hn hs w w' hpos hw hw' M (fun i : Fin n => x i)
  have hlog : convEmp v s w n x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, log (finiteLaplaceGaussMixture v s w (x i)) := by
    unfold convEmp
    congr 1
    exact (Fin.sum_univ_eq_sum_range
      (fun i => log (finiteLaplaceGaussMixture v s w (x i))) n).symm
  have hlog' : convEmp v s w' n x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, log (finiteLaplaceGaussMixture v s w' (x i)) := by
    unfold convEmp
    congr 1
    exact (Fin.sum_univ_eq_sum_range
      (fun i => log (finiteLaplaceGaussMixture v s w' (x i))) n).symm
  have hite : ∑ i : Fin n, (if M < |x i| then convLogEnvelope v s hs (x i) else 0) =
      ∑ i : Fin n, convTrunc v s hs M (x i) := by
    refine sum_congr rfl fun i _ => ?_
    simp [convTrunc]
  have htail : (2 / (n : ℝ)) * ∑ i : Fin n, convTrunc v s hs M (x i) =
      2 * convEmpTrunc v s hs M n x := by
    rw [Fin.sum_univ_eq_sum_range (fun i => convTrunc v s hs M (x i)) n,
      convEmpTrunc, div_eq_mul_inv, mul_assoc]
  rw [hlog, hlog', ← htail, ← hite]
  exact hfin

lemma continuousOn_convPopLogLik_grid {Q : Measure ℝ} [IsProbabilityMeasure Q] (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (habs : Integrable (fun y : ℝ => |y|) Q) :
    ContinuousOn (fun w : Grid s → ℝ => convPopLogLik v Q s (weightOfGrid w))
      (probSimplex (Grid s)) := by
  intro w hw
  rw [continuousWithinAt_iff]
  intro ε hε
  obtain ⟨M, hM⟩ :=
    ((tendsto_order.1 (tendsto_convPopTrunc_zero (Q := Q) hs hpos habs)).2 (ε / 4)
      (by linarith)).exists
  have hCpos : 0 < convEquiConst v s hs (M : ℝ) := convEquiConst_pos hv hs hpos _
  have hcardPos : 0 < Fintype.card (Grid s) := by
    have : Nonempty (Grid s) := ⟨⟨s.min' hs, min'_mem _ _⟩⟩
    exact Fintype.card_pos
  let C : ℝ := convEquiConst v s hs (M : ℝ)
  let card : ℝ := Fintype.card (Grid s)
  have hcard : (0 : ℝ) < card := by
    unfold card
    exact_mod_cast hcardPos
  let δ : ℝ := (ε / 2) / (C * card)
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  intro w' hw' hdist
  have hcoord : ∀ i, |w i - w' i| ≤ dist w w' := by
    intro i
    have hall := (dist_pi_le_iff dist_nonneg).1 (le_rfl : dist w w' ≤ dist w w')
    simpa [Real.dist_eq] using hall i
  have hl1 : ∑ i, |w i - w' i| ≤ card * dist w w' := by
    calc
      ∑ i, |w i - w' i| ≤ ∑ _i : Grid s, dist w w' :=
        sum_le_sum fun i _ => hcoord i
      _ = card * dist w w' := by
          simp [sum_const, nsmul_eq_mul, card]
  have hwW := weightOfGrid_isProbWeight hw
  have hw'W := weightOfGrid_isProbWeight hw'
  have hpop := abs_convPop_sub hv hs (weightOfGrid w) (weightOfGrid w') hpos hwW hw'W
    (M : ℝ) habs
  have hl1on : l1On s (weightOfGrid w) (weightOfGrid w') = ∑ i, |w i - w' i| :=
    l1On_weightOfGrid w w'
  have hτ : convPopTrunc v Q s hs (M : ℝ) < ε / 4 := hM
  have hdist' : dist w' w < δ := hdist
  have hCd : C * (card * δ) = ε / 2 := by
    unfold δ
    have hne : C * card ≠ 0 := mul_ne_zero hCpos.ne' hcard.ne'
    calc
      C * (card * ((ε / 2) / (C * card))) = (C * card) * ((ε / 2) / (C * card)) := by ring
      _ = ε / 2 := mul_div_cancel₀ _ hne
  have hhalf : 2 * (ε / 4) = ε / 2 := by ring
  calc
    dist (convPopLogLik v Q s (weightOfGrid w') ) (convPopLogLik v Q s (weightOfGrid w))
        = |convPopLogLik v Q s (weightOfGrid w') - convPopLogLik v Q s (weightOfGrid w)| := by
          simp [Real.dist_eq]
    _ ≤ C * ∑ i, |w i - w' i| + 2 * convPopTrunc v Q s hs (M : ℝ) := by
          simpa [C, hl1on, abs_sub_comm] using hpop
    _ ≤ C * (card * dist w' w) + 2 * convPopTrunc v Q s hs (M : ℝ) := by
          gcongr
          simpa [dist_comm] using hl1
    _ < C * (card * δ) + 2 * (ε / 4) := by
          have hposMul : 0 < C * card := mul_pos hCpos hcard
          have h1 : C * (card * dist w' w) < C * (card * δ) := by
            simpa [mul_assoc] using mul_lt_mul_of_pos_left hdist' hposMul
          linarith [hτ]
    _ = ε / 2 + ε / 2 := by rw [hCd, hhalf]
    _ = ε := by ring

/-- Quantitative gap: off every `ℓ¹` ball about the unique population maximizer,
the population criterion drops by a fixed amount. -/
theorem exists_convPopLogLik_gap {Q : Measure ℝ} [IsProbabilityMeasure Q] (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (habs : Integrable (fun y : ℝ => |y|) Q)
    (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar)
    (hmax : ∀ w, isProbWeight s w → convPopLogLik v Q s w ≤ convPopLogLik v Q s wstar)
    (hunique : ∀ w, isProbWeight s w → convPopLogLik v Q s w = convPopLogLik v Q s wstar →
      l1On s w wstar = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ η, 0 < η ∧ ∀ w, isProbWeight s w → ε ≤ l1On s w wstar →
      convPopLogLik v Q s w ≤ convPopLogLik v Q s wstar - η := by
  let wS : Grid s → ℝ := gridOfWeight (s := s) wstar
  have hwS : wS ∈ probSimplex (Grid s) := gridOfWeight_mem_probSimplex hwstar
  let far : Set (Grid s → ℝ) :=
    {w | w ∈ probSimplex (Grid s) ∧ ε ≤ ∑ i, |w i - wS i|}
  have hfarClosed : IsClosed far := by
    have hclosedL1 : IsClosed {w : Grid s → ℝ | ε ≤ ∑ i, |w i - wS i|} :=
      isClosed_le continuous_const
        (continuous_finsetSum Finset.univ fun i _ =>
          ((continuous_apply i).sub continuous_const).abs)
    have hEq : far = {w | ε ≤ ∑ i, |w i - wS i|} ∩ probSimplex (Grid s) := by
      ext w
      simp only [far, Set.mem_inter_iff, Set.mem_ofPred_eq, and_comm]
    rw [hEq]
    exact hclosedL1.inter isClosed_probSimplex
  have hfarCompact : IsCompact far :=
    IsCompact.of_isClosed_subset isCompact_probSimplex hfarClosed fun w hw => hw.1
  let gap : (Grid s → ℝ) → ℝ :=
    fun w => convPopLogLik v Q s wstar - convPopLogLik v Q s (weightOfGrid w)
  have hcont : ContinuousOn gap far := by
    refine ContinuousOn.sub continuousOn_const ?_
    exact (continuousOn_convPopLogLik_grid hv hs hpos habs).mono fun w hw => hw.1
  have hposGap : ∀ w ∈ far, 0 < gap w := by
    intro w hwfar
    have hprob := weightOfGrid_isProbWeight hwfar.1
    have hl1 : l1On s (weightOfGrid w) wstar = ∑ i, |w i - wS i| := by
      have hagree : ∀ lam ∈ s, weightOfGrid wS lam = wstar lam :=
        weightOfGrid_gridOfWeight_agree (s := s) wstar
      rw [← l1On_weightOfGrid w wS]
      unfold l1On
      refine sum_congr rfl fun lam hlam => ?_
      rw [hagree lam hlam]
    have hge : ε ≤ l1On s (weightOfGrid w) wstar := by
      rw [hl1]
      exact hwfar.2
    have hle := hmax _ hprob
    have hne : convPopLogLik v Q s (weightOfGrid w) ≠ convPopLogLik v Q s wstar := by
      intro heq
      have hzero := hunique _ hprob heq
      linarith
    exact sub_pos.mpr (lt_of_le_of_ne hle hne)
  obtain ⟨η, hη, hηle⟩ := hfarCompact.exists_forall_le' hcont hposGap
  refine ⟨η, hη, ?_⟩
  intro w hw hfar
  let wG : Grid s → ℝ := gridOfWeight (s := s) w
  have hwG : wG ∈ probSimplex (Grid s) := gridOfWeight_mem_probSimplex hw
  have hl1 : ∑ i, |wG i - wS i| = l1On s w wstar := by
    have hleft : ∑ i, |wG i - wS i| = l1On s (weightOfGrid wG) (weightOfGrid wS) :=
      (l1On_weightOfGrid wG wS).symm
    have hagreeW : ∀ lam ∈ s, weightOfGrid (gridOfWeight (s := s) w) lam = w lam :=
      weightOfGrid_gridOfWeight_agree (s := s) w
    have hagreeS : ∀ lam ∈ s, weightOfGrid (gridOfWeight (s := s) wstar) lam = wstar lam :=
      weightOfGrid_gridOfWeight_agree (s := s) wstar
    rw [hleft]
    unfold l1On
    refine sum_congr rfl fun lam hlam => ?_
    rw [hagreeW lam hlam, hagreeS lam hlam]
  have hwFar : wG ∈ far := by
    refine ⟨hwG, ?_⟩
    rw [hl1]
    exact hfar
  have hpop : convPopLogLik v Q s (weightOfGrid wG) = convPopLogLik v Q s w :=
    convPop_congr_on (weightOfGrid_gridOfWeight_agree (s := s) w)
  have hdrop : η ≤ convPopLogLik v Q s wstar - convPopLogLik v Q s (weightOfGrid wG) := hηle wG hwFar
  linarith

/-- A uniform deviation smaller than half the population gap pulls every sample
maximizer inside the `ℓ¹` ball. -/
theorem convSampleMax_l1_lt {Q : Measure ℝ} (_hs : s.Nonempty) (wstar : ℝ → ℝ)
    (hwstar : isProbWeight s wstar) {ε η δ : ℝ} (_hε : 0 < ε) (hδ : 2 * δ < η)
    (hgap : ∀ w, isProbWeight s w → ε ≤ l1On s w wstar →
      convPopLogLik v Q s w ≤ convPopLogLik v Q s wstar - η)
    {n : ℕ} {x : ℕ → ℝ}
    (hdev : ∀ w, isProbWeight s w →
      |convEmp v s w n x - convPopLogLik v Q s w| ≤ δ)
    {w : ℝ → ℝ} (hw : IsConvSampleMax v s n x w) :
    l1On s w wstar < ε := by
  by_contra hfar
  have hge : ε ≤ l1On s w wstar := le_of_not_gt hfar
  have hpop := hgap w hw.1 hge
  have hdevW := hdev w hw.1
  have hdevStar := hdev wstar hwstar
  rw [abs_le] at hdevW hdevStar
  have hbetter := hw.2 wstar hwstar
  linarith

lemma abs_convEmp_sub_pop {Q : Measure ℝ} [IsProbabilityMeasure Q] (hv : v ≠ 0) {n : ℕ}
    (hn : 0 < n) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (habs : Integrable (fun y : ℝ => |y|) Q) (M : ℝ) {N : ℕ} (hN : 0 < N)
    {w : ℝ → ℝ} (hw : isProbWeight s w) {f : Grid s → Fin (N + 1)}
    (hf : f ∈ simplexNetIdx N) (x : ℕ → ℝ) (mesh eNet eTail : ℝ)
    (hmesh : l1On s w (weightOfGrid (simplexNetWeight N f)) ≤ mesh)
    (hnet : |convEmp v s (weightOfGrid (simplexNetWeight N f)) n x -
        convPopLogLik v Q s (weightOfGrid (simplexNetWeight N f))| ≤ eNet)
    (htr : convEmpTrunc v s hs M n x ≤ convPopTrunc v Q s hs M + eTail) :
    |convEmp v s w n x - convPopLogLik v Q s w| ≤
      2 * convEquiConst v s hs M * mesh + 2 * eTail +
        4 * convPopTrunc v Q s hs M + eNet := by
  let u : ℝ → ℝ := weightOfGrid (simplexNetWeight N f)
  have hu : isProbWeight s u :=
    weightOfGrid_isProbWeight (simplexNetWeight_mem_probSimplex hN hf)
  have hemp := convEmpiricalAbsRange hv hn hs w u hpos hw hu M x
  have hpop := abs_convPop_sub hv hs w u hpos hw hu M habs
  have htri : |convEmp v s w n x - convPopLogLik v Q s w| ≤
      |convEmp v s w n x - convEmp v s u n x| +
        |convEmp v s u n x - convPopLogLik v Q s u| +
        |convPopLogLik v Q s u - convPopLogLik v Q s w| := by
    have h1 : |convEmp v s w n x - convPopLogLik v Q s w| ≤
        |convEmp v s w n x - convEmp v s u n x| +
          |convEmp v s u n x - convPopLogLik v Q s w| := abs_sub_le _ _ _
    have h2 : |convEmp v s u n x - convPopLogLik v Q s w| ≤
        |convEmp v s u n x - convPopLogLik v Q s u| +
          |convPopLogLik v Q s u - convPopLogLik v Q s w| := abs_sub_le _ _ _
    linarith
  have hpopComm : |convPopLogLik v Q s u - convPopLogLik v Q s w| = |convPopLogLik v Q s w - convPopLogLik v Q s u| :=
    abs_sub_comm _ _
  calc
    |convEmp v s w n x - convPopLogLik v Q s w|
        ≤ |convEmp v s w n x - convEmp v s u n x| +
            |convEmp v s u n x - convPopLogLik v Q s u| +
            |convPopLogLik v Q s u - convPopLogLik v Q s w| := htri
    _ ≤ (convEquiConst v s hs M * l1On s w u + 2 * convEmpTrunc v s hs M n x) +
          |convEmp v s u n x - convPopLogLik v Q s u| +
          |convPopLogLik v Q s u - convPopLogLik v Q s w| := by
          linarith [hemp]
    _ ≤ (convEquiConst v s hs M * l1On s w u + 2 * convEmpTrunc v s hs M n x) +
          eNet + |convPopLogLik v Q s u - convPopLogLik v Q s w| := by
          linarith [show |convEmp v s u n x - convPopLogLik v Q s u| ≤ eNet by simpa [u] using hnet]
    _ ≤ (convEquiConst v s hs M * l1On s w u + 2 * convEmpTrunc v s hs M n x) +
          eNet + (convEquiConst v s hs M * l1On s w u + 2 * convPopTrunc v Q s hs M) := by
          linarith [show |convPopLogLik v Q s u - convPopLogLik v Q s w| ≤
            convEquiConst v s hs M * l1On s w u + 2 * convPopTrunc v Q s hs M by
            rw [hpopComm]; simpa [u] using hpop]
    _ ≤ 2 * convEquiConst v s hs M * mesh + 2 * (convPopTrunc v Q s hs M + eTail) +
          eNet + 2 * convPopTrunc v Q s hs M := by
          have hC : 0 ≤ convEquiConst v s hs M :=
            le_of_lt (convEquiConst_pos hv hs hpos M)
          have hl1 : l1On s w u ≤ mesh := hmesh
          nlinarith
    _ = 2 * convEquiConst v s hs M * mesh + 2 * eTail +
          4 * convPopTrunc v Q s hs M + eNet := by ring

/-- On the canonical i.i.d. model, the outer measure of the samples that admit a
maximizer at `ℓ¹` distance at least `ε` from the unique population maximizer
tends to `0`. -/
theorem tendsto_measureReal_exists_farConvMax {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hv : v ≠ 0) (hs : s.Nonempty) (hpos : ∀ lam ∈ s, 0 < lam)
    (habs : Integrable (fun y : ℝ => |y|) Q) (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar)
    (hmax : ∀ w, isProbWeight s w → convPopLogLik v Q s w ≤ convPopLogLik v Q s wstar)
    (hunique : ∀ w, isProbWeight s w → convPopLogLik v Q s w = convPopLogLik v Q s wstar →
      l1On s w wstar = 0)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal Q).real
        {x | ∃ w, IsConvSampleMax v s n x w ∧ ε ≤ l1On s w wstar})
      atTop (𝓝 0) := by
  obtain ⟨η, hη, hgap⟩ := exists_convPopLogLik_gap hv hs hpos habs wstar hwstar hmax hunique hε
  let δ : ℝ := η / 3
  have hδpos : 0 < δ := by positivity
  have hδ : 2 * δ < η := by unfold δ; linarith
  let eNet : ℝ := η / 12
  let eTail : ℝ := η / 24
  have heNet : 0 < eNet := by positivity
  have heTail : 0 < eTail := by positivity
  obtain ⟨M, hM⟩ :=
    ((tendsto_order.1 (tendsto_convPopTrunc_zero (Q := Q) hs hpos habs)).2 (η / 48)
      (by positivity)).exists
  have hτ : convPopTrunc v Q s hs (M : ℝ) ≤ η / 48 := hM.le
  have hCpos : 0 < convEquiConst v s hs (M : ℝ) := convEquiConst_pos hv hs hpos _
  have : Nonempty (Grid s) := ⟨⟨s.min' hs, min'_mem _ _⟩⟩
  let rhs : ℝ := 48 * convEquiConst v s hs (M : ℝ) *
    ((Fintype.card (Grid s) - 1 : ℕ) : ℝ) / η
  obtain ⟨N, hNg⟩ := exists_nat_gt rhs
  have hN : 0 < N := by
    have hrhs : 0 ≤ rhs := by positivity
    have : (0 : ℝ) < N := lt_of_le_of_lt hrhs hNg
    exact Nat.cast_pos.mp this
  let mesh : ℝ := 2 * ((Fintype.card (Grid s) - 1 : ℕ) : ℝ) / (N : ℝ)
  have hmeshC : 2 * convEquiConst v s hs (M : ℝ) * mesh ≤ η / 12 := by
    unfold mesh
    set C : ℝ := convEquiConst v s hs (M : ℝ)
    set k : ℝ := ((Fintype.card (Grid s) - 1 : ℕ) : ℝ)
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hrewrite : 2 * C * (2 * k / N) = (4 * C * k) / N := by ring
    rw [hrewrite, div_le_iff₀ hNpos]
    have h48 : 48 * C * k < N * η := by
      have hNg' : 48 * C * k / η < N := by simpa [rhs, C, k] using hNg
      rwa [div_lt_iff₀ hη] at hNg'
    nlinarith [h48]
  let P : Measure (ℕ → ℝ) := iidReal Q
  let uOf : (Grid s → Fin (N + 1)) → ℝ → ℝ :=
    fun f => weightOfGrid (simplexNetWeight N f)
  let D : ℕ → Set (ℕ → ℝ) := fun n =>
    {x | (∀ f ∈ simplexNetIdx (ι := Grid s) N,
        |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet) ∧
      convEmpTrunc v s hs (M : ℝ) n x ≤ convPopTrunc v Q s hs (M : ℝ) + eTail}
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
        exact hg (isClosed_Iic.measurableSet)
      have htruncMeas : MeasurableSet {x | convEmpTrunc v s hs (M : ℝ) n x ≤
          convPopTrunc v Q s hs (M : ℝ) + eTail} := by
        have hg : Measurable fun x : ℕ → ℝ => convEmpTrunc v s hs (M : ℝ) n x := by
          unfold convEmpTrunc
          refine (Finset.measurable_sum _ fun i _ => ?_).const_mul _
          exact (measurable_convTrunc hs (M : ℝ)).comp (measurable_pi_apply i)
        exact hg (isClosed_Iic.measurableSet)
      have hinter : MeasurableSet (⋂ f ∈ simplexNetIdx (ι := Grid s) N,
          {x | |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet}) :=
        MeasurableSet.biInter (simplexNetIdx (ι := Grid s) N).countable_toSet hballs
      simpa [D, ofPred_and, ofPred_forall] using hinter.inter htruncMeas
  have hGD : ∀ n x, 0 < n → x ∈ G n → x ∈ D n := by
    intro n x hn hx
    have hne : n ≠ 0 := hn.ne'
    simpa [G, hne] using hx
  have hclose : ∀ n x, 0 < n → x ∈ G n →
      ∀ w, IsConvSampleMax v s n x w → l1On s w wstar < ε := by
    intro n x hn hx w hw
    have hxD : x ∈ D n := hGD n x hn hx
    have hdev : ∀ z, isProbWeight s z →
        |convEmp v s z n x - convPopLogLik v Q s z| ≤ δ := by
      intro z hz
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
      have htr : convEmpTrunc v s hs (M : ℝ) n x ≤ convPopTrunc v Q s hs (M : ℝ) + eTail := hxD.2
      have hbound := abs_convEmp_sub_pop (Q := Q) hv hn hs hpos habs (M : ℝ) hN hz hf
        x mesh eNet eTail hmesh hnet htr
      have hsum : 2 * convEquiConst v s hs (M : ℝ) * mesh + 2 * eTail +
          4 * convPopTrunc v Q s hs (M : ℝ) + eNet ≤ δ := by
        unfold δ eNet eTail
        nlinarith [hmeshC, hτ]
      exact le_trans hbound hsum
    exact convSampleMax_l1_lt (Q := Q) hs wstar hwstar hε hδ hgap hdev hw
  have hae : ∀ᵐ x ∂P, ∀ᶠ n in atTop, x ∈ G n := by
    have hnetAe : ∀ᵐ x ∂P, ∀ f ∈ simplexNetIdx (ι := Grid s) N,
        Tendsto (fun n => convEmp v s (uOf f) n x) atTop
          (𝓝 (convPopLogLik v Q s (uOf f))) := by
      rw [eventually_all_finset (simplexNetIdx (ι := Grid s) N)]
      intro f hf
      have hu := weightOfGrid_isProbWeight (simplexNetWeight_mem_probSimplex hN hf)
      simpa [P, uOf] using ae_tendsto_convEmpiricalLog hv hs (uOf f) hpos hu habs
    have htrAe : ∀ᵐ x ∂P, Tendsto (fun n => convEmpTrunc v s hs (M : ℝ) n x) atTop
        (𝓝 (convPopTrunc v Q s hs (M : ℝ))) := by
      simpa [P] using ae_tendsto_convEmpiricalTrunc hs hpos (M : ℝ) habs
    filter_upwards [hnetAe, htrAe] with x hx hxt
    have hnetEv : ∀ᶠ n in atTop, ∀ f ∈ simplexNetIdx (ι := Grid s) N,
        |convEmp v s (uOf f) n x - convPopLogLik v Q s (uOf f)| ≤ eNet := by
      rw [eventually_all_finset (simplexNetIdx (ι := Grid s) N)]
      intro f hf
      filter_upwards [((tendsto_iff_dist_tendsto_zero.mp (hx f hf)).eventually
          (Iio_mem_nhds heNet))] with n hn
      exact le_of_lt (by simpa [Real.dist_eq] using hn)
    have htrEv : ∀ᶠ n in atTop,
        convEmpTrunc v s hs (M : ℝ) n x ≤ convPopTrunc v Q s hs (M : ℝ) + eTail := by
      filter_upwards [(tendsto_order.1 hxt).2 (convPopTrunc v Q s hs (M : ℝ) + eTail)
          (by linarith)] with n hn
      exact hn.le
    filter_upwards [hnetEv, htrEv, eventually_gt_atTop 0] with n hn htr npos
    have hmem : x ∈ D n := ⟨hn, htr⟩
    have hne : n ≠ 0 := npos.ne'
    simpa [G, hne] using hmem
  have hmeasG : ∀ n, MeasurableSet (G n) := hGmeas
  have hGprob : Tendsto (fun n => P.real (G n)) atTop (𝓝 1) := by
    let F : ℕ → (ℕ → ℝ) → ℝ := fun n ω => (G n).indicator (1 : (ℕ → ℝ) → ℝ) ω
    have hFmeas : ∀ n, AEStronglyMeasurable (F n) P := fun n =>
      ((measurable_indicator_const_iff (1 : ℝ)).2 (hmeasG n)).aestronglyMeasurable
    have hbound : ∀ n, ∀ᵐ ω ∂P, ‖F n ω‖ ≤ (1 : ℝ) := by
      intro n
      refine ae_of_all P fun ω => ?_
      simp only [F]
      by_cases hω : ω ∈ G n
      · rw [indicator_of_mem hω, Pi.one_apply]
        simp
      · rw [indicator_of_notMem hω]
        simp
    have hlim : ∀ᵐ ω ∂P, Tendsto (fun n => F n ω) atTop (𝓝 1) := by
      filter_upwards [hae] with ω hω
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hω] with n hn
      simp only [F, indicator_of_mem hn, Pi.one_apply]
    have hconv := tendsto_integral_of_dominated_convergence (fun _ : ℕ → ℝ => (1 : ℝ))
      hFmeas (integrable_const _) hbound hlim
    have hFint : ∀ n, ∫ ω, F n ω ∂P = P.real (G n) := by
      intro n
      simpa [F] using integral_indicator_one (μ := P) (hmeasG n)
    have hOne : ∫ _ : ℕ → ℝ, (1 : ℝ) ∂P = 1 := by
      rw [integral_const, measureReal_univ_eq_one]
      simp
    have hconv' : Tendsto (fun n => P.real (G n)) atTop (𝓝 (∫ _ : ℕ → ℝ, (1 : ℝ) ∂P)) := by
      convert hconv using 1
      ext n
      exact (hFint n).symm
    simpa [hOne] using hconv'
  let bad : ℕ → Set (ℕ → ℝ) :=
    fun n => {x | ∃ w, IsConvSampleMax v s n x w ∧ ε ≤ l1On s w wstar}
  have hsub : ∀ n, bad n ⊆ (G n)ᶜ := by
    intro n x hx hG
    rcases hx with ⟨w, hw, hfar⟩
    by_cases hn : n = 0
    · simp [G, hn] at hG
    · have hn0 : 0 < n := Nat.pos_of_ne_zero hn
      have hlt := hclose n x hn0 hG w hw
      exact not_le_of_gt hlt hfar
  have hcompl : Tendsto (fun n => P.real (G n)ᶜ) atTop (𝓝 0) := by
    have hsub1 : ∀ n, P (G n) ≤ 1 := by
      intro n
      have hle : P (G n) ≤ P Set.univ := measure_mono (Set.subset_univ (G n))
      simpa [measure_univ] using hle
    have heq : ∀ n, P.real (G n)ᶜ = 1 - P.real (G n) := by
      intro n
      rw [measureReal_def, measure_compl (hmeasG n) (measure_ne_top P (G n)), measure_univ,
        ENNReal.toReal_sub_of_le (hsub1 n) ENNReal.one_ne_top]
      simp [measureReal_def]
    have htend : Tendsto (fun n => 1 - P.real (G n)) atTop (𝓝 (1 - 1)) :=
      tendsto_const_nhds.sub hGprob
    simpa [heq, sub_self] using htend
  refine squeeze_zero (fun _ => measureReal_nonneg)
    (fun n => measureReal_mono (hsub n) (measure_ne_top P (G n)ᶜ)) hcompl

/-- Under the pilot convolution, every far sample maximizer of the convolved criterion
has probability tending to zero. Uniqueness is the convolved Gibbs theorem. -/
theorem tendsto_measureReal_exists_farConvMax_of_pilot (hv : v ≠ 0) (hs : s.Nonempty)
    (hpos : ∀ lam ∈ s, 0 < lam) (wstar : ℝ → ℝ) (hwstar : isProbWeight s wstar)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun n => (iidReal (laplaceGaussMixtureLaw v s wstar)).real
        {x | ∃ w, IsConvSampleMax v s n x w ∧ ε ≤ l1On s w wstar})
      atTop (𝓝 0) := by
  have : IsProbabilityMeasure (laplaceGaussMixtureLaw v s wstar) :=
    isProbabilityMeasure_laplaceGaussMixtureLaw hs hpos hwstar
  exact tendsto_measureReal_exists_farConvMax (Q := laplaceGaussMixtureLaw v s wstar) hv hs hpos
    (integrable_abs_laplaceGaussMixtureLaw hs hpos hwstar) wstar hwstar
    (fun w hw => convPopLogLik_le_of_wellSpecified hv hs hpos hwstar hw)
    (fun w hw heq => l1On_eq_zero_of_convPopLogLik_eq hv hs hpos hwstar hw heq) hε

end

end LeanWikiLib.Probability.LaplaceGaussianConvolution
