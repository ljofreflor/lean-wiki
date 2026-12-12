/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.EmWeightBetaMinGaussian
import Mathlib.Tactic

/-!
# EmWeight in-probability with data-dependent weights

Reference weights remain the universal constant `λ*_j = κ n t`. The estimator
uses a pilot-dependent inflation

`λ̂ⱼ(ω) = κ n (t + α |ωⱼ|)`

with `0 < α < 1 − 1/κ`. On the universal pilot-error event `|ωⱼ| ≤ t` and under
the strengthened beta-min margin

`βmin > (κ + 1 + κ α) t`,

the uniform weight error is at most `κ α n t`, which is strictly below every
selection margin of `λ*`. Combined with reference recovery at the `κ`-threshold,
this inhabits `EmWeightConcentrationGoalInProb` with genuinely data-dependent
`λ̂`.
-/

namespace OracleLasso.EmWeightDataDependentGaussian

open OracleLasso.EmWeightBetaMinGaussian
open OracleLasso.EmWeightNullGaussian
open OracleLasso.OracleTransfer
open OracleLasso.OracleTransferMeasure
open OracleLasso.EndogenousBetaMin
open OracleLasso.DataDrivenScales
open OracleLasso.DataDrivenLearning
open LeanWikiLib.Optimization.WeightedLassoStability
open LeanWikiLib.Probability.GaussianMax
open MeasureTheory Filter Topology Real Finset

private theorem abs_add_error_ge
    (β ε Z : ℝ) (herr : |Z - β| ≤ ε) : |β| - ε ≤ |Z| := by
  have : |β| ≤ |Z| + |Z - β| := by
    calc
      |β| = |Z + (β - Z)| := by ring_nf
      _ ≤ |Z| + |β - Z| := abs_add_le _ _
      _ = |Z| + |Z - β| := by rw [abs_sub_comm]
  linarith

/-- Strengthened beta-min threshold for pilot-inflated weights. -/
noncomputable def dataDepBetaMinThreshold (κ α t : ℝ) : ℝ :=
  (κ + 1 + κ * α) * t

theorem dataDep_threshold_gt_kappa_plus_one
    (κ α t : ℝ) (ht : 0 < t) (hα : 0 < α) (hκ : 0 < κ) :
    (κ + 1) * t < dataDepBetaMinThreshold κ α t := by
  dsimp [dataDepBetaMinThreshold]
  have hpos : 0 < κ * α := mul_pos hκ hα
  have : κ + 1 < κ + 1 + κ * α := by linarith
  exact mul_lt_mul_of_pos_right this ht

/-- Data-dependent weight from noise coordinates. -/
noncomputable def lamHatDataDep {p : ℕ} (n : ℕ) (κ α t : ℝ)
    (ω : Fin p → ℝ) : Fin p → ℝ :=
  fun j => κ * (n : ℝ) * (t + α * |ω j|)

theorem lamHatDataDep_nonneg {p : ℕ} (n : ℕ) (κ α t : ℝ)
    (ω : Fin p → ℝ) (hκ : 0 ≤ κ) (hα : 0 ≤ α) (ht : 0 ≤ t) :
    ∀ j, 0 ≤ lamHatDataDep n κ α t ω j := by
  intro j
  have : 0 ≤ t + α * |ω j| := add_nonneg ht (mul_nonneg hα (abs_nonneg _))
  exact mul_nonneg (mul_nonneg hκ (Nat.cast_nonneg _)) this

/-- Pathwise admissibility of pilot-inflated weights about `λ* = κ n t`. -/
theorem admissible_of_pilotError_dataDep
    (n p : ℕ) (δ κ α : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hα0 : 0 < α) (hα : α < 1 - 1 / κ)
    (beta0 : Fin p → ℝ) (ω : Fin p → ℝ)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hS : (supportOf beta0).Nonempty)
    (hmargin :
      dataDepBetaMinThreshold κ α (universalNoiseScale n p δ) <
        betaMin beta0 (supportOf beta0) hS) :
    lamHatDataDep n κ α (universalNoiseScale n p δ) ω ∈
      AdmissibleWeightRegion (n : ℝ)
        (fun _ => κ * (n : ℝ) * universalNoiseScale n p δ)
        (fun j => beta0 j + ω j) := by
  intro j
  set t := universalNoiseScale n p δ
  set lamStar := κ * (n : ℝ) * t
  set lamHat := lamHatDataDep n κ α t ω
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκpos : (0 : ℝ) < κ := lt_trans (by norm_num) hκ
  have hαbound : κ * α < κ - 1 := by
    have hα' : α < 1 - κ⁻¹ := by simpa [one_div] using hα
    have hmul : κ * α < κ * (1 - κ⁻¹) := mul_lt_mul_of_pos_left hα' hκpos
    have hID : κ * (1 - κ⁻¹) = κ - 1 := by
      calc
        κ * (1 - κ⁻¹) = κ * 1 - κ * κ⁻¹ := by ring
        _ = κ - κ * κ⁻¹ := by ring
        _ = κ - 1 := by rw [mul_inv_cancel₀ hκpos.ne']
    rwa [hID] at hmul
  have herrAbs : |lamHat j - lamStar| ≤ (κ * α) * (n : ℝ) * t := by
    have hrew : lamHat j - lamStar = κ * (n : ℝ) * (α * |ω j|) := by
      simp [lamHat, lamHatDataDep, lamStar]; ring
    have habs : |lamHat j - lamStar| = κ * (n : ℝ) * (α * |ω j|) := by
      rw [hrew, abs_of_nonneg]
      exact mul_nonneg (mul_nonneg hκpos.le hn0.le)
        (mul_nonneg hα0.le (abs_nonneg _))
    have hω : α * |ω j| ≤ α * t :=
      mul_le_mul_of_nonneg_left (herr j) hα0.le
    have : κ * (n : ℝ) * (α * |ω j|) ≤ κ * (n : ℝ) * (α * t) :=
      mul_le_mul_of_nonneg_left hω (mul_nonneg hκpos.le hn0.le)
    have hID : κ * (n : ℝ) * (α * t) = (κ * α) * (n : ℝ) * t := by ring
    calc
      |lamHat j - lamStar| = κ * (n : ℝ) * (α * |ω j|) := habs
      _ ≤ κ * (n : ℝ) * (α * t) := this
      _ = (κ * α) * (n : ℝ) * t := hID
  dsimp [selectionMargin]
  have herrLt : |lamHat j - lamStar| < |(n : ℝ) * |beta0 j + ω j| - lamStar| := by
    by_cases hj : beta0 j = 0
    · have hZ : |beta0 j + ω j| = |ω j| := by simp [hj]
      have hnt : (n : ℝ) * |beta0 j + ω j| ≤ (n : ℝ) * t := by
        rw [hZ]; exact mul_le_mul_of_nonneg_left (herr j) hn0.le
      have hstrict : (n : ℝ) * t < lamStar := by
        have : (1 : ℝ) * ((n : ℝ) * t) < κ * ((n : ℝ) * t) :=
          mul_lt_mul_of_pos_right hκ (mul_pos hn0 ht)
        simpa [one_mul, mul_assoc, lamStar] using this
      have hlt : (n : ℝ) * |beta0 j + ω j| < lamStar := lt_of_le_of_lt hnt hstrict
      have habs :
          |(n : ℝ) * |beta0 j + ω j| - lamStar| =
            lamStar - (n : ℝ) * |beta0 j + ω j| := by
        rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
      have hmar : (κ - 1) * (n : ℝ) * t ≤
          lamStar - (n : ℝ) * |beta0 j + ω j| := by
        have : lamStar - (n : ℝ) * t ≤
            lamStar - (n : ℝ) * |beta0 j + ω j| := sub_le_sub_left hnt _
        have hID : lamStar - (n : ℝ) * t = (κ - 1) * (n : ℝ) * t := by
          simp [lamStar]; ring
        linarith
      have hgap : (κ * α) * (n : ℝ) * t < (κ - 1) * (n : ℝ) * t := by
        have h2 : (κ * α) * (n : ℝ) < (κ - 1) * (n : ℝ) :=
          mul_lt_mul_of_pos_right hαbound hn0
        exact mul_lt_mul_of_pos_right h2 ht
      calc
        |lamHat j - lamStar| ≤ (κ * α) * (n : ℝ) * t := herrAbs
        _ < (κ - 1) * (n : ℝ) * t := hgap
        _ ≤ lamStar - (n : ℝ) * |beta0 j + ω j| := hmar
        _ = |(n : ℝ) * |beta0 j + ω j| - lamStar| := habs.symm
    · have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
      have hβmin : betaMin beta0 (supportOf beta0) hS ≤ |beta0 j| :=
        inf'_le _ hjS
      have hZabs : |beta0 j + ω j - beta0 j| ≤ t := by simpa using herr j
      have hlow : |beta0 j| - t ≤ |beta0 j + ω j| :=
        abs_add_error_ge (beta0 j) t (beta0 j + ω j) hZabs
      have hgap : dataDepBetaMinThreshold κ α t < |beta0 j| :=
        lt_of_lt_of_le hmargin hβmin
      have hZlow : (κ + κ * α) * t < |beta0 j + ω j| := by
        have : dataDepBetaMinThreshold κ α t - t < |beta0 j| - t := by linarith
        have hrew : dataDepBetaMinThreshold κ α t - t = (κ + κ * α) * t := by
          dsimp [dataDepBetaMinThreshold]; ring
        have : (κ + κ * α) * t < |beta0 j| - t := by simpa [hrew] using this
        exact lt_of_lt_of_le this hlow
      have hlt : lamStar < (n : ℝ) * |beta0 j + ω j| := by
        have hneed : κ * t < |beta0 j + ω j| := by
          have : κ < κ + κ * α := by nlinarith [hα0, hκpos]
          exact lt_trans (mul_lt_mul_of_pos_right this ht) hZlow
        have := mul_lt_mul_of_pos_left hneed hn0
        simpa [lamStar, mul_comm, mul_left_comm, mul_assoc] using this
      have habs :
          |(n : ℝ) * |beta0 j + ω j| - lamStar| =
            (n : ℝ) * |beta0 j + ω j| - lamStar :=
        abs_of_pos (sub_pos.mpr hlt)
      have hmar : (κ * α) * (n : ℝ) * t <
          (n : ℝ) * |beta0 j + ω j| - lamStar := by
        have : (n : ℝ) * ((κ + κ * α) * t) - lamStar <
            (n : ℝ) * |beta0 j + ω j| - lamStar :=
          sub_lt_sub_right (mul_lt_mul_of_pos_left hZlow hn0) _
        have hID :
            (n : ℝ) * ((κ + κ * α) * t) - lamStar =
              (κ * α) * (n : ℝ) * t := by
          simp [lamStar]; ring
        simpa [hID] using this
      calc
        |lamHat j - lamStar| ≤ (κ * α) * (n : ℝ) * t := herrAbs
        _ < (n : ℝ) * |beta0 j + ω j| - lamStar := hmar
        _ = |(n : ℝ) * |beta0 j + ω j| - lamStar| := habs.symm
  simpa [lamHat, lamStar] using herrLt

/-- Data-dependent-weight experiment. -/
noncomputable def dataDepExperiment (n p : ℕ → ℕ) (δ κ α : ℝ)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hn : ∀ k, 0 < n k) (hδ : -1 < δ) (hκ : 0 ≤ κ) (hα : 0 ≤ α)
    [∀ k, NeZero (p k)] :
    IndexedSoftThresholdExperimentGrows (fun k => Fin (p k) → ℝ) where
  p := p
  μ := fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k)
  isProb := fun k =>
    iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
  sampleSize := fun k => (n k : ℝ)
  beta0 := beta0
  Z := fun k ω j => beta0 k j + ω j
  lamStar := fun k => lamUniv n p δ κ k
  lamHat := fun k ω =>
    lamHatDataDep (n k) κ α (universalNoiseScale (n k) (p k) δ) ω

/-- Inhabitation under pilot-inflated data-dependent weights. -/
theorem emWeightConcentrationGoalInProb_dataDep_iid
    (n p : ℕ → ℕ) (δ κ α : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hα0 : 0 < α) (hα : α < 1 - 1 / κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ᶠ k in atTop,
      dataDepBetaMinThreshold κ α (universalNoiseScale (n k) (p k) δ) <
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) :
    EmWeightConcentrationGoalInProb
      (dataDepExperiment n p δ κ α beta0 hn (by linarith) (by linarith)
        (by linarith)) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hκ0 : (0 : ℝ) ≤ κ := by linarith
  have hα00 : (0 : ℝ) ≤ α := by linarith
  set exp := dataDepExperiment n p δ κ α beta0 hn hδ' hκ0 hα00
  refine ⟨fun k => Nat.cast_pos.mpr (hn k),
    fun k j => lamUniv_nonneg n p δ κ k hκ0 j,
    fun k ω j =>
      lamHatDataDep_nonneg (n k) κ α (universalNoiseScale (n k) (p k) δ) ω
        hκ0 hα00 (universalNoiseScale_nonneg _ _ _) j, ?_⟩
  have hErr :=
    tendsto_prob_forall_abs_le_universal_iid n p δ hδ hn hp2 hp_top
  have hsub :
      ∀ᶠ k in atTop,
        {ω : Fin (p k) → ℝ | ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ} ⊆
          admissibleEventRand (exp.sampleSize k) (exp.lamStar k)
              (exp.Z k) (exp.lamHat k) ∩
            referenceRecoversTrueSupport (exp.sampleSize k)
              (exp.lamStar k) (exp.beta0 k) (exp.Z k) := by
    filter_upwards [hmargin] with k hm ω herr
    have ht := universalNoiseScale_pos (n k) (p k) δ (hn k) hδ'
    have hκpos : (0 : ℝ) < κ := lt_trans (by norm_num) hκ
    have hm_ref :
        (κ + 1) * universalNoiseScale (n k) (p k) δ <
          betaMin (beta0 k) (supportOf (beta0 k)) (hS k) :=
      lt_trans (dataDep_threshold_gt_kappa_plus_one κ α
        (universalNoiseScale (n k) (p k) δ) ht hα0 hκpos) hm
    refine ⟨?_, ?_⟩
    · change lamHatDataDep (n k) κ α (universalNoiseScale (n k) (p k) δ) ω ∈
        AdmissibleWeightRegion (n k : ℝ)
          (fun _ => κ * (n k : ℝ) * universalNoiseScale (n k) (p k) δ)
          (fun j => beta0 k j + ω j)
      exact admissible_of_pilotError_dataDep (n k) (p k) δ κ α (hn k) hδ'
        hκ hα0 hα (beta0 k) ω herr (hS k) hm
    · exact referenceRecovers_noise_of_pilotError_betaMin (n k) (p k) δ κ
        (hn k) hδ' hκ (beta0 k) ω herr (hS k) hm_ref
  have hle :
      ∀ᶠ k in atTop,
        (exp.μ k).real
            {ω | ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ} ≤
          (exp.μ k).real
            (admissibleEventRand (exp.sampleSize k) (exp.lamStar k)
                (exp.Z k) (exp.lamHat k) ∩
              referenceRecoversTrueSupport (exp.sampleSize k)
                (exp.lamStar k) (exp.beta0 k) (exp.Z k)) := by
    filter_upwards [hsub] with k hs
    haveI : IsProbabilityMeasure (exp.μ k) := exp.isProb k
    exact measureReal_mono hs
  have hle1 : ∀ k,
      (exp.μ k).real
          (admissibleEventRand (exp.sampleSize k) (exp.lamStar k)
              (exp.Z k) (exp.lamHat k) ∩
            referenceRecoversTrueSupport (exp.sampleSize k)
              (exp.lamStar k) (exp.beta0 k) (exp.Z k)) ≤ 1 := by
    intro k
    haveI : IsProbabilityMeasure (exp.μ k) := exp.isProb k
    calc
      _ ≤ (exp.μ k).real Set.univ := measureReal_mono (Set.subset_univ _)
      _ = 1 := by rw [probReal_univ]
  have hTend :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hErr tendsto_const_nhds hle
      (Eventually.of_forall hle1)
  simpa [exp, dataDepExperiment, lamUniv, thresh, lamHatDataDep] using hTend

end OracleLasso.EmWeightDataDependentGaussian
