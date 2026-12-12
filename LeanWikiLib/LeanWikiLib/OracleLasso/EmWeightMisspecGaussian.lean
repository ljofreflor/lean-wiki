/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.EmWeightBetaMinGaussian
import Mathlib.Tactic

/-!
# EmWeight in-probability with misspecified constant weights (`λ̂ ≠ λ*`)

Keep the universal reference `λ* = κ n t` and take a strictly smaller constant
estimator `λ̂ = κ̂ n t` with `1 < κ̂ < κ`. Under the strengthened beta-min margin

`βmin > (2κ − κ̂ + 1) t`

and the universal pilot-error event `|ωⱼ| ≤ t`:

* weight error equals `(κ − κ̂) n t`;
* inactive selection margins are at least `(κ − 1) n t > (κ − κ̂) n t`;
* active selection margins exceed `(κ − κ̂) n t`;

so `λ̂` lies in the admissible region about `λ*`, while reference recovery of
`S` is inherited from the `κ`-threshold certificate. This inhabits
`EmWeightConcentrationGoalInProb` with genuinely unequal weights.
-/

namespace OracleLasso.EmWeightMisspecGaussian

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

/-- Strengthened beta-min threshold leaving room for constant misspecification. -/
noncomputable def misspecBetaMinThreshold (κ κHat t : ℝ) : ℝ :=
  (2 * κ - κHat + 1) * t

theorem misspec_threshold_gt_kappa_plus_one
    (κ κHat t : ℝ) (ht : 0 < t) (hκHat : κHat < κ) :
    (κ + 1) * t < misspecBetaMinThreshold κ κHat t := by
  dsimp [misspecBetaMinThreshold]
  have : κ + 1 < 2 * κ - κHat + 1 := by linarith
  exact mul_lt_mul_of_pos_right this ht

/-- Pathwise admissibility for `λ̂ = κ̂ n t` about `λ* = κ n t`. -/
theorem admissible_of_pilotError_misspec
    (n p : ℕ) (δ κ κHat : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (hκHat : 1 < κHat)
    (hκord : κHat < κ)
    (beta0 : Fin p → ℝ) (ω : Fin p → ℝ)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hS : (supportOf beta0).Nonempty)
    (hmargin :
      misspecBetaMinThreshold κ κHat (universalNoiseScale n p δ) <
        betaMin beta0 (supportOf beta0) hS) :
    (fun _ : Fin p => κHat * (n : ℝ) * universalNoiseScale n p δ) ∈
      AdmissibleWeightRegion (n : ℝ)
        (fun _ => κ * (n : ℝ) * universalNoiseScale n p δ)
        (fun j => beta0 j + ω j) := by
  intro j
  set t := universalNoiseScale n p δ
  set lamStar := κ * (n : ℝ) * t
  set lamHat := κHat * (n : ℝ) * t
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have herrAbs : |lamHat - lamStar| = (κ - κHat) * (n : ℝ) * t := by
    have hcalc : lamStar - lamHat = (κ - κHat) * (n : ℝ) * t := by
      simp [lamStar, lamHat]; ring
    calc
      |lamHat - lamStar| = |lamStar - lamHat| := by rw [abs_sub_comm]
      _ = |(κ - κHat) * (n : ℝ) * t| := by rw [hcalc]
      _ = (κ - κHat) * (n : ℝ) * t := by
        rw [abs_of_nonneg]
        exact mul_nonneg (mul_nonneg (sub_nonneg.mpr hκord.le) hn0.le) ht.le
  dsimp [selectionMargin]
  have herrLt : |lamHat - lamStar| < |(n : ℝ) * |beta0 j + ω j| - lamStar| := by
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
            lamStar - (n : ℝ) * |beta0 j + ω j| := by
          exact sub_le_sub_left hnt _
        have hID : lamStar - (n : ℝ) * t = (κ - 1) * (n : ℝ) * t := by
          simp [lamStar]; ring
        linarith
      have hgap : (κ - κHat) * (n : ℝ) * t < (κ - 1) * (n : ℝ) * t := by
        have h1 : κ - κHat < κ - 1 := by linarith
        have h2 : (κ - κHat) * (n : ℝ) < (κ - 1) * (n : ℝ) :=
          mul_lt_mul_of_pos_right h1 hn0
        exact mul_lt_mul_of_pos_right h2 ht
      calc
        |lamHat - lamStar| = (κ - κHat) * (n : ℝ) * t := herrAbs
        _ < (κ - 1) * (n : ℝ) * t := hgap
        _ ≤ lamStar - (n : ℝ) * |beta0 j + ω j| := hmar
        _ = |(n : ℝ) * |beta0 j + ω j| - lamStar| := habs.symm
    · have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
      have hβmin : betaMin beta0 (supportOf beta0) hS ≤ |beta0 j| :=
        inf'_le _ hjS
      have hZabs : |beta0 j + ω j - beta0 j| ≤ t := by simpa using herr j
      have hlow : |beta0 j| - t ≤ |beta0 j + ω j| :=
        abs_add_error_ge (beta0 j) t (beta0 j + ω j) hZabs
      have hgap : misspecBetaMinThreshold κ κHat t < |beta0 j| :=
        lt_of_lt_of_le hmargin hβmin
      have hZlow : (2 * κ - κHat) * t < |beta0 j + ω j| := by
        have : misspecBetaMinThreshold κ κHat t - t < |beta0 j| - t := by
          linarith
        have hrew : misspecBetaMinThreshold κ κHat t - t = (2 * κ - κHat) * t := by
          dsimp [misspecBetaMinThreshold]; ring
        have : (2 * κ - κHat) * t < |beta0 j| - t := by
          simpa [hrew] using this
        exact lt_of_lt_of_le this hlow
      have hlt : lamStar < (n : ℝ) * |beta0 j + ω j| := by
        have hneed : κ * t < |beta0 j + ω j| := by
          have : κ < 2 * κ - κHat := by linarith
          exact lt_trans (mul_lt_mul_of_pos_right this ht) hZlow
        have := mul_lt_mul_of_pos_left hneed hn0
        simpa [lamStar, mul_comm, mul_left_comm, mul_assoc] using this
      have habs :
          |(n : ℝ) * |beta0 j + ω j| - lamStar| =
            (n : ℝ) * |beta0 j + ω j| - lamStar :=
        abs_of_pos (sub_pos.mpr hlt)
      have hmar : (κ - κHat) * (n : ℝ) * t <
          (n : ℝ) * |beta0 j + ω j| - lamStar := by
        have : (n : ℝ) * ((2 * κ - κHat) * t) - lamStar <
            (n : ℝ) * |beta0 j + ω j| - lamStar := by
          exact sub_lt_sub_right (mul_lt_mul_of_pos_left hZlow hn0) _
        have hID :
            (n : ℝ) * ((2 * κ - κHat) * t) - lamStar =
              (κ - κHat) * (n : ℝ) * t := by
          simp [lamStar]; ring
        simpa [hID] using this
      calc
        |lamHat - lamStar| = (κ - κHat) * (n : ℝ) * t := herrAbs
        _ < (n : ℝ) * |beta0 j + ω j| - lamStar := hmar
        _ = |(n : ℝ) * |beta0 j + ω j| - lamStar| := habs.symm
  simpa [lamHat, lamStar] using herrLt

/-- Misspecified-weight experiment: `λ̂ = κ̂ n t`, `λ* = κ n t`. -/
noncomputable def misspecExperiment (n p : ℕ → ℕ) (δ κ κHat : ℝ)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hn : ∀ k, 0 < n k) (hδ : -1 < δ) (hκ : 0 ≤ κ) (hκHat : 0 ≤ κHat)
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
  lamHat := fun k _ => lamUniv n p δ κHat k

/-- Inhabitation under misspecified constant weights and strengthened βmin. -/
theorem emWeightConcentrationGoalInProb_misspec_iid
    (n p : ℕ → ℕ) (δ κ κHat : ℝ) (hδ : 0 < δ)
    (hκ : 1 < κ) (hκHat : 1 < κHat) (hκord : κHat < κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ᶠ k in atTop,
      misspecBetaMinThreshold κ κHat (universalNoiseScale (n k) (p k) δ) <
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) :
    EmWeightConcentrationGoalInProb
      (misspecExperiment n p δ κ κHat beta0 hn (by linarith) (by linarith)
        (by linarith)) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hκ0 : (0 : ℝ) ≤ κ := by linarith
  have hκHat0 : (0 : ℝ) ≤ κHat := by linarith
  set exp := misspecExperiment n p δ κ κHat beta0 hn hδ' hκ0 hκHat0
  refine ⟨fun k => Nat.cast_pos.mpr (hn k),
    fun k j => lamUniv_nonneg n p δ κ k hκ0 j,
    fun k _ j => lamUniv_nonneg n p δ κHat k hκHat0 j, ?_⟩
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
    have hm_ref :
        (κ + 1) * universalNoiseScale (n k) (p k) δ <
          betaMin (beta0 k) (supportOf (beta0 k)) (hS k) :=
      lt_trans (misspec_threshold_gt_kappa_plus_one κ κHat
        (universalNoiseScale (n k) (p k) δ) ht hκord) hm
    refine ⟨?_, ?_⟩
    · change
        (fun _ : Fin (p k) => κHat * (n k : ℝ) * universalNoiseScale (n k) (p k) δ) ∈
          AdmissibleWeightRegion (n k : ℝ)
            (fun _ => κ * (n k : ℝ) * universalNoiseScale (n k) (p k) δ)
            (fun j => beta0 k j + ω j)
      exact admissible_of_pilotError_misspec (n k) (p k) δ κ κHat (hn k) hδ'
        hκ hκHat hκord (beta0 k) ω herr (hS k) hm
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
  simpa [exp, misspecExperiment, lamUniv, thresh] using hTend

end OracleLasso.EmWeightMisspecGaussian
