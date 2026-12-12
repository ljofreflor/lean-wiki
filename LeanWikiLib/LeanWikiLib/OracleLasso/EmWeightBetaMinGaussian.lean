/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.EmWeightNullGaussian
import LeanWikiLib.OracleLasso.EndogenousBetaMin
import Mathlib.Tactic

/-!
# EmWeight in-probability with nonempty support (beta-min margin)

On the universal pilot-error event `|ωⱼ| ≤ tₖ` with eventual
`βmin(Sₖ) > (κ+1) tₖ` and constant weights `λ* = λ̂ = κ n tₖ` (`κ > 1`):

* inactive: `|Z| ≤ t ≤ κ t` ⇒ soft-threshold vanishes and margins positive;
* active: `|Z| ≥ βmin − t > κ t` ⇒ soft-threshold stays nonzero and margins
  positive.

Thus `P(admissible ∩ reference recovers S) → 1`.
-/

namespace OracleLasso.EmWeightBetaMinGaussian

open OracleLasso.EmWeightNullGaussian
open OracleLasso.OracleTransfer
open OracleLasso.OracleTransferMeasure
open OracleLasso.EndogenousBetaMin
open OracleLasso.DataDrivenScales
open OracleLasso.DataDrivenLearning
open LeanWikiLib.Optimization.WeightedLassoStability
open LeanWikiLib.Probability.GaussianMax
open MeasureTheory Filter Topology Real Finset

/-- True-support finset from `beta0`. -/
noncomputable def supportOf {p : ℕ} (beta0 : Fin p → ℝ) : Finset (Fin p) :=
  univ.filter (fun j => beta0 j ≠ 0)

theorem mem_supportOf_iff {p : ℕ} (beta0 : Fin p → ℝ) (j : Fin p) :
    j ∈ supportOf beta0 ↔ beta0 j ≠ 0 := by
  simp [supportOf]

private theorem abs_add_error_ge
    (β ε Z : ℝ) (herr : |Z - β| ≤ ε) : |β| - ε ≤ |Z| := by
  have : |β| ≤ |Z| + |Z - β| := by
    calc
      |β| = |Z + (β - Z)| := by ring_nf
      _ ≤ |Z| + |β - Z| := abs_add_le _ _
      _ = |Z| + |Z - β| := by rw [abs_sub_comm]
  linarith

/-- Reference recovery on the noise space. -/
theorem referenceRecovers_noise_of_pilotError_betaMin
    (n p : ℕ) (δ κ : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (beta0 : Fin p → ℝ) (ω : Fin p → ℝ)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hS : (supportOf beta0).Nonempty)
    (hmargin :
      (κ + 1) * universalNoiseScale n p δ < betaMin beta0 (supportOf beta0) hS) :
    ω ∈ referenceRecoversTrueSupport (n : ℝ)
      (fun _ : Fin p => κ * (n : ℝ) * universalNoiseScale n p δ)
      beta0
      (fun ω' j => beta0 j + ω' j) := by
  intro j
  set t := universalNoiseScale n p δ
  set lam := κ * (n : ℝ) * t
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlam0 : 0 ≤ lam :=
    mul_nonneg (mul_nonneg (le_of_lt (lt_trans (by norm_num : (0 : ℝ) < 1) hκ))
      hn0.le) ht.le
  by_cases hj : beta0 j = 0
  · have hZ : |beta0 j + ω j| = |ω j| := by simp [hj]
    have hthr : (n : ℝ) * |beta0 j + ω j| ≤ lam := by
      rw [hZ]
      have hnt : (n : ℝ) * |ω j| ≤ (n : ℝ) * t :=
        mul_le_mul_of_nonneg_left (herr j) hn0.le
      have hκt : (n : ℝ) * t ≤ lam := by
        have : (1 : ℝ) * ((n : ℝ) * t) ≤ κ * ((n : ℝ) * t) :=
          mul_le_mul_of_nonneg_right hκ.le (mul_nonneg hn0.le ht.le)
        simpa [one_mul, mul_assoc, lam] using this
      exact le_trans hnt hκt
    constructor
    · intro _; exact hj
    · intro _
      exact (orthogonalMap_eq_zero_iff (n : ℝ) lam (beta0 j + ω j) hn0 hlam0).mpr
        hthr
  · have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
    have hβmin : betaMin beta0 (supportOf beta0) hS ≤ |beta0 j| :=
      inf'_le _ hjS
    have hZabs : |beta0 j + ω j - beta0 j| ≤ t := by simpa using herr j
    have hlow : |beta0 j| - t ≤ |beta0 j + ω j| :=
      abs_add_error_ge (beta0 j) t (beta0 j + ω j) hZabs
    have hgap : κ * t < |beta0 j| - t := by
      have : (κ + 1) * t < |beta0 j| := lt_of_lt_of_le hmargin hβmin
      linarith
    have hZlow : κ * t < |beta0 j + ω j| := lt_of_lt_of_le hgap hlow
    have hthr : lam < (n : ℝ) * |beta0 j + ω j| := by
      have := mul_lt_mul_of_pos_left hZlow hn0
      simpa [lam, mul_comm, mul_left_comm, mul_assoc] using this
    constructor
    · intro h0
      have : (n : ℝ) * |beta0 j + ω j| ≤ lam :=
        (orthogonalMap_eq_zero_iff (n : ℝ) lam (beta0 j + ω j) hn0 hlam0).mp h0
      exact (not_le_of_gt hthr this).elim
    · intro hbeta0
      exact (hj hbeta0).elim

/-- Admissible margins on the same event. -/
theorem admissible_of_pilotError_betaMin
    (n p : ℕ) (δ κ : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (beta0 : Fin p → ℝ) (ω : Fin p → ℝ)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ)
    (hS : (supportOf beta0).Nonempty)
    (hmargin :
      (κ + 1) * universalNoiseScale n p δ < betaMin beta0 (supportOf beta0) hS) :
    (fun _ : Fin p => κ * (n : ℝ) * universalNoiseScale n p δ) ∈
      AdmissibleWeightRegion (n : ℝ)
        (fun _ => κ * (n : ℝ) * universalNoiseScale n p δ)
        (fun j => beta0 j + ω j) := by
  apply lamStar_mem_admissible
  intro j
  set t := universalNoiseScale n p δ
  set lam := κ * (n : ℝ) * t
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  dsimp [selectionMargin]
  by_cases hj : beta0 j = 0
  · have hZ : |beta0 j + ω j| = |ω j| := by simp [hj]
    have hnt : (n : ℝ) * |beta0 j + ω j| ≤ (n : ℝ) * t := by
      rw [hZ]; exact mul_le_mul_of_nonneg_left (herr j) hn0.le
    have hstrict : (n : ℝ) * t < lam := by
      have : (1 : ℝ) * ((n : ℝ) * t) < κ * ((n : ℝ) * t) :=
        mul_lt_mul_of_pos_right hκ (mul_pos hn0 ht)
      simpa [one_mul, mul_assoc, lam] using this
    have hlt : (n : ℝ) * |beta0 j + ω j| < lam := lt_of_le_of_lt hnt hstrict
    have habs :
        |(n : ℝ) * |beta0 j + ω j| - lam| = lam - (n : ℝ) * |beta0 j + ω j| := by
      rw [abs_sub_comm, abs_of_pos (sub_pos.mpr hlt)]
    simpa [habs] using sub_pos.mpr hlt
  · have hjS : j ∈ supportOf beta0 := (mem_supportOf_iff beta0 j).mpr hj
    have hβmin : betaMin beta0 (supportOf beta0) hS ≤ |beta0 j| :=
      inf'_le _ hjS
    have hZabs : |beta0 j + ω j - beta0 j| ≤ t := by simpa using herr j
    have hlow : |beta0 j| - t ≤ |beta0 j + ω j| :=
      abs_add_error_ge (beta0 j) t (beta0 j + ω j) hZabs
    have hgap : κ * t < |beta0 j| - t := by
      have : (κ + 1) * t < |beta0 j| := lt_of_lt_of_le hmargin hβmin
      linarith
    have hZlow : κ * t < |beta0 j + ω j| := lt_of_lt_of_le hgap hlow
    have hlt : lam < (n : ℝ) * |beta0 j + ω j| := by
      have := mul_lt_mul_of_pos_left hZlow hn0
      simpa [lam, mul_comm, mul_left_comm, mul_assoc] using this
    have habs :
        |(n : ℝ) * |beta0 j + ω j| - lam| =
          (n : ℝ) * |beta0 j + ω j| - lam :=
      abs_of_pos (sub_pos.mpr hlt)
    simpa [habs] using sub_pos.mpr hlt

/-- Nonempty-support experiment with perfect constant weights. -/
noncomputable def betaMinExperiment (n p : ℕ → ℕ) (δ κ : ℝ)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hn : ∀ k, 0 < n k) (hδ : -1 < δ) (hκ : 0 ≤ κ)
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
  lamHat := fun k _ => lamUniv n p δ κ k

/-- Inhabitation under eventual beta-min margin `(κ+1)t`. -/
theorem emWeightConcentrationGoalInProb_betaMin_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hmargin : ∀ᶠ k in atTop,
      (κ + 1) * universalNoiseScale (n k) (p k) δ <
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) :
    EmWeightConcentrationGoalInProb
      (betaMinExperiment n p δ κ beta0 hn (by linarith) (by linarith)) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hκ0 : (0 : ℝ) ≤ κ := by linarith
  set exp := betaMinExperiment n p δ κ beta0 hn hδ' hκ0
  refine ⟨fun k => Nat.cast_pos.mpr (hn k),
    fun k j => lamUniv_nonneg n p δ κ k hκ0 j,
    fun k _ j => lamUniv_nonneg n p δ κ k hκ0 j, ?_⟩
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
    refine ⟨?_, ?_⟩
    · change
        (fun _ : Fin (p k) => κ * (n k : ℝ) * universalNoiseScale (n k) (p k) δ) ∈
          AdmissibleWeightRegion (n k : ℝ)
            (fun _ => κ * (n k : ℝ) * universalNoiseScale (n k) (p k) δ)
            (fun j => beta0 k j + ω j)
      exact admissible_of_pilotError_betaMin (n k) (p k) δ κ (hn k) hδ' hκ
        (beta0 k) ω herr (hS k) hm
    · exact referenceRecovers_noise_of_pilotError_betaMin (n k) (p k) δ κ
        (hn k) hδ' hκ (beta0 k) ω herr (hS k) hm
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
  simpa [exp, betaMinExperiment] using hTend

end OracleLasso.EmWeightBetaMinGaussian
