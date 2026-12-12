/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.OracleTransferMeasure
import LeanWikiLib.OracleLasso.DataDrivenScales
import LeanWikiLib.OracleLasso.DataDrivenLearning
import LeanWikiLib.Probability.GaussianMax
import Mathlib.Tactic

/-!
# EmWeight in-probability inhabitation: null iid Gaussian pilots

On the product space `Ωₖ = Fin pₖ → ℝ` with `Z = id` and null signal
`β⁰ ≡ 0`, take a constant reference weight
`λ*_j = κ · n · tₖ` at the universal noise threshold `tₖ`. Setting
`λ̂ = λ*` (perfect weight knowledge) yields:

* on `{pilotMax ≤ tₖ}` with `κ > 1`, every selection margin is positive, so
  `λ*` is admissible;
* the same event implies reference soft-thresholds vanish, recovering the
  empty true support.

Combined with LeanWiki universal-threshold concentration, this inhabits
`EmWeightConcentrationGoalInProb` for a concrete growing-dimension experiment.
-/

namespace OracleLasso.EmWeightNullGaussian

open OracleLasso.OracleTransfer
open OracleLasso.OracleTransferMeasure
open OracleLasso.DataDrivenScales
open OracleLasso.DataDrivenLearning
open LeanWikiLib.Optimization.WeightedLassoStability
open LeanWikiLib.Probability.GaussianMax
open MeasureTheory Filter Topology Real

/-- Universal threshold (alias of `universalNoiseScale`). -/
noncomputable def thresh (n p : ℕ → ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  universalNoiseScale (n k) (p k) δ

/-- Constant inactive weight `κ · n · t`. -/
noncomputable def lamUniv (n p : ℕ → ℕ) (δ κ : ℝ) (k : ℕ) : Fin (p k) → ℝ :=
  fun _ => κ * (n k : ℝ) * thresh n p δ k

theorem lamUniv_nonneg (n p : ℕ → ℕ) (δ κ : ℝ) (k : ℕ)
    (hκ : 0 ≤ κ) :
    ∀ j, 0 ≤ lamUniv n p δ κ k j := by
  intro j
  exact mul_nonneg (mul_nonneg hκ (Nat.cast_nonneg _))
    (universalNoiseScale_nonneg (n k) (p k) δ)

/-- Null signal. -/
def beta0Null {p : ℕ} : Fin p → ℝ := fun _ => 0

/-- On `pilotMax ≤ t` with `κ > 1` and `t > 0`, every selection margin of
`λ* = κ n t` is strictly positive. -/
theorem selectionMargin_pos_of_pilotMax_le
    (n p : ℕ) (δ κ : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (ω : Fin p → ℝ)
    (hle : pilotMaxAbs ω ≤ universalNoiseScale n p δ) :
    ∀ j, 0 < selectionMargin (n : ℝ)
      (κ * (n : ℝ) * universalNoiseScale n p δ) (ω j) := by
  intro j
  set t := universalNoiseScale n p δ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have habs : |ω j| ≤ t := (pilotMaxAbs_le_iff ω t).mp hle j
  have hnt : (n : ℝ) * |ω j| ≤ (n : ℝ) * t :=
    mul_le_mul_of_nonneg_left habs hn0.le
  have hstrict : (n : ℝ) * t < κ * (n : ℝ) * t := by
    have : (1 : ℝ) * ((n : ℝ) * t) < κ * ((n : ℝ) * t) :=
      mul_lt_mul_of_pos_right hκ (mul_pos hn0 ht)
    simpa [one_mul, mul_assoc] using this
  have hlt : (n : ℝ) * |ω j| < κ * (n : ℝ) * t := lt_of_le_of_lt hnt hstrict
  dsimp [selectionMargin]
  have hlam : 0 < κ * (n : ℝ) * t - (n : ℝ) * |ω j| := by linarith
  have habseq :
      |(n : ℝ) * |ω j| - κ * (n : ℝ) * t| =
        κ * (n : ℝ) * t - (n : ℝ) * |ω j| := by
    rw [abs_sub_comm, abs_of_pos hlam]
  simpa [habseq] using hlam

/-- Pilot-max event ⇒ reference recovers the null support. -/
theorem reference_recovers_null_of_pilotMax_le
    (n p : ℕ) (δ κ : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 ≤ κ)
    (ω : Fin p → ℝ)
    (hle : pilotMaxAbs ω ≤ universalNoiseScale n p δ) :
    ω ∈ referenceRecoversTrueSupport (n : ℝ)
      (fun _ : Fin p => κ * (n : ℝ) * universalNoiseScale n p δ)
      (beta0Null : Fin p → ℝ) (fun ω' j => ω' j) := by
  intro j
  set t := universalNoiseScale n p δ
  have ht0 : 0 ≤ t := universalNoiseScale_nonneg n p δ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hlam0 : 0 ≤ κ * (n : ℝ) * t :=
    mul_nonneg (mul_nonneg (le_trans (by norm_num : (0 : ℝ) ≤ 1) hκ) hn0.le) ht0
  have habs : |ω j| ≤ t := (pilotMaxAbs_le_iff ω t).mp hle j
  have hnt : (n : ℝ) * |ω j| ≤ (n : ℝ) * t :=
    mul_le_mul_of_nonneg_left habs hn0.le
  have hκt : (n : ℝ) * t ≤ κ * (n : ℝ) * t := by
    have : (1 : ℝ) * ((n : ℝ) * t) ≤ κ * ((n : ℝ) * t) :=
      mul_le_mul_of_nonneg_right hκ (mul_nonneg hn0.le ht0)
    simpa [one_mul, mul_assoc] using this
  have hthr : (n : ℝ) * |ω j| ≤ κ * (n : ℝ) * t := le_trans hnt hκt
  constructor
  · intro _; rfl
  · intro _
    exact (orthogonalMap_eq_zero_iff (n : ℝ)
      (κ * (n : ℝ) * t) (ω j) hn0 hlam0).mpr hthr

/-- Pilot-max event ⇒ constant `λ*` is admissible (needs `κ > 1`). -/
theorem admissible_of_pilotMax_le
    (n p : ℕ) (δ κ : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (ω : Fin p → ℝ)
    (hle : pilotMaxAbs ω ≤ universalNoiseScale n p δ) :
    (fun _ : Fin p => κ * (n : ℝ) * universalNoiseScale n p δ) ∈
      AdmissibleWeightRegion (n : ℝ)
        (fun _ : Fin p => κ * (n : ℝ) * universalNoiseScale n p δ)
        (fun j => ω j) :=
  lamStar_mem_admissible (n : ℝ)
    (fun _ : Fin p => κ * (n : ℝ) * universalNoiseScale n p δ)
    (fun j => ω j)
    (selectionMargin_pos_of_pilotMax_le n p δ κ hn hδ hκ ω hle)

/-- Null iid Gaussian experiment with perfect constant weights. -/
noncomputable def nullExperiment (n p : ℕ → ℕ) (δ κ : ℝ)
    (hn : ∀ k, 0 < n k) (hδ : -1 < δ) (hκ : 0 ≤ κ)
    [∀ k, NeZero (p k)] :
    IndexedSoftThresholdExperimentGrows (fun k => Fin (p k) → ℝ) where
  p := p
  μ := fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k)
  isProb := fun k =>
    iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
  sampleSize := fun k => (n k : ℝ)
  beta0 := fun _ => beta0Null
  Z := fun _ ω j => ω j
  lamStar := fun k => lamUniv n p δ κ k
  lamHat := fun k _ => lamUniv n p δ κ k

/-- Inhabitation of the high-probability EmWeight goal under null iid Gaussians. -/
theorem emWeightConcentrationGoalInProb_null_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop) :
    EmWeightConcentrationGoalInProb
      (nullExperiment n p δ κ hn (by linarith : (-1 : ℝ) < δ)
        (by linarith : (0 : ℝ) ≤ κ)) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hκ0 : (0 : ℝ) ≤ κ := by linarith
  set exp := nullExperiment n p δ κ hn hδ' hκ0
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k; exact Nat.cast_pos.mpr (hn k)
  · intro k j; exact lamUniv_nonneg n p δ κ k hκ0 j
  · intro k _ j; exact lamUniv_nonneg n p δ κ k hκ0 j
  · have hmax :=
      tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hmax tendsto_const_nhds ?_ ?_
    · intro k
      haveI : IsProbabilityMeasure (exp.μ k) := exp.isProb k
      exact measureReal_mono fun ω hω => by
        have hadm :=
          admissible_of_pilotMax_le (n k) (p k) δ κ (hn k) hδ' hκ ω hω
        have href :=
          reference_recovers_null_of_pilotMax_le (n k) (p k) δ κ
            (hn k) hδ' (by linarith) ω hω
        refine ⟨?_, ?_⟩
        · change (fun _ : Fin (p k) => κ * (n k : ℝ) * thresh n p δ k) ∈
            AdmissibleWeightRegion (n k : ℝ)
              (fun _ => κ * (n k : ℝ) * thresh n p δ k) (fun j => ω j)
          simpa [exp, nullExperiment, thresh, lamUniv] using hadm
        · change ω ∈ referenceRecoversTrueSupport (n k : ℝ)
            (fun _ : Fin (p k) => κ * (n k : ℝ) * thresh n p δ k)
            beta0Null (fun ω' j => ω' j)
          simpa [exp, nullExperiment, thresh, beta0Null] using href
    · intro k
      haveI : IsProbabilityMeasure (exp.μ k) := exp.isProb k
      exact measureReal_le_one

/-- Corollary: true (null) support recovery in probability. -/
theorem tendsto_prob_trueSupport_null_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        (trueSupportEventRand (n k : ℝ) (beta0Null : Fin (p k) → ℝ)
          (fun ω j => ω j)
          (fun _ => lamUniv n p δ κ k)))
      atTop (nhds 1) := by
  have h :=
    emWeightConcentrationGoalInProb_null_iid n p δ κ hδ hκ hn hp2 hp_top
  exact tendsto_prob_trueSupport_of_emWeightConcentrationInProb
    (nullExperiment n p δ κ hn (by linarith) (by linarith)) h

end OracleLasso.EmWeightNullGaussian
