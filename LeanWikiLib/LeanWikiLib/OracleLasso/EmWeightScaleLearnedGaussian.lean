/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.EmWeightTwoPointGaussian
import LeanWikiLib.OracleLasso.DataDrivenLearning
import LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
import Mathlib.Tactic

/-!
# EmWeight with data-learned scale and fixed shape

Avoids the large-H `mkCertificate` path. Keep a fixed two-point shape
`(L,H,q)` and learn only the soft-threshold scale from the inactive pilot
floor:

`λ*_j = κ n t · φ(|βⱼ|) / φ(0)`,
`λ̂ⱼ(ω) = κ n · floor(ω) · φ(|βⱼ+ωⱼ|) / φ(0)`,

where `floor = inactivePilotFloor = max(t, pilotMax)`. On the event
`pilotMax ≤ t` one has `floor = t`, so the weights collapse to the
shape-normalized two-point EmWeight already inhabited. Combined with
`P(pilotMax ≤ t) → 1`, this yields data-learned EmWeight without exploding
certificate odds.
-/

namespace OracleLasso.EmWeightScaleLearnedGaussian

open OracleLasso.EmWeightTwoPointGaussian
open OracleLasso.EmWeightBetaMinGaussian
open OracleLasso.EmWeightNullGaussian
open OracleLasso.OracleTransfer
open OracleLasso.OracleTransferMeasure
open OracleLasso.EndogenousBetaMin
open OracleLasso.DataDrivenScales
open OracleLasso.DataDrivenLearning
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open LeanWikiLib.Optimization.WeightedLassoStability
open LeanWikiLib.Probability.GaussianMax
open MeasureTheory Filter Topology Real Finset

/-- Scale-learned shape-normalized weights. -/
noncomputable def lamScaleLearned {p : ℕ} (n : ℕ) (κ scale L H q : ℝ)
    (mag : Fin p → ℝ) : Fin p → ℝ :=
  fun j =>
    κ * (n : ℝ) * scale * twoPointWeight L H q (mag j) /
      twoPointWeight L H q 0

theorem lamScaleLearned_eq_lamTwoPoint {p : ℕ}
    (n : ℕ) (κ t L H q : ℝ) (mag : Fin p → ℝ) :
    lamScaleLearned (p := p) n κ t L H q mag =
      lamTwoPoint n κ t L H q mag :=
  rfl

theorem lamScaleLearned_eq_twoPoint_of_floor_eq
    {p : ℕ} [NeZero p] (n : ℕ) (δ κ L H q : ℝ) (pilot : Fin p → ℝ)
    (mag : Fin p → ℝ)
    (hle : pilotMaxAbs pilot ≤ universalNoiseScale n p δ) :
    lamScaleLearned n κ (inactivePilotFloor n δ pilot) L H q mag =
      lamTwoPoint n κ (universalNoiseScale n p δ) L H q mag := by
  have hfloor := inactivePilotFloor_eq_universal_of_pilotMax_le n δ pilot hle
  funext j
  simp [lamScaleLearned, lamTwoPoint, hfloor]

/-- Scale-learned EmWeight experiment. -/
noncomputable def scaleLearnedExperiment (n p : ℕ → ℕ) (δ κ L H q : ℝ)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hn : ∀ k, 0 < n k) (hδ : -1 < δ) (hκ : 0 ≤ κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    [∀ k, NeZero (p k)] :
    IndexedSoftThresholdExperimentGrows (fun k => Fin (p k) → ℝ) where
  p := p
  μ := fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k)
  isProb := fun k =>
    iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
  sampleSize := fun k => (n k : ℝ)
  beta0 := beta0
  Z := fun k ω j => beta0 k j + ω j
  lamStar := fun k =>
    lamTwoPoint (n k) κ (universalNoiseScale (n k) (p k) δ) L H q
      (fun j => |beta0 k j|)
  lamHat := fun k ω =>
    lamScaleLearned (n k) κ (inactivePilotFloor (n k) δ ω) L H q
      (fun j => |beta0 k j + ω j|)

/-- On the pilot-max event the scale-learned experiment matches the fixed-scale
two-point experiment pathwise. -/
theorem scaleLearned_eq_twoPoint_on_pilotMax
    (n p : ℕ → ℕ) (δ κ L H q : ℝ)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hn : ∀ k, 0 < n k) (hδ : -1 < δ) (hκ : 0 ≤ κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    [∀ k, NeZero (p k)]
    (k : ℕ) (ω : Fin (p k) → ℝ)
    (hle : pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ) :
    (scaleLearnedExperiment n p δ κ L H q beta0 hn hδ hκ hL hLH hq).lamHat k ω =
      (twoPointExperiment n p δ κ L H q beta0 hn hδ hκ hL hLH hq).lamHat k ω := by
  ext j
  dsimp [scaleLearnedExperiment, twoPointExperiment]
  have := lamScaleLearned_eq_twoPoint_of_floor_eq (n k) δ κ L H q ω
    (fun i => |beta0 k i + ω i|) hle
  simpa using congrArg (fun f => f j) this

/-- Inhabitation: data-learned inactive scale + fixed shape. -/
theorem emWeightConcentrationGoalInProb_scaleLearned_iid
    (n p : ℕ → ℕ) (δ κ L H q : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hLip : 0 < twoPointLip L H)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (hS : ∀ k, (supportOf (beta0 k)).Nonempty)
    (hfit : ∀ᶠ k in atTop,
      noiseScaleFitsLip κ L H (twoPointWeight L H q 0)
        (universalNoiseScale (n k) (p k) δ))
    (hmargin : ∀ᶠ k in atTop,
      twoPointBetaMinThreshold κ L H (twoPointWeight L H q 0)
          (universalNoiseScale (n k) (p k) δ) <
        betaMin (beta0 k) (supportOf (beta0 k)) (hS k)) :
    EmWeightConcentrationGoalInProb
      (scaleLearnedExperiment n p δ κ L H q beta0 hn (by linarith) (by linarith)
        hL hLH hq) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hκ0 : (0 : ℝ) ≤ κ := by linarith
  set exp :=
    scaleLearnedExperiment n p δ κ L H q beta0 hn hδ' hκ0 hL hLH hq
  set exp0 :=
    twoPointExperiment n p δ κ L H q beta0 hn hδ' hκ0 hL hLH hq
  -- Reuse the two-point inhabitation; on the pilot-max event the experiments
  -- agree, and that event has probability → 1.
  have htwo :=
    emWeightConcentrationGoalInProb_twoPoint_iid n p δ κ L H q hδ hκ hL hLH hq
      hLip hn hp2 hp_top beta0 hS hfit hmargin
  refine ⟨fun k => Nat.cast_pos.mpr (hn k), ?_, ?_, ?_⟩
  · intro k j
    exact lamTwoPoint_nonneg (n k) κ (universalNoiseScale (n k) (p k) δ) L H q
      (fun i => |beta0 k i|) hκ0 (universalNoiseScale_nonneg _ _ _) hL hLH hq j
  · intro k ω j
    have hfloor : 0 ≤ inactivePilotFloor (n k) δ ω :=
      le_of_lt (inactivePilotFloor_pos (n k) δ ω (hn k) hδ')
    exact div_nonneg
      (mul_nonneg (mul_nonneg (mul_nonneg hκ0 (Nat.cast_nonneg _)) hfloor)
        (le_trans hL.le
          (twoPointWeight_ge_min L H q (|beta0 k j + ω j|) hL hLH.le hq)))
      (twoPointWeight_pos_at_zero L H q hL hLH hq).le
  · have hErr :=
      tendsto_prob_forall_abs_le_universal_iid n p δ hδ hn hp2 hp_top
    have hsub :
        ∀ᶠ k in atTop,
          {ω : Fin (p k) → ℝ |
              ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ} ⊆
            admissibleEventRand (exp.sampleSize k) (exp.lamStar k)
                (exp.Z k) (exp.lamHat k) ∩
              referenceRecoversTrueSupport (exp.sampleSize k)
                (exp.lamStar k) (exp.beta0 k) (exp.Z k) := by
      filter_upwards [hfit, hmargin] with k hf hm ω herr
      have hpilot : pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ := by
        refine (pilotMaxAbs_le_iff _ _).mpr fun j => herr j
      have hlam :
          exp.lamHat k ω = exp0.lamHat k ω :=
        scaleLearned_eq_twoPoint_on_pilotMax n p δ κ L H q beta0 hn hδ' hκ0
          hL hLH hq k ω hpilot
      have hadm :=
        admissible_of_pilotError_twoPoint (n k) (p k) δ κ L H q
          (hn k) hδ' hκ hL hLH hq hLip (beta0 k) ω herr (hS k) hf hm
      have href :=
        referenceRecovers_of_pilotError_twoPoint (n k) (p k) δ κ L H q
          (hn k) hδ' hκ hL hLH hq hLip (beta0 k) ω herr (hS k) hm
      refine ⟨?_, ?_⟩
      · show exp.lamHat k ω ∈
            AdmissibleWeightRegion (exp.sampleSize k) (exp.lamStar k) (exp.Z k ω)
        rw [hlam]
        dsimp [exp, exp0, scaleLearnedExperiment, twoPointExperiment]
        exact hadm
      · dsimp [exp, exp0, scaleLearnedExperiment, twoPointExperiment]
        exact href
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
    simpa [exp, scaleLearnedExperiment] using hTend

end OracleLasso.EmWeightScaleLearnedGaussian
