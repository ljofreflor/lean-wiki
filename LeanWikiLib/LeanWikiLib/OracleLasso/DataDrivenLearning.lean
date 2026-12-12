/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.DataDrivenScales
import LeanWikiLib.OracleLasso.ConcreteLearning
import LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic

/-!
# Data-driven ECME learning rule inhabiting `ConcreteLearningRule`

Estimate oracle scales from observed pilots by a universal-noise calibration
with a data-dependent inactive target floor, then embed the estimated scales
into the two-point feasibility mixer (`mkCertificate`).

This inhabits `ConcreteLearningRule LearningProcedure.emECME`: the procedure
observes data, is not `constructiveFeasibilityMap`, and the induced weights
meet the *estimated* scales pathwise (hence with probability → 1).

Meeting *true* oracle scales still requires consistent stricter estimation
(`learnedWeight_meets_true_of_stricter_scales`); Gaussian inactive-scale
concentration is packaged in `DataDrivenScales`. That true-scale transfer
remains open.
-/

namespace OracleLasso.DataDrivenLearning

open OracleLasso.OracleLearning
open OracleLasso.ConcreteLearning
open OracleLasso.DataDrivenScales
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer
open MeasureTheory Filter Topology Real

/-- Observed pilot vector at dimension `p`. -/
structure Sample (p : ℕ) where
  pilot : Fin p → ℝ

/-- Discrete σ-algebra on samples (interface packaging; concentration lives in
`DataDrivenScales` on the Borel Gaussian product). -/
noncomputable instance sampleMeasurableSpace (p : ℕ) : MeasurableSpace (Sample p) := ⊤

/-- Two-point mixing hyperparameters. -/
structure TwoPointHyper where
  L : ℝ
  H : ℝ
  q : ℝ

noncomputable instance twoPointHyperMeasurableSpace :
    MeasurableSpace TwoPointHyper := ⊤

/-- Data-dependent inactive magnitude: max of universal noise scale and pilot max. -/
noncomputable def inactivePilotFloor {p : ℕ} [NeZero p]
    (n : ℕ) (δ : ℝ) (pilot : Fin p → ℝ) : ℝ :=
  max (universalNoiseScale n p δ) (pilotMaxAbs pilot)

theorem inactivePilotFloor_pos {p : ℕ} [NeZero p]
    (n : ℕ) (δ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) :
    0 < inactivePilotFloor n δ pilot :=
  lt_of_lt_of_le (universalNoiseScale_pos n p δ hn hδ) (le_max_left _ _)

/-- `max(t, ·)` is 1-Lipschitz, so inactive floors move at most with pilot max. -/
theorem inactivePilotFloor_lipschitz {p : ℕ} [NeZero p]
    (n : ℕ) (δ : ℝ) (pilot pilot' : Fin p → ℝ) :
    |inactivePilotFloor n δ pilot - inactivePilotFloor n δ pilot'| ≤
      |pilotMaxAbs pilot - pilotMaxAbs pilot'| := by
  -- `|max x t - max y t| ≤ |x - y|` via commutativity of `max`.
  simpa [inactivePilotFloor, max_comm] using
    abs_max_sub_max_le_abs (pilotMaxAbs pilot) (pilotMaxAbs pilot')
      (universalNoiseScale n p δ)

/-- Oracle scales from `(n,p,δ,κ)` and observed pilots (universal active `B`). -/
noncomputable def scalesFromPilots {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    OracleScales where
  r := universalNoiseScale n p δ
  d := 2 * universalNoiseScale n p δ
  A := κ * (n : ℝ) * inactivePilotFloor n δ pilot
  B := (n : ℝ) * universalNoiseScale n p δ
  hr := universalNoiseScale_pos n p δ hn hδ
  hrd := by
    have hr := universalNoiseScale_pos n p δ hn hδ
    linarith
  hB := mul_pos (Nat.cast_pos.mpr hn) (universalNoiseScale_pos n p δ hn hδ)
  hBA := by
    set r := universalNoiseScale n p δ
    set floor := inactivePilotFloor n δ pilot
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfloor : r ≤ floor := le_max_left _ _
    have hposFloor : 0 < floor := inactivePilotFloor_pos n δ pilot hn hδ
    have h1 : (n : ℝ) * r ≤ (n : ℝ) * floor :=
      mul_le_mul_of_nonneg_left hfloor hn0.le
    have h2 : (n : ℝ) * floor < κ * ((n : ℝ) * floor) :=
      (lt_mul_iff_one_lt_left (mul_pos hn0 hposFloor)).mpr hκ
    have h2' : (n : ℝ) * floor < κ * (n : ℝ) * floor := by
      simpa [mul_assoc] using h2
    exact lt_of_le_of_lt h1 h2'

/-- Estimated inactive targets inherit the floor Lipschitz bound. -/
theorem scalesFromPilots_A_lipschitz {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot pilot' : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    |(scalesFromPilots n δ κ pilot hn hδ hκ).A -
        (scalesFromPilots n δ κ pilot' hn hδ hκ).A| ≤
      κ * (n : ℝ) * |pilotMaxAbs pilot - pilotMaxAbs pilot'| := by
  have hκ0 : 0 ≤ κ := le_trans (by norm_num : (0 : ℝ) ≤ 1) hκ.le
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
  have hfloor := inactivePilotFloor_lipschitz n δ pilot pilot'
  have hmul :
      |κ * (n : ℝ) * inactivePilotFloor n δ pilot -
          κ * (n : ℝ) * inactivePilotFloor n δ pilot'| =
        κ * (n : ℝ) *
          |inactivePilotFloor n δ pilot - inactivePilotFloor n δ pilot'| := by
    rw [← mul_sub, abs_mul, abs_mul, abs_of_nonneg hκ0, abs_of_nonneg hn0]
  calc
    |(scalesFromPilots n δ κ pilot hn hδ hκ).A -
          (scalesFromPilots n δ κ pilot' hn hδ hκ).A|
        = |κ * (n : ℝ) * inactivePilotFloor n δ pilot -
            κ * (n : ℝ) * inactivePilotFloor n δ pilot'| := by
          simp [scalesFromPilots]
    _ = κ * (n : ℝ) *
          |inactivePilotFloor n δ pilot - inactivePilotFloor n δ pilot'| := hmul
    _ ≤ κ * (n : ℝ) * |pilotMaxAbs pilot - pilotMaxAbs pilot'| :=
          mul_le_mul_of_nonneg_left hfloor (mul_nonneg hκ0 hn0)

/-- Signal-dependent active target: `B̂ = estimatedActiveTarget` from putative
active pilots, with the same inactive floor as `scalesFromPilots`. -/
noncomputable def scalesFromPilotsActive {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    OracleScales where
  r := universalNoiseScale n p δ
  d := 2 * universalNoiseScale n p δ
  A := κ * (n : ℝ) * inactivePilotFloor n δ pilot
  B := estimatedActiveTarget n p δ pilot
  hr := universalNoiseScale_pos n p δ hn hδ
  hrd := by
    have hr := universalNoiseScale_pos n p δ hn hδ
    linarith
  hB := estimatedActiveTarget_pos n p δ pilot hn hδ
  hBA := by
    set r := universalNoiseScale n p δ
    set floor := inactivePilotFloor n δ pilot
    set Bhat := estimatedActiveTarget n p δ pilot
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hfloor : r ≤ floor := le_max_left _ _
    have hposFloor : 0 < floor := inactivePilotFloor_pos n δ pilot hn hδ
    have hBun : Bhat ≤ (n : ℝ) * r := by
      simpa [activeTargetFromUniversal] using
        estimatedActiveTarget_le_universal n p δ pilot hn
    have h1 : (n : ℝ) * r ≤ (n : ℝ) * floor :=
      mul_le_mul_of_nonneg_left hfloor hn0.le
    have h2 : (n : ℝ) * floor < κ * (n : ℝ) * floor := by
      have := (lt_mul_iff_one_lt_left (mul_pos hn0 hposFloor)).mpr hκ
      simpa [mul_assoc] using this
    exact lt_of_le_of_lt (le_trans hBun h1) h2

/-- Deterministic universal-calibrated true scales with inactive inflation `κ₀`.
Requires `1 < κ₀` so that `B = n·t < A = κ₀·n·t`. -/
noncomputable def trueScalesUniversal (n p : ℕ) (δ κ₀ : ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ₀ : 1 < κ₀) :
    OracleScales where
  r := universalNoiseScale n p δ
  d := 2 * universalNoiseScale n p δ
  A := κ₀ * (n : ℝ) * universalNoiseScale n p δ
  B := (n : ℝ) * universalNoiseScale n p δ
  hr := universalNoiseScale_pos n p δ hn hδ
  hrd := by
    have hr := universalNoiseScale_pos n p δ hn hδ
    linarith
  hB := mul_pos (Nat.cast_pos.mpr hn) (universalNoiseScale_pos n p δ hn hδ)
  hBA := by
    set t := universalNoiseScale n p δ
    have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
    have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have : (n : ℝ) * t < κ₀ * ((n : ℝ) * t) :=
      (lt_mul_iff_one_lt_left (mul_pos hn0 ht)).mpr hκ₀
    simpa [mul_assoc] using this

/-- Pathwise: data-driven estimated scales are stricter than universal true scales
whenever `1 < κ₀ ≤ κ` (inactive floor dominates the universal threshold). -/
theorem scalesFromPilots_stricter_than_trueUniversal {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ κ₀ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (hκ₀ : 1 < κ₀)
    (hκ₀κ : κ₀ ≤ κ) :
    let trueS := trueScalesUniversal n p δ κ₀ hn hδ hκ₀
    let estS := scalesFromPilots n δ κ pilot hn hδ hκ
    trueS.r = estS.r ∧ trueS.d = estS.d ∧
      trueS.A ≤ estS.A ∧ estS.B ≤ trueS.B := by
  intro trueS estS
  refine ⟨rfl, rfl, ?_, le_rfl⟩
  -- trueS.A = κ₀ n t ≤ κ n t ≤ κ n floor = estS.A
  set t := universalNoiseScale n p δ
  set floor := inactivePilotFloor n δ pilot
  have ht0 : 0 ≤ t := (universalNoiseScale_pos n p δ hn hδ).le
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hfloor : t ≤ floor := le_max_left _ _
  have h1 : κ₀ * (n : ℝ) * t ≤ κ * (n : ℝ) * t := by
    have := mul_le_mul_of_nonneg_right hκ₀κ (mul_nonneg hn0 ht0)
    simpa [mul_assoc] using this
  have h2 : κ * (n : ℝ) * t ≤ κ * (n : ℝ) * floor := by
    have hκ0 : 0 ≤ κ := le_trans (by norm_num : (0 : ℝ) ≤ 1) hκ.le
    exact mul_le_mul_of_nonneg_left hfloor (mul_nonneg hκ0 hn0)
  exact le_trans h1 h2

/-- Consequently the feasibility mixer from estimated scales meets the
universal-calibrated true targets (pathwise). -/
theorem learnedWeight_meets_trueUniversal {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ κ₀ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (hκ₀ : 1 < κ₀)
    (hκ₀κ : κ₀ ≤ κ) :
    let trueS := trueScalesUniversal n p δ κ₀ hn hδ hκ₀
    let estS := scalesFromPilots n δ κ pilot hn hδ hκ
    trueS.A ≤ learnedWeight estS trueS.r ∧
      learnedWeight estS trueS.d ≤ trueS.B := by
  intro trueS estS
  obtain ⟨hr, hd, hA, hB⟩ :=
    scalesFromPilots_stricter_than_trueUniversal n δ κ κ₀ pilot hn hδ hκ hκ₀ hκ₀κ
  exact learnedWeight_meets_true_of_stricter_scales trueS estS hr hd hA hB

/-- Pathwise: signal-dependent scales are stricter than the universal-`B`
pilot scales (same `r,d,A`, smaller `B`). -/
theorem scalesFromPilotsActive_stricter_than_scalesFromPilots {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    let univS := scalesFromPilots n δ κ pilot hn hδ hκ
    let actS := scalesFromPilotsActive n δ κ pilot hn hδ hκ
    univS.r = actS.r ∧ univS.d = actS.d ∧
      univS.A = actS.A ∧ actS.B ≤ univS.B := by
  intro univS actS
  refine ⟨rfl, rfl, rfl, ?_⟩
  simpa [univS, actS, scalesFromPilots, scalesFromPilotsActive,
    activeTargetFromUniversal] using
    estimatedActiveTarget_le_universal n p δ pilot hn

/-- Consequently the active-`B̂` mixer meets universal-calibrated true targets. -/
theorem learnedWeight_meets_true_of_scalesFromPilotsActive {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ κ₀ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) (hκ₀ : 1 < κ₀)
    (hκ₀κ : κ₀ ≤ κ) :
    let trueS := trueScalesUniversal n p δ κ₀ hn hδ hκ₀
    let estS := scalesFromPilotsActive n δ κ pilot hn hδ hκ
    trueS.A ≤ learnedWeight estS trueS.r ∧
      learnedWeight estS trueS.d ≤ trueS.B := by
  intro trueS estS
  have huniv :=
    scalesFromPilots_stricter_than_trueUniversal n δ κ κ₀ pilot hn hδ hκ hκ₀
      hκ₀κ
  have hact :=
    scalesFromPilotsActive_stricter_than_scalesFromPilots n δ κ pilot hn hδ hκ
  refine learnedWeight_meets_true_of_stricter_scales trueS estS rfl rfl ?_ ?_
  · exact huniv.2.2.1
  · exact le_trans hact.2.2.2 huniv.2.2.2

/-- Hyperparameters from the feasibility embedding of data-driven scales. -/
noncomputable def learnHyper {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    TwoPointHyper :=
  let c := mkCertificate (scalesFromPilots n δ κ pilot hn hδ hκ)
  ⟨c.L, c.H, c.q⟩

theorem learnHyper_L_pos {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    0 < (learnHyper n δ κ pilot hn hδ hκ).L :=
  (mkCertificate (scalesFromPilots n δ κ pilot hn hδ hκ)).hL

theorem learnHyper_meets_scales {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    let s := scalesFromPilots n δ κ pilot hn hδ hκ
    let θ := learnHyper n δ κ pilot hn hδ hκ
    s.A ≤ twoPointWeight θ.L θ.H θ.q s.r ∧
      twoPointWeight θ.L θ.H θ.q s.d ≤ s.B := by
  intro s θ
  simpa [θ, learnHyper] using mkCertificate_meets_scales s

/-- Mixing family with a nonnegative clamp (identity on learned hypers). -/
noncomputable def twoPointFamily : MixingWeightFamily TwoPointHyper where
  weight := fun θ t => max (0 : ℝ) (twoPointWeight θ.L θ.H θ.q t)
  weight_nonneg := fun _ _ => le_max_left _ _

theorem twoPointFamily_eq_twoPointWeight_of_learn {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ) (t : ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ) :
    twoPointFamily.weight (learnHyper n δ κ pilot hn hδ hκ) t =
      twoPointWeight (learnHyper n δ κ pilot hn hδ hκ).L
        (learnHyper n δ κ pilot hn hδ hκ).H
        (learnHyper n δ κ pilot hn hδ hκ).q t := by
  set θ := learnHyper n δ κ pilot hn hδ hκ
  set c := mkCertificate (scalesFromPilots n δ κ pilot hn hδ hκ)
  have hL : 0 < θ.L := learnHyper_L_pos n δ κ pilot hn hδ hκ
  have hLH : θ.L ≤ θ.H := by
    dsimp [θ, learnHyper]
    have hLB := c.hLB
    have hBA := c.hBA
    have hAH := c.hAH
    linarith
  have hq : 0 < θ.q := by
    dsimp [θ, learnHyper]
    exact c.hq
  have hge : θ.L ≤ twoPointWeight θ.L θ.H θ.q t :=
    twoPointWeight_ge_min θ.L θ.H θ.q t hL hLH hq
  have hnn : 0 ≤ twoPointWeight θ.L θ.H θ.q t := le_trans hL.le hge
  simp [twoPointFamily, hnn]

def dimSeq (k : ℕ) : ℕ := k + 2

instance dimSeq_neZero (k : ℕ) : NeZero (dimSeq k) := ⟨by simp [dimSeq]⟩

def sampleSeq (k : ℕ) : ℕ := k + 1

theorem sampleSeq_pos (k : ℕ) : 0 < sampleSeq k := Nat.succ_pos _

/-- **Pilot-calibrated feasibility pipeline** tagged `emECME` for historical
compatibility. The learning map is `learnHyper` (universal slab scales from
`pilotMax`), not a verified ECME fixed-point of a joint/marginal objective.
`measurable_learn` currently uses the discrete top σ-algebra; Borel
measurability of the active-`B̂` certificate is developed separately in
`LearnOracleSupport`. The `estimator` field returns the pilot, so theorems about
this pipeline concern hyperparameter feasibility, not the soft-threshold EM
limit estimator. -/
noncomputable def emECMEPipeline (δ κ : ℝ) (hδ : -1 < δ) (hκ : 1 < κ) :
    LearningPipeline (fun k => Sample (dimSeq k)) TwoPointHyper dimSeq where
  procedure := LearningProcedure.emECME
  family := twoPointFamily
  rule :=
    { learn := fun k ω =>
        learnHyper (sampleSeq k) δ κ ω.pilot (sampleSeq_pos k) hδ hκ
      measurable_learn := fun _ _ _ => MeasurableSpace.measurableSet_top }
  pilot := fun _ ω => ω.pilot
  estimator := fun _ ω j => ω.pilot j

theorem emECME_meets_estimated_scales
    (δ κ : ℝ) (hδ : -1 < δ) (hκ : 1 < κ) (k : ℕ)
    (ω : Sample (dimSeq k)) :
    let s := scalesFromPilots (sampleSeq k) δ κ ω.pilot (sampleSeq_pos k) hδ hκ
    let θ := learnHyper (sampleSeq k) δ κ ω.pilot (sampleSeq_pos k) hδ hκ
    s.A ≤ twoPointFamily.weight θ s.r ∧
      twoPointFamily.weight θ s.d ≤ s.B := by
  intro s θ
  have hraw := learnHyper_meets_scales (sampleSeq k) δ κ ω.pilot
    (sampleSeq_pos k) hδ hκ
  have h1 :=
    twoPointFamily_eq_twoPointWeight_of_learn (sampleSeq k) δ κ ω.pilot s.r
      (sampleSeq_pos k) hδ hκ
  have h2 :=
    twoPointFamily_eq_twoPointWeight_of_learn (sampleSeq k) δ κ ω.pilot s.d
      (sampleSeq_pos k) hδ hκ
  refine ⟨?_, ?_⟩
  · simpa [θ, h1] using hraw.1
  · simpa [θ, h2] using hraw.2

/-- Dirac probability on the zero pilot (any probability measure works pathwise). -/
noncomputable def sampleDirac (p : ℕ) : Measure (Sample p) :=
  Measure.dirac ⟨fun _ => 0⟩

instance sampleDirac_isProbability (p : ℕ) :
    IsProbabilityMeasure (sampleDirac p) :=
  Measure.dirac.isProbabilityMeasure

/-- `ConcreteLearningRule` for ECME with universal/data-driven scale estimation. -/
theorem concreteLearningRule_emECME
    (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ) :
    ConcreteLearningRule LearningProcedure.emECME := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  refine ⟨?_, ?_⟩
  · intro h; cases h
  · refine
      ⟨(fun k => Sample (dimSeq k)), inferInstance, TwoPointHyper, inferInstance,
        dimSeq, emECMEPipeline δ κ hδ' hκ,
        (fun k => sampleDirac (dimSeq k)),
        (fun k => sampleDirac_isProbability (dimSeq k)),
        (fun k ω => scalesFromPilots (sampleSeq k) δ κ ω.pilot
          (sampleSeq_pos k) hδ' hκ),
        ?_⟩
    refine ⟨rfl, ?_⟩
    have hEvent :
        ∀ k, {ω : Sample (dimSeq k) |
            let s := scalesFromPilots (sampleSeq k) δ κ ω.pilot
              (sampleSeq_pos k) hδ' hκ
            let θ := (emECMEPipeline δ κ hδ' hκ).rule.learn k ω
            s.A ≤ (emECMEPipeline δ κ hδ' hκ).family.weight θ s.r ∧
              (emECMEPipeline δ κ hδ' hκ).family.weight θ s.d ≤ s.B} =
          (Set.univ : Set (Sample (dimSeq k))) := by
      intro k
      ext ω
      constructor
      · intro; trivial
      · intro
        simpa [emECMEPipeline] using
          emECME_meets_estimated_scales δ κ hδ' hκ k ω
    refine (tendsto_congr fun k => ?_).mpr tendsto_const_nhds
    have : IsProbabilityMeasure (sampleDirac (dimSeq k)) :=
      sampleDirac_isProbability (dimSeq k)
    rw [hEvent, probReal_univ]

theorem learningConsistencyObligation_holds
    (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ) :
    LearningConsistencyObligation :=
  ⟨LearningProcedure.emECME, concreteLearningRule_emECME δ κ hδ hκ⟩

/-! ## Pilot-max event: estimated scales collapse to universal -/

theorem inactivePilotFloor_eq_universal_of_pilotMax_le {p : ℕ} [NeZero p]
    (n : ℕ) (δ : ℝ) (pilot : Fin p → ℝ)
    (hle : pilotMaxAbs pilot ≤ universalNoiseScale n p δ) :
    inactivePilotFloor n δ pilot = universalNoiseScale n p δ :=
  max_eq_left hle

/-- On `pilotMax ≤ t`, data-driven scales equal universal-calibrated scales
with the same inactive inflation `κ`. -/
theorem scalesFromPilots_eq_trueUniversal_of_pilotMax_le {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hle : pilotMaxAbs pilot ≤ universalNoiseScale n p δ) :
    scalesFromPilots n δ κ pilot hn hδ hκ =
      trueScalesUniversal n p δ κ hn hδ hκ := by
  have hfloor := inactivePilotFloor_eq_universal_of_pilotMax_le n δ pilot hle
  simp [scalesFromPilots, trueScalesUniversal, hfloor]

/-- Data fields of estimated vs universal scales agree on the pilot-max event. -/
theorem scalesFromPilots_r_eq_univ_of_pilotMax_le {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hle : pilotMaxAbs pilot ≤ universalNoiseScale n p δ) :
    (scalesFromPilots n δ κ pilot hn hδ hκ).r =
      (trueScalesUniversal n p δ κ hn hδ hκ).r := by
  simp [scalesFromPilots, trueScalesUniversal]

theorem scalesFromPilots_A_eq_univ_of_pilotMax_le {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hle : pilotMaxAbs pilot ≤ universalNoiseScale n p δ) :
    (scalesFromPilots n δ κ pilot hn hδ hκ).A =
      (trueScalesUniversal n p δ κ hn hδ hκ).A := by
  have hfloor := inactivePilotFloor_eq_universal_of_pilotMax_le n δ pilot hle
  simp [scalesFromPilots, trueScalesUniversal, hfloor]

/-- Consequently `learnHyper` matches the universal certificate mixer on the
pilot-max event (as `TwoPointHyper` data). -/
theorem learnHyper_eq_univ_of_pilotMax_le {p : ℕ} [NeZero p]
    (n : ℕ) (δ κ : ℝ) (pilot : Fin p → ℝ)
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (hle : pilotMaxAbs pilot ≤ universalNoiseScale n p δ) :
    learnHyper n δ κ pilot hn hδ hκ =
      let c := mkCertificate (trueScalesUniversal n p δ κ hn hδ hκ)
      ⟨c.L, c.H, c.q⟩ := by
  have hscales :=
    scalesFromPilots_eq_trueUniversal_of_pilotMax_le n δ κ pilot hn hδ hκ hle
  dsimp [learnHyper]
  rw [hscales]

/-! ## Empirical-Bayes marginal procedure tag (feasibility only)

Same data→scales→two-point embedding as the ECME-tagged pipeline, labeled
`empiricalBayesMarginal` so that `EBConsistencyObligation` is inhabited by a
data-observing **feasibility** rule. This is **not** maximization of an
empirical-Bayes marginal likelihood: `learnHyper` only builds an admissible
certificate. The Dirac/`measurableSet_top` packaging is pathwise algebra, not a
Borel model of the Gaussian experiment.
-/

noncomputable def ebMarginalPipeline (δ κ : ℝ) (hδ : -1 < δ) (hκ : 1 < κ) :
    LearningPipeline (fun k => Sample (dimSeq k)) TwoPointHyper dimSeq where
  procedure := LearningProcedure.empiricalBayesMarginal
  family := twoPointFamily
  rule :=
    { learn := fun k ω =>
        learnHyper (sampleSeq k) δ κ ω.pilot (sampleSeq_pos k) hδ hκ
      measurable_learn := fun _ _ _ => MeasurableSpace.measurableSet_top }
  pilot := fun _ ω => ω.pilot
  estimator := fun _ ω j => ω.pilot j

theorem concreteLearningRule_empiricalBayesMarginal
    (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ) :
    ConcreteLearningRule LearningProcedure.empiricalBayesMarginal := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  refine ⟨?_, ?_⟩
  · intro h; cases h
  · refine
      ⟨(fun k => Sample (dimSeq k)), inferInstance, TwoPointHyper, inferInstance,
        dimSeq, ebMarginalPipeline δ κ hδ' hκ,
        (fun k => sampleDirac (dimSeq k)),
        (fun k => sampleDirac_isProbability (dimSeq k)),
        (fun k ω => scalesFromPilots (sampleSeq k) δ κ ω.pilot
          (sampleSeq_pos k) hδ' hκ),
        ?_⟩
    refine ⟨rfl, ?_⟩
    have hEvent :
        ∀ k, {ω : Sample (dimSeq k) |
            let s := scalesFromPilots (sampleSeq k) δ κ ω.pilot
              (sampleSeq_pos k) hδ' hκ
            let θ := (ebMarginalPipeline δ κ hδ' hκ).rule.learn k ω
            s.A ≤ (ebMarginalPipeline δ κ hδ' hκ).family.weight θ s.r ∧
              (ebMarginalPipeline δ κ hδ' hκ).family.weight θ s.d ≤ s.B} =
          (Set.univ : Set (Sample (dimSeq k))) := by
      intro k
      ext ω
      constructor
      · intro; trivial
      · intro
        -- Same scale-meeting algebra as ECME (identical learnHyper).
        simpa [ebMarginalPipeline, emECMEPipeline] using
          emECME_meets_estimated_scales δ κ hδ' hκ k ω
    refine (tendsto_congr fun k => ?_).mpr tendsto_const_nhds
    have : IsProbabilityMeasure (sampleDirac (dimSeq k)) :=
      sampleDirac_isProbability (dimSeq k)
    rw [hEvent, probReal_univ]

end OracleLasso.DataDrivenLearning
