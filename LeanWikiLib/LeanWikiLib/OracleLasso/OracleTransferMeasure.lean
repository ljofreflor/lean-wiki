/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.OracleTransfer
import LeanWikiLib.OracleLasso.OracleLearning
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-!
# Probabilistic uniform oracle transfer (orthogonal soft-threshold support)

**Scope.** These results concern the separable orthogonal soft-threshold map
`orthogonalMap`. They establish:

* deterministic region membership ⇒ soft-threshold support equality with a
  reference weight;
* high-probability region membership ⇒ high-probability soft-threshold support
  equality with that reference.

They do **not** by themselves prove:

* multivariate / nonorthogonal selection consistency;
* asymptotic normality of active coefficients;
* that an arbitrary pair of estimators sharing a support is an oracle estimator;
* that EM iteration index `k` coincides with the statistical sample-size index `n`.

The open concentration obligation is a predicate on a concrete indexed experiment
tied to the true support `Sₙ = {j : β⁰ₙⱼ ≠ 0}`, not an unconstrained existential
that admits unrelated trivial constructions.
-/

namespace OracleLasso.OracleTransferMeasure

open OracleLasso.OracleTransfer
open OracleLasso.OracleLearning
open LeanWikiLib.Optimization.WeightedLassoStability
open MeasureTheory Filter Topology

variable {Ω : Type*}

/-- Event: endogenous weights lie in the admissible margin ball (fixed pilot). -/
def admissibleEvent {p : ℕ} (n : ℝ) (lamStar Z : Fin p → ℝ)
    (lamHat : Ω → Fin p → ℝ) : Set Ω :=
  {ω | lamHat ω ∈ AdmissibleWeightRegion n lamStar Z}

/-- Event: soft-threshold supports agree with the reference (fixed pilot). -/
def supportEqEvent {p : ℕ} (n : ℝ) (lamStar Z : Fin p → ℝ)
    (lamHat : Ω → Fin p → ℝ) : Set Ω :=
  {ω | ∀ j, orthogonalMap n (lamHat ω j) (Z j) = 0 ↔
      orthogonalMap n (lamStar j) (Z j) = 0}

/-- Event: soft-threshold support of `lamHat` equals the true support of `beta0`. -/
def trueSupportEvent {p : ℕ} (n : ℝ) (beta0 Z : Fin p → ℝ)
    (lamHat : Ω → Fin p → ℝ) : Set Ω :=
  {ω | ∀ j, orthogonalMap n (lamHat ω j) (Z j) = 0 ↔ beta0 j = 0}

/-- Pathwise inclusion: region membership ⇒ support equality. -/
theorem subset_supportEq_of_admissible
    {p : ℕ} (n : ℝ) (lamStar Z : Fin p → ℝ) (lamHat : Ω → Fin p → ℝ)
    (hn : 0 < n)
    (hStar : ∀ j, 0 ≤ lamStar j)
    (hHat : ∀ ω j, 0 ≤ lamHat ω j) :
    admissibleEvent n lamStar Z lamHat ⊆
      supportEqEvent n lamStar Z lamHat := by
  intro ω hω
  exact support_eq_of_mem_admissible n lamStar (lamHat ω) Z hn hStar
    (fun j => hHat ω j) hω

/-- Measure monotonicity: region probability lower-bounds support-equality
probability. Uniform transfer **without** deterministic `λ̂ → λ*`. -/
theorem measure_supportEq_ge_admissible
    {p : ℕ} [MeasurableSpace Ω] (μ : Measure Ω) (n : ℝ) (lamStar Z : Fin p → ℝ)
    (lamHat : Ω → Fin p → ℝ)
    (hn : 0 < n)
    (hStar : ∀ j, 0 ≤ lamStar j)
    (hHat : ∀ ω j, 0 ≤ lamHat ω j) :
    μ (admissibleEvent n lamStar Z lamHat) ≤
      μ (supportEqEvent n lamStar Z lamHat) :=
  measure_mono (subset_supportEq_of_admissible n lamStar Z lamHat hn hStar hHat)

/-- If admissible-region probability tends to 1, so does support-equality
probability (fixed dimension `p`, statistical index `k` in the sequence). -/
theorem tendsto_prob_supportEq_of_tendsto_prob_admissible
    {p : ℕ} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ k, IsProbabilityMeasure (μ k)]
    (n : ℕ → ℝ) (lamStar : ℕ → Fin p → ℝ) (Z : ℕ → Fin p → ℝ)
    (lamHat : ℕ → Ω → Fin p → ℝ)
    (hn : ∀ k, 0 < n k)
    (hStar : ∀ k j, 0 ≤ lamStar k j)
    (hHat : ∀ k ω j, 0 ≤ lamHat k ω j)
    (hadm :
      Tendsto (fun k => (μ k).real
          (admissibleEvent (n k) (lamStar k) (Z k) (lamHat k)))
        atTop (𝓝 1)) :
    Tendsto (fun k => (μ k).real
        (supportEqEvent (n k) (lamStar k) (Z k) (lamHat k)))
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hadm tendsto_const_nhds ?_ ?_
  · intro k
    have hmono :=
      measure_supportEq_ge_admissible (μ k) (n k) (lamStar k) (Z k)
        (lamHat k) (hn k) (hStar k) (hHat k)
    exact ENNReal.toReal_mono (measure_ne_top _ _) hmono
  · intro k
    exact measureReal_le_one

/-! ## Indexed statistical formulation

Allow growing dimension `p : ℕ → ℕ`, random pilots `Z n ω`, and connection to
the true support `Sₙ`. The statistical sample-size index is `n`; do not confuse
it with EM iteration.
-/

/-- Random-pilot admissible event at sample size `n`. -/
def admissibleEventRand {p : ℕ} (n : ℝ) (lamStar : Fin p → ℝ)
    (Z : Ω → Fin p → ℝ) (lamHat : Ω → Fin p → ℝ) : Set Ω :=
  {ω | lamHat ω ∈ AdmissibleWeightRegion n lamStar (Z ω)}

/-- Soft-threshold support equals true support (random pilot). -/
def trueSupportEventRand {p : ℕ} (n : ℝ) (beta0 : Fin p → ℝ)
    (Z : Ω → Fin p → ℝ) (lamHat : Ω → Fin p → ℝ) : Set Ω :=
  {ω | ∀ j, orthogonalMap n (lamHat ω j) (Z ω j) = 0 ↔ beta0 j = 0}

/-- Uniform weight-error event (random index; growing `p`). -/
def uniformErrorEventRand {p : ℕ} (lamStar : Fin p → ℝ)
    (lamHat : Ω → Fin p → ℝ) (Δ : ℝ) : Set Ω :=
  {ω | ∀ j, |lamHat ω j - lamStar j| < Δ}

/-- Pathwise: uniform error below every (random-pilot) selection margin
⇒ admissible-region membership. -/
theorem subset_admissibleRand_of_uniformError
    {p : ℕ} (n : ℝ) (lamStar : Fin p → ℝ)
    (Z : Ω → Fin p → ℝ) (lamHat : Ω → Fin p → ℝ) (Δ : ℝ)
    (hmar : ∀ ω j, Δ ≤ selectionMargin n (lamStar j) (Z ω j)) :
    uniformErrorEventRand lamStar lamHat Δ ⊆
      admissibleEventRand n lamStar Z lamHat := by
  intro ω hω j
  exact lt_of_lt_of_le (hω j) (hmar ω j)

/-- Reference soft-threshold support equals true support (random pilot). -/
def referenceRecoversTrueSupport {p : ℕ} (n : ℝ) (lamStar beta0 : Fin p → ℝ)
    (Z : Ω → Fin p → ℝ) : Set Ω :=
  {ω | ∀ j, orthogonalMap n (lamStar j) (Z ω j) = 0 ↔ beta0 j = 0}

/-- Pathwise: admissible + reference recovers true support ⇒ estimator recovers
true support. -/
theorem subset_trueSupport_of_admissible_of_reference
    {p : ℕ} (n : ℝ) (lamStar beta0 : Fin p → ℝ)
    (Z : Ω → Fin p → ℝ) (lamHat : Ω → Fin p → ℝ)
    (hn : 0 < n)
    (hStar : ∀ j, 0 ≤ lamStar j)
    (hHat : ∀ ω j, 0 ≤ lamHat ω j) :
    admissibleEventRand n lamStar Z lamHat ∩
        referenceRecoversTrueSupport n lamStar beta0 Z ⊆
      trueSupportEventRand n beta0 Z lamHat := by
  intro ω hω j
  have hadm : lamHat ω ∈ AdmissibleWeightRegion n lamStar (Z ω) := hω.1
  have href := hω.2 j
  have hsup :=
    support_eq_of_mem_admissible n lamStar (lamHat ω) (Z ω) hn hStar
      (fun j => hHat ω j) hadm j
  exact hsup.trans href

/-- Growing-dimension experiment package (statistical index `n`). -/
structure IndexedSoftThresholdExperiment (Ω : Type*) [MeasurableSpace Ω] where
  p : ℕ → ℕ
  μ : ℕ → Measure Ω
  isProb : ∀ n, IsProbabilityMeasure (μ n)
  /-- Soft-threshold scaling (typically the sample size as a real). -/
  sampleSize : ℕ → ℝ
  beta0 : (n : ℕ) → Fin (p n) → ℝ
  Z : (n : ℕ) → Ω → Fin (p n) → ℝ
  lamStar : (n : ℕ) → Fin (p n) → ℝ
  lamHat : (n : ℕ) → Ω → Fin (p n) → ℝ

/-- Open concentration obligation for a **given** indexed experiment.
Inhabiting this requires proving high-probability admissible-region membership
for the experiment's own `lamHat`, with reference support tied to `Sₙ`
pathwise. It is not an unconstrained `∃ Z, lamHat, …` that can be filled by
unrelated deterministic constants. -/
def EmWeightConcentrationGoal
    {Ω : Type*} [MeasurableSpace Ω]
    (exp : IndexedSoftThresholdExperiment Ω) : Prop :=
  (∀ n, 0 < exp.sampleSize n) ∧
  (∀ n j, 0 ≤ exp.lamStar n j) ∧
  (∀ n ω j, 0 ≤ exp.lamHat n ω j) ∧
  (∀ n ω, ω ∈ referenceRecoversTrueSupport (exp.sampleSize n)
      (exp.lamStar n) (exp.beta0 n) (exp.Z n)) ∧
  Tendsto (fun n => (exp.μ n).real
      (admissibleEventRand (exp.sampleSize n) (exp.lamStar n)
        (exp.Z n) (exp.lamHat n)))
    atTop (𝓝 1)

/-- Reduce `EmWeightConcentrationGoal` to uniform weight-error concentration
under a pathwise selection-margin lower bound and pathwise reference recovery.
Inhabiting the error event for a concrete EM/EB experiment remains open. -/
theorem emWeightConcentrationGoal_of_uniformError
    {Ω : Type*} [MeasurableSpace Ω]
    (exp : IndexedSoftThresholdExperiment Ω) (Δ : ℕ → ℝ)
    (hn : ∀ n, 0 < exp.sampleSize n)
    (hStar : ∀ n j, 0 ≤ exp.lamStar n j)
    (hHat : ∀ n ω j, 0 ≤ exp.lamHat n ω j)
    (href : ∀ n ω, ω ∈ referenceRecoversTrueSupport (exp.sampleSize n)
        (exp.lamStar n) (exp.beta0 n) (exp.Z n))
    (hmar : ∀ n ω j,
      Δ n ≤ selectionMargin (exp.sampleSize n) (exp.lamStar n j) (exp.Z n ω j))
    (herr : Tendsto (fun n => (exp.μ n).real
        (uniformErrorEventRand (exp.lamStar n) (exp.lamHat n) (Δ n)))
      atTop (𝓝 1)) :
    EmWeightConcentrationGoal exp := by
  refine ⟨hn, hStar, hHat, href, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le herr tendsto_const_nhds ?_ ?_
  · intro n
    haveI : IsProbabilityMeasure (exp.μ n) := exp.isProb n
    exact ENNReal.toReal_mono (measure_ne_top (exp.μ n) _)
      (measure_mono (subset_admissibleRand_of_uniformError
        (exp.sampleSize n) (exp.lamStar n) (exp.Z n) (exp.lamHat n) (Δ n)
        (hmar n)))
  · intro n
    haveI : IsProbabilityMeasure (exp.μ n) := exp.isProb n
    exact measureReal_le_one

/-- From concentration + pathwise reference recovery: soft-threshold support
equals the true support with probability → 1. -/
theorem tendsto_prob_trueSupport_of_emWeightConcentration
    {Ω : Type*} [MeasurableSpace Ω]
    (exp : IndexedSoftThresholdExperiment Ω)
    (h : EmWeightConcentrationGoal exp) :
    Tendsto (fun n => (exp.μ n).real
        (trueSupportEventRand (exp.sampleSize n) (exp.beta0 n)
          (exp.Z n) (exp.lamHat n)))
      atTop (𝓝 1) := by
  obtain ⟨hn, hStar, hHat, href, hadm⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hadm tendsto_const_nhds ?_ ?_
  · intro n
    haveI : IsProbabilityMeasure (exp.μ n) := exp.isProb n
    have hsub :
        admissibleEventRand (exp.sampleSize n) (exp.lamStar n) (exp.Z n)
            (exp.lamHat n) ⊆
          trueSupportEventRand (exp.sampleSize n) (exp.beta0 n)
            (exp.Z n) (exp.lamHat n) := by
      intro ω hadmω
      exact (subset_trueSupport_of_admissible_of_reference
          (exp.sampleSize n) (exp.lamStar n) (exp.beta0 n) (exp.Z n)
          (exp.lamHat n) (hn n) (hStar n) (hHat n))
        ⟨hadmω, href n ω⟩
    exact ENNReal.toReal_mono (measure_ne_top (exp.μ n) _) (measure_mono hsub)
  · intro n
    haveI : IsProbabilityMeasure (exp.μ n) := exp.isProb n
    exact measureReal_le_one

/-! ## Indexed high-probability packaging (P0 correction)

The pathwise `referenceRecoversTrueSupport` conjunct in
`EmWeightConcentrationGoal` cannot hold for unbounded Gaussian pilots with
deterministic reference weights. The statistically intended obligation is
high-probability joint admissible membership and reference recovery on
growing-dimension sample spaces.
-/

/-- Growing-dimension soft-threshold experiment (statistical index `n`). -/
structure IndexedSoftThresholdExperimentGrows
    (Ω : ℕ → Type*) [∀ n, MeasurableSpace (Ω n)] where
  p : ℕ → ℕ
  μ : (n : ℕ) → Measure (Ω n)
  isProb : ∀ n, IsProbabilityMeasure (μ n)
  sampleSize : ℕ → ℝ
  beta0 : (n : ℕ) → Fin (p n) → ℝ
  Z : (n : ℕ) → Ω n → Fin (p n) → ℝ
  lamStar : (n : ℕ) → Fin (p n) → ℝ
  lamHat : (n : ℕ) → Ω n → Fin (p n) → ℝ

/-- High-probability EmWeight obligation: nonnegativity +
`P(admissible ∩ reference recovers Sₙ) → 1`. -/
def EmWeightConcentrationGoalInProb
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (exp : IndexedSoftThresholdExperimentGrows Ω) : Prop :=
  (∀ n, 0 < exp.sampleSize n) ∧
  (∀ n j, 0 ≤ exp.lamStar n j) ∧
  (∀ n ω j, 0 ≤ exp.lamHat n ω j) ∧
  Tendsto (fun n => (exp.μ n).real
      (admissibleEventRand (exp.sampleSize n) (exp.lamStar n)
          (exp.Z n) (exp.lamHat n) ∩
        referenceRecoversTrueSupport (exp.sampleSize n)
          (exp.lamStar n) (exp.beta0 n) (exp.Z n)))
    atTop (𝓝 1)

/-- Pathwise goal implies the in-probability goal on a constant sample space. -/
theorem emWeightConcentrationGoalInProb_of_pathwise
    {Ω₀ : Type*} [MeasurableSpace Ω₀]
    (exp : IndexedSoftThresholdExperiment Ω₀)
    (h : EmWeightConcentrationGoal exp) :
    EmWeightConcentrationGoalInProb
      { p := exp.p
        μ := exp.μ
        isProb := exp.isProb
        sampleSize := exp.sampleSize
        beta0 := exp.beta0
        Z := exp.Z
        lamStar := exp.lamStar
        lamHat := exp.lamHat } := by
  obtain ⟨hn, hStar, hHat, href, hadm⟩ := h
  refine ⟨hn, hStar, hHat, ?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hadm tendsto_const_nhds ?_ ?_
  · intro n
    have : IsProbabilityMeasure (exp.μ n) := exp.isProb n
    exact measureReal_mono fun ω hω => ⟨hω, href n ω⟩
  · intro n
    have : IsProbabilityMeasure (exp.μ n) := exp.isProb n
    exact measureReal_le_one

/-- In-probability EmWeight ⇒ true-support recovery in probability. -/
theorem tendsto_prob_trueSupport_of_emWeightConcentrationInProb
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (exp : IndexedSoftThresholdExperimentGrows Ω)
    (h : EmWeightConcentrationGoalInProb exp) :
    Tendsto (fun n => (exp.μ n).real
        (trueSupportEventRand (exp.sampleSize n) (exp.beta0 n)
          (exp.Z n) (exp.lamHat n)))
      atTop (𝓝 1) := by
  obtain ⟨hn, hStar, hHat, hjoint⟩ := h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hjoint tendsto_const_nhds ?_ ?_
  · intro n
    have : IsProbabilityMeasure (exp.μ n) := exp.isProb n
    exact ENNReal.toReal_mono (measure_ne_top (exp.μ n) _)
      (measure_mono
        (subset_trueSupport_of_admissible_of_reference
          (exp.sampleSize n) (exp.lamStar n) (exp.beta0 n)
          (exp.Z n) (exp.lamHat n) (hn n) (hStar n) (hHat n)))
  · intro n
    have : IsProbabilityMeasure (exp.μ n) := exp.isProb n
    exact measureReal_le_one

/-- Assemble the in-probability goal from separate high-probability admissible
and reference-recovery events (Bonferroni). -/
theorem emWeightConcentrationGoalInProb_of_tendsto_parts
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (exp : IndexedSoftThresholdExperimentGrows Ω)
    (hn : ∀ n, 0 < exp.sampleSize n)
    (hStar : ∀ n j, 0 ≤ exp.lamStar n j)
    (hHat : ∀ n ω j, 0 ≤ exp.lamHat n ω j)
    (hA_meas : ∀ n, MeasurableSet
      (admissibleEventRand (exp.sampleSize n) (exp.lamStar n)
        (exp.Z n) (exp.lamHat n)))
    (hR_meas : ∀ n, MeasurableSet
      (referenceRecoversTrueSupport (exp.sampleSize n)
        (exp.lamStar n) (exp.beta0 n) (exp.Z n)))
    (hA : Tendsto (fun n => (exp.μ n).real
        (admissibleEventRand (exp.sampleSize n) (exp.lamStar n)
          (exp.Z n) (exp.lamHat n))) atTop (𝓝 1))
    (hR : Tendsto (fun n => (exp.μ n).real
        (referenceRecoversTrueSupport (exp.sampleSize n)
          (exp.lamStar n) (exp.beta0 n) (exp.Z n))) atTop (𝓝 1)) :
    EmWeightConcentrationGoalInProb exp := by
  refine ⟨hn, hStar, hHat, ?_⟩
  -- Reuse Bonferroni from EndogenousBetaMin via the same argument inline.
  have hAc : Tendsto (fun n =>
      (exp.μ n).real
        (admissibleEventRand (exp.sampleSize n) (exp.lamStar n)
          (exp.Z n) (exp.lamHat n))ᶜ) atTop (nhds 0) := by
    have heq : ∀ n,
        (exp.μ n).real
            (admissibleEventRand (exp.sampleSize n) (exp.lamStar n)
              (exp.Z n) (exp.lamHat n))ᶜ =
          1 - (exp.μ n).real
            (admissibleEventRand (exp.sampleSize n) (exp.lamStar n)
              (exp.Z n) (exp.lamHat n)) := by
      intro n
      have : IsProbabilityMeasure (exp.μ n) := exp.isProb n
      have hsum := measureReal_compl (μ := exp.μ n) (hA_meas n)
      rw [probReal_univ] at hsum
      linarith
    exact (tendsto_congr heq).mpr (by simpa using hA.const_sub (1 : ℝ))
  have hRc : Tendsto (fun n =>
      (exp.μ n).real
        (referenceRecoversTrueSupport (exp.sampleSize n)
          (exp.lamStar n) (exp.beta0 n) (exp.Z n))ᶜ) atTop (nhds 0) := by
    have heq : ∀ n,
        (exp.μ n).real
            (referenceRecoversTrueSupport (exp.sampleSize n)
              (exp.lamStar n) (exp.beta0 n) (exp.Z n))ᶜ =
          1 - (exp.μ n).real
            (referenceRecoversTrueSupport (exp.sampleSize n)
              (exp.lamStar n) (exp.beta0 n) (exp.Z n)) := by
      intro n
      have : IsProbabilityMeasure (exp.μ n) := exp.isProb n
      have hsum := measureReal_compl (μ := exp.μ n) (hR_meas n)
      rw [probReal_univ] at hsum
      linarith
    exact (tendsto_congr heq).mpr (by simpa using hR.const_sub (1 : ℝ))
  have hsum_c : Tendsto (fun n =>
      (exp.μ n).real
          (admissibleEventRand (exp.sampleSize n) (exp.lamStar n)
            (exp.Z n) (exp.lamHat n))ᶜ +
        (exp.μ n).real
          (referenceRecoversTrueSupport (exp.sampleSize n)
            (exp.lamStar n) (exp.beta0 n) (exp.Z n))ᶜ)
      atTop (nhds 0) := by
    simpa using hAc.add hRc
  have hunion_c : Tendsto (fun n =>
      (exp.μ n).real
        ((admissibleEventRand (exp.sampleSize n) (exp.lamStar n)
            (exp.Z n) (exp.lamHat n))ᶜ ∪
          (referenceRecoversTrueSupport (exp.sampleSize n)
            (exp.lamStar n) (exp.beta0 n) (exp.Z n))ᶜ))
      atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum_c
      (fun _ => measureReal_nonneg) (fun n => measureReal_union_le _ _)
  have hinter_c : Tendsto (fun n =>
      (exp.μ n).real
        (admissibleEventRand (exp.sampleSize n) (exp.lamStar n)
            (exp.Z n) (exp.lamHat n) ∩
          referenceRecoversTrueSupport (exp.sampleSize n)
            (exp.lamStar n) (exp.beta0 n) (exp.Z n))ᶜ)
      atTop (nhds 0) := by
    refine (tendsto_congr fun n => ?_).mpr hunion_c
    simp
  have hinter : ∀ n,
      (exp.μ n).real
          (admissibleEventRand (exp.sampleSize n) (exp.lamStar n)
              (exp.Z n) (exp.lamHat n) ∩
            referenceRecoversTrueSupport (exp.sampleSize n)
              (exp.lamStar n) (exp.beta0 n) (exp.Z n)) =
        1 - (exp.μ n).real
          (admissibleEventRand (exp.sampleSize n) (exp.lamStar n)
              (exp.Z n) (exp.lamHat n) ∩
            referenceRecoversTrueSupport (exp.sampleSize n)
              (exp.lamStar n) (exp.beta0 n) (exp.Z n))ᶜ := by
    intro n
    have : IsProbabilityMeasure (exp.μ n) := exp.isProb n
    have hmeas : MeasurableSet
        (admissibleEventRand (exp.sampleSize n) (exp.lamStar n)
            (exp.Z n) (exp.lamHat n) ∩
          referenceRecoversTrueSupport (exp.sampleSize n)
            (exp.lamStar n) (exp.beta0 n) (exp.Z n)) :=
      (hA_meas n).inter (hR_meas n)
    have hsum := measureReal_compl (μ := exp.μ n) hmeas
    rw [probReal_univ] at hsum
    linarith
  exact (tendsto_congr hinter).mpr (by simpa using hinter_c.const_sub (1 : ℝ))

end OracleLasso.OracleTransferMeasure
