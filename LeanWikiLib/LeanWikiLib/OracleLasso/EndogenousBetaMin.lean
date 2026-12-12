/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Optimization.GreedyCardinality
import LeanWikiLib.Optimization.MonotoneThresholding
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-!
# Endogenous threshold vs statistical beta-min

Distinguish the true signal strength
`βmin,ₙ = min_{j∈Sₙ} |β⁰ⱼ|`
from the algorithmic deletion threshold `b̂ₙ,ₖ` produced by the greedy
sparsity budget at EM iteration `k`.
-/

namespace OracleLasso.EndogenousBetaMin

open LeanWikiLib.Optimization.GreedyCardinality
open LeanWikiLib.Optimization.MonotoneThresholding
open Real Finset MeasureTheory Filter Topology

/-- True beta-min on a nonempty active set `S`. -/
noncomputable def betaMin {p : ℕ} (beta0 : Fin p → ℝ)
    (S : Finset (Fin p)) (hS : S.Nonempty) : ℝ :=
  S.inf' hS fun j => |beta0 j|

/-- Endogenous magnitude threshold from a greedy feasible prefix. -/
noncomputable def endogenousThreshold (n G : ℝ) (u : List ℝ) : ℝ :=
  let sortedU := u.mergeSort (fun a b => |a| ≤ |b|)
  let costs := sortedU.map fun x => (n / 2) * x ^ 2
  let k := greedyCard G costs
  if k = 0 then 0 else |sortedU.getD (k - 1) 0|

theorem endogenous_order_agrees (n a b : ℝ) (hn : 0 ≤ n)
    (h : |a| ≤ |b|) :
    (n / 2) * a ^ 2 ≤ (n / 2) * b ^ 2 :=
  cost_mono_of_abs_mono n a b hn h

/-- Deterministic separation certificate (`b ≥ 0`). -/
def ExactSupportSeparation {p : ℕ} (u : Fin p → ℝ) (b : ℝ)
    (S : Finset (Fin p)) : Prop :=
  0 ≤ b ∧ (∀ j ∉ S, |u j| ≤ b) ∧ (∀ j ∈ S, b < |u j|)

/-- Separation ⇒ hard-threshold support equals `S`. -/
theorem hardThreshold_support_eq_of_separation
    {p : ℕ} (u : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (hsep : ExactSupportSeparation u b S) :
    ∀ j, hardThreshold b (u j) = 0 ↔ j ∉ S := by
  intro j
  obtain ⟨hb0, hinact, hact⟩ := hsep
  constructor
  · intro h0
    by_cases hS : j ∈ S
    · have hb : b < |u j| := hact j hS
      have hpos : 0 < |u j| := lt_of_le_of_lt hb0 hb
      have hu0 : u j ≠ 0 := abs_pos.mp hpos
      have hkeep : hardThreshold b (u j) = u j := by
        simp [hardThreshold, not_le.mpr hb]
      have : hardThreshold b (u j) ≠ 0 := by simpa [hkeep] using hu0
      exact (this h0).elim
    · exact hS
  · intro hj
    have hle : |u j| ≤ b := hinact j hj
    simp [hardThreshold, hle]

/-- Open statistical separation obligation: with positive probability tending
to 1, the endogenous threshold separates inactive and active M-step
coordinates relative to the true support `S`.

Inhabiting this requires uniform estimation error + beta-min + budget control;
it is not discharged by the deterministic certificate above. -/
def EndogenousSeparationGoal
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    (p : ℕ → ℕ) (u : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (bHat : (n : ℕ) → Ω → ℝ)
    (beta0 : (n : ℕ) → Fin (p n) → ℝ) : Prop :=
  (∀ n, IsProbabilityMeasure (μ n)) ∧
  Tendsto (fun n => (μ n).real
      {ω | ExactSupportSeparation (u n ω) (bHat n ω)
        {j : Fin (p n) | beta0 n j ≠ 0}})
    atTop (nhds (1 : ℝ))

/-- Assemble exact support separation from inactive upper and active lower controls. -/
theorem exactSupportSeparation_of_inactive_active
    {p : ℕ} (u : Fin p → ℝ) (b : ℝ)
    (S : Finset (Fin p)) (hb0 : 0 ≤ b)
    (hinact : ∀ j ∉ S, |u j| ≤ b)
    (hact : ∀ j ∈ S, b < |u j|) :
    ExactSupportSeparation u b S :=
  ⟨hb0, hinact, hact⟩

/-- Active margin from beta-min dominating the threshold plus uniform pilot error.
If `∀ j ∈ S, |uⱼ − β⁰ⱼ| ≤ ε` and `b + ε < βmin(S)`, then `b < |uⱼ|` on `S`. -/
theorem active_margin_of_betaMin_estimation
    {p : ℕ} (u beta0 : Fin p → ℝ) (b ε : ℝ)
    (S : Finset (Fin p)) (hS : S.Nonempty)
    (herr : ∀ j ∈ S, |u j - beta0 j| ≤ ε)
    (hmargin : b + ε < betaMin beta0 S hS) :
    ∀ j ∈ S, b < |u j| := by
  intro j hj
  have hβj : betaMin beta0 S hS ≤ |beta0 j| :=
    Finset.inf'_le (fun i => |beta0 i|) hj
  have htri : |beta0 j| ≤ |u j| + |u j - beta0 j| := by
    have : |beta0 j| = |(beta0 j - u j) + u j| := by ring_nf
    rw [this]
    calc
      |(beta0 j - u j) + u j| ≤ |beta0 j - u j| + |u j| := abs_add_le _ _
      _ = |u j - beta0 j| + |u j| := by rw [abs_sub_comm]
      _ = |u j| + |u j - beta0 j| := by ring
  have herrj : |u j - beta0 j| ≤ ε := herr j hj
  have : b < |u j| := by
    have : b + ε < |u j| + |u j - beta0 j| :=
      lt_of_lt_of_le (lt_of_lt_of_le hmargin hβj) htri
    linarith
  exact this

/-- Deterministic separation when inactive max ≤ `b`, beta-min clears `b+ε`,
and active pilots have uniform estimation error ≤ `ε`. -/
theorem exactSupportSeparation_of_betaMin_and_inactiveMax
    {p : ℕ} (u beta0 : Fin p → ℝ) (b ε : ℝ)
    (S : Finset (Fin p)) (hS : S.Nonempty) (hb0 : 0 ≤ b)
    (hinact : ∀ j ∉ S, |u j| ≤ b)
    (herr : ∀ j ∈ S, |u j - beta0 j| ≤ ε)
    (hmargin : b + ε < betaMin beta0 S hS) :
    ExactSupportSeparation u b S :=
  exactSupportSeparation_of_inactive_active u b S hb0 hinact
    (active_margin_of_betaMin_estimation u beta0 b ε S hS herr hmargin)

/-- Bonferroni intersection under measurable events:
`P(A)→1` and `P(B)→1` imply `P(A ∩ B)→1`. -/
theorem tendsto_prob_inter_of_tendsto_one_measurable
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (μ n)]
    (A B : ℕ → Set Ω)
    (hA_meas : ∀ n, MeasurableSet (A n))
    (hB_meas : ∀ n, MeasurableSet (B n))
    (hA : Tendsto (fun n => (μ n).real (A n)) atTop (nhds 1))
    (hB : Tendsto (fun n => (μ n).real (B n)) atTop (nhds 1)) :
    Tendsto (fun n => (μ n).real (A n ∩ B n)) atTop (nhds 1) := by
  have hAc : Tendsto (fun n => (μ n).real (A n)ᶜ) atTop (nhds 0) := by
    have heq : ∀ n, (μ n).real (A n)ᶜ = 1 - (μ n).real (A n) := by
      intro n
      have hsum := measureReal_compl (μ := μ n) (hA_meas n)
      rw [probReal_univ] at hsum
      linarith
    exact (tendsto_congr heq).mpr (by simpa using hA.const_sub (1 : ℝ))
  have hBc : Tendsto (fun n => (μ n).real (B n)ᶜ) atTop (nhds 0) := by
    have heq : ∀ n, (μ n).real (B n)ᶜ = 1 - (μ n).real (B n) := by
      intro n
      have hsum := measureReal_compl (μ := μ n) (hB_meas n)
      rw [probReal_univ] at hsum
      linarith
    exact (tendsto_congr heq).mpr (by simpa using hB.const_sub (1 : ℝ))
  have hsum_c : Tendsto (fun n =>
      (μ n).real (A n)ᶜ + (μ n).real (B n)ᶜ) atTop (nhds 0) := by
    simpa using hAc.add hBc
  have hunion_c : Tendsto (fun n =>
      (μ n).real ((A n)ᶜ ∪ (B n)ᶜ)) atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      hsum_c (fun _ => measureReal_nonneg)
      (fun n => measureReal_union_le _ _)
  have hinter_c : Tendsto (fun n => (μ n).real (A n ∩ B n)ᶜ) atTop (nhds 0) := by
    refine (tendsto_congr fun n => ?_).mpr hunion_c
    simp
  have hinter : ∀ n, (μ n).real (A n ∩ B n) =
      1 - (μ n).real (A n ∩ B n)ᶜ := by
    intro n
    have hmeas : MeasurableSet (A n ∩ B n) := (hA_meas n).inter (hB_meas n)
    have hsum := measureReal_compl (μ := μ n) hmeas
    rw [probReal_univ] at hsum
    linarith
  exact (tendsto_congr hinter).mpr (by simpa using hinter_c.const_sub (1 : ℝ))

/-- Statistical separation from inactive-control and active-margin events with
probabilities → 1. Packaging step toward `EndogenousSeparationGoal`.
The deterministic βmin→active-margin link is
`active_margin_of_betaMin_estimation`; inhabiting the probabilistic
estimation-error / inactive-max events remains open. -/
theorem endogenousSeparation_of_inactive_active_events
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (μ n)]
    (p : ℕ → ℕ) (u : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (bHat : (n : ℕ) → Ω → ℝ)
    (S : (n : ℕ) → Finset (Fin (p n)))
    (hA_meas : ∀ n, MeasurableSet
      {ω | 0 ≤ bHat n ω ∧ ∀ j ∉ S n, |u n ω j| ≤ bHat n ω})
    (hB_meas : ∀ n, MeasurableSet
      {ω | ∀ j ∈ S n, bHat n ω < |u n ω j|})
    (hA : Tendsto (fun n => (μ n).real
        {ω | 0 ≤ bHat n ω ∧ ∀ j ∉ S n, |u n ω j| ≤ bHat n ω})
      atTop (nhds 1))
    (hB : Tendsto (fun n => (μ n).real
        {ω | ∀ j ∈ S n, bHat n ω < |u n ω j|})
      atTop (nhds 1)) :
    Tendsto (fun n => (μ n).real
        {ω | ExactSupportSeparation (u n ω) (bHat n ω) (S n)})
      atTop (nhds 1) := by
  set A : ℕ → Set Ω := fun n =>
    {ω | 0 ≤ bHat n ω ∧ ∀ j ∉ S n, |u n ω j| ≤ bHat n ω}
  set B : ℕ → Set Ω := fun n =>
    {ω | ∀ j ∈ S n, bHat n ω < |u n ω j|}
  have hinter :=
    tendsto_prob_inter_of_tendsto_one_measurable μ A B hA_meas hB_meas hA hB
  have heq : ∀ n,
      {ω | ExactSupportSeparation (u n ω) (bHat n ω) (S n)} = A n ∩ B n := by
    intro n
    ext ω
    simp only [ExactSupportSeparation, A, B, Set.mem_inter_iff, Set.mem_ofPred_eq]
    constructor
    · intro h
      exact ⟨⟨h.1, h.2.1⟩, h.2.2⟩
    · intro h
      exact ⟨h.1.1, h.1.2, h.2⟩
  have heq' : ∀ n,
      (μ n).real {ω | ExactSupportSeparation (u n ω) (bHat n ω) (S n)} =
        (μ n).real (A n ∩ B n) := fun n => by rw [heq n]
  exact (tendsto_congr heq').mpr hinter

/-- If the endogenous threshold dominates a universal noise cutoff and the
inactive coordinates are below that cutoff, inactive control holds. -/
theorem inactive_control_of_threshold_dominates
    {p : ℕ} (u : Fin p → ℝ) (b thresh : ℝ) (S : Finset (Fin p))
    (hle : thresh ≤ b) (hT : ∀ j ∉ S, |u j| ≤ thresh) :
    ∀ j ∉ S, |u j| ≤ b :=
  fun j hj => le_trans (hT j hj) hle

/-- Under a pathwise beta-min margin `b̂(ω)+ε < βmin` and measurable estimation
events, uniform active pilot error with probability → 1 implies the active
margin event has probability → 1. -/
theorem tendsto_prob_active_margin_of_estimation
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (μ n)]
    (p : ℕ → ℕ) (u : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (bHat : (n : ℕ) → Ω → ℝ)
    (beta0 : (n : ℕ) → Fin (p n) → ℝ)
    (S : (n : ℕ) → Finset (Fin (p n)))
    (ε : ℕ → ℝ) (hS : ∀ n, (S n).Nonempty)
    (hmargin : ∀ n ω, bHat n ω + ε n < betaMin (beta0 n) (S n) (hS n))
    (hErr : Tendsto (fun n => (μ n).real
        {ω | ∀ j ∈ S n, |u n ω j - beta0 n j| ≤ ε n})
      atTop (nhds 1)) :
    Tendsto (fun n => (μ n).real
        {ω | ∀ j ∈ S n, bHat n ω < |u n ω j|})
      atTop (nhds 1) := by
  have hsub : ∀ n,
      {ω | ∀ j ∈ S n, |u n ω j - beta0 n j| ≤ ε n} ⊆
        {ω | ∀ j ∈ S n, bHat n ω < |u n ω j|} := by
    intro n ω herr
    exact active_margin_of_betaMin_estimation (u n ω) (beta0 n) (bHat n ω)
      (ε n) (S n) (hS n) herr (hmargin n ω)
  have hle : ∀ n,
      (μ n).real {ω | ∀ j ∈ S n, |u n ω j - beta0 n j| ≤ ε n} ≤
        (μ n).real {ω | ∀ j ∈ S n, bHat n ω < |u n ω j|} :=
    fun n => measureReal_mono (hsub n)
  -- Squeeze: 1 ← P(Err) ≤ P(Act) ≤ 1 ⇒ P(Act) → 1
  have hAct_le_one : ∀ n,
      (μ n).real {ω | ∀ j ∈ S n, bHat n ω < |u n ω j|} ≤ 1 := by
    intro n
    calc
      (μ n).real {ω | ∀ j ∈ S n, bHat n ω < |u n ω j|} ≤
          (μ n).real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      _ = 1 := by rw [probReal_univ]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hErr tendsto_const_nhds hle
    hAct_le_one

/-- Inactive-control concentration from a noise cutoff dominated by `b̂`:
`P(inactive |u| ≤ thresh)→1` and `P(0 ≤ thresh ≤ b̂)→1` imply inactive control
with probability → 1. -/
theorem tendsto_prob_inactive_control_of_noise_cutoff
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (μ n)]
    (p : ℕ → ℕ) (u : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (bHat : (n : ℕ) → Ω → ℝ) (thresh : (n : ℕ) → Ω → ℝ)
    (S : (n : ℕ) → Finset (Fin (p n)))
    (hT_meas : ∀ n, MeasurableSet
      {ω | ∀ j ∉ S n, |u n ω j| ≤ thresh n ω})
    (hb_meas : ∀ n, MeasurableSet
      {ω | 0 ≤ bHat n ω ∧ thresh n ω ≤ bHat n ω})
    (hT : Tendsto (fun n => (μ n).real
        {ω | ∀ j ∉ S n, |u n ω j| ≤ thresh n ω})
      atTop (nhds 1))
    (hb : Tendsto (fun n => (μ n).real
        {ω | 0 ≤ bHat n ω ∧ thresh n ω ≤ bHat n ω})
      atTop (nhds 1)) :
    Tendsto (fun n => (μ n).real
        {ω | 0 ≤ bHat n ω ∧ ∀ j ∉ S n, |u n ω j| ≤ bHat n ω})
      atTop (nhds 1) := by
  set A : ℕ → Set Ω := fun n =>
    {ω | ∀ j ∉ S n, |u n ω j| ≤ thresh n ω}
  set B : ℕ → Set Ω := fun n =>
    {ω | 0 ≤ bHat n ω ∧ thresh n ω ≤ bHat n ω}
  set C : ℕ → Set Ω := fun n =>
    {ω | 0 ≤ bHat n ω ∧ ∀ j ∉ S n, |u n ω j| ≤ bHat n ω}
  have hinter :=
    tendsto_prob_inter_of_tendsto_one_measurable μ A B hT_meas hb_meas hT hb
  have hsub : ∀ n, A n ∩ B n ⊆ C n := by
    intro n ω hω
    refine ⟨hω.2.1, ?_⟩
    exact inactive_control_of_threshold_dominates (u n ω) (bHat n ω)
      (thresh n ω) (S n) hω.2.2 hω.1
  have hle : ∀ n, (μ n).real (A n ∩ B n) ≤ (μ n).real (C n) :=
    fun n => measureReal_mono (hsub n)
  have hC_le_one : ∀ n, (μ n).real (C n) ≤ 1 := by
    intro n
    calc
      (μ n).real (C n) ≤ (μ n).real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      _ = 1 := by rw [probReal_univ]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hinter tendsto_const_nhds hle
    hC_le_one

/-- C9a-style deterministic certificate: on the uniform pilot-error event
`∀ j, |uⱼ − β⁰ⱼ| ≤ t` with `t ≥ 0`, if `βmin > 2t` then the hard threshold `t`
separates true support. -/
theorem exactSupportSeparation_of_uniform_pilot_error
    {p : ℕ} (u beta0 : Fin p → ℝ) (t : ℝ)
    (S : Finset (Fin p)) (hS : S.Nonempty)
    (ht0 : 0 ≤ t)
    (herr : ∀ j, |u j - beta0 j| ≤ t)
    (hsupp : ∀ j, j ∈ S ↔ beta0 j ≠ 0)
    (hmargin : 2 * t < betaMin beta0 S hS) :
    ExactSupportSeparation u t S := by
  refine exactSupportSeparation_of_inactive_active u t S ht0 ?_ ?_
  · -- inactive: β⁰ⱼ = 0 ⇒ |uⱼ| ≤ t
    intro j hj
    have hβ0 : beta0 j = 0 := by
      have : ¬ (beta0 j ≠ 0) := mt (hsupp j).mpr hj
      simpa using this
    have : |u j| = |u j - beta0 j| := by simp [hβ0]
    exact this ▸ herr j
  · -- active: |uⱼ| ≥ βmin − t > t
    intro j hj
    have hβj : betaMin beta0 S hS ≤ |beta0 j| :=
      Finset.inf'_le (fun i => |beta0 i|) hj
    have htri : |beta0 j| ≤ |u j| + |u j - beta0 j| := by
      have : |beta0 j| = |(beta0 j - u j) + u j| := by ring_nf
      rw [this]
      calc
        |(beta0 j - u j) + u j| ≤ |beta0 j - u j| + |u j| := abs_add_le _ _
        _ = |u j - beta0 j| + |u j| := by rw [abs_sub_comm]
        _ = |u j| + |u j - beta0 j| := by ring
    have : 2 * t < |u j| + |u j - beta0 j| :=
      lt_of_lt_of_le (lt_of_lt_of_le hmargin hβj) htri
    have herrj : |u j - beta0 j| ≤ t := herr j
    linarith

/-- Under uniform pilot-error concentration at a deterministic threshold sequence
and an eventual beta-min margin `2 tₙ < βmin`, exact support separation holds
with probability → 1. This is the C9a statistical packaging once the
estimation-error event is inhabited (e.g. via EV on centered Gaussians). -/
theorem tendsto_prob_exactSeparation_of_pilot_error
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    [∀ n, IsProbabilityMeasure (μ n)]
    (p : ℕ → ℕ) (u : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (beta0 : (n : ℕ) → Fin (p n) → ℝ)
    (S : (n : ℕ) → Finset (Fin (p n)))
    (thresh : ℕ → ℝ) (hS : ∀ n, (S n).Nonempty)
    (hthresh0 : ∀ n, 0 ≤ thresh n)
    (hsupp : ∀ n j, j ∈ S n ↔ beta0 n j ≠ 0)
    (hErr : Tendsto (fun n => (μ n).real
        {ω | ∀ j, |u n ω j - beta0 n j| ≤ thresh n})
      atTop (nhds 1))
    (hmargin : ∀ᶠ n in atTop, 2 * thresh n < betaMin (beta0 n) (S n) (hS n)) :
    Tendsto (fun n => (μ n).real
        {ω | ExactSupportSeparation (u n ω) (thresh n) (S n)})
      atTop (nhds 1) := by
  have hsub :
      ∀ᶠ n in atTop,
        {ω | ∀ j, |u n ω j - beta0 n j| ≤ thresh n} ⊆
          {ω | ExactSupportSeparation (u n ω) (thresh n) (S n)} := by
    filter_upwards [hmargin] with n hm ω herr
    exact exactSupportSeparation_of_uniform_pilot_error
      (u n ω) (beta0 n) (thresh n) (S n) (hS n) (hthresh0 n) herr
      (hsupp n) hm
  -- Eventually P(Err) ≤ P(Sep) ≤ 1, with P(Err) → 1.
  have hle :
      ∀ᶠ n in atTop,
        (μ n).real {ω | ∀ j, |u n ω j - beta0 n j| ≤ thresh n} ≤
          (μ n).real {ω | ExactSupportSeparation (u n ω) (thresh n) (S n)} := by
    filter_upwards [hsub] with n hs
    exact measureReal_mono hs
  have hSep_le_one : ∀ n,
      (μ n).real {ω | ExactSupportSeparation (u n ω) (thresh n) (S n)} ≤ 1 := by
    intro n
    calc
      (μ n).real _ ≤ (μ n).real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      _ = 1 := by rw [probReal_univ]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hErr tendsto_const_nhds hle
    (Eventually.of_forall hSep_le_one)

/-- Specialize: deterministic universal threshold as `b̂`, under pilot-error
concentration and eventual `βmin > 2 tₙ`. -/
theorem endogenousSeparationGoal_of_pilot_error_threshold
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    (p : ℕ → ℕ) (u : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (beta0 : (n : ℕ) → Fin (p n) → ℝ)
    (thresh : ℕ → ℝ)
    (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (S : (n : ℕ) → Finset (Fin (p n)))
    (hS : ∀ n, (S n).Nonempty)
    (hS_eq : ∀ n, S n = ({j : Fin (p n) | beta0 n j ≠ 0} : Finset (Fin (p n))))
    (hthresh0 : ∀ n, 0 ≤ thresh n)
    (hsupp : ∀ n j, j ∈ S n ↔ beta0 n j ≠ 0)
    (hErr : Tendsto (fun n => (μ n).real
        {ω | ∀ j, |u n ω j - beta0 n j| ≤ thresh n})
      atTop (nhds 1))
    (hmargin : ∀ᶠ n in atTop, 2 * thresh n < betaMin (beta0 n) (S n) (hS n)) :
    EndogenousSeparationGoal μ p u (fun n _ => thresh n) beta0 := by
  refine ⟨hprob, ?_⟩
  haveI : ∀ n, IsProbabilityMeasure (μ n) := hprob
  have h :=
    tendsto_prob_exactSeparation_of_pilot_error μ p u beta0 S thresh hS
      hthresh0 hsupp hErr hmargin
  refine (tendsto_congr fun n => ?_).mpr h
  -- bHat is constant in ω; rewrite support
  simp [hS_eq n, ExactSupportSeparation]

/-- Assemble `EndogenousSeparationGoal` from inactive-control and active-margin
concentration on the true support. -/
theorem endogenousSeparationGoal_of_inactive_active
    {Ω : Type*} [MeasurableSpace Ω] (μ : ℕ → Measure Ω)
    (p : ℕ → ℕ) (u : (n : ℕ) → Ω → Fin (p n) → ℝ)
    (bHat : (n : ℕ) → Ω → ℝ)
    (beta0 : (n : ℕ) → Fin (p n) → ℝ)
    (hprob : ∀ n, IsProbabilityMeasure (μ n))
    (S : (n : ℕ) → Finset (Fin (p n)))
    (hS_eq : ∀ n, S n = ({j : Fin (p n) | beta0 n j ≠ 0} : Finset (Fin (p n))))
    (hA_meas : ∀ n, MeasurableSet
      {ω | 0 ≤ bHat n ω ∧ ∀ j ∉ S n, |u n ω j| ≤ bHat n ω})
    (hB_meas : ∀ n, MeasurableSet
      {ω | ∀ j ∈ S n, bHat n ω < |u n ω j|})
    (hA : Tendsto (fun n => (μ n).real
        {ω | 0 ≤ bHat n ω ∧ ∀ j ∉ S n, |u n ω j| ≤ bHat n ω})
      atTop (nhds 1))
    (hB : Tendsto (fun n => (μ n).real
        {ω | ∀ j ∈ S n, bHat n ω < |u n ω j|})
      atTop (nhds 1)) :
    EndogenousSeparationGoal μ p u bHat beta0 := by
  refine ⟨hprob, ?_⟩
  have h :=
    endogenousSeparation_of_inactive_active_events (μ := μ) p u bHat S
      hA_meas hB_meas hA hB
  refine (tendsto_congr fun n => ?_).mpr h
  simp [hS_eq n]

end OracleLasso.EndogenousBetaMin
