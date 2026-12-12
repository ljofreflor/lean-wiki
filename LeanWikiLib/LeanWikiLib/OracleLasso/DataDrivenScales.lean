/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.OracleLearning
import LeanWikiLib.OracleLasso.ConcreteLearning
import LeanWikiLib.OracleLasso.EndogenousBetaMin
import LeanWikiLib.OracleLasso.EndogenousSeparationGaussian
import LeanWikiLib.Probability.GaussianMax
import Mathlib.Tactic

/-!
# Data-driven oracle-scale estimators (interface)

Construct measurable maps from observed pilots to candidate oracle scales.
These observe data, so they are eligible for `ConcreteLearningRule` (unlike
`constructiveFeasibilityMap`). Concentration of the estimated scales onto a
stricter envelope of the true targets remains partially open; the inactive
pilot-max vs universal-threshold half is tied to LeanWiki GaussianMax EV.

Combined with `learnedWeight_meets_true_of_stricter_scales`, consistent
stricter scale estimation would discharge learning.
-/

namespace OracleLasso.DataDrivenScales

open OracleLasso.OracleLearning
open OracleLasso.ConcreteLearning
open OracleLasso.EndogenousBetaMin
open OracleLasso.EndogenousSeparationGaussian
open LeanWikiLib.Probability.GaussianMax
open MeasureTheory Filter Topology Real Finset

/-- Inactive-max pilot magnitude on `Fin p`. -/
noncomputable def pilotMaxAbs {p : ℕ} [NeZero p] (pilot : Fin p → ℝ) : ℝ :=
  (univ : Finset (Fin p)).sup' univ_nonempty fun j => |pilot j|

/-- Universal-threshold scale from `(n,p,δ)` (deterministic calibration). -/
noncomputable def universalNoiseScale (n p : ℕ) (δ : ℝ) : ℝ :=
  Real.sqrt
    ((2 * (1 + δ) * Real.log ((max p 2 : ℕ) : ℝ)) / (n : ℝ))

/-- Candidate inactive weight target from noise scale and sample size:
`A = κ · n · tₙ` with `κ ≥ 1` (grows like `√(n log p)`). -/
noncomputable def inactiveTargetFromUniversal
    (n p : ℕ) (δ κ : ℝ) : ℝ :=
  κ * (n : ℝ) * universalNoiseScale n p δ

/-- Procedure tag: data-using ECME / threshold calibration (not constructive). -/
def procedure : LearningProcedure := LearningProcedure.emECME

theorem procedure_ne_constructive :
    procedure ≠ LearningProcedure.constructiveFeasibilityMap := by
  intro h
  cases h

/-- Pilot-max is nonnegative. -/
theorem pilotMaxAbs_nonneg {p : ℕ} [NeZero p] (pilot : Fin p → ℝ) :
    0 ≤ pilotMaxAbs pilot := by
  obtain ⟨j, hj⟩ := univ_nonempty (α := Fin p)
  have : |pilot j| ≤ pilotMaxAbs pilot := by
    simp only [pilotMaxAbs]
    exact le_sup' (fun i => |pilot i|) hj
  exact le_trans (abs_nonneg _) this

/-- Universal noise scale is nonnegative. -/
theorem universalNoiseScale_nonneg (n p : ℕ) (δ : ℝ) :
    0 ≤ universalNoiseScale n p δ :=
  Real.sqrt_nonneg _

/-- Universal noise scale is strictly positive for `n > 0`, `δ > -1`. -/
theorem universalNoiseScale_pos (n p : ℕ) (δ : ℝ)
    (hn : 0 < n) (hδ : -1 < δ) :
    0 < universalNoiseScale n p δ := by
  dsimp [universalNoiseScale]
  refine Real.sqrt_pos.mpr ?_
  have hlog : 0 < Real.log ((max p 2 : ℕ) : ℝ) :=
    Real.log_pos (Nat.one_lt_cast.mpr
      (lt_of_lt_of_le (by norm_num : (1 : ℕ) < 2) (Nat.le_max_right _ _)))
  have h1δ : 0 < 1 + δ := by linarith
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  positivity

/-- `pilotMaxAbs` matches LeanWiki `inactiveMax` on the identity product. -/
theorem pilotMaxAbs_eq_inactiveMax {p : ℕ} [NeZero p] (pilot : Fin p → ℝ) :
    pilotMaxAbs pilot = inactiveMax (fun j (ω : Fin p → ℝ) => ω j) pilot := by
  simp [pilotMaxAbs, inactiveMax]

/-- Coordinatewise absolute bound iff pilot-max is below the threshold. -/
theorem pilotMaxAbs_le_iff {p : ℕ} [NeZero p] (pilot : Fin p → ℝ) (t : ℝ) :
    pilotMaxAbs pilot ≤ t ↔ ∀ j, |pilot j| ≤ t := by
  constructor
  · intro h j
    have : |pilot j| ≤ pilotMaxAbs pilot := by
      simp only [pilotMaxAbs]
      exact le_sup' (fun i => |pilot i|) (mem_univ j)
    exact le_trans this h
  · intro h
    obtain ⟨j0, hj0⟩ := univ_nonempty (α := Fin p)
    have hle : ∀ j ∈ univ, |pilot j| ≤ t := fun j _ => h j
    simpa [pilotMaxAbs] using (sup'_le univ_nonempty (fun j => |pilot j|) hle)

/-- Under κ ≥ 1, the universal inactive target dominates `n · pilotMax`
whenever the pilot-max sits below the universal noise scale. -/
theorem inactiveTarget_ge_n_mul_pilotMax
    (n p : ℕ) (δ κ : ℝ) (hκ : 1 ≤ κ) [NeZero p]
    (pilot : Fin p → ℝ)
    (hle : pilotMaxAbs pilot ≤ universalNoiseScale n p δ) :
    (n : ℝ) * pilotMaxAbs pilot ≤ inactiveTargetFromUniversal n p δ κ := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have hpil : 0 ≤ pilotMaxAbs pilot := pilotMaxAbs_nonneg pilot
  have ht : 0 ≤ universalNoiseScale n p δ := universalNoiseScale_nonneg n p δ
  have h1 : (n : ℝ) * pilotMaxAbs pilot ≤ (n : ℝ) * universalNoiseScale n p δ :=
    mul_le_mul_of_nonneg_left hle hn0
  have h2 : (n : ℝ) * universalNoiseScale n p δ ≤
      κ * (n : ℝ) * universalNoiseScale n p δ := by
    have : (1 : ℝ) * ((n : ℝ) * universalNoiseScale n p δ) ≤
        κ * ((n : ℝ) * universalNoiseScale n p δ) :=
      mul_le_mul_of_nonneg_right hκ (mul_nonneg hn0 ht)
    simpa [one_mul, mul_assoc] using this
  calc
    (n : ℝ) * pilotMaxAbs pilot ≤ (n : ℝ) * universalNoiseScale n p δ := h1
    _ ≤ κ * (n : ℝ) * universalNoiseScale n p δ := h2
    _ = inactiveTargetFromUniversal n p δ κ := rfl

/-- Iid N(0,1/n) product: `P(pilotMaxAbs ≤ universalNoiseScale) → 1`. -/
theorem tendsto_prob_pilotMaxAbs_le_universal_iid
    (n p : ℕ → ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          pilotMaxAbs ω ≤ universalNoiseScale (n k) (p k) δ})
      atTop (nhds 1) := by
  have hcoord :=
    tendsto_prob_forall_abs_le_universal_iid n p δ hδ hn hp2 hp_top
  refine (tendsto_congr fun k => ?_).mpr hcoord
  set t : ℝ := universalNoiseScale (n k) (p k) δ
  have hset :
      {ω : Fin (p k) → ℝ | pilotMaxAbs ω ≤ t} =
        {ω | ∀ j, |ω j| ≤ t} := by
    ext ω
    simp only [Set.mem_setOf_eq]
    exact pilotMaxAbs_le_iff ω t
  simp only [universalNoiseScale, t] at hset ⊢
  exact congrArg _ hset

/-- Consequently, with κ ≥ 1 the data-driven inactive target eventually
dominates `n · pilotMaxAbs` with probability → 1 (iid Gaussian pilots). -/
theorem tendsto_prob_inactiveTarget_ge_n_pilotMax_iid
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 ≤ κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          (n k : ℝ) * pilotMaxAbs ω ≤
            inactiveTargetFromUniversal (n k) (p k) δ κ})
      atTop (nhds 1) := by
  have hmax :=
    tendsto_prob_pilotMaxAbs_le_universal_iid n p δ hδ hn hp2 hp_top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le hmax tendsto_const_nhds ?_ ?_
  · intro k
    have : IsProbabilityMeasure (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    refine measureReal_mono ?_
    intro ω hω
    exact inactiveTarget_ge_n_mul_pilotMax (n k) (p k) δ κ hκ ω hω
  · intro k
    have : IsProbabilityMeasure (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one

/-! ## Active-pilot lower envelope (signal-dependent B interface) -/

/-- Minimum absolute pilot on the true support. -/
noncomputable def activePilotMin {p : ℕ} (u : Fin p → ℝ)
    (S : Finset (Fin p)) (hS : S.Nonempty) : ℝ :=
  S.inf' hS fun j => |u j|

/-- Candidate active weight upper bound `B = n · t`. -/
noncomputable def activeTargetFromUniversal (n p : ℕ) (δ : ℝ) : ℝ :=
  (n : ℝ) * universalNoiseScale n p δ

theorem activeTargetFromUniversal_nonneg (n p : ℕ) (δ : ℝ) :
    0 ≤ activeTargetFromUniversal n p δ :=
  mul_nonneg (Nat.cast_nonneg _) (universalNoiseScale_nonneg n p δ)

/-- Under exact support separation at threshold `b`, every active pilot
exceeds `b`, so the active-pilot minimum does too. -/
theorem activePilotMin_gt_of_separation {p : ℕ}
    (u : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p)) (hS : S.Nonempty)
    (hsep : ExactSupportSeparation u b S) :
    b < activePilotMin u S hS := by
  obtain ⟨_, _, hact⟩ := hsep
  exact (Finset.lt_inf'_iff hS).mpr fun j hj => hact j hj

/-- Pathwise: separation at the universal threshold ⇒ active pilots clear
`t`, so `n · activePilotMin > B_univ = n · t`. -/
theorem activeTarget_lt_n_mul_activePilotMin_of_separation
    (n p : ℕ) (δ : ℝ) [NeZero p]
    (u : Fin p → ℝ) (S : Finset (Fin p)) (hS : S.Nonempty)
    (hn : 0 < n)
    (hsep : ExactSupportSeparation u (universalNoiseScale n p δ) S) :
    activeTargetFromUniversal n p δ < (n : ℝ) * activePilotMin u S hS := by
  set t := universalNoiseScale n p δ
  have ht := activePilotMin_gt_of_separation u t S hS hsep
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have : (n : ℝ) * t < (n : ℝ) * activePilotMin u S hS :=
    mul_lt_mul_of_pos_left ht hn0
  simpa [activeTargetFromUniversal, t] using this

/-- Iid Gaussians: under eventual `βmin > 2 t`, the active-pilot minimum
clears the universal threshold (hence `n·activePilotMin > B_univ`) with
probability → 1. -/
theorem tendsto_prob_activePilotMin_gt_universal_iid
    (n p : ℕ → ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (S : (k : ℕ) → Finset (Fin (p k)))
    (hS : ∀ k, (S k).Nonempty)
    (hS_eq : ∀ k,
      S k = ({j : Fin (p k) | beta0 k j ≠ 0} : Finset (Fin (p k))))
    (hsupp : ∀ k j, j ∈ S k ↔ beta0 k j ≠ 0)
    (hmargin : ∀ᶠ k in atTop,
      2 * universalThresh n p δ k < betaMin (beta0 k) (S k) (hS k)) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          universalNoiseScale (n k) (p k) δ <
            activePilotMin (fun j => beta0 k j + ω j) (S k) (hS k)})
      atTop (nhds 1) := by
  have hSep :=
    endogenousSeparationGoalIndexed_iid_of_betaMin_margin n p δ hδ hn hp2
      hp_top beta0 S hS hS_eq hsupp hmargin
  obtain ⟨_, hTendSep⟩ := hSep
  have hsub : ∀ k,
      {ω : Fin (p k) → ℝ |
          ExactSupportSeparation (fun j => beta0 k j + ω j)
            (universalThresh n p δ k) (S k)} ⊆
        {ω |
          universalNoiseScale (n k) (p k) δ <
            activePilotMin (fun j => beta0 k j + ω j) (S k) (hS k)} := by
    intro k ω hsep
    have ht_eq : universalThresh n p δ k = universalNoiseScale (n k) (p k) δ := by
      simp [universalThresh, universalNoiseScale]
    simpa [ht_eq] using
      activePilotMin_gt_of_separation (fun j => beta0 k j + ω j)
        (universalThresh n p δ k) (S k) (hS k) hsep
  have hle : ∀ k,
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω | ExactSupportSeparation (fun j => beta0 k j + ω j)
            (universalThresh n p δ k) (S k)} ≤
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω |
            universalNoiseScale (n k) (p k) δ <
              activePilotMin (fun j => beta0 k j + ω j) (S k) (hS k)} :=
    fun k => measureReal_mono (hsub k)
  have hle1 : ∀ k,
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω |
            universalNoiseScale (n k) (p k) δ <
              activePilotMin (fun j => beta0 k j + ω j) (S k) (hS k)} ≤ 1 := by
    intro k
    haveI : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one
  have hTendSep' :
      Tendsto (fun k =>
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω | ExactSupportSeparation (fun j => beta0 k j + ω j)
            (universalThresh n p δ k) (S k)})
        atTop (nhds 1) := by
    refine (tendsto_congr fun k => ?_).mp hTendSep
    simp [hS_eq k, ExactSupportSeparation]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hTendSep' tendsto_const_nhds
    hle hle1

/-! ## Putative active support and signal-dependent `B̂` -/

/-- Data-driven putative active set: pilots strictly above a threshold. -/
noncomputable def putativeActiveSupport {p : ℕ}
    (pilot : Fin p → ℝ) (thr : ℝ) : Finset (Fin p) :=
  (univ : Finset (Fin p)).filter fun j => thr < |pilot j|

theorem mem_putativeActiveSupport_iff {p : ℕ}
    (pilot : Fin p → ℝ) (thr : ℝ) (j : Fin p) :
    j ∈ putativeActiveSupport pilot thr ↔ thr < |pilot j| := by
  simp [putativeActiveSupport]

/-- Under exact support separation at `thr`, the putative active set equals `S`. -/
theorem putativeActiveSupport_eq_of_separation {p : ℕ}
    (u : Fin p → ℝ) (thr : ℝ) (S : Finset (Fin p))
    (hsep : ExactSupportSeparation u thr S) :
    putativeActiveSupport u thr = S := by
  ext j
  obtain ⟨_, hinact, hact⟩ := hsep
  constructor
  · intro hj
    have : thr < |u j| := (mem_putativeActiveSupport_iff u thr j).mp hj
    by_contra hnotin
    exact (not_lt_of_ge (hinact j hnotin)) this
  · intro hj
    exact (mem_putativeActiveSupport_iff u thr j).mpr (hact j hj)

/-- Estimated active-pilot minimum: inf on the putative active set, or the
threshold itself when that set is empty (conservative fallback). -/
noncomputable def estimatedActivePilotMin {p : ℕ}
    (pilot : Fin p → ℝ) (thr : ℝ) : ℝ :=
  if h : (putativeActiveSupport pilot thr).Nonempty then
    (putativeActiveSupport pilot thr).inf' h fun j => |pilot j|
  else
    thr

theorem estimatedActivePilotMin_eq_activePilotMin_of_separation {p : ℕ}
    (u : Fin p → ℝ) (thr : ℝ) (S : Finset (Fin p)) (hS : S.Nonempty)
    (hsep : ExactSupportSeparation u thr S) :
    estimatedActivePilotMin u thr = activePilotMin u S hS := by
  have heq := putativeActiveSupport_eq_of_separation u thr S hsep
  dsimp [estimatedActivePilotMin, activePilotMin]
  simp [heq, hS]

theorem thr_lt_estimatedActivePilotMin_of_separation {p : ℕ}
    (u : Fin p → ℝ) (thr : ℝ) (S : Finset (Fin p)) (hS : S.Nonempty)
    (hsep : ExactSupportSeparation u thr S) :
    thr < estimatedActivePilotMin u thr := by
  rw [estimatedActivePilotMin_eq_activePilotMin_of_separation u thr S hS hsep]
  exact activePilotMin_gt_of_separation u thr S hS hsep

/-- Signal-dependent active-weight upper bound:
`B̂ = n · t² / estimatedActivePilotMin` when the estimated minimum exceeds `t`,
otherwise the universal `n · t`. Under separation this is strictly below
`n · t`. -/
noncomputable def estimatedActiveTarget (n p : ℕ) (δ : ℝ)
    (pilot : Fin p → ℝ) : ℝ :=
  let t := universalNoiseScale n p δ
  let m := estimatedActivePilotMin pilot t
  if t < m then (n : ℝ) * t * t / m else (n : ℝ) * t

theorem estimatedActiveTarget_pos (n p : ℕ) (δ : ℝ) [NeZero p]
    (pilot : Fin p → ℝ) (hn : 0 < n) (hδ : -1 < δ) :
    0 < estimatedActiveTarget n p δ pilot := by
  dsimp [estimatedActiveTarget]
  set t := universalNoiseScale n p δ
  set m := estimatedActivePilotMin pilot t
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  split_ifs with hm
  · have hm0 : 0 < m := lt_trans ht hm
    positivity
  · positivity

theorem estimatedActiveTarget_le_universal (n p : ℕ) (δ : ℝ)
    (pilot : Fin p → ℝ) (hn : 0 < n) :
    estimatedActiveTarget n p δ pilot ≤
      activeTargetFromUniversal n p δ := by
  dsimp [estimatedActiveTarget, activeTargetFromUniversal]
  set t := universalNoiseScale n p δ
  set m := estimatedActivePilotMin pilot t
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg _
  have ht0 : 0 ≤ t := universalNoiseScale_nonneg n p δ
  split_ifs with hm
  · have hmpos : 0 < m := lt_of_le_of_lt ht0 hm
    have : (n : ℝ) * t * t / m ≤ (n : ℝ) * t := by
      rw [div_le_iff₀ hmpos]
      nlinarith [hm.le, mul_nonneg hn0 ht0]
    convert this using 1 <;> ring
  · exact le_rfl

theorem estimatedActiveTarget_lt_universal_of_separation
    (n p : ℕ) (δ : ℝ) [NeZero p]
    (u : Fin p → ℝ) (S : Finset (Fin p)) (hS : S.Nonempty)
    (hn : 0 < n) (hδ : -1 < δ)
    (hsep : ExactSupportSeparation u (universalNoiseScale n p δ) S) :
    estimatedActiveTarget n p δ u <
      activeTargetFromUniversal n p δ := by
  set t := universalNoiseScale n p δ
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hm : t < estimatedActivePilotMin u t :=
    thr_lt_estimatedActivePilotMin_of_separation u t S hS hsep
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  set m := estimatedActivePilotMin u t
  have hmpos : 0 < m := lt_trans ht hm
  have hrew : estimatedActiveTarget n p δ u = (n : ℝ) * t * t / m := by
    change (if t < m then (n : ℝ) * t * t / m else (n : ℝ) * t) = (n : ℝ) * t * t / m
    simp only [hm, ite_true]
  have hgoal : (n : ℝ) * t * t / m < (n : ℝ) * t := by
    rw [div_lt_iff₀ hmpos]
    nlinarith [hm, mul_pos hn0 ht]
  simpa [hrew, activeTargetFromUniversal, t] using hgoal

/-- In-probability: under eventual βmin margin, the signal-dependent `B̂` is
strictly below the universal active target with probability → 1. -/
theorem tendsto_prob_estimatedActiveTarget_lt_universal_iid
    (n p : ℕ → ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ)
    (S : (k : ℕ) → Finset (Fin (p k)))
    (hS : ∀ k, (S k).Nonempty)
    (hS_eq : ∀ k,
      S k = ({j : Fin (p k) | beta0 k j ≠ 0} : Finset (Fin (p k))))
    (hsupp : ∀ k j, j ∈ S k ↔ beta0 k j ≠ 0)
    (hmargin : ∀ᶠ k in atTop,
      2 * universalThresh n p δ k < betaMin (beta0 k) (S k) (hS k)) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          estimatedActiveTarget (n k) (p k) δ
              (fun j => beta0 k j + ω j) <
            activeTargetFromUniversal (n k) (p k) δ})
      atTop (nhds 1) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hSep :=
    endogenousSeparationGoalIndexed_iid_of_betaMin_margin n p δ hδ hn hp2
      hp_top beta0 S hS hS_eq hsupp hmargin
  obtain ⟨_, hTendSep⟩ := hSep
  have hsub : ∀ k,
      {ω : Fin (p k) → ℝ |
          ExactSupportSeparation (fun j => beta0 k j + ω j)
            (universalThresh n p δ k) (S k)} ⊆
        {ω |
          estimatedActiveTarget (n k) (p k) δ
              (fun j => beta0 k j + ω j) <
            activeTargetFromUniversal (n k) (p k) δ} := by
    intro k ω hsep
    have ht_eq :
        universalThresh n p δ k = universalNoiseScale (n k) (p k) δ := by
      simp [universalThresh, universalNoiseScale]
    rw [ht_eq] at hsep
    exact estimatedActiveTarget_lt_universal_of_separation (n k) (p k) δ
      (fun j => beta0 k j + ω j) (S k) (hS k) (hn k) hδ' hsep
  have hle : ∀ k,
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω | ExactSupportSeparation (fun j => beta0 k j + ω j)
            (universalThresh n p δ k) (S k)} ≤
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω |
            estimatedActiveTarget (n k) (p k) δ
                (fun j => beta0 k j + ω j) <
              activeTargetFromUniversal (n k) (p k) δ} :=
    fun k => measureReal_mono (hsub k)
  have hle1 : ∀ k,
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω |
            estimatedActiveTarget (n k) (p k) δ
                (fun j => beta0 k j + ω j) <
              activeTargetFromUniversal (n k) (p k) δ} ≤ 1 := by
    intro k
    haveI : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_le_one
  have hTendSep' :
      Tendsto (fun k =>
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω | ExactSupportSeparation (fun j => beta0 k j + ω j)
            (universalThresh n p δ k) (S k)})
        atTop (nhds 1) := by
    refine (tendsto_congr fun k => ?_).mp hTendSep
    simp [hS_eq k, ExactSupportSeparation]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hTendSep' tendsto_const_nhds
    hle hle1

end OracleLasso.DataDrivenScales
