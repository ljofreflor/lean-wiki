/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.GemBudgetSeparation
import LeanWikiLib.OracleLasso.EndogenousSeparationGaussian
import LeanWikiLib.OracleLasso.DataDrivenScales
import LeanWikiLib.OracleLasso.DataDrivenLearning
import Mathlib.Tactic

/-!
# In-probability GEM budget–separation coupling (iid Gaussians)

Under eventual `βmin > 2 tₖ`, exact support separation holds with probability
→ 1. The deterministic GEM coupling then yields a monotone deletion
certificate on that event whenever the improvement budget dominates the
worst-case inactive cost `(n/2)·p·t²` (using `#Sᶜ ≤ p`).

Thus, with a pathwise budget lower bound of that form,
`P(monotoneDeletionCertificate) → 1`.
-/

namespace OracleLasso.GemBudgetSeparationGaussian

open OracleLasso.GemBudgetSeparation
open OracleLasso.MonotoneThresholdEM
open OracleLasso.EndogenousBetaMin
open OracleLasso.EndogenousSeparationGaussian
open OracleLasso.DataDrivenScales
open OracleLasso.DataDrivenLearning
open LeanWikiLib.Optimization.SparsityBudget
open LeanWikiLib.Optimization.BregmanDeletion
open LeanWikiLib.Probability.GaussianMax
open Finset
open MeasureTheory Filter Topology Real Finset

/-- Inactive-complement cardinality is at most `p`. -/
theorem card_inactive_le_p {p : ℕ} (S : Finset (Fin p)) :
    ((univ.filter (fun j : Fin p => j ∉ S)).card : ℝ) ≤ (p : ℝ) := by
  have hcard :
      (univ.filter (fun j : Fin p => j ∉ S)).card ≤ Fintype.card (Fin p) :=
    card_le_univ _
  have hcard' : (univ.filter (fun j : Fin p => j ∉ S)).card ≤ p := by
    simpa [Fintype.card_fin] using hcard
  exact Nat.cast_le.mpr hcard'

/-- Worst-case cost bound using `#Sᶜ ≤ p`. -/
theorem eligibleDeletionCost_le_p_mul_sq
    {p : ℕ} (n : ℝ) (u : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (hn : 0 ≤ n) (hb0 : 0 ≤ b)
    (hsep : ExactSupportSeparation u b S) :
    eligibleDeletionCost n u b S ≤ (n / 2) * (p : ℝ) * b ^ 2 := by
  have h1 := eligibleDeletionCost_le_card_mul_sq n u b S hn hb0 hsep
  have h2 := card_inactive_le_p S
  have hnn : 0 ≤ n / 2 := div_nonneg hn (by norm_num)
  have hb2 : 0 ≤ b ^ 2 := sq_nonneg b
  calc
    eligibleDeletionCost n u b S
        ≤ (n / 2) * ((univ.filter (fun j => j ∉ S)).card : ℝ) * b ^ 2 := h1
    _ ≤ (n / 2) * (p : ℝ) * b ^ 2 := by
        have := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right h2 hb2) hnn
        simpa [mul_assoc] using this

/-- Separation + univ budget ⇒ monotone GEM certificate. -/
theorem monotoneDeletionCertificate_of_separation_budget_univ
    {p : ℕ} (n : ℝ) (u βold : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p))
    (q : (Fin p → ℝ) → ℝ)
    (hn : 0 ≤ n) (hsep : ExactSupportSeparation u b S)
    (hbudget : (n / 2) * (p : ℝ) * b ^ 2 ≤ improvementBudget q βold u) :
    monotoneDeletionCertificate n u βold (eligibleInactive u b S) q := by
  have hb0 : 0 ≤ b := hsep.1
  have hcost := eligibleDeletionCost_le_p_mul_sq n u b S hn hb0 hsep
  dsimp [monotoneDeletionCertificate]
  exact le_trans (by simpa [eligibleDeletionCost] using hcost) hbudget

/-- In-probability GEM certificate under iid separation and pathwise univ budget. -/
theorem tendsto_prob_monotoneDeletion_iid_of_betaMin_budget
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
      2 * universalThresh n p δ k < betaMin (beta0 k) (S k) (hS k))
    (βold : (k : ℕ) → (Fin (p k) → ℝ) → Fin (p k) → ℝ)
    (q : (k : ℕ) → (Fin (p k) → ℝ) → ℝ)
    (hbudget : ∀ k ω,
      ((n k : ℝ) / 2) * (p k : ℝ) * (universalThresh n p δ k) ^ 2 ≤
        improvementBudget (q k) (βold k ω)
          (fun j => beta0 k j + ω j)) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          monotoneDeletionCertificate (n k : ℝ)
            (fun j => beta0 k j + ω j) (βold k ω)
            (eligibleInactive (fun j => beta0 k j + ω j)
              (universalThresh n p δ k) (S k))
            (q k)})
      atTop (nhds (1 : ℝ)) := by
  have hSep :=
    endogenousSeparationGoalIndexed_iid_of_betaMin_margin n p δ hδ hn hp2
      hp_top beta0 S hS hS_eq hsupp hmargin
  obtain ⟨_, hTendSep⟩ := hSep
  have hsub :
      ∀ k,
        {ω : Fin (p k) → ℝ |
            ExactSupportSeparation (fun j => beta0 k j + ω j)
              (universalThresh n p δ k) (S k)} ⊆
          {ω |
            monotoneDeletionCertificate (n k : ℝ)
              (fun j => beta0 k j + ω j) (βold k ω)
              (eligibleInactive (fun j => beta0 k j + ω j)
                (universalThresh n p δ k) (S k))
              (q k)} := by
    intro k ω hsep
    exact monotoneDeletionCertificate_of_separation_budget_univ
      (n k : ℝ) (fun j => beta0 k j + ω j) (βold k ω)
      (universalThresh n p δ k) (S k) (q k)
      (Nat.cast_nonneg _) hsep (hbudget k ω)
  have hle : ∀ k,
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω | ExactSupportSeparation (fun j => beta0 k j + ω j)
            (universalThresh n p δ k) (S k)} ≤
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω |
            monotoneDeletionCertificate (n k : ℝ)
              (fun j => beta0 k j + ω j) (βold k ω)
              (eligibleInactive (fun j => beta0 k j + ω j)
                (universalThresh n p δ k) (S k))
              (q k)} :=
    fun k => measureReal_mono (hsub k)
  have hCert_le_one : ∀ k,
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω |
            monotoneDeletionCertificate (n k : ℝ)
              (fun j => beta0 k j + ω j) (βold k ω)
              (eligibleInactive (fun j => beta0 k j + ω j)
                (universalThresh n p δ k) (S k))
              (q k)} ≤ 1 := by
    intro k
    haveI : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    calc
      _ ≤ (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      _ = 1 := by rw [probReal_univ]
  -- Rewrite separation event to the `hS_eq` form used by `hTendSep`.
  have hTendSep' :
      Tendsto (fun k =>
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω | ExactSupportSeparation (fun j => beta0 k j + ω j)
            (universalThresh n p δ k) (S k)})
        atTop (nhds 1) := by
    refine (tendsto_congr fun k => ?_).mp hTendSep
    simp [hS_eq k, ExactSupportSeparation]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hTendSep' tendsto_const_nhds
    hle hCert_le_one

/-! ## Concrete surplus-budget witness

The pathwise budget hypothesis in
`tendsto_prob_monotoneDeletion_iid_of_betaMin_budget` is discharged by a
spike objective that awards the univ cost bound at a fixed reference
`βold ≡ 0` and zero elsewhere. This is an exogenous GEM budget (not an
EM iterate), but it inhabits the statistical coupling with an explicit `q`.
-/

/-- Spike objective: value `B` at `βold`, else `0`. -/
noncomputable def spikeBudgetQ {p : ℕ} (B : ℝ) (βold : Fin p → ℝ) :
    (Fin p → ℝ) → ℝ :=
  fun β => if β = βold then B else 0

theorem improvementBudget_spike_of_ne {p : ℕ} (B : ℝ)
    (βold u : Fin p → ℝ) (hne : u ≠ βold) :
    improvementBudget (spikeBudgetQ B βold) βold u = B := by
  simp [improvementBudget, spikeBudgetQ, hne]

/-- Univ cost bound as a concrete surplus at the zero reference. -/
noncomputable def univSurplusBudget (n p : ℕ) (δ : ℝ) : ℝ :=
  ((n : ℝ) / 2) * (p : ℝ) * (universalNoiseScale n p δ) ^ 2

theorem univSurplusBudget_eq_univ_cost (n p : ℕ) (δ : ℝ) :
    univSurplusBudget n p δ =
      ((n : ℝ) / 2) * (p : ℝ) * (universalNoiseScale n p δ) ^ 2 :=
  rfl

/-- Inhabitation with `βold ≡ 0` and spike surplus equal to the univ cost.
Requires that the soft-threshold pilot is not identically zero on the
certificate event (automatic under nonempty active support + separation). -/
theorem tendsto_prob_monotoneDeletion_iid_spikeBudget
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
      2 * universalThresh n p δ k < betaMin (beta0 k) (S k) (hS k))
    (hnez : ∀ k (ω : Fin (p k) → ℝ),
      ExactSupportSeparation (fun j => beta0 k j + ω j)
          (universalThresh n p δ k) (S k) →
        (fun j => beta0 k j + ω j) ≠ fun _ => (0 : ℝ)) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          monotoneDeletionCertificate (n k : ℝ)
            (fun j => beta0 k j + ω j) (fun _ => (0 : ℝ))
            (eligibleInactive (fun j => beta0 k j + ω j)
              (universalThresh n p δ k) (S k))
            (spikeBudgetQ (univSurplusBudget (n k) (p k) δ)
              (fun _ => (0 : ℝ)))})
      atTop (nhds (1 : ℝ)) := by
  -- Reduce to the general pathwise-budget theorem on the separation event
  -- by restricting attention to outcomes where separation holds (hence u≠0).
  have hSep :=
    endogenousSeparationGoalIndexed_iid_of_betaMin_margin n p δ hδ hn hp2
      hp_top beta0 S hS hS_eq hsupp hmargin
  obtain ⟨_, hTendSep⟩ := hSep
  have hsub : ∀ k,
      {ω : Fin (p k) → ℝ |
          ExactSupportSeparation (fun j => beta0 k j + ω j)
            (universalThresh n p δ k) (S k)} ⊆
        {ω |
          monotoneDeletionCertificate (n k : ℝ)
            (fun j => beta0 k j + ω j) (fun _ => (0 : ℝ))
            (eligibleInactive (fun j => beta0 k j + ω j)
              (universalThresh n p δ k) (S k))
            (spikeBudgetQ (univSurplusBudget (n k) (p k) δ)
              (fun _ => (0 : ℝ)))} := by
    intro k ω hsep
    have hne := hnez k ω hsep
    have hbud :
        ((n k : ℝ) / 2) * (p k : ℝ) * (universalThresh n p δ k) ^ 2 ≤
          improvementBudget
            (spikeBudgetQ (univSurplusBudget (n k) (p k) δ)
              (fun _ => (0 : ℝ)))
            (fun _ => (0 : ℝ))
            (fun j => beta0 k j + ω j) := by
      have ht : universalThresh n p δ k = universalNoiseScale (n k) (p k) δ := by
        simp [universalThresh, universalNoiseScale]
      rw [improvementBudget_spike_of_ne _ _ _ hne, univSurplusBudget, ht]
    exact monotoneDeletionCertificate_of_separation_budget_univ
      (n k : ℝ) (fun j => beta0 k j + ω j) (fun _ => (0 : ℝ))
      (universalThresh n p δ k) (S k)
      (spikeBudgetQ (univSurplusBudget (n k) (p k) δ) (fun _ => (0 : ℝ)))
      (Nat.cast_nonneg _) hsep hbud
  have hle : ∀ k,
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω | ExactSupportSeparation (fun j => beta0 k j + ω j)
            (universalThresh n p δ k) (S k)} ≤
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω |
            monotoneDeletionCertificate (n k : ℝ)
              (fun j => beta0 k j + ω j) (fun _ => (0 : ℝ))
              (eligibleInactive (fun j => beta0 k j + ω j)
                (universalThresh n p δ k) (S k))
              (spikeBudgetQ (univSurplusBudget (n k) (p k) δ)
                (fun _ => (0 : ℝ)))} :=
    fun k => measureReal_mono (hsub k)
  have hle1 : ∀ k,
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω |
            monotoneDeletionCertificate (n k : ℝ)
              (fun j => beta0 k j + ω j) (fun _ => (0 : ℝ))
              (eligibleInactive (fun j => beta0 k j + ω j)
                (universalThresh n p δ k) (S k))
              (spikeBudgetQ (univSurplusBudget (n k) (p k) δ)
                (fun _ => (0 : ℝ)))} ≤ 1 := by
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

/-- Nonempty active support + separation ⇒ pilot is not the zero vector. -/
theorem ne_zero_of_separation_nonempty {p : ℕ}
    (u : Fin p → ℝ) (b : ℝ) (S : Finset (Fin p)) (hS : S.Nonempty)
    (hsep : ExactSupportSeparation u b S) :
    u ≠ fun _ => (0 : ℝ) := by
  intro hu
  obtain ⟨j, hj⟩ := hS
  have : b < |u j| := hsep.2.2 j hj
  have : b < 0 := by simpa [hu] using this
  exact (not_lt_of_ge hsep.1 this).elim

/-- Spike-budget inhabitation with the automatic `u ≠ 0` witness. -/
theorem tendsto_prob_monotoneDeletion_iid_spikeBudget'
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
          monotoneDeletionCertificate (n k : ℝ)
            (fun j => beta0 k j + ω j) (fun _ => (0 : ℝ))
            (eligibleInactive (fun j => beta0 k j + ω j)
              (universalThresh n p δ k) (S k))
            (spikeBudgetQ (univSurplusBudget (n k) (p k) δ)
              (fun _ => (0 : ℝ)))})
      atTop (nhds (1 : ℝ)) :=
  tendsto_prob_monotoneDeletion_iid_spikeBudget n p δ hδ hn hp2 hp_top
    beta0 S hS hS_eq hsupp hmargin fun k ω hsep =>
      ne_zero_of_separation_nonempty _ _ _ (hS k) hsep

/-! ## First soft-threshold EM iterate (null / fully inactive design) -/

/-- Homogeneous soft-threshold weight `κ n t`. -/
noncomputable def univWeight {p : ℕ} (n : ℕ) (κ t : ℝ) : Fin p → ℝ :=
  fun _ => κ * (n : ℝ) * t

/-- On the universal pilot-error event with `1 < κ`, every coordinate satisfies
`|ωⱼ| ≤ t < κ t = wⱼ/n`, so the soft-threshold M-step is identically zero and
the pilot→0 GEM certificate applies. -/
theorem monotoneDeletionCertificate_univWeight_of_pilotError
    (n p : ℕ) (δ κ : ℝ) [NeZero p]
    (hn : 0 < n) (hδ : -1 < δ) (hκ : 1 < κ)
    (ω : Fin p → ℝ)
    (herr : ∀ j, |ω j| ≤ universalNoiseScale n p δ) :
    let t := universalNoiseScale n p δ
    let w := univWeight (p := p) n κ t
    let q := auxObj (orthogonalQuadratic (n : ℝ) ω) w
    let S : Finset (Fin p) := ∅
    monotoneDeletionCertificate (n : ℝ) (fun _ => (0 : ℝ)) ω
      (eligibleInactive ω t S) q := by
  intro t w q S
  have ht : 0 < t := universalNoiseScale_pos n p δ hn hδ
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hκpos : (0 : ℝ) < κ := lt_trans (by norm_num) hκ
  have hw : ∀ j, 0 ≤ w j := fun j => by
    dsimp [w, univWeight]; positivity
  have hle : ∀ j, |ω j| ≤ w j / n := by
    intro j
    have hwdiv : w j / n = κ * t := by
      dsimp [w, univWeight]
      field_simp [hn0.ne']
    have hκt : t ≤ κ * t := by
      have : (1 : ℝ) ≤ κ := le_of_lt hκ
      nlinarith [ht.le]
    exact (herr j).trans (by simpa [hwdiv] using hκt)
  have hsep : ExactSupportSeparation ω t S := by
    refine ⟨ht.le, ?_, ?_⟩
    · intro j _hj; exact herr j
    · intro j hj
      have : j ∈ (∅ : Finset (Fin p)) := by simpa [S] using hj
      exact absurd this (by simp)
  exact monotoneDeletionCertificate_of_pilot_to_zero (n : ℝ) ω w t S
    hn0 hw hle hsep

/-- In-probability: first soft-threshold EM iterate yields a GEM certificate
under iid inactive Gaussians and homogeneous universal weights. -/
theorem tendsto_prob_monotoneDeletion_iid_pilot_to_zero
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          let t := universalNoiseScale (n k) (p k) δ
          let w := univWeight (p := p k) (n k) κ t
          let q := auxObj (orthogonalQuadratic (n k : ℝ) ω) w
          monotoneDeletionCertificate (n k : ℝ) (fun _ => (0 : ℝ)) ω
            (eligibleInactive ω t (∅ : Finset (Fin (p k)))) q})
      atTop (nhds (1 : ℝ)) := by
  have hδ' : (-1 : ℝ) < δ := by linarith
  have hErr :=
    tendsto_prob_forall_abs_le_universal_iid n p δ hδ hn hp2 hp_top
  have hsub :
      ∀ᶠ k in atTop,
        {ω : Fin (p k) → ℝ |
            ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ} ⊆
          {ω : Fin (p k) → ℝ |
            let t := universalNoiseScale (n k) (p k) δ
            let w := univWeight (p := p k) (n k) κ t
            let q := auxObj (orthogonalQuadratic (n k : ℝ) ω) w
            monotoneDeletionCertificate (n k : ℝ) (fun _ => (0 : ℝ)) ω
              (eligibleInactive ω t (∅ : Finset (Fin (p k)))) q} := by
    filter_upwards with k ω herr
    exact monotoneDeletionCertificate_univWeight_of_pilotError
      (n k) (p k) δ κ (hn k) hδ' hκ ω herr
  have hle :
      ∀ᶠ k in atTop,
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
            {ω | ∀ j, |ω j| ≤ universalNoiseScale (n k) (p k) δ} ≤
          (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
            {ω |
              let t := universalNoiseScale (n k) (p k) δ
              let w := univWeight (p := p k) (n k) κ t
              let q := auxObj (orthogonalQuadratic (n k : ℝ) ω) w
              monotoneDeletionCertificate (n k : ℝ) (fun _ => (0 : ℝ)) ω
                (eligibleInactive ω t (∅ : Finset (Fin (p k)))) q} := by
    filter_upwards [hsub] with k hs
    haveI : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    exact measureReal_mono hs
  have hle1 : ∀ k,
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω |
            let t := universalNoiseScale (n k) (p k) δ
            let w := univWeight (p := p k) (n k) κ t
            let q := auxObj (orthogonalQuadratic (n k : ℝ) ω) w
            monotoneDeletionCertificate (n k : ℝ) (fun _ => (0 : ℝ)) ω
              (eligibleInactive ω t (∅ : Finset (Fin (p k)))) q} ≤ 1 := by
    intro k
    haveI : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    calc
      _ ≤ (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      _ = 1 := by rw [probReal_univ]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hErr tendsto_const_nhds hle
    (Eventually.of_forall hle1)

/-- In-probability GEM certificate for the soft-threshold M-step under
eventual `βmin > 2 t` and homogeneous weights `κ n t` with `1 < κ`. -/
theorem tendsto_prob_monotoneDeletion_iid_softThreshold
    (n p : ℕ → ℕ) (δ κ : ℝ) (hδ : 0 < δ) (hκ : 1 < κ)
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
          let Z := fun j => beta0 k j + ω j
          let t := universalNoiseScale (n k) (p k) δ
          let w := univWeight (p := p k) (n k) κ t
          let q := auxObj (orthogonalQuadratic (n k : ℝ) Z) w
          let u := softThresholdMStep (n k : ℝ) Z w (Nat.cast_ne_zero.mpr (hn k).ne')
          monotoneDeletionCertificate (n k : ℝ) u Z
            (eligibleInactive u (universalThresh n p δ k) (S k)) q})
      atTop (nhds (1 : ℝ)) := by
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
          let Z := fun j => beta0 k j + ω j
          let t := universalNoiseScale (n k) (p k) δ
          let w := univWeight (p := p k) (n k) κ t
          let q := auxObj (orthogonalQuadratic (n k : ℝ) Z) w
          let u := softThresholdMStep (n k : ℝ) Z w
            (Nat.cast_ne_zero.mpr (hn k).ne')
          monotoneDeletionCertificate (n k : ℝ) u Z
            (eligibleInactive u (universalThresh n p δ k) (S k)) q} := by
    intro k ω hsepω
    have ht_eq : universalThresh n p δ k =
        universalNoiseScale (n k) (p k) δ := by
      simp [universalThresh, universalNoiseScale]
    set Z := fun j : Fin (p k) => beta0 k j + ω j
    set t := universalNoiseScale (n k) (p k) δ
    set w := univWeight (p := p k) (n k) κ t
    have hn0 : (0 : ℝ) < n k := Nat.cast_pos.mpr (hn k)
    have htpos : 0 < t := universalNoiseScale_pos (n k) (p k) δ (hn k) hδ'
    have hw : ∀ j, 0 ≤ w j := fun j => by dsimp [w, univWeight]; positivity
    have hsep' : ExactSupportSeparation Z t (S k) := by
      simpa [Z, t, ht_eq] using hsepω
    have hwb : ∀ j, j ∉ S k → t ≤ w j / n k := by
      intro j _hj
      have hwdiv : w j / n k = κ * t := by
        dsimp [w, univWeight]
        field_simp [hn0.ne']
      have hκt : t ≤ κ * t := by
        have : (1 : ℝ) ≤ κ := le_of_lt hκ
        nlinarith [htpos.le]
      simpa [hwdiv] using hκt
    exact monotoneDeletionCertificate_of_separation_softThreshold
      (n k : ℝ) Z w t (S k) hn0 hw hsep' hwb
  have hle : ∀ k,
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω | ExactSupportSeparation (fun j => beta0 k j + ω j)
            (universalThresh n p δ k) (S k)} ≤
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω |
            let Z := fun j => beta0 k j + ω j
            let t := universalNoiseScale (n k) (p k) δ
            let w := univWeight (p := p k) (n k) κ t
            let q := auxObj (orthogonalQuadratic (n k : ℝ) Z) w
            let u := softThresholdMStep (n k : ℝ) Z w
              (Nat.cast_ne_zero.mpr (hn k).ne')
            monotoneDeletionCertificate (n k : ℝ) u Z
              (eligibleInactive u (universalThresh n p δ k) (S k)) q} :=
    fun k => measureReal_mono (hsub k)
  have hle1 : ∀ k,
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω |
            let Z := fun j => beta0 k j + ω j
            let t := universalNoiseScale (n k) (p k) δ
            let w := univWeight (p := p k) (n k) κ t
            let q := auxObj (orthogonalQuadratic (n k : ℝ) Z) w
            let u := softThresholdMStep (n k : ℝ) Z w
              (Nat.cast_ne_zero.mpr (hn k).ne')
            monotoneDeletionCertificate (n k : ℝ) u Z
              (eligibleInactive u (universalThresh n p δ k) (S k)) q} ≤ 1 := by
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

end OracleLasso.GemBudgetSeparationGaussian
