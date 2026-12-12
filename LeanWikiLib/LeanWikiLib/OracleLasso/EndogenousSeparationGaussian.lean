/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.EndogenousBetaMin
import LeanWikiLib.Probability.GaussianMax
import Mathlib.Tactic

/-!
# Endogenous separation under iid centered Gaussian pilots

On product spaces `Ωₖ = Fin pₖ → ℝ` with `Eⱼ ∼ᵢᵢ𝒹 N(0,1/n)`, set
`uⱼ = β⁰ⱼ + Eⱼ`. GaussianMax EV gives uniform pilot-error concentration at the
universal threshold. With an eventual beta-min margin `βmin > 2 tₖ`, exact
support separation holds with probability → 1.

This is the growing-dimension form of `EndogenousSeparationGoal` (indexed sample
spaces). The fixed-`Ω` packaging in `EndogenousBetaMin` remains available for
constant-dimension arguments.
-/

namespace OracleLasso.EndogenousSeparationGaussian

open OracleLasso.EndogenousBetaMin
open LeanWikiLib.Probability.GaussianMax
open MeasureTheory Filter Topology Real

/-- Growing-dimension statistical separation obligation. -/
def EndogenousSeparationGoalIndexed
    {Ω : ℕ → Type*} [∀ k, MeasurableSpace (Ω k)]
    (μ : (k : ℕ) → Measure (Ω k))
    (p : ℕ → ℕ) (u : (k : ℕ) → Ω k → Fin (p k) → ℝ)
    (bHat : (k : ℕ) → Ω k → ℝ)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ) : Prop :=
  (∀ k, IsProbabilityMeasure (μ k)) ∧
  Tendsto (fun k => (μ k).real
      {ω | ExactSupportSeparation (u k ω) (bHat k ω)
        ({j : Fin (p k) | beta0 k j ≠ 0} : Finset (Fin (p k)))})
    atTop (nhds (1 : ℝ))

/-- Universal noise threshold at sample size index `k`. -/
noncomputable def universalThresh (n p : ℕ → ℕ) (δ : ℝ) (k : ℕ) : ℝ :=
  Real.sqrt
    ((2 * (1 + δ) * Real.log ((max (p k) 2 : ℕ) : ℝ)) / (n k : ℝ))

theorem universalThresh_nonneg (n p : ℕ → ℕ) (δ : ℝ) (k : ℕ) :
    0 ≤ universalThresh n p δ k :=
  Real.sqrt_nonneg _

theorem centered_error_eq_coord_bound
    (p : ℕ) (beta0 : Fin p → ℝ) (t : ℝ) :
    {ω : Fin p → ℝ | ∀ j, |(beta0 j + ω j) - beta0 j| ≤ t} =
      {ω | ∀ j, |ω j| ≤ t} := by
  ext ω
  constructor <;> intro h j <;> simpa using h j

/-- Iid centered Gaussians: uniform pilot error at the universal threshold
has probability → 1. -/
theorem tendsto_prob_centered_pilot_error_iid
    (n p : ℕ → ℕ) (δ : ℝ) (hδ : 0 < δ)
    (hn : ∀ k, 0 < n k) (hp2 : ∀ k, 2 ≤ p k)
    [∀ k, NeZero (p k)]
    (hp_top : Tendsto (fun k => (p k : ℝ)) atTop atTop)
    (beta0 : (k : ℕ) → Fin (p k) → ℝ) :
    Tendsto (fun k =>
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
        {ω : Fin (p k) → ℝ |
          ∀ j, |(beta0 k j + ω j) - beta0 k j| ≤ universalThresh n p δ k})
      atTop (nhds 1) := by
  have hcoord :=
    tendsto_prob_forall_abs_le_universal_iid n p δ hδ hn hp2 hp_top
  refine (tendsto_congr fun k => ?_).mpr hcoord
  simp only [universalThresh]
  congr 1
  exact centered_error_eq_coord_bound (p k) (beta0 k) _

/-- C9a inhabitation on the canonical iid product under eventual βmin margin. -/
theorem endogenousSeparationGoalIndexed_iid_of_betaMin_margin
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
    EndogenousSeparationGoalIndexed
      (fun k => iidInactiveGaussianMeasure (n k) (p k) (hn k))
      p
      (fun k ω j => beta0 k j + ω j)
      (fun k _ => universalThresh n p δ k)
      beta0 := by
  refine ⟨fun k => iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k), ?_⟩
  have hErr :=
    tendsto_prob_centered_pilot_error_iid n p δ hδ hn hp2 hp_top beta0
  have hsub :
      ∀ᶠ k in atTop,
        {ω : Fin (p k) → ℝ |
            ∀ j, |(beta0 k j + ω j) - beta0 k j| ≤ universalThresh n p δ k} ⊆
          {ω | ExactSupportSeparation (fun j => beta0 k j + ω j)
            (universalThresh n p δ k) (S k)} := by
    filter_upwards [hmargin] with k hm ω herr
    exact exactSupportSeparation_of_uniform_pilot_error
      (fun j => beta0 k j + ω j) (beta0 k) (universalThresh n p δ k)
      (S k) (hS k) (universalThresh_nonneg n p δ k) herr (hsupp k) hm
  have hle :
      ∀ᶠ k in atTop,
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
            {ω | ∀ j, |(beta0 k j + ω j) - beta0 k j| ≤
              universalThresh n p δ k} ≤
          (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
            {ω | ExactSupportSeparation (fun j => beta0 k j + ω j)
              (universalThresh n p δ k) (S k)} := by
    filter_upwards [hsub] with k hs
    exact measureReal_mono hs
  have hSep_le_one : ∀ k,
      (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real
          {ω | ExactSupportSeparation (fun j => beta0 k j + ω j)
            (universalThresh n p δ k) (S k)} ≤ 1 := by
    intro k
    haveI : IsProbabilityMeasure
        (iidInactiveGaussianMeasure (n k) (p k) (hn k)) :=
      iidInactiveGaussianMeasure_isProbability (n k) (p k) (hn k)
    calc
      _ ≤ (iidInactiveGaussianMeasure (n k) (p k) (hn k)).real Set.univ :=
        measureReal_mono (Set.subset_univ _)
      _ = 1 := by rw [probReal_univ]
  have hTend :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hErr tendsto_const_nhds hle
      (Eventually.of_forall hSep_le_one)
  refine (tendsto_congr fun k => ?_).mpr hTend
  simp [hS_eq k, ExactSupportSeparation]

end OracleLasso.EndogenousSeparationGaussian
