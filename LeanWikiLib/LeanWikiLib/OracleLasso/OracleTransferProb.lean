/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.OracleTransfer
import LeanWikiLib.OracleLasso.OracleTransferMeasure
import Mathlib.Topology.Constructions
import Mathlib.Tactic

/-!
# Sufficient conditions for entering the admissible weight region

Deterministic / filter packaging of Theorem VII:
if endogenous weights converge coordinatewise to a reference with strictly
positive selection margins, they eventually lie in the admissible region,
hence inherit the reference soft-threshold support.

This does **not** prove that EM weights converge; it isolates the exact
statistical obligation that remains.
-/

namespace OracleLasso.OracleTransferProb

open OracleLasso.OracleTransfer
open LeanWikiLib.Optimization.WeightedLassoStability
open Filter Topology

/-- Uniform weight error below the minimal selection margin implies membership. -/
theorem mem_admissible_of_uniform_error
    {p : ℕ} (n : ℝ) (lamStar lamHat Z : Fin p → ℝ) (Δ : ℝ)
    (_hΔ : 0 < Δ)
    (hmar : ∀ j, Δ ≤ selectionMargin n (lamStar j) (Z j))
    (herr : ∀ j, abs (lamHat j - lamStar j) < Δ) :
    lamHat ∈ AdmissibleWeightRegion n lamStar Z := by
  intro j
  exact lt_of_lt_of_le (herr j) (hmar j)

/-- Finite-dimensional eventual membership under pointwise convergence to a
reference with positive margins (fixed design scores / pilots). -/
theorem eventually_mem_admissible_of_tendsto
    {p : ℕ} (n : ℝ) (lamStar Z : Fin p → ℝ) (lamHat : ℕ → Fin p → ℝ)
    (hpos : ∀ j, 0 < selectionMargin n (lamStar j) (Z j))
    (hconv : ∀ j, Tendsto (fun k => lamHat k j) atTop (𝓝 (lamStar j))) :
    ∀ᶠ k in atTop, lamHat k ∈ AdmissibleWeightRegion n lamStar Z := by
  -- For each j, eventually |lamHat_k(j) - lamStar(j)| < margin_j
  have hj : ∀ j, ∀ᶠ k in atTop,
      abs (lamHat k j - lamStar j) < selectionMargin n (lamStar j) (Z j) := by
    intro j
    have hnhds :=
      Metric.tendsto_nhds.mp (hconv j)
        (selectionMargin n (lamStar j) (Z j)) (hpos j)
    refine hnhds.mono fun k hk => ?_
    simpa [Real.dist_eq, abs_sub_comm] using hk
  -- Finite intersection over Fin p
  have hAll := Filter.eventually_all.mpr hj
  exact hAll.mono fun k hk j => hk j

/-- Corollary: eventual support equality with the reference. -/
theorem eventually_support_eq_of_tendsto
    {p : ℕ} (n : ℝ) (lamStar Z : Fin p → ℝ) (lamHat : ℕ → Fin p → ℝ)
    (hn : 0 < n)
    (hStar : ∀ j, 0 ≤ lamStar j)
    (hHat : ∀ k j, 0 ≤ lamHat k j)
    (hpos : ∀ j, 0 < selectionMargin n (lamStar j) (Z j))
    (hconv : ∀ j, Tendsto (fun k => lamHat k j) atTop (𝓝 (lamStar j))) :
    ∀ᶠ k in atTop, ∀ j,
      (orthogonalMap n (lamHat k j) (Z j) = 0 ↔
        orthogonalMap n (lamStar j) (Z j) = 0) := by
  have hmem := eventually_mem_admissible_of_tendsto n lamStar Z lamHat hpos hconv
  exact hmem.mono fun k hk j =>
    support_eq_of_mem_admissible n lamStar (lamHat k) Z hn hStar (hHat k) hk j

/-- Deterministic hypothesis that closes the transfer once inhabited:
weights converge coordinatewise to a positive-margin reference.
EM/EB must still be shown to produce such a sequence (in probability). -/
def EmWeightConcentrationHypothesis {p : ℕ} (n : ℝ)
    (lamHat : ℕ → Fin p → ℝ) (lamStar Z : Fin p → ℝ) : Prop :=
  (∀ j, 0 < selectionMargin n (lamStar j) (Z j)) ∧
  (∀ j, Tendsto (fun k => lamHat k j) atTop (𝓝 (lamStar j)))

theorem eventually_support_eq_of_emWeightConcentration
    {p : ℕ} (n : ℝ) (lamStar Z : Fin p → ℝ) (lamHat : ℕ → Fin p → ℝ)
    (hn : 0 < n)
    (hStar : ∀ j, 0 ≤ lamStar j)
    (hHat : ∀ k j, 0 ≤ lamHat k j)
    (h : EmWeightConcentrationHypothesis n lamHat lamStar Z) :
    ∀ᶠ k in atTop, ∀ j,
      (orthogonalMap n (lamHat k j) (Z j) = 0 ↔
        orthogonalMap n (lamStar j) (Z j) = 0) :=
  eventually_support_eq_of_tendsto n lamStar Z lamHat hn hStar hHat h.1 h.2

/-- Deterministic filter marker retained for algorithmic EM sequences
(iteration index `k`, fixed pilot). The probabilistic sample-size-indexed
obligation tied to the true support is
`OracleTransferMeasure.EmWeightConcentrationGoal` on an
`IndexedSoftThresholdExperiment`. -/
abbrev EmWeightConcentrationGoal
    {Ω : Type*} [MeasurableSpace Ω]
    (exp : OracleLasso.OracleTransferMeasure.IndexedSoftThresholdExperiment Ω) :
    Prop :=
  OracleLasso.OracleTransferMeasure.EmWeightConcentrationGoal exp

end OracleLasso.OracleTransferProb
