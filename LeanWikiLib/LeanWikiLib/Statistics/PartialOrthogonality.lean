/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Statistics.DesignConditions
import Mathlib.Tactic

/-!
# Partial orthogonality, irrepresentable markers, and pilot zero-consistency

* Huang–Ma–Zhang (2008): partial orthogonality for zero-consistent marginal
  pilots when `pₙ ≫ n`.
* Irrepresentable / weighted irrepresentable markers for selection consistency.
* Minimum signal strength.

Design predicates only; probabilistic consequences are project-level.
-/

namespace LeanWikiLib.Statistics

open Finset
open DesignConditions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Partial orthogonality: inactive–active Gram entries uniformly small. -/
def PartialOrthogonality (Gram : Matrix ι ι ℝ) (S : Finset ι) (η : ℝ) : Prop :=
  ∀ j ∈ Sᶜ, ∀ k ∈ S, |Gram j k| ≤ η

/-- ℓ₁ irrepresentable marker using an explicit active inverse Gram action.
`α j` plays the role of `Σ_{SS}^{-1} Σ_{S j}` for inactive `j`. -/
def IrrepresentableOf (S : Finset ι) (α : ι → ι → ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ j ∈ Sᶜ, (∑ k ∈ S, |α j k|) ≤ 1 - κ

/-- Weighted irrepresentable marker for adaptive / coefficient-specific weights. -/
def WeightedIrrepresentableOf (S : Finset ι) (w : ι → ℝ)
    (α : ι → ι → ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ (∀ i, 0 < w i) ∧
    ∀ j ∈ Sᶜ, (∑ k ∈ S, |(w j)⁻¹ * w k * α j k|) ≤ 1 - κ

/-- Minimum signal strength on the active set. -/
def MinSignalStrength (β : ι → ℝ) (S : Finset ι) (d : ℝ) : Prop :=
  0 < d ∧ ∀ j ∈ S, d ≤ |β j|

/-- Deterministic pilot zero-consistency on inactive coordinates. -/
def PilotZeroOnInactive (βtilde : ι → ℝ) (S : Finset ι) : Prop :=
  ∀ j ∈ Sᶜ, βtilde j = 0

/-- Adaptive Lasso weights from a pilot (cap `M` when pilot is zero). -/
noncomputable def adaptiveWeight (βtilde : ι → ℝ) (M : ℝ) (j : ι) : ℝ :=
  if βtilde j = 0 then M else (|βtilde j|)⁻¹

set_option linter.unusedSectionVars false in
theorem adaptiveWeight_pos (βtilde : ι → ℝ) (M : ℝ) (hM : 0 < M) (j : ι) :
    0 < adaptiveWeight βtilde M j := by
  simp only [adaptiveWeight]
  split_ifs with h
  · exact hM
  · exact inv_pos.mpr (abs_pos.mpr h)

theorem adaptiveWeight_of_pilotZero
    (βtilde : ι → ℝ) (M : ℝ) (S : Finset ι)
    (hz : PilotZeroOnInactive βtilde S) (j : ι) (hj : j ∈ Sᶜ) :
    adaptiveWeight βtilde M j = M := by
  simp [adaptiveWeight, hz j hj]

/-- Under pilot zero-consistency, inactive adaptive weights equal the common cap. -/
theorem inactive_adaptiveWeights_eq_cap
    (βtilde : ι → ℝ) (M : ℝ) (S : Finset ι)
    (hz : PilotZeroOnInactive βtilde S) :
    ∀ j ∈ Sᶜ, adaptiveWeight βtilde M j = M :=
  fun j hj => adaptiveWeight_of_pilotZero βtilde M S hz j hj

end LeanWikiLib.Statistics
