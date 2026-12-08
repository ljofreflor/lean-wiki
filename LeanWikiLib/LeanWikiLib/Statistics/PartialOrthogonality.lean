/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Statistics.DesignConditions
import Mathlib.Tactic

/-!
# Partial orthogonality and pilot zero-consistency (HMZ)

HMZ rate zero-consistency is `rₙ max_{j∉S}|β̃ₙⱼ| = O_P(1)` with `rₙ → ∞`,
**not** exact recovery of zeros by the pilot.
-/

namespace LeanWikiLib.Statistics

open Finset Filter
open DesignConditions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def PartialOrthogonality (Gram : Matrix ι ι ℝ) (S : Finset ι) (η : ℝ) : Prop :=
  ∀ j ∈ Sᶜ, ∀ k ∈ S, |Gram j k| ≤ η

def IrrepresentableOf (S : Finset ι) (α : ι → ι → ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ j ∈ Sᶜ, (∑ k ∈ S, |α j k|) ≤ 1 - κ

def WeightedIrrepresentableOf (S : Finset ι) (w : ι → ℝ)
    (α : ι → ι → ℝ) (κ : ℝ) : Prop :=
  0 < κ ∧ (∀ i, 0 < w i) ∧
    ∀ j ∈ Sᶜ, (∑ k ∈ S, |(w j)⁻¹ * w k * α j k|) ≤ 1 - κ

def MinSignalStrength (β : ι → ℝ) (S : Finset ι) (d : ℝ) : Prop :=
  0 < d ∧ ∀ j ∈ S, d ≤ |β j|

/-- Deterministic idealization (exact zeros). -/
def PilotExactZeroOnInactive (βtilde : ι → ℝ) (S : Finset ι) : Prop :=
  ∀ j ∈ Sᶜ, βtilde j = 0

/-- Alias for existing call sites; prefer rate markers for HMZ semantics. -/
def PilotZeroOnInactive (βtilde : ι → ℝ) (S : Finset ι) : Prop :=
  PilotExactZeroOnInactive βtilde S

/-- HMZ rate marker: `r · maxInactive ≤ C` with `r > 0`. -/
def ZeroConsistencyRateMarker (rMaxInactive r C : ℝ) : Prop :=
  0 < r ∧ 0 ≤ C ∧ r * rMaxInactive ≤ C

def ZeroConsistencyRateSeq (r M : ℕ → ℝ) : Prop :=
  Tendsto r atTop atTop ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop, 0 ≤ M n ∧ r n * M n ≤ C

def ActivePilotSeparation (βtilde : ι → ℝ) (S : Finset ι) (δ : ℝ) : Prop :=
  0 < δ ∧ ∀ j ∈ S, δ ≤ |βtilde j|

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
  have h0 : βtilde j = 0 := hz j hj
  simp [adaptiveWeight, h0]

theorem inactive_adaptiveWeights_eq_cap
    (βtilde : ι → ℝ) (M : ℝ) (S : Finset ι)
    (hz : PilotZeroOnInactive βtilde S) :
    ∀ j ∈ Sᶜ, adaptiveWeight βtilde M j = M :=
  fun j hj => adaptiveWeight_of_pilotZero βtilde M S hz j hj

theorem maxInactive_le_of_zeroConsistencyRate
    (rMaxInactive r C : ℝ) (h : ZeroConsistencyRateMarker rMaxInactive r C) :
    rMaxInactive ≤ C / r := by
  have hr : 0 < r := h.1
  have : rMaxInactive * r ≤ C := by
    simpa [mul_comm] using h.2.2
  exact (le_div_iff₀ hr).mpr this

end LeanWikiLib.Statistics
