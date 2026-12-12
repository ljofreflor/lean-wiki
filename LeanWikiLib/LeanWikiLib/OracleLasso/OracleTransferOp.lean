/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.OracleTransferMeasure
import Mathlib.Tactic

/-!
# Sufficient statistical condition for admissible-region membership

If the uniform weight error is eventually smaller than a positive margin
lower bound with probability → 1, then
`P(λ̂ ∈ AdmissibleWeightRegion) → 1`.

Combined with `tendsto_prob_supportEq_of_tendsto_prob_admissible`, this yields
support oracle transfer in probability from an `o_p`-type weight-error
hypothesis — still without requiring pathwise deterministic `λ̂ → λ*`.

Inhabiting the error hypothesis for EM/EB remains open.
-/

namespace OracleLasso.OracleTransferOp

open OracleLasso.OracleTransfer
open OracleLasso.OracleTransferMeasure
open LeanWikiLib.Optimization.WeightedLassoStability
open MeasureTheory Filter Topology Set

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Event: uniform weight error below a fixed slack `Δ`. -/
def uniformErrorEvent {p : ℕ} (lamStar : Fin p → ℝ) (lamHat : Ω → Fin p → ℝ)
    (Δ : ℝ) : Set Ω :=
  {ω | ∀ j, |lamHat ω j - lamStar j| < Δ}

/-- Pathwise: uniform error below every selection margin ⇒ admissible. -/
theorem subset_admissible_of_uniformError
    {p : ℕ} (n : ℝ) (lamStar Z : Fin p → ℝ) (lamHat : Ω → Fin p → ℝ) (Δ : ℝ)
    (hmar : ∀ j, Δ ≤ selectionMargin n (lamStar j) (Z j)) :
    uniformErrorEvent lamStar lamHat Δ ⊆
      admissibleEvent n lamStar Z lamHat := by
  intro ω hω j
  exact lt_of_lt_of_le (hω j) (hmar j)

theorem measure_admissible_ge_uniformError
    {p : ℕ} (μ : Measure Ω) (n : ℝ) (lamStar Z : Fin p → ℝ)
    (lamHat : Ω → Fin p → ℝ) (Δ : ℝ)
    (hmar : ∀ j, Δ ≤ selectionMargin n (lamStar j) (Z j)) :
    μ (uniformErrorEvent lamStar lamHat Δ) ≤
      μ (admissibleEvent n lamStar Z lamHat) :=
  measure_mono (subset_admissible_of_uniformError n lamStar Z lamHat Δ hmar)

/-- If `P(‖λ̂−λ*‖_∞ < Δ_n) → 1` and `Δ_n` is below all selection margins,
then `P(admissible) → 1`. -/
theorem tendsto_prob_admissible_of_tendsto_prob_uniformError
    {p : ℕ} (μ : ℕ → Measure Ω)
    [∀ k, IsProbabilityMeasure (μ k)]
    (n : ℕ → ℝ) (lamStar : ℕ → Fin p → ℝ) (Z : ℕ → Fin p → ℝ)
    (lamHat : ℕ → Ω → Fin p → ℝ) (Δ : ℕ → ℝ)
    (hmar : ∀ k j, Δ k ≤ selectionMargin (n k) (lamStar k j) (Z k j))
    (herr :
      Tendsto (fun k => (μ k).real
          (uniformErrorEvent (lamStar k) (lamHat k) (Δ k)))
        atTop (𝓝 1)) :
    Tendsto (fun k => (μ k).real
        (admissibleEvent (n k) (lamStar k) (Z k) (lamHat k)))
      atTop (𝓝 1) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le herr tendsto_const_nhds ?_ ?_
  · intro k
    exact ENNReal.toReal_mono (measure_ne_top _ _)
      (measure_admissible_ge_uniformError (μ k) (n k) (lamStar k) (Z k)
        (lamHat k) (Δ k) (hmar k))
  · intro k
    exact measureReal_le_one

/-- Combined: uniform-error concentration ⇒ support-equality concentration. -/
theorem tendsto_prob_supportEq_of_tendsto_prob_uniformError
    {p : ℕ} (μ : ℕ → Measure Ω)
    [∀ k, IsProbabilityMeasure (μ k)]
    (n : ℕ → ℝ) (lamStar : ℕ → Fin p → ℝ) (Z : ℕ → Fin p → ℝ)
    (lamHat : ℕ → Ω → Fin p → ℝ) (Δ : ℕ → ℝ)
    (hn : ∀ k, 0 < n k)
    (hStar : ∀ k j, 0 ≤ lamStar k j)
    (hHat : ∀ k ω j, 0 ≤ lamHat k ω j)
    (hmar : ∀ k j, Δ k ≤ selectionMargin (n k) (lamStar k j) (Z k j))
    (herr :
      Tendsto (fun k => (μ k).real
          (uniformErrorEvent (lamStar k) (lamHat k) (Δ k)))
        atTop (𝓝 1)) :
    Tendsto (fun k => (μ k).real
        (supportEqEvent (n k) (lamStar k) (Z k) (lamHat k)))
      atTop (𝓝 1) :=
  tendsto_prob_supportEq_of_tendsto_prob_admissible μ n lamStar Z lamHat hn
    hStar hHat
    (tendsto_prob_admissible_of_tendsto_prob_uniformError μ n lamStar Z lamHat
      Δ hmar herr)

end OracleLasso.OracleTransferOp
