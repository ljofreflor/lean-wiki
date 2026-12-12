/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.OracleTransferProb
import LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
import Mathlib.Tactic

/-!
# Bridge from coefficient convergence to weight-region membership

If coordinate iterates `β_k → β*` and endogenous weights are
`λ_k = w(|β_k|)` for a fixed two-point mixer, then `λ_k → w(|β*|)`
coordinatewise. Positive selection margins at the limit weight then
discharge `EmWeightConcentrationHypothesis`, and Theorem VII transfers
support.

This reduces the remaining statistical obligation to proving that EM
produces such a convergent coefficient sequence (or a probabilistic
analogue). It does **not** inhabit the sample-size-indexed
`EmWeightConcentrationGoal` on an `IndexedSoftThresholdExperiment`, which
requires concentration of endogenous weights relative to the true support
`Sₙ` — not merely algorithmic agreement of two soft-threshold supports.
-/

namespace OracleLasso.EmWeightBridge

open OracleLasso.OracleTransferProb
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
open LeanWikiLib.Optimization.WeightedLassoStability
open Filter Topology Real

/-- Endogenous two-point weight from a coefficient. -/
noncomputable def weightOfCoef (L H q β : ℝ) : ℝ :=
  twoPointWeight L H q (abs β)

theorem tendsto_weightOfCoef_of_tendsto_coef
    (L H q : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (β : ℕ → ℝ) (βStar : ℝ)
    (hβ : Tendsto β atTop (𝓝 βStar)) :
    Tendsto (fun k => weightOfCoef L H q (β k)) atTop
      (𝓝 (weightOfCoef L H q βStar)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hK : 0 ≤ (H - L) ^ 2 / 4 := by positivity
  -- Choose δ so that Lip * δ < ε; if Lip = 0 any δ works.
  by_cases h0 : (H - L) ^ 2 / 4 = 0
  · -- Weight is constant in β
    filter_upwards with k
    have hwt : |weightOfCoef L H q (β k) - weightOfCoef L H q βStar| ≤
        ((H - L) ^ 2 / 4) * |abs (β k) - abs βStar| := by
      simpa [weightOfCoef] using
        twoPointWeight_lipschitz L H q hL hLH hq (abs (β k)) (abs βStar)
    have : |weightOfCoef L H q (β k) - weightOfCoef L H q βStar| = 0 := by
      have : 0 ≤ |abs (β k) - abs βStar| := abs_nonneg _
      nlinarith [hwt, h0]
    simpa [Real.dist_eq, this] using hε
  · have hKpos : 0 < (H - L) ^ 2 / 4 := lt_of_le_of_ne hK (Ne.symm h0)
    have hδ : 0 < ε / ((H - L) ^ 2 / 4) := div_pos hε hKpos
    have hβδ := Metric.tendsto_nhds.mp hβ (ε / ((H - L) ^ 2 / 4)) hδ
    filter_upwards [hβδ] with k hk
    have habs : |abs (β k) - abs βStar| ≤ |β k - βStar| :=
      abs_abs_sub_abs_le_abs_sub _ _
    have hwt : |weightOfCoef L H q (β k) - weightOfCoef L H q βStar| ≤
        ((H - L) ^ 2 / 4) * |abs (β k) - abs βStar| := by
      simpa [weightOfCoef] using
        twoPointWeight_lipschitz L H q hL hLH hq (abs (β k)) (abs βStar)
    have hcomb :
        |weightOfCoef L H q (β k) - weightOfCoef L H q βStar| ≤
          ((H - L) ^ 2 / 4) * |β k - βStar| :=
      le_trans hwt (mul_le_mul_of_nonneg_left habs hK)
    have hdist : |β k - βStar| < ε / ((H - L) ^ 2 / 4) := by
      simpa [Real.dist_eq, abs_sub_comm] using hk
    have :
        ((H - L) ^ 2 / 4) * |β k - βStar| < ε := by
      have := mul_lt_mul_of_pos_left hdist hKpos
      rwa [mul_div_cancel₀ _ hKpos.ne'] at this
    have hlt := lt_of_le_of_lt hcomb this
    simpa [Real.dist_eq] using hlt

/-- Fixed mixer + coefficient convergence ⇒ weight concentration hypothesis. -/
theorem emWeightConcentrationHypothesis_of_coef_tendsto
    {p : ℕ} (n L H q : ℝ) (β : ℕ → Fin p → ℝ) (βStar Z : Fin p → ℝ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hβ : ∀ j, Tendsto (fun k => β k j) atTop (𝓝 (βStar j)))
    (hpos : ∀ j,
      0 < selectionMargin n (weightOfCoef L H q (βStar j)) (Z j)) :
    EmWeightConcentrationHypothesis n
      (fun k j => weightOfCoef L H q (β k j))
      (fun j => weightOfCoef L H q (βStar j)) Z := by
  refine ⟨hpos, fun j => ?_⟩
  exact tendsto_weightOfCoef_of_tendsto_coef L H q hL hLH hq
    (fun k => β k j) (βStar j) (hβ j)

/-- Deterministic Lipschitz transfer: uniform pilot/magnitude error
`≤ ε` implies uniform two-point weight error `≤ ((H−L)²/4)·ε`. -/
theorem uniformWeightError_le_of_uniformPilotError
    {p : ℕ} (L H q : ℝ) (tStar tHat : Fin p → ℝ) (ε : ℝ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hε : ∀ j, |tHat j - tStar j| ≤ ε) :
    ∀ j, |twoPointWeight L H q (tHat j) - twoPointWeight L H q (tStar j)| ≤
      ((H - L) ^ 2 / 4) * ε := by
  intro j
  have hlip :=
    twoPointWeight_lipschitz L H q hL hLH hq (tHat j) (tStar j)
  have hK : 0 ≤ (H - L) ^ 2 / 4 := by positivity
  exact le_trans hlip (mul_le_mul_of_nonneg_left (hε j) hK)

/-- If the pilot error is below `Δ / Lip` (with `Lip = (H−L)²/4 > 0`),
the uniform weight error is strictly below `Δ`. -/
theorem uniformWeightError_lt_of_uniformPilotError_div
    {p : ℕ} (L H q : ℝ) (tStar tHat : Fin p → ℝ) (Δ : ℝ)
    (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hLip : 0 < (H - L) ^ 2 / 4) (_hΔ : 0 < Δ)
    (hε : ∀ j, |tHat j - tStar j| < Δ / ((H - L) ^ 2 / 4)) :
    ∀ j, |twoPointWeight L H q (tHat j) - twoPointWeight L H q (tStar j)| < Δ := by
  intro j
  have hlip :=
    twoPointWeight_lipschitz L H q hL hLH hq (tHat j) (tStar j)
  have hmul :
      ((H - L) ^ 2 / 4) * |tHat j - tStar j| < Δ := by
    have := mul_lt_mul_of_pos_left (hε j) hLip
    rwa [mul_div_cancel₀ _ hLip.ne'] at this
  exact lt_of_le_of_lt hlip hmul

/-- Corollary: support transfer under coefficient convergence to a
positive-margin two-point weight. -/
theorem eventually_support_eq_of_coef_tendsto
    {p : ℕ} (n L H q : ℝ) (β : ℕ → Fin p → ℝ) (βStar Z : Fin p → ℝ)
    (hn : 0 < n) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hStar : ∀ j, 0 ≤ weightOfCoef L H q (βStar j))
    (hHat : ∀ k j, 0 ≤ weightOfCoef L H q (β k j))
    (hβ : ∀ j, Tendsto (fun k => β k j) atTop (𝓝 (βStar j)))
    (hpos : ∀ j,
      0 < selectionMargin n (weightOfCoef L H q (βStar j)) (Z j)) :
    ∀ᶠ k in atTop, ∀ j,
      (orthogonalMap n (weightOfCoef L H q (β k j)) (Z j) = 0 ↔
        orthogonalMap n (weightOfCoef L H q (βStar j)) (Z j) = 0) :=
  eventually_support_eq_of_emWeightConcentration n
    (fun j => weightOfCoef L H q (βStar j)) Z
    (fun k j => weightOfCoef L H q (β k j))
    hn hStar hHat
    (emWeightConcentrationHypothesis_of_coef_tendsto n L H q β βStar Z
      hL hLH hq hβ hpos)

end OracleLasso.EmWeightBridge
