/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Statistics.Dimensionality
import LeanWikiLib.Statistics.HighDimWeights
import LeanWikiLib.Statistics.PartialOrthogonality
import LeanWikiLib.Statistics.OraclePenaltyConditions
import Mathlib.Tactic

/-!
# Diverging-dimensionality regimes for glm-oracle

Imports LeanWiki regime markers and HD weight conditions. Distinguishes:

* Fixed `p`
* `pₙ = o(√n)`, `pₙ ≍ √n`, `√(n log p) ≪ p ≪ n`, `p ≍ n`, `p ≫ n`
* Upper bounds `p = o(n^α)` vs exact rates `p ≍ n^α`

The candidate learning window `√(n log pₙ) ≪ pₙ ≪ n` (equivalently
`1/2 < α < 1` under `p ≍ n^α`) is a **research hypothesis**, not a theorem.

Oracle properties ≠ oracle inequalities.
-/

namespace OracleLasso.Dimensionality

open LeanWikiLib.Statistics
open LeanWikiLib.Statistics.Dimensionality
open Filter Real

/-- Project wrapper: Fan–Peng existence scale. -/
abbrev FanPengScale := FanPengExistenceScale

/-- Project wrapper: Zou–Zhang polynomial growth. -/
abbrev ZouZhangScale := ZouZhangPolynomial

/-- Project wrapper: Fan–Lv logarithmic NP-dimensionality. -/
abbrev FanLvScale := FanLvLogDim

/-- Candidate hyperparameter-learning window (hypothesis). -/
abbrev LearningWindow := CandidateLearningWindow

/-- HD weight oracle for total-likelihood EM weights. -/
abbrev HdWeightOracle := WeightOracleConditionHD

/-- Fixed support size with diverging ambient dimension. -/
def FixedSupportDivergingAmbient (s : ℕ) (p : ℕ → ℕ) : Prop :=
  Tendsto (fun n : ℕ => (p n : ℝ)) atTop atTop ∧
    ∀ n, s ≤ p n

/-- Exact power in the candidate window: `p ≍ n^α` with `1/2 < α < 1`. -/
def ExactPowerInLearningWindow (p : ℕ → ℕ) (α c : ℝ) : Prop :=
  ExactPowerGrowth p α c ∧ (1 / 2 : ℝ) < α ∧ α < 1

/-- Exact power in the Fan–Peng existence regime: `α < 1/4`. -/
def ExactPowerInFanPeng (p : ℕ → ℕ) (α c : ℝ) : Prop :=
  ExactPowerGrowth p α c ∧ α < (1 / 4 : ℝ)

/-- Pointwise: `p / n^{1/4} = (p / n^α) · n^(α − 1/4)`. -/
theorem p_div_n_quarter_eq_scaled (p n : ℕ) (α : ℝ) (hn : 0 < n) :
    (p : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) =
      ((p : ℝ) / (n : ℝ) ^ α) * (n : ℝ) ^ (α - 1 / 4) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnne : (n : ℝ) ≠ 0 := hn0.ne'
  have hpow : (n : ℝ) ^ α / (n : ℝ) ^ (1 / 4 : ℝ) = (n : ℝ) ^ (α - 1 / 4) :=
    (Real.rpow_sub hn0 α (1 / 4 : ℝ)).symm
  calc
    (p : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)
        = ((p : ℝ) / (n : ℝ) ^ α) *
            ((n : ℝ) ^ α / (n : ℝ) ^ (1 / 4 : ℝ)) := by
          field_simp [hnne]
    _ = ((p : ℝ) / (n : ℝ) ^ α) * (n : ℝ) ^ (α - 1 / 4) := by rw [hpow]

/-- Exact power below Fan–Peng implies the Fan–Peng existence scale. -/
theorem fanPeng_of_exactPower_lt_quarter
    (p : ℕ → ℕ) (α c : ℝ) (h : ExactPowerInFanPeng p α c) :
    FanPengExistenceScale p := by
  have hα : α < (1 / 4 : ℝ) := h.2
  have hneg : 0 < (1 / 4 : ℝ) - α := sub_pos.mpr hα
  have hpowReal : Tendsto (fun x : ℝ => x ^ (-((1 / 4 : ℝ) - α))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hneg
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (α - 1 / 4)) atTop (nhds 0) := by
    have : Tendsto (fun n : ℕ => (n : ℝ) ^ (-((1 / 4 : ℝ) - α))) atTop (nhds 0) :=
      hpowReal.comp tendsto_natCast_atTop_atTop
    convert this using 1
    ext n; ring_nf
  have hprod :
      Tendsto (fun n : ℕ =>
        ((p n : ℝ) / (n : ℝ) ^ α) * (n : ℝ) ^ (α - 1 / 4)) atTop (nhds (c * 0)) :=
    h.1.2.mul hpow
  simp only [mul_zero] at hprod
  have hlittle : LittleOPower p (1 / 4 : ℝ) := by
    refine Tendsto.congr' ?_ hprod
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact (p_div_n_quarter_eq_scaled (p n) n α hn).symm
  exact fanPengExistence_of_littleO_quarter p hlittle

/-- Under exact power growth with `α < 1`, ambient dimension is `o(n)`. -/
theorem o_n_of_exactPower_lt_one
    (p : ℕ → ℕ) (α c : ℝ) (h : ExactPowerGrowth p α c) (hα : α < 1) :
    Tendsto (fun n : ℕ => (p n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
  tendsto_p_div_n_of_exactPower p α c h hα

/-- Exact power in the candidate window implies `p = o(n)`. -/
theorem learningWindow_o_n_of_exactPower
    (p : ℕ → ℕ) (α c : ℝ) (h : ExactPowerInLearningWindow p α c) :
    Tendsto (fun n : ℕ => (p n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
  o_n_of_exactPower_lt_one p α c h.1 h.2.2

end OracleLasso.Dimensionality
