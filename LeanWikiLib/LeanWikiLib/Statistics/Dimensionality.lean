/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Tactic

/-!
# Asymptotic dimensionality regimes

Growth relations between sample size `n` and ambient dimension `pₙ` used by
Fan–Peng (2004), Zou–Zhang (2009), Fan–Lv (2011), Huang–Ma–Zhang (2008).

Regime **definitions**, not oracle theorems. Distinguish `pₙ = o(n^α)` from
`pₙ ≍ n^α`.
-/

namespace LeanWikiLib.Statistics.Dimensionality

open Filter Real

abbrev DimSeq := ℕ → ℕ

/-- Eventual positivity of ambient dimension (avoids `/ pₙ` singularities). -/
def EventuallyPositive (p : DimSeq) : Prop :=
  ∀ᶠ n in atTop, 0 < p n

/-- Exact power growth: `pₙ / n^α → c` for some `c > 0`. -/
def ExactPowerGrowth (p : DimSeq) (α c : ℝ) : Prop :=
  0 < c ∧ Tendsto (fun n : ℕ => (p n : ℝ) / (n : ℝ) ^ α) atTop (nhds c)

/-- Asymptotic equivalence `pₙ ≍ n^α`: positive limit of the ratio (same as
`ExactPowerGrowth`). Prefer this name when stating `p ≍ n^α` without naming `c`. -/
def AsymptoticPowerEquiv (p : DimSeq) (α : ℝ) : Prop :=
  ∃ c : ℝ, ExactPowerGrowth p α c

/-- Little-o power bound: `pₙ / n^α → 0`. -/
def LittleOPower (p : DimSeq) (α : ℝ) : Prop :=
  Tendsto (fun n : ℕ => (p n : ℝ) / (n : ℝ) ^ α) atTop (nhds 0)

/-- Big-O power bound: `pₙ = O(n^α)`. -/
def BigOPower (p : DimSeq) (α : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, (p n : ℝ) ≤ C * (n : ℝ) ^ α

/-- Fan–Peng (2004) **existence** scale (Theorem 1): `pₙ⁴ / n → 0`.
Distinct from the oracle theorem, which additionally needs `λₙ → 0`,
`n/(pₙ λₙ) → ∞`, and `pₙ/n → 0`. -/
def FanPengExistenceScale (p : DimSeq) : Prop :=
  Tendsto (fun n : ℕ => (p n : ℝ) ^ 4 / (n : ℝ)) atTop (nhds 0)

/-- Fan–Peng oracle ambient condition: `pₙ / n → 0` (part of Theorem 2). -/
def FanPengOracleAmbient (p : DimSeq) : Prop :=
  Tendsto (fun n : ℕ => (p n : ℝ) / (n : ℝ)) atTop (nhds 0)

/-- Zou–Zhang (2009): `pₙ = O(n^ν)` with `0 ≤ ν < 1`. -/
def ZouZhangPolynomial (p : DimSeq) (ν : ℝ) : Prop :=
  0 ≤ ν ∧ ν < 1 ∧ BigOPower p ν

/-- Fan–Lv (2011) NP-dimensionality: `log pₙ = O(n^α)`, `α ∈ (0,1)`. -/
def FanLvLogDim (p : DimSeq) (α : ℝ) : Prop :=
  0 < α ∧ α < 1 ∧
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
      Real.log ((max (p n) 2 : ℕ) : ℝ) ≤ C * (n : ℝ) ^ α

/-- Candidate glm-oracle learning window (hypothesis):
`√(n log pₙ) ≪ pₙ ≪ n`. For `pₙ ≍ n^α` this is `1/2 < α < 1`.
Requires eventual positivity so the ratio is well-defined. -/
def CandidateLearningWindow (p : DimSeq) : Prop :=
  EventuallyPositive p ∧
  Tendsto (fun n : ℕ =>
      (n : ℝ).sqrt * (Real.log ((max (p n) 2 : ℕ) : ℝ)).sqrt / (p n : ℝ))
    atTop (nhds 0) ∧
  FanPengOracleAmbient p

/-- Exact power growth with `c > 0` implies eventual positivity of `p`. -/
theorem eventuallyPositive_of_exactPower
    (p : DimSeq) (α c : ℝ) (h : ExactPowerGrowth p α c) :
    EventuallyPositive p := by
  have hc := h.1
  have htend := h.2
  have hpos : ∀ᶠ n in atTop, 0 < (p n : ℝ) / (n : ℝ) ^ α := by
    have : ∀ᶠ x in nhds c, 0 < x := eventually_gt_nhds hc
    exact htend.eventually this
  filter_upwards [hpos, eventually_gt_atTop 0] with n hp hn
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hden : 0 < (n : ℝ) ^ α := Real.rpow_pos_of_pos hn0 _
  have : 0 < (p n : ℝ) := (div_pos_iff_of_pos_right hden).mp hp
  exact_mod_cast this

/-- Identity used in Fan–Peng scale comparisons. -/
theorem rpow_quarter_pow_four (n : ℝ) (hn : 0 ≤ n) :
    (n ^ (1 / 4 : ℝ)) ^ 4 = n := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hn]
  norm_num

/-- Algebraic rewriting of the Fan–Peng quotient. -/
theorem fanPeng_quot_eq (p n : ℕ) :
    (p : ℝ) ^ 4 / (n : ℝ) =
      ((p : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  rw [div_pow]
  congr 1
  exact (rpow_quarter_pow_four (n : ℝ) hn0).symm

/-- Pointwise identity: `p/n = (p/n^α) · n^(α−1)` for `n > 0`. -/
theorem p_div_n_eq_scaled (p n : ℕ) (α : ℝ) (hn : 0 < n) :
    (p : ℝ) / (n : ℝ) =
      ((p : ℝ) / (n : ℝ) ^ α) * (n : ℝ) ^ (α - 1) := by
  have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hnne : (n : ℝ) ≠ 0 := hn0.ne'
  have hpow : (n : ℝ) ^ α / (n : ℝ) = (n : ℝ) ^ (α - 1) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hn0]
    ring_nf
  calc
    (p : ℝ) / (n : ℝ)
        = ((p : ℝ) / (n : ℝ) ^ α) * ((n : ℝ) ^ α / (n : ℝ)) := by
          field_simp [hnne]
    _ = ((p : ℝ) / (n : ℝ) ^ α) * (n : ℝ) ^ (α - 1) := by rw [hpow]

/-- Fan–Peng scale from `pₙ = o(n^{1/4})`. -/
theorem fanPengExistence_of_littleO_quarter
    (p : DimSeq) (h : LittleOPower p (1 / 4 : ℝ)) :
    FanPengExistenceScale p := by
  have hpow :
      Tendsto (fun n : ℕ => ((p n : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ)) ^ 4)
        atTop (nhds 0) := by
    simpa using (h.pow (4 : ℕ))
  exact Tendsto.congr (fun n => (fanPeng_quot_eq (p n) n).symm) hpow

/-- Exact power with `α < 1` implies `pₙ / n → 0`. -/
theorem tendsto_p_div_n_of_exactPower
    (p : DimSeq) (α c : ℝ) (h : ExactPowerGrowth p α c) (hα : α < 1) :
    Tendsto (fun n : ℕ => (p n : ℝ) / (n : ℝ)) atTop (nhds 0) := by
  have hneg : 0 < 1 - α := sub_pos.mpr hα
  have hpowReal : Tendsto (fun x : ℝ => x ^ (-(1 - α))) atTop (nhds 0) :=
    tendsto_rpow_neg_atTop hneg
  have hpow : Tendsto (fun n : ℕ => (n : ℝ) ^ (α - 1)) atTop (nhds 0) := by
    have : Tendsto (fun n : ℕ => (n : ℝ) ^ (-(1 - α))) atTop (nhds 0) :=
      hpowReal.comp tendsto_natCast_atTop_atTop
    convert this using 1
    ext n
    ring_nf
  have hprod :
      Tendsto (fun n : ℕ =>
        ((p n : ℝ) / (n : ℝ) ^ α) * (n : ℝ) ^ (α - 1)) atTop (nhds (c * 0)) :=
    h.2.mul hpow
  simp only [mul_zero] at hprod
  refine Tendsto.congr' ?_ hprod
  filter_upwards [eventually_gt_atTop 0] with n hn
  exact (p_div_n_eq_scaled (p n) n α hn).symm

end LeanWikiLib.Statistics.Dimensionality
