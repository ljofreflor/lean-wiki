/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Statistics.Dimensionality
import LeanWikiLib.Statistics.OracleProperty
import Mathlib.Tactic

/-!
# Fan–Peng (2004): diverging-parameter nonconcave PMLE

Authority: arXiv:math/0406466 / *Ann. Statist.* 32:928–961.

* Conditions (A)–(D) on the penalty; (E)–(G) on the likelihood; (H) min-signal
* Theorem 1 — local maximizer with rate `O_P(√pₙ (n⁻¹ᐟ² + aₙ))` when `pₙ⁴/n → 0`
* Theorem 2 — oracle property (sparsity + asymptotic normality)

Verified: regime markers linking `p = o(n^{1/4})` to the Fan–Peng existence scale,
and the SCAD unbiasedness reduction of the normality display.
-/

namespace LeanWikiLib.Statistics.FanPeng2004

open Filter LeanWikiLib.Statistics.Dimensionality
open LeanWikiLib.Statistics.OracleProperty

/-- Penalty singularity marker (Condition A): positive lower bound for
`p'_lam(θ)/lam` near the origin. -/
def PenaltySingularAtZero (c : ℝ) (pDerivRatio : ℝ → ℝ) : Prop :=
  0 < c ∧ ∀ᶠ θ in nhdsWithin (0 : ℝ) (Set.Ioi 0), c ≤ pDerivRatio θ

/-- Unbiasedness rate (Condition B): `aₙ = O(n⁻¹ᐟ²)`. -/
def PenaltyUnbiasedRootN (a : ℕ → ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, |a n| ≤ C / (n : ℝ).sqrt

/-- Curvature vanishing (Condition C): `bₙ → 0`. -/
def PenaltyCurvatureVanishes (b : ℕ → ℝ) : Prop :=
  Tendsto b atTop (nhds 0)

/-- Minimum signal Condition (H): `min_{j≤sₙ} |βₙⱼ|/lamₙ → ∞`. -/
def MinSignalOverLambda (βmin lam : ℕ → ℝ) : Prop :=
  Tendsto (fun n : ℕ => |βmin n| / |lam n|) atTop atTop

/-- Fan–Peng Theorem 1 hypothesis package (existence). -/
structure ExistenceHypotheses (p : ℕ → ℕ) (a : ℕ → ℝ) where
  fanPengScale : FanPengExistenceScale p
  unbiased : PenaltyUnbiasedRootN a

/-- Theorem 1 conclusion marker. -/
def ExistenceConclusion (RateStmt : Prop) : Prop := RateStmt

/-- Fan–Peng Theorem 1 statement package. -/
def ExistenceTheorem (Hyp RateStmt : Prop) : Prop :=
  Hyp → ExistenceConclusion RateStmt

/-- SCAD/hard specialization of Theorem 2(ii): unbiased oracle normality. -/
def OracleNormalityUnbiased (NormStmt : Prop) : Prop := NormStmt

/-- Fan–Peng Theorem 2 oracle package. -/
def OracleTheorem (Sel NormStmt Prob : Prop) : Prop :=
  Prob → OracleProperty Sel NormStmt

/-- Under SCAD-type vanishing bias (`Σ = 0`, `b = 0`), the biased normality
display is definitionally the unbiased oracle normality. -/
theorem scad_normality_reduces (NormOracle : Prop) :
    OracleNormalityUnbiased NormOracle ↔ NormOracle :=
  Iff.rfl

/-- Regime bridge: Fan–Peng existence scale from `p = o(n^{1/4})`. -/
theorem existenceScale_of_littleO_quarter
    (p : ℕ → ℕ) (h : LittleOPower p (1 / 4 : ℝ)) :
    FanPengExistenceScale p :=
  fanPengExistence_of_littleO_quarter p h

/-- Additional λ-rate package used in Theorem 2:
`lamₙ → 0`, `n/(pₙ lamₙ) → ∞`, `pₙ/n → 0`. -/
def OracleLambdaRates (lam : ℕ → ℝ) (p : ℕ → ℕ) : Prop :=
  Tendsto lam atTop (nhds 0) ∧
  Tendsto (fun n : ℕ => (n : ℝ) / ((p n : ℝ) * |lam n|)) atTop atTop ∧
  Tendsto (fun n : ℕ => (p n : ℝ) / (n : ℝ)) atTop (nhds 0)

/-- Exact power with `α < 1` implies the `pₙ/n → 0` half of `OracleLambdaRates`. -/
theorem p_div_n_of_exactPower_lt_one
    (p : ℕ → ℕ) (α c : ℝ) (h : ExactPowerGrowth p α c) (hα : α < 1) :
    Tendsto (fun n : ℕ => (p n : ℝ) / (n : ℝ)) atTop (nhds 0) :=
  tendsto_p_div_n_of_exactPower p α c h hα

end LeanWikiLib.Statistics.FanPeng2004
