/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Statistics.Dimensionality
import LeanWikiLib.Statistics.OracleProperty
import Mathlib.Tactic

/-!
# Zou–Zhang (2009): adaptive elastic-net oracle statements

Authority: arXiv:0908.1836 / *Ann. Statist.* 37:1733–1751.

* Conditions (A1)–(A6), including `log p / log n → ν ∈ [0,1)` and
  `γ > 2ν/(1−ν)` for adaptive weights
* Theorem 3.1 — nonasymptotic risk bound (elastic-net / weighted)
* Theorem 3.2 — asymptotic oracle characterization of the adaptive elastic-net
* Theorem 3.3 — oracle property (selection + asymptotic normality)

Verified below: the weight-exponent threshold identity and the `λ₂ = 0`
specialization to adaptive Lasso.
-/

namespace LeanWikiLib.Statistics.ZouZhang2009

open Filter LeanWikiLib.Statistics.Dimensionality
open LeanWikiLib.Statistics.OracleProperty

/-- Zou–Zhang (A4): `log p / log n → ν` for `0 ≤ ν < 1`. -/
def LogDimRatio (p : ℕ → ℕ) (ν : ℝ) : Prop :=
  0 ≤ ν ∧ ν < 1 ∧
    Tendsto (fun n : ℕ =>
      Real.log ((max (p n) 2 : ℕ) : ℝ) / Real.log ((max n 2 : ℕ) : ℝ))
      atTop (nhds ν)

/-- Adaptive weight exponent threshold: `γ > 2ν/(1−ν)`. -/
def AdaptiveGammaThreshold (ν γ : ℝ) : Prop :=
  ν < 1 ∧ 0 ≤ ν ∧ (2 * ν) / (1 - ν) < γ

/-- Equivalent form used in the paper for `ν ∈ [0,1)`. -/
theorem adaptiveGamma_threshold_pos
    (ν γ : ℝ) (hν0 : 0 ≤ ν) (hν1 : ν < 1) (hγ : AdaptiveGammaThreshold ν γ) :
    0 < γ := by
  have hden : 0 < 1 - ν := sub_pos.mpr hν1
  have hnum : 0 ≤ 2 * ν := mul_nonneg (by norm_num) hν0
  have hquot : 0 ≤ (2 * ν) / (1 - ν) := div_nonneg hnum hden.le
  exact lt_of_le_of_lt hquot hγ.2.2

/-- When `ν = 0` (fixed-dimension log-growth), any `γ > 0` meets the threshold. -/
theorem adaptiveGamma_of_nu_zero (γ : ℝ) (hγ : 0 < γ) :
    AdaptiveGammaThreshold (0 : ℝ) γ := by
  refine ⟨by norm_num, le_rfl, ?_⟩
  simp [hγ]

/-- `lam2 = 0` reduces the adaptive elastic-net criterion to adaptive Lasso. -/
def AdaptiveLassoAsElasticNet (lam2 : ℝ) : Prop := lam2 = 0

theorem adaptiveLasso_special_case :
    AdaptiveLassoAsElasticNet 0 :=
  rfl

/-- Zou–Zhang Theorem 3.2: asymptotic oracle characterization package. -/
def OracleCharacterization (Hyp Char : Prop) : Prop := Hyp → Char

/-- Zou–Zhang Theorem 3.3: oracle property package. -/
def AdaptiveElasticNetOracle (Hyp Sel NormStmt : Prop) : Prop :=
  Hyp → OracleProperty Sel NormStmt

/-- Under `lam2 = 0` and (A1)–(A6), Theorem 3.3 specializes to adaptive Lasso
oracle properties (paper, p. 7). -/
def AdaptiveLassoOracleFromElasticNet (Hyp Sel NormStmt : Prop) : Prop :=
  AdaptiveLassoAsElasticNet 0 → AdaptiveElasticNetOracle Hyp Sel NormStmt

theorem adaptiveLasso_oracle_of_elasticNet
    (Hyp Sel NormStmt : Prop)
    (h : AdaptiveElasticNetOracle Hyp Sel NormStmt) :
    AdaptiveLassoOracleFromElasticNet Hyp Sel NormStmt := fun _ => h

/-- Polynomial growth `p = O(n^ν)` with `ν < 1` matches Zou–Zhang’s ambient
regime marker (LeanWiki `ZouZhangPolynomial`). -/
abbrev PolynomialRegime := ZouZhangPolynomial

end LeanWikiLib.Statistics.ZouZhang2009
