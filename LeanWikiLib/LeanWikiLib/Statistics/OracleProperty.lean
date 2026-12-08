/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Optimization.AdaptiveLasso
import Mathlib.Tactic

/-!
# Abstract Fan–Li / Fan–Peng oracle property schema

Oracle **properties** (selection consistency + asymptotic normality matching the
oracle MLE on the true support) — distinct from oracle **inequalities**.

Source templates: Fan–Li (2001), Fan–Peng (2004), Zou (2006), Huang–Ma–Zhang
(2008), Zou–Zhang (2009), Fan–Lv (2011).
-/

namespace LeanWikiLib.Statistics.OracleProperty

open LeanWikiLib.Optimization

/-- Selection consistency in probability: abstract marker that the estimator
recovers the true support with probability tending to one.

The probabilistic quantifier is left as a Prop parameter `P` so that source
theorems can specialize without encoding a measure theory stack here. -/
def SelectionConsistency (P : Prop) : Prop := P

/-- Asymptotic normality matching an oracle active-set benchmark.

`NormStmt` is the source-specific CLT claim (e.g. after studentization by the
restricted Fisher information). -/
def AsymptoticNormality (NormStmt : Prop) : Prop := NormStmt

/-- Fan–Li oracle property: selection consistency and oracle asymptotic normality. -/
def OracleProperty (Sel NormStmt : Prop) : Prop :=
  SelectionConsistency Sel ∧ AsymptoticNormality NormStmt

/-- Deterministic support recovery (finite-sample exact oracle event). -/
def ExactSupportRecovery {ι : Type*} (β βhat : ι → ℝ) : Prop :=
  OracleSelection β βhat

/-- Weak oracle (Fan–Lv / Lv–Fan): sparsity of the inactive block plus an
`L_∞` rate on the active block — strictly weaker than asymptotic normality. -/
def WeakOracleProperty (Sparse ActiveRate : Prop) : Prop :=
  Sparse ∧ ActiveRate

end LeanWikiLib.Statistics.OracleProperty
