/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.PriorFeasibility
import LeanWikiLib.OracleLasso.OracleMomentProblem
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Tactic

/-!
# Data-driven learning of oracle-compatible mixing measures

Feasibility of `𝒜(r,d,A,B)` is **not** the final scientific result. A learning
rule `T` must produce `π̂ₙ = T(Xₙ,Yₙ)` inside the oracle-compatible class
with probability tending to one.

This module separates:

* finite-sample feasibility of the target class (proved);
* the mathematical interface of a data-driven learning pipeline;
* existence of a pipeline whose induced weights are oracle-compatible (open).

A constructive scales→mixer map is **not** empirical Bayes unless it is derived
from marginal-likelihood estimation on observed data.
-/

namespace OracleLasso.OracleLearning

open OracleLasso.PriorFeasibility
open OracleLasso.OracleMomentProblem
open Filter Real MeasureTheory Topology

/-- Finite-sample oracle scales for total-likelihood weights. -/
structure OracleScales where
  r : ℝ
  d : ℝ
  A : ℝ
  B : ℝ
  hr : 0 < r
  hrd : r < d
  hB : 0 < B
  hBA : B < A

/-- Candidate learning procedures (mutually distinct estimators). -/
inductive LearningProcedure where
  | jointMarginalMAP
  | empiricalBayesMarginal
  | nonparametricMLE
  | hierarchicalHyperprior
  | emECME
  /-- Deterministic feasibility embedding of prescribed scales (not data-driven). -/
  | constructiveFeasibilityMap

/-- The target class for given scales is nonempty (re-export of feasibility). -/
theorem admissible_nonempty_of_scales (scales : OracleScales) :
    ∃ L H q : ℝ, AdmissibleTwoPoint scales.r scales.d scales.A scales.B L H q :=
  admissibleTwoPoint_nonempty scales.r scales.d scales.A scales.B
    scales.hr scales.hrd scales.hB scales.hBA

/-- HD asymptotic scale marker (candidate sufficient form, not a theorem):
`Aₙ / √(n log pₙ) → ∞` and `Bₙ / √n → 0`. -/
def HDOracleScaleMarker (n p : ℕ → ℕ) (A B : ℕ → ℝ) : Prop :=
  Tendsto (fun k =>
      A k /
        ((n k : ℝ).sqrt *
          (Real.log ((max (p k) 2 : ℕ) : ℝ)).sqrt))
    atTop atTop ∧
  Tendsto (fun k => B k / (n k : ℝ).sqrt) atTop (nhds 0)

/-! ## Mathematical learning interface

Connects observed data, a measurable learning rule, a parameterized mixing
family, the induced Laplace-tilt weight, effective EM penalties, and the
resulting regression estimator. The statistical index is `n`. Algorithmic EM
iteration indices are intentionally absent from this interface.
-/

/-- Parameterized family of mixing distributions through an induced weight
`w(θ, t)` (Laplace-tilt / EM effective rate at magnitude `t`). -/
structure MixingWeightFamily (Θ : Type*) where
  weight : Θ → ℝ → ℝ
  weight_nonneg : ∀ θ t, 0 ≤ weight θ t

/-- Measurable map from sample-size-indexed data to mixing hyperparameters. -/
structure MeasurableLearningRule
    (Ω : ℕ → Type*) (Θ : Type*)
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Θ] where
  learn : (n : ℕ) → Ω n → Θ
  measurable_learn : ∀ n, Measurable (learn n)

/-- Full data → prior → weight → estimator pipeline at growing dimension `p n`. -/
structure LearningPipeline
    (Ω : ℕ → Type*) (Θ : Type*) (p : ℕ → ℕ)
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Θ] where
  procedure : LearningProcedure
  family : MixingWeightFamily Θ
  rule : MeasurableLearningRule Ω Θ
  /-- Design / response package encoded in the sample space element. -/
  pilot : (n : ℕ) → Ω n → Fin (p n) → ℝ
  /-- Regression estimator produced after weighting (e.g. weighted LASSO / EM). -/
  estimator : (n : ℕ) → Ω n → Fin (p n) → ℝ

/-- Effective EM weights induced by the learned mixer at observed pilots. -/
noncomputable def LearningPipeline.effectiveWeight
    {Ω : ℕ → Type*} {Θ : Type*} {p : ℕ → ℕ}
    [∀ n, MeasurableSpace (Ω n)] [MeasurableSpace Θ]
    (pipe : LearningPipeline Ω Θ p) (n : ℕ) (ω : Ω n) : Fin (p n) → ℝ :=
  fun j => pipe.family.weight (pipe.rule.learn n ω) |pipe.pilot n ω j|

/-- True support of the coefficient sequence at sample size index `n`. -/
def trueSupport {p : ℕ} (beta0 : Fin p → ℝ) : Set (Fin p) :=
  {j | beta0 j ≠ 0}

/-- Soft-threshold / estimator support. -/
def estimatorSupport {p : ℕ} (β : Fin p → ℝ) : Set (Fin p) :=
  {j | β j ≠ 0}

/-- Open obligation: a concrete **data-driven** pipeline for `proc` whose induced
weights meet estimated oracle scales with probability → 1.

This is a genuine statistical proposition. It is not `True`, is not discharged by
feasibility alone, and excludes the pure constructive scales→mixer embedding
(`constructiveFeasibilityMap`), which does not observe data. -/
def ConcreteLearningRule (proc : LearningProcedure) : Prop :=
  proc ≠ LearningProcedure.constructiveFeasibilityMap ∧
    ∃ (Ω : ℕ → Type) (_ : ∀ n, MeasurableSpace (Ω n)) (Θ : Type)
      (_ : MeasurableSpace Θ) (p : ℕ → ℕ)
      (pipe : LearningPipeline Ω Θ p)
      (μ : (n : ℕ) → Measure (Ω n))
      (_ : ∀ n, IsProbabilityMeasure (μ n))
      (scaleEst : (n : ℕ) → Ω n → OracleScales),
        pipe.procedure = proc ∧
        Tendsto (fun n => (μ n).real
            {ω |
              let s := scaleEst n ω
              s.A ≤ pipe.family.weight (pipe.rule.learn n ω) s.r ∧
                pipe.family.weight (pipe.rule.learn n ω) s.d ≤ s.B})
          atTop (𝓝 1)

/-- Package of intended asymptotic scales (always constructible as data). -/
structure LearningConsistencySetup where
  n : ℕ → ℕ
  p : ℕ → ℕ
  scales : ℕ → OracleScales

/-- HD marker evaluated on a consistency setup. -/
def LearningConsistencySetup.hdMarker (s : LearningConsistencySetup) : Prop :=
  HDOracleScaleMarker s.n s.p (fun k => (s.scales k).A) (fun k => (s.scales k).B)

/-- Open research obligation: some data-driven procedure is oracle-compatible.
Unproved; do not inhabit by the constructive feasibility map. -/
def LearningConsistencyObligation : Prop :=
  ∃ proc : LearningProcedure, ConcreteLearningRule proc

/-- Legacy name retained for research docs: the open consistency obligation. -/
abbrev LearningConsistencyGoal := LearningConsistencyObligation

end OracleLasso.OracleLearning
