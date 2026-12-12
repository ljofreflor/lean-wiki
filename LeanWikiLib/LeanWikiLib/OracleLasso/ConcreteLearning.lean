/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.OracleLasso.PriorFeasibility
import LeanWikiLib.OracleLasso.OracleLearning
import Mathlib.Tactic

/-!
# Constructive feasibility map into the admissible prior class

Extracts the constructive two-point feasibility witness as an explicit
function of the target oracle scales. This is a deterministic map
`scales ↦ (L,H,q)` that is guaranteed to land in `𝒜(r,d,A,B)`.

It is **not** a data-driven estimator and is **not** empirical Bayes: the
scales `(r,d,A,B)` may themselves depend on unknown design quantities. The
remaining obligation is to estimate those scales (or an equivalent reference
weight) from data so that the output enters the stability region of the
orthogonal soft-threshold transfer theorems.
-/

namespace OracleLasso.ConcreteLearning

open OracleLasso.PriorFeasibility
open OracleLasso.OracleLearning
open LeanWikiLib.Analysis.LaplaceTransform.Weight
open Real

/-- Explicit low rate: half the active target. -/
noncomputable def defaultL (B : ℝ) : ℝ := B / 2

/-- Explicit high rate from the large-H construction. -/
noncomputable def defaultH (L A B r d : ℝ) : ℝ := largeH L A B r d

/-- Explicit odds: midpoint of the feasible interval. -/
noncomputable def defaultQ (L H A B r d : ℝ) : ℝ :=
  (qLo L H A r + qHi L H B d) / 2

/-- Concrete certificate constructor (definitional form of
`exists_twoPoint_certificate`). -/
noncomputable def mkCertificate
    (scales : OracleScales) : TwoPointCertificate scales.r scales.d scales.A scales.B :=
  let L := defaultL scales.B
  let H := defaultH L scales.A scales.B scales.r scales.d
  let q := defaultQ L H scales.A scales.B scales.r scales.d
  have hL : 0 < L := half_pos scales.hB
  have hLB : L < scales.B := half_lt_self scales.hB
  have hA : 0 < scales.A := lt_trans scales.hB scales.hBA
  have hAH : scales.A < H := largeH_gt_A L scales.A scales.B scales.r scales.d hA
  have hH2A : 2 * scales.A ≤ H := largeH_ge_two_A L scales.A scales.B scales.r scales.d
  have hHexp :
      L + Real.log (max (2 * kappa L scales.A scales.B) 1) /
          (scales.d - scales.r) + 1 ≤ H :=
    le_max_right _ _
  have hcompat :=
    qLo_le_qHi_of_largeH L scales.A scales.B scales.r scales.d H
      hL scales.hB hLB scales.hBA scales.hrd hH2A hHexp
  have hAL : L < scales.A := lt_trans hLB scales.hBA
  have hBH : scales.B < H := lt_trans scales.hBA hAH
  have hq : 0 < q := by
    have h1 := qLo_pos L H scales.A scales.r hL hAL hAH
    have h2 := qHi_pos L H scales.B scales.d hL hLB hBH
    dsimp [q, defaultQ]
    positivity
  have hLo : qLo L H scales.A scales.r ≤ q := by
    dsimp [q, defaultQ]
    linarith [hcompat]
  have hHi : q ≤ qHi L H scales.B scales.d := by
    dsimp [q, defaultQ]
    linarith [hcompat]
  { L := L, H := H, q := q
    hL := hL, hLB := hLB, hBA := scales.hBA, hAH := hAH
    hq := hq, hLo := hLo, hHi := hHi }

/-- The concrete map lands in the finite-sample admissible class. -/
theorem mkCertificate_meets_scales (scales : OracleScales) :
    scales.A ≤ twoPointWeight (mkCertificate scales).L (mkCertificate scales).H
      (mkCertificate scales).q scales.r ∧
    twoPointWeight (mkCertificate scales).L (mkCertificate scales).H
      (mkCertificate scales).q scales.d ≤ scales.B :=
  ⟨certificate_satisfies_inactive (mkCertificate scales),
    certificate_satisfies_active (mkCertificate scales)⟩

/-- Procedure tag: constructive feasibility embedding, **not** empirical Bayes. -/
def procedure : LearningProcedure := LearningProcedure.constructiveFeasibilityMap

/-- Induced coordinate weight at argument `t` from the feasibility mixer. -/
noncomputable def learnedWeight (scales : OracleScales) (t : ℝ) : ℝ :=
  let c := mkCertificate scales
  twoPointWeight c.L c.H c.q t

theorem learnedWeight_meets_inactive (scales : OracleScales) :
    scales.A ≤ learnedWeight scales scales.r :=
  (mkCertificate_meets_scales scales).1

theorem learnedWeight_meets_active (scales : OracleScales) :
    learnedWeight scales scales.d ≤ scales.B :=
  (mkCertificate_meets_scales scales).2

/-- Scale-transfer: a constructive mixer built from stricter estimated scales
`(Â ≥ A, B̂ ≤ B)` with the same pilot magnitudes still meets the true targets.
This reduces data-driven oracle learning to consistent scale estimation; it does
**not** inhabit `ConcreteLearningRule`. -/
theorem learnedWeight_meets_true_of_stricter_scales
    (trueScales estScales : OracleScales)
    (hr : trueScales.r = estScales.r) (hd : trueScales.d = estScales.d)
    (hA : trueScales.A ≤ estScales.A) (hB : estScales.B ≤ trueScales.B) :
    trueScales.A ≤ learnedWeight estScales trueScales.r ∧
      learnedWeight estScales trueScales.d ≤ trueScales.B := by
  have hmeet := mkCertificate_meets_scales estScales
  refine ⟨?_, ?_⟩
  · -- A ≤ Â ≤ w(r̂) = w(r)
    have : estScales.A ≤ learnedWeight estScales estScales.r := hmeet.1
    rw [← hr] at this
    exact le_trans hA this
  · -- w(d̂) = w(d) ≤ B̂ ≤ B
    have : learnedWeight estScales estScales.d ≤ estScales.B := hmeet.2
    rw [← hd] at this
    exact le_trans this hB

/-- The constructive map does **not** inhabit `ConcreteLearningRule`, which
requires a data-driven procedure distinct from `constructiveFeasibilityMap`. -/
theorem not_concreteLearningRule_of_feasibilityMap :
    ¬ ConcreteLearningRule procedure := by
  intro h
  exact h.1 rfl

end OracleLasso.ConcreteLearning
