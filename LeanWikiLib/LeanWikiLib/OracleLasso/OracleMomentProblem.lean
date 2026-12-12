/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Analysis.LaplaceTransform.Weight
import LeanWikiLib.OracleLasso.PriorFeasibility
import Mathlib.Tactic

/-!
# Oracle weight restrictions as generalized moment constraints

For tilted moments `m₁(t) = ∫ λ e^{-tλ} π(dλ)` and `m₂(t) = ∫ λ² e^{-tλ} π(dλ)`
with `m₁(t) > 0`,
```
w(t) ≥ A  ⟺  m₂(t) − A m₁(t) ≥ 0  ⟺  ∫ λ(λ−A) e^{-tλ} π(dλ) ≥ 0,
w(t) ≤ B  ⟺  m₂(t) − B m₁(t) ≤ 0  ⟺  ∫ λ(λ−B) e^{-tλ} π(dλ) ≤ 0.
```
The integral forms are recorded as the intended measure-theoretic reading of
the algebraic moment predicates used in LeanWiki `Weight`.
-/

namespace OracleLasso.OracleMomentProblem

open LeanWikiLib.Analysis.LaplaceTransform.Weight
open OracleLasso.PriorFeasibility

/-- Algebraic inactive oracle constraint. -/
def InactiveMomentConstraint (m1 m2 A : ℝ) : Prop :=
  0 ≤ m2 - A * m1

/-- Algebraic active oracle constraint. -/
def ActiveMomentConstraint (m1 m2 B : ℝ) : Prop :=
  m2 - B * m1 ≤ 0

/-- Equivalence: weight lower bound ↔ inactive moment inequality. -/
theorem inactive_iff_weight
    (m1 m2 A : ℝ) (hm1 : 0 < m1) :
    A ≤ emWeightOfMoments m1 m2 ↔ InactiveMomentConstraint m1 m2 A :=
  weight_ge_iff_moment m1 m2 A hm1

/-- Equivalence: weight upper bound ↔ active moment inequality. -/
theorem active_iff_weight
    (m1 m2 B : ℝ) (hm1 : 0 < m1) :
    emWeightOfMoments m1 m2 ≤ B ↔ ActiveMomentConstraint m1 m2 B :=
  weight_le_iff_moment m1 m2 B hm1

/-- Finite-sample admissible set (algebraic two-point form). -/
def AdmissibleTwoPoint (r d A B L H q : ℝ) : Prop :=
  0 < L ∧ L < B ∧ B < A ∧ A < H ∧ 0 < q ∧
    A ≤ twoPointWeight L H q r ∧ twoPointWeight L H q d ≤ B

/-- Nonemptiness of the algebraic admissible class. -/
theorem admissibleTwoPoint_nonempty
    (r d A B : ℝ)
    (hr : 0 < r) (hrd : r < d) (hB : 0 < B) (hBA : B < A) :
    ∃ L H q : ℝ, AdmissibleTwoPoint r d A B L H q :=
  admissible_nonempty r d A B hr hrd hB hBA

end OracleLasso.OracleMomentProblem
