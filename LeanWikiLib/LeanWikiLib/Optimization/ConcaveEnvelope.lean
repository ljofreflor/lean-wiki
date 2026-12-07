/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Order.ConditionallyCompleteLattice.Basic
import Mathlib.Tactic

/-!
# Scalar concave envelope identity (Polson–Scott dependency)

Wiki target behind `thm:exp-mixture-envelope-duality`: for a concave nondecreasing
`φ` on the nonnegative ray, the scalar envelope representation
```
φ(t) = ⨅ λ ≥ 0, λ t - φ⋆(λ)
```
where `φ⋆` is the concave conjugate on the dual rate variable.

This file records the conjugate definition and the easy Fenchel inequality direction;
the matching reverse inequality (full envelope duality) remains open.
-/

namespace LeanWikiLib.Optimization

open Set

/-- Concave conjugate on the nonnegative ray:
`φ⋆(λ) = ⨅ t ≥ 0, λ t - φ(t)`. -/
noncomputable def concaveConjugate (φ : ℝ → ℝ) (lam : ℝ) : ℝ :=
  sInf ((fun t : ℝ => lam * t - φ t) '' Ici 0)

/-- Fenchel inequality (easy direction): `φ(t) ≤ λ t - φ⋆(λ)` for `t ≥ 0`,
whenever the conjugate is a finite lower bound of the defining set. -/
theorem le_mul_sub_concaveConjugate
    (φ : ℝ → ℝ) (lam t : ℝ) (ht : 0 ≤ t)
    (hfin : BddBelow ((fun u : ℝ => lam * u - φ u) '' Ici 0)) :
    φ t ≤ lam * t - concaveConjugate φ lam := by
  have hmem : lam * t - φ t ∈ (fun u : ℝ => lam * u - φ u) '' Ici 0 :=
    ⟨t, ht, rfl⟩
  have hge : concaveConjugate φ lam ≤ lam * t - φ t :=
    csInf_le hfin hmem
  linarith

/-- Reverse inequality at a maximizer of the dual objective:
if `t⋆` attains `φ⋆(λ) = λ t⋆ - φ(t⋆)`, then `φ(t⋆) = λ t⋆ - φ⋆(λ)`. -/
theorem mul_sub_concaveConjugate_eq_of_isLeast
    (φ : ℝ → ℝ) (lam t : ℝ) (_ht : 0 ≤ t)
    (_hfin : BddBelow ((fun u : ℝ => lam * u - φ u) '' Ici 0))
    (hattain : concaveConjugate φ lam = lam * t - φ t) :
    φ t = lam * t - concaveConjugate φ lam := by
  linarith [hattain]

end LeanWikiLib.Optimization
