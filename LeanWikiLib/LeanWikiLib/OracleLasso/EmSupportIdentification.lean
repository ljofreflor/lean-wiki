/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Optimization.WeightedLassoStability
import Mathlib.Tactic

/-!
# Finite support identification during EM (Theorem VIII, orthogonal core)

If EM weight iterates converge geometrically to a limit with a strict
selection margin, then after finitely many iterations the soft-threshold
support matches the limit support.

Deterministic corollary of support stability + a contraction bound.
Does **not** prove that the hierarchical EM map is contractive.
-/

namespace OracleLasso.EmSupportIdentification

open LeanWikiLib.Optimization.WeightedLassoStability
open Real

theorem support_eq_limit_of_margin
    (n lamHat lamk Z : ℝ) (hn : 0 < n)
    (hHat : 0 ≤ lamHat) (hk : 0 ≤ lamk)
    (hmargin : abs (lamk - lamHat) < selectionMargin n lamHat Z) :
    (orthogonalMap n lamk Z = 0 ↔ orthogonalMap n lamHat Z = 0) :=
  support_stable_of_margin n lamHat lamk Z hn hHat hk hmargin

/-- Geometric weight error bound implies eventual support identification
once `C * rho^K < margin`. -/
theorem finite_support_id_of_geometric
    (n lamHat Z C rho : ℝ) (lam : ℕ → ℝ)
    (hn : 0 < n) (hHat : 0 ≤ lamHat)
    (hC : 0 ≤ C) (hrho : 0 ≤ rho) (hrho1 : rho ≤ 1)
    (hkpos : ∀ k, 0 ≤ lam k)
    (hgeom : ∀ k, abs (lam k - lamHat) ≤ C * rho ^ k)
    (hK : ∃ K : ℕ, C * rho ^ K < selectionMargin n lamHat Z) :
    ∃ K : ℕ, ∀ k, K ≤ k →
      (orthogonalMap n (lam k) Z = 0 ↔ orthogonalMap n lamHat Z = 0) := by
  obtain ⟨K, hKlt⟩ := hK
  refine ⟨K, fun k hk => ?_⟩
  have hbound : abs (lam k - lamHat) ≤ C * rho ^ k := hgeom k
  have hpow : rho ^ k ≤ rho ^ K := pow_le_pow_of_le_one hrho hrho1 hk
  have hdecay : C * rho ^ k ≤ C * rho ^ K :=
    mul_le_mul_of_nonneg_left hpow hC
  have hlt : abs (lam k - lamHat) < selectionMargin n lamHat Z :=
    lt_of_le_of_lt (le_trans hbound hdecay) hKlt
  exact support_eq_limit_of_margin n lamHat (lam k) Z hn hHat (hkpos k) hlt

end OracleLasso.EmSupportIdentification
