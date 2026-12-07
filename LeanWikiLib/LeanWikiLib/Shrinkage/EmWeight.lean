/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import LeanWikiLib.Shrinkage.LogPenalty
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic

/-!
# EM / one-step weights from Laplace-rate mixers

* glm-oracle: `w(t)=∫ λ² e^{-tλ} dπ / ∫ λ e^{-tλ} dπ`
* GDP / Armagan–Dunson–Lee: Gamma mixer ⇒ `(α+1)/(η+t)`
* Leng–Tran–Nott BaLasso / Griffin–Brown NEG: related hierarchical adaptive
  shrinkage (distinct hierarchies — see wiki sources)

Closed-form Gamma identity via tilted Gamma moments.
-/

namespace LeanWikiLib.Shrinkage

open Real

/-- Tilted Gamma moment factor equal to the Laplace transform moment of
`λ ↦ λ^k` against a `Gamma(α,η)` density after the `e^{-tλ}` tilt. -/
noncomputable def gammaTiltedMoment (α η t k : ℝ) : ℝ :=
  η ^ α / Gamma α * Gamma (α + k) / (η + t) ^ (α + k)

noncomputable def emWeightFromMoments (m2 m1 : ℝ) : ℝ :=
  m2 / m1

noncomputable def gammaEmWeight (α η t : ℝ) : ℝ :=
  emWeightFromMoments (gammaTiltedMoment α η t 2) (gammaTiltedMoment α η t 1)

theorem gammaEmWeight_eq
    (α η t : ℝ) (hα : 0 < α) (hη : 0 < η) (ht : 0 ≤ t) :
    gammaEmWeight α η t = (α + 1) / (η + t) := by
  have hηt : 0 < η + t := add_pos_of_pos_of_nonneg hη ht
  have hα1 : 0 < α + 1 := by linarith
  have hGα : Gamma α ≠ 0 := (Gamma_pos_of_pos hα).ne'
  have hGα1 : Gamma (α + 1) ≠ 0 := (Gamma_pos_of_pos hα1).ne'
  have hrec2 : Gamma (α + 2) = (α + 1) * Gamma (α + 1) := by
    simpa [show α + 2 = α + 1 + 1 by ring] using Gamma_add_one hα1.ne'
  have hpow : (η + t) ^ (α + 2) = (η + t) ^ (α + 1) * (η + t) := by
    simpa [show α + 2 = α + 1 + 1 by ring] using rpow_add_one hηt.ne' (α + 1)
  simp only [gammaEmWeight, emWeightFromMoments, gammaTiltedMoment]
  rw [hpow, hrec2]
  field_simp [hGα, hGα1, hηt.ne']

theorem gammaEmWeight_eq_logPenaltyWeight
    (α η t : ℝ) (hα : 0 < α) (hη : 0 < η) (ht : 0 ≤ t) :
    gammaEmWeight α η t = logPenaltyWeight (α + 1) η t := by
  rw [gammaEmWeight_eq α η t hα hη ht, logPenaltyWeight_eq_div]

/-- Large-signal vanishing of the Gamma EM weight (Fan–Li unbiasedness form). -/
theorem gammaEmWeight_lt_of_large
    (α η t ε : ℝ) (hα : 0 < α) (hη : 0 < η) (hε : 0 < ε)
    (ht : (α + 1) / ε - η < t) (ht0 : 0 ≤ t) :
    gammaEmWeight α η t < ε := by
  have hw := gammaEmWeight_eq α η t hα hη ht0
  rw [hw]
  have hηt : 0 < η + t := add_pos_of_pos_of_nonneg hη ht0
  have h : (α + 1) / ε < η + t := by linarith
  have h' : α + 1 < ε * (η + t) := by
    have := (div_lt_iff₀ hε).mp h
    linarith
  exact (div_lt_iff₀ hηt).mpr h'

end LeanWikiLib.Shrinkage
