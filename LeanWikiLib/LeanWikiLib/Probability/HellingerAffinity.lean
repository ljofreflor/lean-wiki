/-
Copyright (c) 2026 LeanWiki contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: LeanWiki
-/
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic

/-!
# Hellinger affinity algebra from a cosine (bounded) gap

If a bounded test separates two densities by `Δ` and the Hellinger affinity is
`ρ`, the Cauchy–Schwarz factorization of the authentic marginal MAP proof yields

`Δ² ≤ (2 - 2ρ)(2 + 2ρ) ≤ 8(1 - ρ)`.

Hence `ρ ≤ exp(-Δ²/8)`. These inequalities are purely algebraic; the integral
identification of `Δ` with the normal–Laplace cosine gap is separate.
-/

namespace LeanWikiLib.Probability.HellingerAffinity

open Real

/-- Algebraic bound: `(2-2ρ)(2+2ρ) ≤ 8(1-ρ)` whenever `ρ ≤ 1`. -/
theorem two_minus_two_mul_two_plus_two_le_eight {ρ : ℝ} (hρ : ρ ≤ 1) :
    (2 - 2 * ρ) * (2 + 2 * ρ) ≤ 8 * (1 - ρ) := by
  have hfac : (2 - 2 * ρ) * (2 + 2 * ρ) = 4 * (1 - ρ) * (1 + ρ) := by ring
  have h1 : 0 ≤ 1 - ρ := sub_nonneg.mpr hρ
  have h2 : 1 + ρ ≤ 2 := by linarith
  calc
    (2 - 2 * ρ) * (2 + 2 * ρ) = 4 * (1 - ρ) * (1 + ρ) := hfac
    _ ≤ 4 * (1 - ρ) * 2 := by nlinarith
    _ = 8 * (1 - ρ) := by ring

/-- From the Cauchy–Schwarz factorization `Δ² ≤ (2-2ρ)(2+2ρ)` deduce `Δ² ≤ 8(1-ρ)`. -/
theorem sq_gap_le_eight_mul_one_sub {Δ ρ : ℝ} (hρ : ρ ≤ 1)
    (hΔ : Δ ^ 2 ≤ (2 - 2 * ρ) * (2 + 2 * ρ)) :
    Δ ^ 2 ≤ 8 * (1 - ρ) :=
  hΔ.trans (two_minus_two_mul_two_plus_two_le_eight hρ)

/-- `1 - u ≤ e^{-u}` rewritten for the affinity gap. -/
theorem one_sub_le_exp_neg_of_nonneg (u : ℝ) :
    1 - u ≤ exp (-u) :=
  one_sub_le_exp_neg u

/-- If `Δ²/8 ≤ 1 - ρ` and `ρ ≤ 1`, then `ρ ≤ exp(-Δ²/8)`. -/
theorem affinity_le_exp_of_gap {Δ ρ : ℝ} (_hρ1 : ρ ≤ 1)
    (hgap : Δ ^ 2 / 8 ≤ 1 - ρ) :
    ρ ≤ exp (-(Δ ^ 2) / 8) := by
  have hle : ρ ≤ 1 - Δ ^ 2 / 8 := by linarith
  have hexp : 1 - Δ ^ 2 / 8 ≤ exp (-(Δ ^ 2) / 8) := by
    simpa [neg_div] using one_sub_le_exp_neg_of_nonneg (Δ ^ 2 / 8)
  exact hle.trans hexp

/-- Packaging used by Lemma 10: CS gap plus algebra yields the exponential affinity bound. -/
theorem affinity_le_exp_of_cs_gap {Δ ρ : ℝ} (hρ1 : ρ ≤ 1)
    (hΔ : Δ ^ 2 ≤ (2 - 2 * ρ) * (2 + 2 * ρ)) :
    ρ ≤ exp (-(Δ ^ 2) / 8) := by
  have h8 := sq_gap_le_eight_mul_one_sub (Δ := Δ) hρ1 hΔ
  have hgap : Δ ^ 2 / 8 ≤ 1 - ρ :=
    (div_le_iff₀ (by norm_num : (0 : ℝ) < 8)).2 (by linarith [h8])
  exact affinity_le_exp_of_gap (Δ := Δ) hρ1 hgap

end LeanWikiLib.Probability.HellingerAffinity
