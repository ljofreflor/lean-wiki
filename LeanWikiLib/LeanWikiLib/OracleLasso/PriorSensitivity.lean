/-
Copyright (c) 2026 glm-oracle contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: glm-oracle
-/
import LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
import LeanWikiLib.Analysis.LaplaceTransform.FiniteWeightDeriv
import LeanWikiLib.Optimization.WeightedLassoStability
import Mathlib.Tactic

/-!
# Inverse-prior restrictions from dynamical stability

If EM weights come from a two-point mixer with rate gap `(H-L)`, coefficient
perturbations of size `ε` move weights by at most `((H-L)²/4)·ε`, via
`w' = −Var` and Popoviciu's variance bound `Var ≤ (H−L)²/4`.

The inequality `((H-L)²/4)·ε < Δ` is a **sufficient** stability certificate
ensuring that coefficient errors of size `ε` keep weights inside a
selection-margin ball of radius `Δ`. It is **not** a necessary condition on
the prior: sharper variance control, smaller local gaps, or alternative
contraction analyses may certify stability under weaker gap restrictions.

A diverging maximum rate does not by itself imply escape of a nonvanishing
probability mass to infinity, lack of tightness, or divergence of moments.

This is a consequence of Popoviciu Lipschitz control, not a prescription of a
named prior family.
-/

namespace OracleLasso.PriorSensitivity

open LeanWikiLib.Analysis.LaplaceTransform.PriorSensitivity
open LeanWikiLib.Optimization.WeightedLassoStability
open Real

/-- Re-export: two-point EM weight is locally Lipschitz with constant `(H-L)²/4`. -/
theorem emWeight_lipschitz_of_twoPoint
    (L H q : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q) (t1 t2 : ℝ) :
    |LeanWikiLib.Analysis.LaplaceTransform.Weight.twoPointWeight L H q t1 -
        LeanWikiLib.Analysis.LaplaceTransform.Weight.twoPointWeight L H q t2| ≤
      ((H - L) ^ 2 / 4) * |t1 - t2| :=
  twoPointWeight_lipschitz L H q hL hLH hq t1 t2

/-- Sufficient stability certificate: coefficient error `ε` keeps the weight
inside a selection margin `Δ` whenever `((H-L)²/4)·ε < Δ`. Not necessary. -/
theorem margin_stable_under_coeff_pert
    (L H q t ε Δ : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hε : 0 ≤ ε) (hrest : ((H - L) ^ 2 / 4) * ε < Δ) :
    ∀ t', |t' - t| ≤ ε →
      |LeanWikiLib.Analysis.LaplaceTransform.Weight.twoPointWeight L H q t' -
          LeanWikiLib.Analysis.LaplaceTransform.Weight.twoPointWeight L H q t| < Δ :=
  weight_pert_lt_margin_of_coeff_pert L H q t ε Δ hL hLH hq hε hrest

/-- Combined with orthogonal support stability: if the weight perturbation
induced by a coefficient error stays below the selection margin, the
soft-threshold support is unchanged. -/
theorem support_stable_of_coeff_pert_below_margin
    (n L H q t ε Z : ℝ) (hL : 0 < L) (hLH : L < H) (hq : 0 < q)
    (hn : 0 < n) (hε : 0 ≤ ε)
    (hwStar : 0 ≤ LeanWikiLib.Analysis.LaplaceTransform.Weight.twoPointWeight L H q t)
    (hrest :
      ((H - L) ^ 2 / 4) * ε <
        selectionMargin n
          (LeanWikiLib.Analysis.LaplaceTransform.Weight.twoPointWeight L H q t) Z) :
    ∀ t', |t' - t| ≤ ε →
      0 ≤ LeanWikiLib.Analysis.LaplaceTransform.Weight.twoPointWeight L H q t' →
      (orthogonalMap n
          (LeanWikiLib.Analysis.LaplaceTransform.Weight.twoPointWeight L H q t') Z = 0 ↔
        orthogonalMap n
          (LeanWikiLib.Analysis.LaplaceTransform.Weight.twoPointWeight L H q t) Z = 0) := by
  intro t' ht' hw'
  have hΔ := weight_pert_lt_margin_of_coeff_pert L H q t ε
    (selectionMargin n
      (LeanWikiLib.Analysis.LaplaceTransform.Weight.twoPointWeight L H q t) Z)
    hL hLH hq hε hrest t' ht'
  exact support_stable_of_margin n
    (LeanWikiLib.Analysis.LaplaceTransform.Weight.twoPointWeight L H q t)
    (LeanWikiLib.Analysis.LaplaceTransform.Weight.twoPointWeight L H q t')
    Z hn hwStar hw' hΔ

/-- Gap consequence of the **sufficient** Popoviciu stability budget:
`((H−L)²/4)·ε < Δ` with `ε > 0` forces `|H−L| < 2 √(Δ/ε)`.

This is an implication of the certificate, not a necessary prior restriction.
It does not prescribe Gamma/horseshoe/DP families. -/
theorem rate_gap_lt_of_stability_budget
    (L H ε Δ : ℝ) (hε : 0 < ε) (_hΔ : 0 ≤ Δ)
    (hrest : ((H - L) ^ 2 / 4) * ε < Δ) :
    |H - L| < 2 * Real.sqrt (Δ / ε) := by
  have hnn : 0 ≤ (H - L) ^ 2 := sq_nonneg _
  have h4 : (H - L) ^ 2 * ε < 4 * Δ := by
    have := mul_lt_mul_of_pos_right hrest (by norm_num : (0 : ℝ) < 4)
    convert this using 1 <;> ring
  have hsq : (H - L) ^ 2 < 4 * (Δ / ε) := by
    calc
      (H - L) ^ 2 = ((H - L) ^ 2 * ε) * ε⁻¹ := by field_simp [hε.ne']
      _ < (4 * Δ) * ε⁻¹ := mul_lt_mul_of_pos_right h4 (inv_pos.mpr hε)
      _ = 4 * (Δ / ε) := by field_simp [hε.ne']
  have hsqrt4 : Real.sqrt 4 = 2 := by
    refine (Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)).2 ?_
    norm_num
  have hmul : Real.sqrt (4 * (Δ / ε)) = 2 * Real.sqrt (Δ / ε) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), hsqrt4]
  have habs : Real.sqrt ((H - L) ^ 2) = |H - L| := sqrt_sq_eq_abs _
  rw [← habs, ← hmul]
  exact Real.sqrt_lt_sqrt hnn hsq

/-- Finite discrete mixers inherit the same Lipschitz/prior-gap budget via
Popoviciu (`FiniteWeightDeriv`). -/
theorem finiteEmWeight_lipschitz
    {ι : Type*} [Fintype ι] (rate p : ι → ℝ) (L H : ℝ)
    (hp : ∀ i, 0 ≤ p i) (hrate : ∀ i, 0 ≤ rate i)
    (hL : ∀ i, L ≤ rate i) (hH : ∀ i, rate i ≤ H)
    (hm1 : ∀ u, 0 < LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer.finiteM1 rate p u)
    (t1 t2 : ℝ) :
    |LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer.finiteWeight rate p t1 -
        LeanWikiLib.Analysis.LaplaceTransform.FiniteMixer.finiteWeight rate p t2| ≤
      ((H - L) ^ 2 / 4) * |t1 - t2| :=
  LeanWikiLib.Analysis.LaplaceTransform.FiniteWeightDeriv.finiteWeight_lipschitz
    rate p L H hp hrate hL hH hm1 t1 t2

end OracleLasso.PriorSensitivity
